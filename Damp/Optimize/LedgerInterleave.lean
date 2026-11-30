/-
Interleave adjacent complementary-guard blocks around `phash`-bearing statements
(`--O3 --ledger-opt`).

When a circuit executes one guarded branch `A` (e.g., Red) followed immediately
by a variable-disjoint complementary-guard branch `B` (e.g., Blue), each
containing `phash`-bearing statements (like `is_red`/`is_blue` or `sendShielded`
`zswap-cn`/`zswap-cc`), interleaving `A` and `B` statement-chunks at `phash`
points brings both branches' witnesses and ledger reads into scope before each
paired `phash`, enabling `Circuit.shareBranchPhash` inside `optimizeMax` to
share the persistent hashes across the two branches.

Not `Pass.Sound` (the order of inactive-vs-active ledger reads/groups changes,
so the public transcript/groups differ), but `Pass.SoundLedger`
(`Damp/Proofs/Optimize/LedgerInterleave.lean`): for any `Prims` and any
`Exec.Oracles`, the inactive branch's witnesses and ledger statements leave the
private state, private transcript, and ledger state unchanged and commute past
the active branch's statements up to `Exec.State.obs`.

When `B` asks a user's witness or another contract, the blocks are interleaved
only if every statement of `A` certainly succeeds where `A`'s guard is 0
(`interleaveSafe`): a call that fails in `A` then never asks `B`'s question
first.
-/
import Damp.Optimize.MergeChecks
import Damp.Optimize.HashRanges
import Damp.Optimize.LedgerMerge
import Damp.Optimize.WitnessIfMerge
import Damp.Optimize.DeadPhash

namespace Damp.IR

namespace LedgerInterleave

/-- Variables read by a statement, including `witness` `args` and `ledger` `ops`
    (needed by `Exec.step`, which evaluates witness `args`). -/
def lrUses : Stmt → List Var
  | .bind _ _ e | .assert e _ | .constrain e _ => e.vars
  | .witness g _ args _ _ => g.vars ++ Expr.varsList args
  | .ledger g _ ops => g.vars ++ opsVars ops
  | .bindVal _ _ e => e.vars
  | .constrainEq a b => a.vars ++ b.vars
  | .unpack _ e _ => e.vars
  | .witnessTyped g _ args _ _ => g.vars ++ Expr.varsList args
  | .ledgerTyped g _ ops => g.vars ++ opsVars ops

/-- Whether a statement is one of the typed statements, which are never interleaved. -/
def isTypedStmt : Stmt → Bool
  | .bindVal .. | .constrainEq .. | .unpack .. | .witnessTyped .. | .ledgerTyped .. => true
  | _ => false

mutual
/-- Whether an expression contains any `.phash`. -/
def exprHasPhash : Expr → Bool
  | .phash .. => true
  | .add a b | .mul a b | .eq a b | .lt _ a b => exprHasPhash a || exprHasPhash b
  | .select c a b => exprHasPhash c || exprHasPhash a || exprHasPhash b
  | .neg a | .disclose a | .divmod _ _ a => exprHasPhash a
  | .hash xs | .zop _ xs => exprListHasPhash xs
  | _ => false
def exprListHasPhash : List Expr → Bool
  | [] => false
  | x :: xs => exprHasPhash x || exprListHasPhash xs
end

/-- Whether a statement mentions `.phash`. -/
def stmtHasPhash : Stmt → Bool
  | .bind _ _ e => exprHasPhash e
  | .assert c _ => exprHasPhash c
  | .constrain e _ => exprHasPhash e
  | .witness g _ args _ _ => exprHasPhash g || exprListHasPhash args
  | .ledger g _ ops => exprHasPhash g || ops.any fun op => (op.encode .const).any exprHasPhash
  | .bindVal _ _ e | .unpack _ e _ => exprHasPhash e
  | .constrainEq a b => exprHasPhash a || exprHasPhash b
  | .witnessTyped g _ args _ _ => exprHasPhash g || exprListHasPhash args
  | .ledgerTyped g _ ops => exprHasPhash g || ops.any fun op => (op.encode .const).any exprHasPhash

/-- Guard expression of a `.witness` or `.ledger` statement, if any. -/
def stmtGuard? : Stmt → Option Expr
  | .witness g _ _ _ _ => some g
  | .ledger g _ _ => some g
  | _ => none

/-- Whether an expression is a bare variable (whose evaluation is total). -/
def isVarExpr : Expr → Bool
  | .var _ => true
  | _ => false

/-- Conservatively check whether `e` must evaluate to `0` whenever `g` evaluates to `0`
    under the bindings in `D`. Because `.select` evaluates both branches before branching,
    either branch being `.const 0` while the other implies `0` (or both implying `0`)
    forces `e = 0` whenever `e` is defined. -/
def guardImpliesZero (D : Defs) (g : Expr) : Nat → Expr → Bool
  | 0, e => e == g || D.resolve e == D.resolve g
  | fuel + 1, e =>
      if e == g || D.resolve e == D.resolve g then true
      else match D.resolve e with
        | .const 0 => true
        | .mul a b => guardImpliesZero D g fuel a || guardImpliesZero D g fuel b
        | .select _ a b =>
            (a == .const 0 && guardImpliesZero D g fuel b) ||
            (b == .const 0 && guardImpliesZero D g fuel a) ||
            (guardImpliesZero D g fuel a && guardImpliesZero D g fuel b)
        | _ =>
            match e with
            | .var v => match D.lookup v with
              | some d => guardImpliesZero D g fuel d
              | none => false
            | _ => false

/-- Whether statement guard `g'` resolves to `D.resolve g`, or is a variable whose
    `D`-definition implies `0` whenever `g = 0`. -/
def guardZeroAt (D : Defs) (g g' : Expr) : Bool :=
  D.resolve g' == D.resolve g || (isVarExpr g' && guardImpliesZero D g 4 g')

/-- Forget any binding whose target or RHS mentions a variable in `vs`. -/
def defsForget (vs : List Var) (D : Defs) : Defs :=
  D.filter fun (v, e) => !vs.contains v && e.vars.all (!vs.contains ·)

/-- Whether `s` definitely checks `asBool` on a guard equivalent to `D.resolve g`
    whose own variables do not intersect `forbidden`. -/
def guardChecked (D : Defs) (g : Expr) (forbidden : List Var) : Stmt → Bool
  | .witness g' _ _ (_ :: _) _ => D.resolve g' == D.resolve g && g'.vars.all (!forbidden.contains ·)
  | .ledger g' (_ :: _) _ => D.resolve g' == D.resolve g && g'.vars.all (!forbidden.contains ·)
  | .ledger g' _ (_ :: _) => D.resolve g' == D.resolve g && g'.vars.all (!forbidden.contains ·)
  | _ => false

/-- Walking `stmts` from `D`, every `.witness` or `.ledger` guard satisfies `guardZeroAt`
    for `g` under the running definitions. -/
def blockGuardsOk (D : Defs) (g : Expr) : List Stmt → Bool
  | [] => true
  | s :: rest =>
      (match stmtGuard? s with
       | some g' => guardZeroAt D g g'
       | none => true) &&
      blockGuardsOk (D.after s) g rest

/-- Split `stmts` into `(pre, phashStmt)` chunks plus trailing statements after the
    last `stmtHasPhash` statement. -/
def splitAtPhash : List Stmt → List (List Stmt × Stmt) × List Stmt
  | [] => ([], [])
  | s :: rest =>
      let (chunks, tail) := splitAtPhash rest
      if stmtHasPhash s then
        (([], s) :: chunks, tail)
      else match chunks with
        | (pre, p) :: more => ((s :: pre, p) :: more, tail)
        | [] => ([], s :: tail)

/-- Zip paired `(A_pre_k, a_k)` and `(B_pre_k, b_k)` chunks so `B`'s setup precedes `[a_k, b_k]`. -/
def zipChunks : List (List Stmt × Stmt) → List (List Stmt × Stmt) → List Stmt
  | [], [] => []
  | (pa, a) :: as, [] => pa ++ a :: zipChunks as []
  | [], (pb, b) :: bs => pb ++ b :: zipChunks [] bs
  | (pa, a) :: as, (pb, b) :: bs => pa ++ pb ++ [a, b] ++ zipChunks as bs

/-- Interleave `A` and `B` around their `stmtHasPhash` statements. -/
def interleaveAtPhash (A B : List Stmt) : List Stmt :=
  let (ca, ta) := splitAtPhash A
  let (cb, tb) := splitAtPhash B
  zipChunks ca cb ++ ta ++ tb

/-- All variables bound by a list of statements. -/
def listBinds (xs : List Stmt) : List Var := xs.flatMap Stmt.binds

/-- All variables read by a list of statements (using `lrUses`). -/
def listUses (xs : List Stmt) : List Var := xs.flatMap lrUses

/-- Partition `rest` into the first contiguous block whose guards satisfy `guardZeroAt Dcur g`
    (ending just before the first `.witness`/`.ledger` whose guard fails `guardZeroAt`, or at the end),
    followed by the complementary block matching `ng`.
    `takeSecond` starts from `defsForget ab D` and stops before any unguarded statement that
    reads/binds variables from `A` or binds guard variables, so trailing return-merge
    statements stay in `rest`. -/
def splitComplementary (D : Defs) (g : Expr) : List Stmt → Option (List Stmt × Expr × List Stmt × List Stmt)
  | [] => none
  | stmts =>
      let rec takeFirst (Dcur : Defs) (acc : List Stmt) : List Stmt → List Stmt × List Stmt
        | [] => (acc.reverse, [])
        | s :: rest =>
            match stmtGuard? s with
            | some g' =>
                if guardZeroAt Dcur g g' then takeFirst (Dcur.after s) (s :: acc) rest
                else (acc.reverse, s :: rest)
            | none => takeFirst (Dcur.after s) (s :: acc) rest
      let (A, afterA) := takeFirst D [] stmts
      match afterA with
      | [] => none
      | b0 :: _ =>
          match stmtGuard? b0 with
          | none => none
          | some ng =>
              if !(D.isNot ng g || D.isNot g ng) then none
              else
                let ab := listBinds A
                let gv := g.vars ++ ng.vars
                let rec takeSecond (Dcur : Defs) (acc : List Stmt) : List Stmt → List Stmt × List Stmt
                  | [] => (acc.reverse, [])
                  | s :: rest =>
                      match stmtGuard? s with
                      | some g' =>
                          if guardZeroAt Dcur ng g' then takeSecond (Dcur.after s) (s :: acc) rest
                          else (acc.reverse, s :: rest)
                      | none =>
                          let touchesA := (lrUses s ++ s.binds).any (ab.contains ·)
                          let touchesG := s.binds.any (gv.contains ·)
                          if touchesA || touchesG then (acc.reverse, s :: rest)
                          else takeSecond (Dcur.after s) (s :: acc) rest
                let (B, rest) := takeSecond (defsForget ab D) [] afterA
                some (A, ng, B, rest)

/-- Check all soundness conditions for interleaving `(A, B)` under `(D, g, ng)`. -/
def canInterleave (D : Defs) (g ng : Expr) (A B : List Stmt) : Bool :=
  let ab := listBinds A
  let bb := listBinds B
  let au := listUses A
  let bu := listUses B
  let allB := ab ++ bb
  !(g == .const 1) &&
    A.any (guardChecked D g allB) &&
    A.any stmtHasPhash &&
    B.any stmtHasPhash &&
    blockGuardsOk (defsForget bb D) g A &&
    blockGuardsOk (defsForget ab D) ng B &&
    g.vars.all (!allB.contains ·) &&
    ng.vars.all (!allB.contains ·) &&
    ab.all (fun v => !bu.contains v && !bb.contains v) &&
    bb.all (fun v => !au.contains v && !ab.contains v) &&
    !A.any isTypedStmt && !B.any isTypedStmt

/-- `x` is a variable of `Z` (so 0), or certainly evaluates to a value of at
    most `n` bits. -/
def fitsZ (f : Bounds.UB) (Z : List Var) (n : Nat) (x : Expr) : Bool :=
  (match x with | .var v => Z.contains v | _ => false) || (Bounds.totalB f x && Bounds.fits f n x)

/-- `e` is 0 where the variables of `Z` are: a variable of `Z`, the constant 0,
    a sum or negation of such, a product with such a factor (the other
    certainly evaluating), a conditional on a bit that certainly evaluates
    both of whose branches are such (`select` evaluates its condition and both
    branches and gives one of the branches, `Expr.evalVal`: whichever the
    condition picks is 0). The last is the mask `select g' v 0` kept around
    what a guarded branch computes from the results of its witnesses and the
    reads of its ledger statements (`v` is then 0 itself); a conditional with
    a branch that is not 0 there is not recognised, whatever its condition. -/
def zeroE (f : Bounds.UB) (Z : List Var) : Expr → Bool
  | .var v => Z.contains v
  | .const 0 => true
  | .add a b => zeroE f Z a && zeroE f Z b
  | .neg a => zeroE f Z a
  | .mul a b => (zeroE f Z a && (Bounds.totalB f b || zeroE f Z b)) || (zeroE f Z b && Bounds.totalB f a)
  | .select c a b => Bounds.isBit f c && Bounds.totalB f c && zeroE f Z a && zeroE f Z b
  | _ => false

/-- `e` certainly evaluates where `g` is 0, given the bounds `f` and the
    variables `Z` that are then 0 (the results of a witness or the reads of a
    ledger statement of the block whose guard is 0 where `g` is: a call not
    made, a program not run, gives zeros, `Exec.step`): `Bounds.totalB`, a
    variable of `Z`, a comparison of two, or a persistent hash of a valid alignment shape whose
    operands certainly evaluate or are in `Z`, every slot known to fit its byte
    width or holding a variable of `Z` (0 fits every width; with `Crypto.prims`
    such a hash has a value, `DeadPhash.eval_phash_of_checks`). -/
def evalsB (f : Bounds.UB) (Z : List Var) (e : Expr) : Bool :=
  Bounds.totalB f e ||
    match e with
    | .var v => Z.contains v
    | .phash _ al xs =>
        alignShapeOk al xs &&
          xs.all (fun x => Bounds.totalB f x || match x with | .var v => Z.contains v | _ => false) &&
          (deadPhashChecks f al xs).all fun
            | .constrain (.var v) _ => Z.contains v
            | _ => false
    | .lt n a b => fitsZ f Z n a && fitsZ f Z n b
    | _ => false

/-- A check that certainly holds where `g` is 0 (`g'` is then 0): `g' * e = 0`,
    `select g' x y - y = 0` (also with a constant `y`), a check of a variable
    that is then 0 against a range that holds 0, and a bit check of a known bit. -/
def checkSafe (D : Defs) (g : Expr) (f : Bounds.UB) (Z : List Var) : Expr → Range → Bool
  | .mul g' e, .zero => WitnessIfMerge.guardImplies D g' g && Bounds.totalB f g' && evalsB f Z e
  | .add (.select g' x y) (.neg y'), .zero =>
      y == y' && WitnessIfMerge.guardImplies D g' g && Bounds.totalB f g' && evalsB f Z x && evalsB f Z y
  | .add (.select g' x (.const c)) (.const k), .zero =>
      Fr.ofInt c + Fr.ofInt k == 0 && WitnessIfMerge.guardImplies D g' g && Bounds.totalB f g' && evalsB f Z x
  | .var v, r => (Z.contains v && r.holds 0) || (r == .bool && Bounds.isBit f (.var v))
  | _, _ => false

/-- Every statement of a block certainly succeeds where `g` is 0
    (`WitnessIfMerge.midSafe`, with `evalsB` for the bindings and the ledger
    operands, so that a block that hashes what it writes passes, and
    `checkSafe` for the checks); `Z` are the variables that are 0 there: the
    results of the block's witnesses and the reads of its ledger statements
    whose guards are 0 where `g` is, and the bindings of expressions of them
    that are then 0 (`zeroE`). The first `k` statements are not required to
    succeed (they stay before the question). -/
def blockSafe (D : Defs) (g : Expr) (f : Bounds.UB) (Z : List Var) (k : Nat) : List Stmt → Bool
  | [] => true
  | u :: rest =>
      let Z' := Z.filter fun v => !u.binds.contains v
      (decide (0 < k) || match u with
        | .bind _ _ e => evalsB f Z e
        | .assert (.const 1) _ => true
        | .assert (.select g' c (.const 1)) _ =>
            WitnessIfMerge.guardImplies D g' g && Bounds.totalB f g' && Bounds.totalB f c
        | .constrain (.select g' x (.const 0)) r =>
            WitnessIfMerge.guardImplies D g' g && r.holds 0 && Bounds.totalB f g' && Bounds.totalB f x
        | .constrain e r => checkSafe D g f Z e r
        | .witness wg _ _ outs _ =>
            WitnessIfMerge.guardImplies D wg g && Bounds.totalB f wg && outs.all (fun o => o.2.all (·.holds 0))
        | .ledger g' [] [] => Bounds.totalB f g'
        | .ledger g' rs ops =>
            -- not run: its reads are 0 when its operands are evaluated (`Exec.step`)
            WitnessIfMerge.guardImplies D g' g && Bounds.totalB f g' &&
              (ops.flatMap (·.encode Expr.const)).all (evalsB f (rs ++ Z'))
        | _ => false) &&
      blockSafe (D.after u) g (Bounds.stmt f u).2
        (match u with
          | .witness wg _ _ outs _ =>
              if WitnessIfMerge.guardImplies D wg g then outs.map Prod.fst ++ Z' else Z'
          | .ledger g' rs _ => if WitnessIfMerge.guardImplies D g' g then rs ++ Z' else Z'
          | .bind v _ e => if zeroE f Z e then v :: Z' else Z'
          | _ => Z') (k - 1) rest

/-- How many statements of `A` `interleaveAtPhash A B` places before the first
    statement of `B` that asks a user's witness or another contract: the
    statements of `A` from there on are placed after it. -/
def beforeFirstAsk (A B : List Stmt) : Nat :=
  let (ca, _) := splitAtPhash A
  let (cb, _) := splitAtPhash B
  let len (c : List Stmt × Stmt) := c.1.length + 1
  let rec go : Nat → List (List Stmt × Stmt) → List (List Stmt × Stmt) → Nat
    -- `B`'s statements after its last persistent hash come after all of `A`
    | _, _, [] => A.length
    | n, as, (pb, b) :: bs =>
        let before := (ca.take n).foldl (fun acc c => acc + len c) 0
        match as with
        | (pa, _) :: as' =>
            if pb.any Stmt.asksWitness then before + pa.length
            else if b.asksWitness then before + pa.length + 1
            else go (n + 1) as' bs
        | [] =>
            if pb.any Stmt.asksWitness || b.asksWitness then before
            else go (n + 1) [] bs
  min A.length (go 0 ca cb)

/-- Whether interleaving keeps the questions of a failing call: if `B` asks a
    user's witness or another contract (`Stmt.asksWitness`), every statement
    of `A` placed after the first such statement of `B` (`beforeFirstAsk`)
    certainly succeeds where `g` is 0 (`blockSafe`, with `g` a bit that cannot
    fail). Interleaving places statements of `A` after
    statements of `B`; where `g` is 0 (the only case in which `B` asks
    anything) a statement of `A` that could fail there, an unguarded cast or
    requirement for instance, would let the call ask `B`'s question before
    failing, a question the original never asks. Where `g` is 1, `B` asks
    nothing, and a statement of `B` placed before `A`'s questions can only
    make the call fail earlier, asking fewer. -/
def interleaveSafe (D : Defs) (g : Expr) (f : Bounds.UB) (A B : List Stmt) : Bool :=
  !B.any Stmt.asksWitness ||
    (Bounds.isBit f g && Bounds.totalB f g && blockSafe D g f [] (beforeFirstAsk A B) A)

/-- Walk statements forward, interleaving adjacent complementary `phash` blocks
    (`D` the definitions and `f` the bounds known before the next statement). -/
def interleaveGo : Nat → Defs → Bounds.UB → List Stmt → List Stmt
  | 0, _, _, xs => xs
  | _, _, _, [] => []
  | fuel + 1, D, f, s :: rest =>
      let candidate := match stmtGuard? s with
        | some g =>
            match splitComplementary D g (s :: rest) with
            | some (A, ng, B, afterB) =>
                if canInterleave D g ng A B && interleaveSafe D g f A B then some (A, B, afterB) else none
            | none => none
        | none => none
      match candidate with
      | some (A, B, afterB) =>
          let D' := (A ++ B).foldl Defs.after D
          let f' := (A ++ B).foldl (fun f s => (Bounds.stmt f s).2) f
          interleaveAtPhash A B ++ interleaveGo fuel D' f' afterB
      | none => s :: interleaveGo fuel (D.after s) (Bounds.stmt f s).2 rest

end LedgerInterleave

/-- Interleave adjacent complementary-guard `phash` blocks (`--O3 --ledger-opt`). -/
def Circuit.ledgerInterleave (c : Circuit) : Circuit :=
  { c with body := (LedgerInterleave.interleaveGo (c.body.size + 1) [] (Bounds.init c.inputs [])
      c.body.toList).toArray }

end Damp.IR
