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
-/
import Damp.Optimize.MergeChecks
import Damp.Optimize.HashRanges
import Damp.Optimize.LedgerMerge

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

/-- Walk statements forward, interleaving adjacent complementary `phash` blocks. -/
def interleaveGo : Nat → Defs → List Stmt → List Stmt
  | 0, _, xs => xs
  | _, _, [] => []
  | fuel + 1, D, s :: rest =>
      let candidate := match stmtGuard? s with
        | some g =>
            match splitComplementary D g (s :: rest) with
            | some (A, ng, B, afterB) =>
                if canInterleave D g ng A B then some (A, B, afterB) else none
            | none => none
        | none => none
      match candidate with
      | some (A, B, afterB) =>
          let D' := (A ++ B).foldl Defs.after D
          interleaveAtPhash A B ++ interleaveGo fuel D' afterB
      | none => s :: interleaveGo fuel (D.after s) rest

end LedgerInterleave

/-- Interleave adjacent complementary-guard `phash` blocks (`--O3 --ledger-opt`). -/
def Circuit.ledgerInterleave (c : Circuit) : Circuit :=
  { c with body := (LedgerInterleave.interleaveGo (c.body.size + 1) [] c.body.toList).toArray }

end Damp.IR
