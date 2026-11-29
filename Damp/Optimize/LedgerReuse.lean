/-
Ledger-level reuse: drop a ledger read whose answer is already known.

Two rewrites, one forward scan:

* **Repeated reads.** A *plain read* `dup n; idx ci false path; popeq c a`
  (`n = 0` the contract state, `n = 2` the call context: `Cell.read`,
  `Counter.read`, the kernel's context reads) under guard `g`, when an earlier
  plain read of the same path, alignment and guard is still valid: its read
  variables are bound to the earlier ones.
* **Read after write.** A plain read of the contract state along `[k]` after a
  *cell write* `push false k; push true v; ins false 1`, or along `[k₁, k₂]`
  after a *map insert* `idx [k₁]; push k₂; push v; ins 1; ins 1` (`mapInsert?`), under the same guard,
  for a single-limb alignment `v.align` equal to the read's: its read
  variables are bound to the written operands (`select g e 0` unless `g` is the
  constant 1; operands of at most `maxExprSize` nodes, so the circuit grows by
  a bounded amount per rewritten read).

What is known is a list of `LFact`s. A fact is forgotten when a variable it
mentions is rebound. At a ledger statement that is not a plain read, a fact
about the contract state survives only if its path begins with constant keys
(at most `maxFramePath` of them) that the statement's program provably leaves
alone (`frameKeeps`, `Damp/Optimize/LedgerFrame.lean`: a write of another
field, of the effects, or another key of the same nested map, any read); a
fact about the call context survives every ledger statement, since no request
changes the call context. A witness call (cross-contract calls included) cannot change the
ledger state in the executor's model, so it forgets only the facts mentioning
its results.

Checkpoints: at a ledger statement whose program has a `ckpt` (`noCkpt`,
`Damp/Optimize/LedgerFrame.lean`) every fact is forgotten, those about the call
context too. A `ckpt` is where Midnight may cut the call's transcript into a
guaranteed and a fallible part, and within one transaction another call's part
may run between the two; a read after a checkpoint is the only thing in the
fallible part that would notice, so it is never answered from a read or a
write before the checkpoint. The reads within one part are answered as before.
The executor's model cannot see where a read stands (it gathers what is read
and checks nothing), so this rule is not something `Pass.SoundLedger` asks for:
the pass is sound with or without it.

Typed statements: a typed witness call is a witness call (the same rules); a
typed ledger statement is never read from or answered, and every fact is
forgotten at it (its program may write anything); `bindVal` and `unpack`
forget the facts mentioning what they bind; `constrainEq` changes nothing. A
read is answered only when none of its read variables may hold a typed value
(`bindable`): the executor evaluates them when it builds the request, so the
read fails on a typed one, and bindings in its place would not.

This is NOT a `Pass.Sound` pass: the rewritten circuit sends fewer ledger
statements, so its public transcript differs. It is `Pass.SoundLedger`
(`Damp/Proofs/Optimize/LedgerReuse.lean`): against the modelled ledger it
keeps outputs, private transcript, private state and ledger state.
-/
import Damp.Optimize.Pass
import Damp.Optimize.LedgerFrame
import Damp.Optimize.MergeChecks
import Damp.IR.LedgerCheck
import Damp.Compile.Emit

namespace Damp.IR
open Damp.Impact
open Damp.Zkir (AlignAtom)

/-- A ledger read whose answer is known: under `guard`, the plain read of
    initial value `n` along `path` under alignment `align` answers `vals`
    (and, with the guard off, `vals` are zeros). -/
structure LFact where
  guard : Expr
  n : Nat
  path : List (Aligned Expr)
  align : List AlignAtom
  vals : List Expr
  deriving Inhabited

mutual
/-- The number of nodes of an expression. -/
def Expr.size : Expr → Nat
  | .var _ | .const _ | .invalid _ => 1
  | .add a b | .mul a b | .lt _ a b | .eq a b => a.size + b.size + 1
  | .neg a | .disclose a | .divmod _ _ a => a.size + 1
  | .select c a b => c.size + a.size + b.size + 1
  | .hash xs | .phash _ _ xs | .zop _ xs => Expr.sizeList xs + 1
def Expr.sizeList : List Expr → Nat
  | [] => 0
  | x :: xs => x.size + Expr.sizeList xs
end

/-- The largest written operand copied into a later read's place. -/
def maxExprSize : Nat := 40

/-- How many facts are kept (older ones are dropped, which is always sound). -/
def maxFacts : Nat := 32

def alignedSame (x y : Aligned Expr) : Bool := x.align == y.align && x.vals == y.vals

def pathSame : List (Aligned Expr) → List (Aligned Expr) → Bool
  | [], [] => true
  | x :: xs, y :: ys => alignedSame x y && pathSame xs ys
  | _, _ => false

def pathVars (path : List (Aligned Expr)) : List Var := path.flatMap fun k => Expr.varsList k.vals

def LFact.vars (f : LFact) : List Var := f.guard.vars ++ pathVars f.path ++ Expr.varsList f.vals

/-- Forget the facts that mention any of `vs`. -/
def forgetVars (vs : List Var) (fs : List LFact) : List LFact :=
  fs.filter fun f => !(f.vars.any vs.contains)

/-- Every atom of the alignment is one field element (no byte string over 31 bytes). -/
def singleLimb (a : List AlignAtom) : Bool :=
  a.all fun | .bytes n => n ≤ 31 | _ => true

/-- A plain read `dup n; idx ci false path; popeq c a (rs as variables)`,
    `n ≤ 2`, reading into distinct variables that the path does not mention,
    the `idx` cached only on the effects or the call context (`n ≥ 1`, whose
    read cache is full): `(n, path, a)`. Also a read of the contract state
    through two uncached `idx` (`dup 0; idx p₁; idx p₂; popeq`, a `Map.lookup`
    or a nested field), which is the plain read along `p₁ ++ p₂`. -/
def plainRead? (rs : List Var) : List (Op Expr) → Option (Nat × List (Aligned Expr) × List AlignAtom)
  | [.dup n, .idx ci false path, .popeq _ a res] =>
      if n ≤ 2 && (!ci || 1 ≤ n) && !rs.isEmpty && res == rs.map Expr.var && decide rs.Nodup &&
          !((pathVars path).any rs.contains)
      then some (n, path, a) else none
  | [.dup 0, .idx false false p₁, .idx false false p₂, .popeq _ a res] =>
      if !rs.isEmpty && res == rs.map Expr.var && decide rs.Nodup && !((pathVars (p₁ ++ p₂)).any rs.contains)
      then some (0, p₁ ++ p₂, a) else none
  | _ => none

/-- A cell write `push false k; push true v; ins false 1`: `(k, v)`. -/
def cellWrite? : List (Op Expr) → Option (Aligned Expr × Aligned Expr)
  | [.push false k, .push true v, .ins false 1] => some (k, v)
  | _ => none

/-- Parameterized map insert matcher: accepts uncached outer `.ins false 1` when `ext = true`. -/
def mapInsertC? (ext : Bool) : List (Op Expr) → Option (Bool × Aligned Expr × Aligned Expr × Aligned Expr)
  | [.idx false true [k₁], .push false k₂, .push true v, .ins false 1, .ins c 1] =>
      if c || ext then some (c, k₁, k₂, v) else none
  | _ => none

/-- A map insert `idx [k₁] (pushing the path); push false k₂; push true v; ins 1; ins 1 (cached)`
    (`Map.insert` on a top-level map, a write of a cell nested in a map or a
    structure): `(k₁, k₂, v)`. -/
def mapInsert? : List (Op Expr) → Option (Aligned Expr × Aligned Expr × Aligned Expr)
  | [.idx false true [k₁], .push false k₂, .push true v, .ins false 1, .ins true 1] => some (k₁, k₂, v)
  | _ => none

/-- The fact a write of `v` at `path` establishes, if the pass may use it. -/
def writeFact (g : Expr) (path : List (Aligned Expr)) (v : Aligned Expr) : Option LFact :=
  if singleLimb v.align && v.vals.length == v.align.length && v.vals.all (fun e => e.size ≤ maxExprSize) then
    some { guard := g, n := 0, path, align := v.align,
           vals := if g == .const 1 then v.vals else v.vals.map fun e => .select g e (.const 0) }
  else none

/-- Whether `e` is a boolean-producing expression (comparison or conditional). -/
def isBoolGuard : Expr → Bool
  | .eq .. | .lt .. | .select .. => true
  | _ => false

/-- Whether `e` is a conjunction `select a b 0` containing `g₀` (directly or via `D`). -/
def isConjOf (D : Defs) (e g₀ : Expr) : Bool :=
  match e with
  | .select a b (.const 0) => a == g₀ || b == g₀ || D.resolve a == g₀ || D.resolve b == g₀
  | _ => false

/-- Whether `g = 1` implies `f.guard = 1` under `D`. -/
def guardImplies (D : Defs) (f : LFact) (g : Expr) : Bool :=
  (f.guard == .const 1 && (f.n == 2 || isBoolGuard (D.resolve g))) || isConjOf D (D.resolve g) f.guard

/-- A fact that answers the plain read `(n, path, a)` under `g` into `rs`,
    without using `Defs`. -/
def findFact (g : Expr) (n : Nat) (path : List (Aligned Expr)) (a : List AlignAtom) (rs : List Var) :
    List LFact → Option LFact
  | [] => none
  | f :: fs =>
      if (f.guard == g || (f.guard == .const 1 && f.n == 2 && !(g.vars.any rs.contains))) &&
          f.n == n && pathSame f.path path && f.align == a && f.vals.length == rs.length &&
          !((Expr.varsList f.vals).any rs.contains)
      then some f else findFact g n path a rs fs

/-- A fact that answers the plain read `(n, path, a)` under `g` into `rs`,
    using `D` to detect stronger or implied guards. -/
def findFactD (D : Defs) (g : Expr) (n : Nat) (path : List (Aligned Expr)) (a : List AlignAtom)
    (rs : List Var) : List LFact → Option LFact
  | [] => none
  | f :: fs =>
      if (f.guard == g || (guardImplies D f g && !(g.vars.any rs.contains))) &&
          f.n == n && pathSame f.path path && f.align == a && f.vals.length == rs.length &&
          !((Expr.varsList f.vals).any rs.contains)
      then some f else findFactD D g n path a rs fs

/-- The expressions bound for `rs` when `f` answers a read under guard `g`. -/
def readVals (g : Expr) (f : LFact) : List Expr :=
  if f.guard == g then f.vals else f.vals.map fun e => .select g e (.const 0)

/-- A read into `rs` may be replaced by bindings of `vals`, given the variables
    `typed` that may hold a typed value: none of `rs` is one, so they hold native
    values before the statement (the executor evaluates them when it builds the
    request, so the read fails on a typed one, where bindings would not); and
    each of `vals` is certainly native, as the emitter asks of a binding. -/
def bindable (typed rs : List Var) (vals : List Expr) : Bool :=
  !(rs.any typed.contains) && vals.all (Emit.isNative typed)

/-- Bind each read variable to its known value. -/
def bindReads (rs : List Var) (vals : List Expr) : List Stmt :=
  (rs.zip vals).map fun (r, e) => .bind r "ledger" e

def addFact (f : LFact) (fs : List LFact) : List LFact := (f :: fs).take maxFacts

/-- The facts kept after a plain read that no fact answered. -/
def missFacts (g : Expr) (rs : List Var) (n : Nat) (path : List (Aligned Expr)) (a : List AlignAtom)
    (fs : List LFact) : List LFact :=
  if g.vars.any rs.contains then forgetVars rs fs
  else addFact { guard := g, n, path, align := a, vals := rs.map Expr.var } (forgetVars rs fs)

/-- How many constant keys of a fact's path the frame analysis protects. -/
def maxFramePath : Nat := 3

/-- A fact survives a ledger statement running `ops`: it is about the call
    context (no request changes it), or about the contract state below a
    constant path that `ops` provably leaves alone (`frameKeeps`). -/
def keepsFact (ops : List (Op Expr)) (f : LFact) : Bool :=
  f.n == 2 || (f.n == 0 && frameKeeps (constPrefix maxFramePath f.path) ops)

/-- A fact survives a ledger statement running `ops` under guard `g`: `ops` has no `ckpt`
    (no fact is carried across a checkpoint, see the file header), and the fact is about the call
    context, about contract state below a constant path untouched by `ops`, or (when `ext = true`)
    under a complementary guard to `g` according to `D`. -/
def keepsFactExt (ext : Bool) (D : Defs) (g : Expr) (ops : List (Op Expr)) (f : LFact) : Bool :=
  noCkpt ops && (keepsFact ops f || (ext && (D.isNot g f.guard || D.isNot f.guard g)))

/-- Match a counter step `idx _ true [k]; addi d / subi d; ins _ 1`: `(k, isAdd, d)`. -/
def counterStep? : List (Op Expr) → Option (Aligned Expr × Bool × Expr)
  | [.idx _ true [k], .addi d, .ins _ 1] => some (k, true, d)
  | [.idx _ true [k], .subi d, .ins _ 1] => some (k, false, d)
  | _ => none

/-- Build the updated expression after a counter step (`v + d` or `v - d`), folding constants. -/
def mkCounterExpr (isAdd : Bool) (v d : Expr) : Expr :=
  match isAdd, v, d with
  | true, .const a, .const b => .const (a + b)
  | false, .const a, .const b => .const (a - b)
  | true, _, _ => .add v d
  | false, _, _ => .add v (.neg d)

/-- Look up an unconditional contract-state `u64` (`bytes 8`) fact for key `k`. -/
def findU64Fact (k : Aligned Expr) : List LFact → Option Expr
  | [] => none
  | f :: fs =>
      if f.guard == .const 1 && f.n == 0 && pathSame f.path [k] && f.align == [.bytes 8] then
        match f.vals with
        | [v] => some v
        | _ => findU64Fact k fs
      else findU64Fact k fs

/-- Match a zero-constrained expression enforcing `var v = 1`. -/
def constrainEqOne? : Expr → Option Var
  | .add (.var v) (.const (-1)) | .add (.const (-1)) (.var v)
  | .add (.var v) (.neg (.const 1)) | .add (.neg (.const 1)) (.var v)
  | .add (.neg (.var v)) (.const 1) | .add (.const 1) (.neg (.var v)) => some v
  | _ => none

/-- Promote facts guarded by `var v` to unconditional (`const 1`) after proving `var v = 1`. -/
def refineFactsEq (v : Var) (fs : List LFact) : List LFact :=
  fs.map fun f => if f.guard == .var v then { f with guard := .const 1 } else f

/-- The facts kept after any other ledger statement (`ext = false` matches `otherFacts`). -/
def otherFactsExt (ext : Bool) (D : Defs) (g : Expr) (rs : List Var) (ops : List (Op Expr))
    (fs : List LFact) : List LFact :=
  let fs' := forgetVars rs (fs.filter (keepsFactExt ext D g ops))
  match rs, cellWrite? ops, mapInsertC? ext ops with
  | [], some (k, v), _ => match writeFact g [k] v with
    | some f => addFact f fs'
    | none => fs'
  | [], none, some (_, k₁, k₂, v) => match writeFact g [k₁, k₂] v with
    | some f => addFact f fs'
    | none => fs'
  | [], none, none =>
      if ext && g == .const 1 then
        match counterStep? ops with
        | some (k, isAdd, d) =>
            match findU64Fact k fs with
            | some v =>
                let v' := mkCounterExpr isAdd v d
                if v'.size ≤ maxExprSize then
                  addFact { guard := .const 1, n := 0, path := [k], align := [.bytes 8], vals := [v'] } fs'
                else fs'
            | none => fs'
        | none => fs'
      else fs'
  | _, _, _ => fs'

/-- The facts kept after any other ledger statement. -/
def otherFacts (g : Expr) (rs : List Var) (ops : List (Op Expr)) (fs : List LFact) : List LFact :=
  otherFactsExt false [] g rs ops fs

/-- A fact that survives `createZswapOutput` (`ctxWitness`, which writes call-context slot 1): about the contract
    state, or about a part of the call context other than slot 1 (`com_indices`, which the
    runtime's `createZswapOutput` extends). -/
def keepsAcrossWitness (f : LFact) : Bool :=
  f.n != 2 || (match constPrefix 1 f.path with
    | [kv] => kv.atoms != [1]
    | _ => false)

/-- Parameterized forward scan (`ext = true` enables complementary-guard preservation, uncached outer `.ins`,
    unconditional counter-step tracking, and `constrainEqOne` guard refinement). `typed` are the
    variables that may hold a typed value (`Circuit.typedVars`). -/
def ledgerReuseGoExt (ext : Bool) (typed : List Var) (D : Defs) : List LFact → List Stmt → List Stmt
  | _, [] => []
  | fs, s :: rest =>
      match s with
      | .bind v _ _ => s :: ledgerReuseGoExt ext typed (D.after s) (forgetVars [v] fs) rest
      | .assert .. => s :: ledgerReuseGoExt ext typed D fs rest
      | .constrain e r =>
          let fs' := if ext && r == .zero then
            match constrainEqOne? e with
            | some v => refineFactsEq v fs
            | none => fs
          else fs
          s :: ledgerReuseGoExt ext typed D fs' rest
      | .witness _ name _ outs _ =>
          -- `createZswapOutput` changes call-context slot 1 (`ctxWitness`); no other witness changes the ledger
          s :: ledgerReuseGoExt ext typed (D.after s)
            (forgetVars (outs.map Prod.fst) (if ctxWitness name then fs.filter keepsAcrossWitness else fs)) rest
      | .ledger g rs ops =>
          match plainRead? rs ops with
          | some (n, path, a) =>
              match (findFactD D g n path a rs fs).filter fun f => bindable typed rs (readVals g f) with
              | some f => bindReads rs (readVals g f) ++ ledgerReuseGoExt ext typed (D.after s) (forgetVars rs fs) rest
              | none => s :: ledgerReuseGoExt ext typed (D.after s) (missFacts g rs n path a fs) rest
          | none => s :: ledgerReuseGoExt ext typed (D.after s) (otherFactsExt ext D g rs ops fs) rest
      | .bindVal v _ _ => s :: ledgerReuseGoExt ext typed (D.after s) (forgetVars [v] fs) rest
      | .constrainEq .. => s :: ledgerReuseGoExt ext typed D fs rest
      | .unpack _ _ outs => s :: ledgerReuseGoExt ext typed (D.after s) (forgetVars outs fs) rest
      | .witnessTyped _ name _ outs _ =>
          s :: ledgerReuseGoExt ext typed (D.after s)
            (forgetVars (outs.map (·.1)) (if ctxWitness name then fs.filter keepsAcrossWitness else fs)) rest
      -- a typed ledger statement may write anything: nothing known survives it
      | .ledgerTyped .. => s :: ledgerReuseGoExt ext typed (D.after s) [] rest

/-- The scan. -/
def ledgerReuseGo (typed : List Var) (D : Defs) (fs : List LFact) (l : List Stmt) : List Stmt :=
  ledgerReuseGoExt false typed D fs l

/-- Drop ledger reads whose answer is already known (see the file header). -/
def Circuit.ledgerReuse (c : Circuit) : Circuit :=
  { c with body := (ledgerReuseGo c.typedVars [] [] c.body.toList).toArray }

/-- Extended `ledgerReuse` for `--O3 --ledger-opt` (`ledgerMaxPasses` only). -/
def Circuit.ledgerReuseMax (c : Circuit) : Circuit :=
  { c with body := (ledgerReuseGoExt true c.typedVars [] [] c.body.toList).toArray }

end Damp.IR
