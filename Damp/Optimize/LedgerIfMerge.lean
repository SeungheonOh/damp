/-
Merge complementary-guard ledger blocks (even when `reads ≠ []` or operands differ)
into a single unconditional `.ledger (.const 1) freshVars opsMerged` block
(`--O3 --ledger-opt`, `Pass.SoundLedger`).

Given two complementary guarded ledger statements
  `s₁ = .ledger g₁ reads₁ ops₁`
  `s₂ = .ledger g₂ reads₂ ops₂`
separated only by statements `mid` past which `s₂` can safely commute
(local statements, isolated witnesses, or witnesses whose guard resolves to `g₁`),
with `!ops₁.isEmpty`, `!ops₂.isEmpty`, `Bounds.isBit f g₁ && Bounds.totalB f g₁`,
`D.isNot g₂ g₁ || D.isNot g₁ g₂`, well-formed `ops₁` and `ops₂`, equal read counts
`reads₁.length == reads₂.length`, non-interfering read variables, and matching Impact
op skeletons whose differing operands can be multiplexed with `Expr.select g₁ e₁ e₂`:

* Exactly one of `(g₁, g₂)` is `(1, 0)` or `(0, 1)` at runtime.
* Replacing `s₁ :: mid ++ [s₂]` by:
    `.ledger (.const 1) freshVars opsMerged`
    `++ reads₁.zip freshVars |>.map (fun (r, fv) => .bind r none (.select g₁ (.var fv) (.const 0)))`
    `++ reads₂.zip freshVars |>.map (fun (r, fv) => .bind r none (.select g₁ (.const 0) (.var fv)))`
    `++ mid`
  where `freshVars` starts strictly above all variables in the circuit, runs `O.ledger`
  once instead of twice (`QueryContext::query` overhead saved) and keeps outputs,
  private transcript, private state, and ledger state (`Pass.SoundLedger`).
-/
import Damp.Optimize.LedgerCompMerge
import Damp.Optimize.LedgerMerge

namespace Damp.IR
open Damp.Impact

namespace LedgerIfMerge

/-- Maximum variable index occurring in an expression (0 if none). -/
def exprMaxVar : Expr → Var
  | .var v => v
  | .const _ | .invalid _ => 0
  | .neg a | .disclose a | .divmod _ _ a => exprMaxVar a
  | .add a b | .mul a b | .lt _ a b | .eq a b => max (exprMaxVar a) (exprMaxVar b)
  | .select c a b => max (exprMaxVar c) (max (exprMaxVar a) (exprMaxVar b))
  | .hash xs | .phash _ _ xs | .zop _ xs => xs.foldl (fun acc e => max acc (exprMaxVar e)) 0

/-- Maximum variable index occurring in a statement (0 if none). -/
def stmtMaxVar : Stmt → Var
  | .bind v _ e => max v (exprMaxVar e)
  | .assert c _ => exprMaxVar c
  | .constrain e _ => exprMaxVar e
  | .witness g _ args outs _ =>
      let am := args.foldl (fun acc e => max acc (exprMaxVar e)) 0
      let om := outs.foldl (fun acc p => max acc p.1) 0
      max (exprMaxVar g) (max am om)
  | .ledger g rs ops =>
      let rm := rs.foldl max 0
      let om := ops.foldl (fun acc op =>
        max acc ((op.encode Expr.const).foldl (fun a e => max a (exprMaxVar e)) 0)) 0
      max (exprMaxVar g) (max rm om)
  | .bindVal v _ e => max v (exprMaxVar e)
  | .constrainEq a b => max (exprMaxVar a) (exprMaxVar b)
  | .unpack _ e outs => max (exprMaxVar e) (outs.foldl max 0)
  | .witnessTyped g _ args outs _ =>
      let am := args.foldl (fun acc e => max acc (exprMaxVar e)) 0
      let om := outs.foldl (fun acc p => max acc p.1) 0
      max (exprMaxVar g) (max am om)
  | .ledgerTyped g reads ops =>
      let rm := (ledgerTypedBoundVars reads).foldl max 0
      let om := ops.foldl (fun acc op =>
        max acc ((op.encode Expr.const).foldl (fun a e => max a (exprMaxVar e)) 0)) 0
      max (exprMaxVar g) (max rm om)

/-- Maximum variable index anywhere in `c` (`inputs`, `outputs`, `body`). -/
def maxCircuitVar (c : Circuit) : Var :=
  let mi := c.inputs.foldl (fun acc p => max acc p.var) 0
  let mo := c.outputs.foldl (fun acc e => max acc (exprMaxVar e.1)) 0
  let mb := c.body.toList.foldl (fun acc s => max acc (stmtMaxVar s)) 0
  max mi (max mo mb)

/-- Multiplex two expressions by guard `g`: `e₁` if `g = 1`, `e₂` if `g = 0`. -/
def muxExpr (g e₁ e₂ : Expr) : Expr :=
  if e₁ == e₂ then e₁ else .select g e₁ e₂

/-- Multiplex two expression lists of the same length. -/
def muxExprs (g : Expr) : List Expr → List Expr → Option (List Expr)
  | [], [] => some []
  | x :: xs, y :: ys => (muxExprs g xs ys).map (muxExpr g x y :: ·)
  | _, _ => none

/-- Multiplex two aligned operands of equal alignment and value count. -/
def muxAligned (g : Expr) (a₁ a₂ : Aligned Expr) : Option (Aligned Expr) :=
  if a₁.align == a₂.align then
    (muxExprs g a₁.vals a₂.vals).map fun vs => { align := a₁.align, vals := vs }
  else none

/-- Multiplex two aligned paths of the same length. -/
def muxPath (g : Expr) : List (Aligned Expr) → List (Aligned Expr) → Option (List (Aligned Expr))
  | [], [] => some []
  | a :: as, b :: bs => do
      let ab ← muxAligned g a b
      let rest ← muxPath g as bs
      pure (ab :: rest)
  | _, _ => none

/-- Structurally zip two `Op Expr` programs under guard `g₁`, assigning fresh `popeq` result
    variables from `fresh`. -/
def zipOps (g₁ : Expr) : List (Op Expr) → List (Op Expr) → List Var → Option (List (Op Expr))
  | [], [], [] => some []
  | op₁ :: ops₁, op₂ :: ops₂, fresh =>
      match op₁, op₂ with
      | .lt, .lt | .eq, .eq | .type, .type | .size, .size | .and, .and | .or, .or
      | .neg, .neg | .log, .log | .root, .root | .pop, .pop | .add, .add | .sub, .sub
      | .member, .member | .ckpt, .ckpt =>
          (zipOps g₁ ops₁ ops₂ fresh).map (op₁ :: ·)
      | .dup n, .dup n' | .swap n, .swap n' | .branch n, .branch n' | .jmp n, .jmp n'
      | .concat n, .concat n' | .concatCached n, .concatCached n' =>
          if n == n' then (zipOps g₁ ops₁ ops₂ fresh).map (op₁ :: ·) else none
      | .ins c n, .ins c' n' =>
          if c == c' && n == n' then (zipOps g₁ ops₁ ops₂ fresh).map (op₁ :: ·) else none
      | .rem c, .rem c' | .pushNull c, .pushNull c' =>
          if c == c' then (zipOps g₁ ops₁ ops₂ fresh).map (op₁ :: ·) else none
      | .addi e₁, .addi e₂ =>
          (zipOps g₁ ops₁ ops₂ fresh).map (.addi (muxExpr g₁ e₁ e₂) :: ·)
      | .subi e₁, .subi e₂ =>
          (zipOps g₁ ops₁ ops₂ fresh).map (.subi (muxExpr g₁ e₁ e₂) :: ·)
      | .push s₁ a₁, .push s₂ a₂ =>
          if s₁ == s₂ then do
            let am ← muxAligned g₁ a₁ a₂
            let rest ← zipOps g₁ ops₁ ops₂ fresh
            pure (.push s₁ am :: rest)
          else none
      | .idx c₁ pp₁ p₁, .idx c₂ pp₂ p₂ =>
          if c₁ == c₂ && pp₁ == pp₂ then do
            let pm ← muxPath g₁ p₁ p₂
            let rest ← zipOps g₁ ops₁ ops₂ fresh
            pure (.idx c₁ pp₁ pm :: rest)
          else none
      | .idxStack p₁, .idxStack p₂ => do
          let pm ← muxPath g₁ p₁ p₂
          let rest ← zipOps g₁ ops₁ ops₂ fresh
          pure (.idxStack pm :: rest)
      | .popeq c₁ a₁ r₁, .popeq c₂ a₂ r₂ =>
          if c₁ == c₂ && a₁ == a₂ && r₁.length == r₂.length && r₁.length ≤ fresh.length then
            let slice := fresh.take r₁.length
            let fresh' := fresh.drop r₁.length
            (zipOps g₁ ops₁ ops₂ fresh').map (.popeq c₁ a₁ (slice.map Expr.var) :: ·)
          else none
      | _, _ => none
  | _, _, _ => none

/-- Disjointness of two variable lists. -/
def disjointVars (xs ys : List Var) : Bool :=
  xs.all (fun v => !ys.contains v)

/-- All non-popeq-result operand variables mentioned by `ops`. -/
def opsNonPopeqVars (ops : List (Op Expr)) : List Var :=
  ops.flatMap fun op => Expr.varsList (op.blank.encode Expr.const)

/-- Check that `s₂ = .ledger g₂ rs₂ ops₂` may commute left past statement `u`
    under defs `D` (where `g₁` has its original value). Nothing moves past a statement
    over typed values. -/
def canCommutePast (D : Defs) (g₁ : Expr) (u s₂ : Stmt) : Bool :=
  !u.isLedger &&
  (match u with
    | .witness wg name _ _ _ =>
        isolatedWitness name || (D.resolve wg == D.resolve g₁)
    | .bindVal .. | .constrainEq .. | .unpack .. | .witnessTyped .. | .ledgerTyped .. => false
    | _ => true) &&
  disjointVars u.mUses s₂.mBinds &&
  disjointVars u.mBinds (g₁.vars ++ s₂.mUses ++ s₂.mBinds)

/-- Check `canCommutePast` across `mid`, advancing `D` step by step. -/
def midCommutable (D : Defs) (g₁ : Expr) (s₂ : Stmt) : List Stmt → Bool
  | [] => true
  | u :: rest => canCommutePast D g₁ u s₂ && midCommutable (D.after u) g₁ s₂ rest

/-- Whether a statement is a `.witness`. -/
def isWitness : Stmt → Bool
  | .witness .. => true
  | _ => false

/-- Check that `s₁ = .ledger g₁ rs₁ ops₁` may commute right past a non-ledger statement `u`
    under defs `D` (where `g₂` has its value): `u` may be a local statement, an isolated
    witness, or a witness whose guard resolves to `g₂`, but no statement over typed values. -/
def canCommuteRight (D : Defs) (g₂ : Expr) (s₁ u : Stmt) : Bool :=
  !u.isLedger &&
  (match u with
    | .witness wg name _ _ _ => isolatedWitness name || (D.resolve wg == D.resolve g₂)
    | .bindVal .. | .constrainEq .. | .unpack .. | .witnessTyped .. | .ledgerTyped .. => false
    | _ => true) &&
  disjointVars s₁.mBinds u.mUses &&
  disjointVars u.mBinds (g₂.vars ++ s₁.mUses ++ s₁.mBinds)

/-- Check `canCommuteRight` across all statements of `mid`, advancing `D` step by step. -/
def midCommutableRight (D : Defs) (g₂ : Expr) (s₁ : Stmt) : List Stmt → Bool
  | [] => true
  | u :: rest =>
      canCommuteRight D g₂ s₁ u && midCommutableRight (D.after u) g₂ s₁ rest

/-- Count differing operand pairs between two equal-length expression lists. -/
def countMuxExprs : List Expr → List Expr → Nat
  | [], [] => 0
  | x :: xs, y :: ys => (if x == y then 0 else 1) + countMuxExprs xs ys
  | _, _ => 0

/-- Count differing operand pairs across two aligned path lists. -/
def countMuxPath : List (Aligned Expr) → List (Aligned Expr) → Nat
  | [], [] => 0
  | a :: as, b :: bs => countMuxExprs a.vals b.vals + countMuxPath as bs
  | _, _ => 0

/-- Count new `Expr.select` nodes introduced by `zipOps` on two matching skeletons. -/
def countNewMuxes : List (Op Expr) → List (Op Expr) → Nat
  | [], [] => 0
  | op₁ :: ops₁, op₂ :: ops₂ =>
      let here := match op₁, op₂ with
        | .addi e₁, .addi e₂ | .subi e₁, .subi e₂ => if e₁ == e₂ then 0 else 1
        | .push _ a₁, .push _ a₂ => countMuxExprs a₁.vals a₂.vals
        | .idx _ _ p₁, .idx _ _ p₂ | .idxStack p₁, .idxStack p₂ => countMuxPath p₁ p₂
        | _, _ => 0
      here + countNewMuxes ops₁ ops₂
  | _, _ => 0

/-- Attempt to merge `s₁ = .ledger g₁ rs₁ ops₁` and `s₂ = .ledger g₂ rs₂ ops₂` using fresh vars
    starting at `nextVar`. Returns `(mergedStmts, freshCount)` on success. `typed` are the
    variables that may hold a typed value (`Circuit.typedVars`); no read variable may be one
    (`bindable`), since the reads are replaced by bindings. -/
def tryMergeLedgers (typed : List Var) (D : Defs) (f : Bounds.UB) (nextVar : Var)
    (g₁ : Expr) (rs₁ : List Var) (ops₁ : List (Op Expr))
    (g₂ : Expr) (rs₂ : List Var) (ops₂ : List (Op Expr)) : Option (List Stmt × Nat) :=
  if !ops₁.isEmpty && !ops₂.isEmpty &&
      Bounds.isBit f g₁ && Bounds.totalB f g₁ &&
      (D.isNot g₂ g₁ || D.isNot g₁ g₂) &&
      (IR.ledgerProblem rs₁ ops₁).isNone &&
      (IR.ledgerProblem rs₂ ops₂).isNone &&
      rs₁.length == rs₂.length &&
      bindable typed (rs₁ ++ rs₂) [] &&
      disjointVars rs₁ rs₂ &&
      disjointVars rs₁ (g₁.vars ++ g₂.vars ++ opsNonPopeqVars ops₁ ++ opsVars ops₂) &&
      disjointVars rs₂ (g₁.vars ++ g₂.vars ++ opsVars ops₁ ++ opsNonPopeqVars ops₂) then
    let k := rs₁.length
    let freshVars := (List.range k).map (nextVar + ·)
    match zipOps g₁ ops₁ ops₂ freshVars with
    | some opsMerged =>
        if (IR.ledgerProblem freshVars opsMerged).isNone &&
            countNewMuxes ops₁ ops₂ < ops₁.length then
          let lead := Stmt.ledger (.const 1) freshVars opsMerged
          let binds₁ := (rs₁.zip freshVars).map fun (r, fv) =>
            Stmt.bind r "" (.select g₁ (.var fv) (.const 0))
          let binds₂ := (rs₂.zip freshVars).map fun (r, fv) =>
            Stmt.bind r "" (.select g₁ (.const 0) (.var fv))
          some (lead :: binds₁ ++ binds₂, k)
        else none
    | none => none
  else none

/-- Advance `Defs` across a list of statements. -/
def defsAfterList : Defs → List Stmt → Defs
  | D, [] => D
  | D, s :: ss => defsAfterList (D.after s) ss

/-- Advance `Bounds.UB` across a list of statements. -/
def boundsAfterList : Bounds.UB → List Stmt → Bounds.UB
  | f, [] => f
  | f, s :: ss => boundsAfterList (Bounds.stmt f s).2 ss

/-- Search up to `window` non-ledger statements ahead for a complementary `.ledger` statement `s₂`,
    trying left-commutation (`placeAfter = false`) or right-commutation of `s₁` past pure `mid`
    (`placeAfter = true`) with `tryMergeLedgers`. -/
def findPartner (typed : List Var) (D₀ : Defs) (f₀ : Bounds.UB) (nextVar : Var)
    (g₁ : Expr) (rs₁ : List Var) (ops₁ : List (Op Expr)) :
    Nat → List Stmt → List Stmt → Option (Bool × List Stmt × Nat × List Stmt × List Stmt)
  | _, [], _ => none
  | 0, _, _ => none
  | w + 1, t :: ts, revMid =>
      match t with
      | .ledger g₂ rs₂ ops₂ =>
          let mid := revMid.reverse
          let D₁ := D₀.after (.ledger g₁ rs₁ ops₁)
          let leftOpt :=
            if midCommutable D₁ g₁ t mid then
              (tryMergeLedgers typed D₁ f₀ nextVar g₁ rs₁ ops₁ g₂ rs₂ ops₂).map fun (block, k) =>
                (false, block, k, mid, ts)
            else none
          let rightOpt := fun (_ : Unit) =>
            if Bounds.isBit f₀ g₁ && Bounds.totalB f₀ g₁ &&
                (D₀.isNot g₂ g₁ || D₀.isNot g₁ g₂) &&
                disjointVars rs₁ (g₂.vars ++ g₁.vars) &&
                midCommutableRight D₀ g₂ (.ledger g₁ rs₁ ops₁) mid then
              let Dmid := defsAfterList D₀ mid
              let fmid := boundsAfterList f₀ mid
              (tryMergeLedgers typed Dmid fmid nextVar g₁ rs₁ ops₁ g₂ rs₂ ops₂).map fun (block, k) =>
                (true, block, k, mid, ts)
            else none
          leftOpt <|> rightOpt ()
      | _ =>
          if t.isLedger then none
          else findPartner typed D₀ f₀ nextVar g₁ rs₁ ops₁ w ts (t :: revMid)

/-- Maximum lookahead between two complementary ledger statements. -/
def mergeWindow : Nat := 32

/-- Main `LedgerIfMerge` scan. -/
def mergeGo (typed : List Var) : Nat → Defs → Bounds.UB → Var → List Stmt → List Stmt
  | 0, _, _, _, l => l
  | _ + 1, _, _, _, [] => []
  | fuel + 1, D, f, nextVar, s₁ :: rest =>
      match s₁ with
      | .ledger g₁ rs₁ ops₁ =>
          match findPartner typed D f nextVar g₁ rs₁ ops₁ (mergeWindow + 1) rest [] with
          | some (placeAfter, block, k, mid, tail) =>
              if placeAfter then
                let Dmid := defsAfterList D mid
                let fmid := boundsAfterList f mid
                let D' := defsAfterList Dmid block
                let f' := boundsAfterList fmid block
                mid ++ block ++ mergeGo typed fuel D' f' (nextVar + k) tail
              else
                let D' := defsAfterList D block
                let f' := boundsAfterList f block
                block ++ mergeGo typed fuel D' f' (nextVar + k) (mid ++ tail)
          | none => s₁ :: mergeGo typed fuel (D.after s₁) (Bounds.stmt f s₁).2 nextVar rest
      | _ => s₁ :: mergeGo typed fuel (D.after s₁) (Bounds.stmt f s₁).2 nextVar rest

end LedgerIfMerge

/-- Merge complementary-guard ledger blocks into a single multiplexed `.ledger` statement
    (`--O3 --ledger-opt`, `Pass.SoundLedger`). -/
def Circuit.ledgerIfMerge (c : Circuit) : Circuit :=
  let baseFresh := LedgerIfMerge.maxCircuitVar c + 1
  { c with body := (LedgerIfMerge.mergeGo c.typedVars c.body.size [] (Bounds.init c.inputs []) baseFresh c.body.toList).toArray }

end Damp.IR
