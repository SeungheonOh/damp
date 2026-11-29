/-
Merge complementary-guard `.witness` calls of the same witness name, shape, result
types/ranges, and compatible arguments into a single unconditional `.witness (.const 1)`
call (`--O3`, `Pass.Sound`, `Pass.KeepsLedger`).

Given two complementary guarded witness calls
  `s₁ = .witness g₁ name args₁ outs₁ sh`
  `s₂ = .witness g₂ name args₂ outs₂ sh`
separated only by statements `mid` past which `s₂` can safely commute (local statements,
or witness/ledger statements whose guard resolves to `g₁`), with:
* `!outs₁.isEmpty`, `outs₁.map Prod.snd == outs₂.map Prod.snd`, distinct non-overlapping
  output variables that both accept `0` on the inactive branch (`Range.holds 0`);
* `Bounds.isBit f g₁ && Bounds.totalB f g₁`, `D.isNot g₂ g₁ || D.isNot g₁ g₂`;
* total arguments (`Bounds.totalB f`) of equal arity with `countMuxExprs args₁ args₂ < outs₁.length`.

Replacing `s₁ :: mid ++ [s₂]` by:
  `.witness (.const 1) name (muxExprs g₁ args₁ args₂) freshOuts sh`
  `++ outs₁.zip freshVars |>.map (fun ((v, _), fv) => .bind v "" (.select g₁ (.var fv) (.const 0)))`
  `++ outs₂.zip freshVars |>.map (fun ((v, _), fv) => .bind v "" (.select g₁ (.const 0) (.var fv)))`
  `++ mid`
runs the witness oracle and private transcript read once instead of twice, preserving
`Circuit.run`, `Exec.run` (`Pass.Sound`), and `Circuit.checkLedger` (`Pass.KeepsLedger`).
-/
import Damp.Optimize.LedgerIfMerge
import Damp.Executor.Witnesses

namespace Damp.IR

namespace WitnessIfMerge

/-- Structural equality on `Ty`. -/
def sameTy : Ty → Ty → Bool
  | .field, .field => true
  | .bool, .bool => true
  | .uint a, .uint b => a == b
  | .enum a, .enum b => a == b
  | .bytes a, .bytes b => a == b
  | _, _ => false

mutual
/-- Structural equality on `Shape`. -/
def sameShape : Shape → Shape → Bool
  | .prim t₁, .prim t₂ => sameTy t₁ t₂
  | .struct n₁ f₁ s₁, .struct n₂ f₂ s₂ => n₁ == n₂ && f₁ == f₂ && sameShapes s₁ s₂
  | .tuple s₁, .tuple s₂ => sameShapes s₁ s₂
  | .vector n₁ s₁, .vector n₂ s₂ => n₁ == n₂ && sameShape s₁ s₂
  | _, _ => false
def sameShapes : List Shape → List Shape → Bool
  | [], [] => true
  | x :: xs, y :: ys => sameShape x y && sameShapes xs ys
  | _, _ => false
end

/-- Maximum lookahead window when searching for a complementary `.witness` partner. -/
def mergeWindow : Nat := 80

/-- Check whether `wg` is guaranteed to evaluate to `0` whenever `g₁` evaluates to `0`. -/
def guardImplies (D : Defs) (wg g₁ : Expr) : Bool :=
  let r := D.resolve wg
  let rg := D.resolve g₁
  r == rg ||
  match r with
  | .select a b c =>
      if c == .const 0 then D.resolve a == rg || D.resolve b == rg
      else if b == .const 0 then D.resolve c == rg
      else false
  | .mul a b => D.resolve a == rg || D.resolve b == rg
  | _ => false

/-- Check that `s₂ = .witness g₂ ...` may commute left past statement `u`
    under defs `D` (where `g₁` has its original value). When `ledgerMode = true`,
    isolated witnesses (`ownPublicKey`, `createZswapInput`, `call:*`) may also
    commute left past `.ledger` statements. The typed statements that ask no oracle
    (`bindVal`, `constrainEq`, `unpack`) are local statements like `bind`; nothing
    moves past a typed witness or ledger statement. -/
def canCommutePastWith (ledgerMode : Bool) (D : Defs) (g₁ : Expr) (u s₂ : Stmt) : Bool :=
  LedgerIfMerge.disjointVars u.mUses s₂.mBinds &&
  LedgerIfMerge.disjointVars u.mBinds (g₁.vars ++ s₂.mUses ++ s₂.mBinds) &&
  (match u with
    | .bind .. | .assert .. | .constrain .. | .bindVal .. | .constrainEq .. | .unpack .. => true
    | .witness wg .. => guardImplies D wg g₁
    | .ledger wg .. =>
        guardImplies D wg g₁ ||
          (ledgerMode && match s₂ with
            | .witness _ name₂ .. => Exec.witnessClass name₂ == .isolated
            | _ => false)
    | .witnessTyped .. | .ledgerTyped .. => false)

/-- Non-ledger-mode specialization (`--O3` compatibility). -/
abbrev canCommutePast := canCommutePastWith false

/-- Check `canCommutePastWith ledgerMode` across `mid`, advancing `D` step by step. -/
def midCommutableWith (ledgerMode : Bool) (D : Defs) (g₁ : Expr) (s₂ : Stmt) : List Stmt → Bool
  | [] => true
  | u :: rest =>
      canCommutePastWith ledgerMode D g₁ u s₂ && midCommutableWith ledgerMode (D.after u) g₁ s₂ rest

/-- Non-ledger-mode specialization (`--O3` compatibility). -/
abbrev midCommutable := midCommutableWith false

/-- Attempt to merge `s₁ = .witness g₁ name₁ args₁ outs₁ sh₁` and
    `s₂ = .witness g₂ name₂ args₂ outs₂ sh₂` using fresh vars starting at `nextVar`. -/
def tryMergeWitnesses (D : Defs) (f : Bounds.UB) (nextVar : Var)
    (g₁ : Expr) (name₁ : String) (args₁ : List Expr) (outs₁ : List (Var × Option Range)) (sh₁ : Shape)
    (g₂ : Expr) (name₂ : String) (args₂ : List Expr) (outs₂ : List (Var × Option Range)) (sh₂ : Shape) :
    Option (List Stmt × Nat) :=
  if name₁ == name₂ && sameShape sh₁ sh₂ &&
      outs₁.length == outs₂.length &&
      outs₁.map Prod.snd == outs₂.map Prod.snd &&
      args₁.length == args₂.length &&
      Bounds.isBit f g₁ && Bounds.totalB f g₁ &&
      (D.isNot g₂ g₁ || D.isNot g₁ g₂) &&
      decide (outs₁.map Prod.fst).Nodup && decide (outs₂.map Prod.fst).Nodup &&
      outs₁.all (fun (_, r) => r.all (fun rng => rng.holds 0)) &&
      args₁.all (Bounds.totalB f) && args₂.all (Bounds.totalB f) &&
      LedgerIfMerge.disjointVars (outs₁.map Prod.fst) (outs₂.map Prod.fst) &&
      LedgerIfMerge.disjointVars (outs₁.map Prod.fst)
        (g₁.vars ++ g₂.vars ++ Expr.varsList args₁ ++ Expr.varsList args₂) &&
      LedgerIfMerge.disjointVars (outs₂.map Prod.fst)
        (g₁.vars ++ g₂.vars ++ Expr.varsList args₁ ++ Expr.varsList args₂) &&
      ((!outs₁.isEmpty && LedgerIfMerge.countMuxExprs args₁ args₂ < outs₁.length) ||
       (outs₁.isEmpty && LedgerIfMerge.countMuxExprs args₁ args₂ == 0)) then
    let k := outs₁.length
    let freshVars := (List.range k).map (nextVar + ·)
    let freshOuts := freshVars.zip (outs₁.map Prod.snd)
    match LedgerIfMerge.muxExprs g₁ args₁ args₂ with
    | some argsMerged =>
        let lead := Stmt.witness (.const 1) name₁ argsMerged freshOuts sh₁
        let binds₁ := (outs₁.zip freshVars).map fun ((v, _), fv) =>
          Stmt.bind v "" (.select g₁ (.var fv) (.const 0))
        let binds₂ := (outs₂.zip freshVars).map fun ((v, _), fv) =>
          Stmt.bind v "" (.select g₁ (.const 0) (.var fv))
        some (lead :: binds₁ ++ binds₂, k)
    | none => none
  else none

/-- Search up to `window` statements ahead for a complementary `.witness` partner `s₂`.
    Tries commuting `s₂` left (`placeAfter = false`) via `midCommutableWith ledgerMode D₁ g₁ s₂ mid`;
    for zero-output witnesses (`outs₁ = [] ∧ outs₂ = []`), falls back to commuting `s₁` right
    (`placeAfter = true`) via `midCommutableWith ledgerMode D₀ g₂ s₁ mid`. -/
def findPartnerWith (ledgerMode : Bool) (D₀ D₁ : Defs) (f₀ : Bounds.UB) (nextVar : Var)
    (g₁ : Expr) (name₁ : String) (args₁ : List Expr) (outs₁ : List (Var × Option Range)) (sh₁ : Shape) :
    Nat → List Stmt → List Stmt → Option (Bool × List Stmt × Nat × List Stmt × List Stmt)
  | _, [], _ => none
  | 0, _, _ => none
  | w + 1, t :: ts, revMid =>
      let cont := findPartnerWith ledgerMode D₀ D₁ f₀ nextVar g₁ name₁ args₁ outs₁ sh₁ w ts (t :: revMid)
      match t with
      | .witness g₂ name₂ args₂ outs₂ sh₂ =>
          if name₁ == name₂ then
            let mid := revMid.reverse
            let leftOpt :=
              if midCommutableWith ledgerMode D₁ g₁ t mid then
                (tryMergeWitnesses D₁ f₀ nextVar g₁ name₁ args₁ outs₁ sh₁ g₂ name₂ args₂ outs₂ sh₂).map
                  fun (block, k) => (false, block, k, mid, ts)
              else none
            match leftOpt with
            | some res => some res
            | none =>
                let rightOpt :=
                  if outs₁.isEmpty && outs₂.isEmpty &&
                      Bounds.isBit f₀ g₁ && Bounds.totalB f₀ g₁ && (D₀.isNot g₂ g₁ || D₀.isNot g₁ g₂) &&
                      midCommutableWith ledgerMode D₀ g₂ (.witness g₁ name₁ args₁ outs₁ sh₁) mid then
                    let Dmid := LedgerIfMerge.defsAfterList D₀ mid
                    let fmid := LedgerIfMerge.boundsAfterList f₀ mid
                    (tryMergeWitnesses Dmid fmid nextVar g₁ name₁ args₁ outs₁ sh₁ g₂ name₂ args₂ outs₂ sh₂).map
                      fun (block, k) => (true, block, k, mid, ts)
                  else none
                match rightOpt with
                | some res => some res
                | none => cont
          else cont
      | _ => cont

/-- Non-ledger-mode specialization (`--O3` compatibility). -/
abbrev findPartner := findPartnerWith false

/-- Main `WitnessIfMerge` scan. -/
def mergeGoWith (ledgerMode : Bool) : Nat → Defs → Bounds.UB → Var → List Stmt → List Stmt
  | 0, _, _, _, l => l
  | _ + 1, _, _, _, [] => []
  | fuel + 1, D, f, nextVar, s₁ :: rest =>
      match s₁ with
      | .witness g₁ name₁ args₁ outs₁ sh₁ =>
          let D₁ := D.after s₁
          match findPartnerWith ledgerMode D D₁ f nextVar g₁ name₁ args₁ outs₁ sh₁ (mergeWindow + 1) rest [] with
          | some (placeAfter, block, k, mid, tail) =>
              if placeAfter then
                let Dmid := LedgerIfMerge.defsAfterList D mid
                let fmid := LedgerIfMerge.boundsAfterList f mid
                let D' := LedgerIfMerge.defsAfterList Dmid block
                let f' := LedgerIfMerge.boundsAfterList fmid block
                mid ++ block ++ mergeGoWith ledgerMode fuel D' f' (nextVar + k) tail
              else
                let D' := LedgerIfMerge.defsAfterList D block
                let f' := LedgerIfMerge.boundsAfterList f block
                block ++ mergeGoWith ledgerMode fuel D' f' (nextVar + k) (mid ++ tail)
          | none => s₁ :: mergeGoWith ledgerMode fuel D₁ (Bounds.stmt f s₁).2 nextVar rest
      | _ => s₁ :: mergeGoWith ledgerMode fuel (D.after s₁) (Bounds.stmt f s₁).2 nextVar rest

/-- Non-ledger-mode specialization (`--O3` compatibility). -/
abbrev mergeGo := mergeGoWith false

end WitnessIfMerge

/-- Merge complementary-guard `.witness` calls into a single unconditional `.witness` statement
    (`--O3`, `Pass.Sound`, `Pass.KeepsLedger`). -/
def Circuit.witnessIfMerge (c : Circuit) : Circuit :=
  let baseFresh := LedgerIfMerge.maxCircuitVar c + 1
  { c with body := (WitnessIfMerge.mergeGoWith false c.body.size [] (Bounds.init c.inputs []) baseFresh c.body.toList).toArray }

/-- `--ledger-opt` variant of `Circuit.witnessIfMerge`: also commutes isolated witnesses
    (`ownPublicKey`, `createZswapInput`, `call:*`) past `.ledger` operations
    (`Pass.SoundLedger`, `Pass.KeepsLedger`). -/
def Circuit.witnessIfMergeLedger (c : Circuit) : Circuit :=
  let baseFresh := LedgerIfMerge.maxCircuitVar c + 1
  { c with body := (WitnessIfMerge.mergeGoWith true c.body.size [] (Bounds.init c.inputs []) baseFresh c.body.toList).toArray }

end Damp.IR
