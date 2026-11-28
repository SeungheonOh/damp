/-
Merge adjacent same-guard effects-only ledger statements whose touched effects
slots are disjoint (`Damp.IR.Circuit.ledgerEffectsMerge`).

After `Circuit.ledgerSink` sinks effects-only ledger writes/reads past pure
code and isolated witnesses, two effects-only ledger statements (no `popeq`,
`rs = []`, `effectsSlots` returns `some S₁` and `some S₂`) can end up
adjacent with the same guard `g`. When `S₁` and `S₂` touch disjoint effects
map slots `0..8`, `ops₁ ++ ops₂` computes the exact same final `effects` as
running `ops₁`, decoding effects, and then running `ops₂`:
  * every read slot in `ops₂` belongs to `S₂`, which is disjoint from `S₁`
    and therefore still holds its initial well-formed entry in `l`, so
    re-encoding `effects` via `decodeEffects` between `ops₁` and `ops₂`
    changes nothing visible to `ops₂`;
  * `decodeEffects` works slot-by-slot, so any runtime error in slot `i ∈ S₁`
    remains untouched by `ops₂` (all mutations in `ops₂` stay within `S₂`),
    and the decoded output slots are idempotent (`decodeEffects_idem`).

Proved `Pass.SoundLedger` and `Pass.KeepsLedger` in
`Damp/Proofs/Optimize/LedgerEffectsMerge.lean`.
-/
import Damp.Optimize.LedgerSink
import Damp.Optimize.LedgerMerge

namespace Damp.IR

namespace LedgerEffectsMerge
open Damp.Impact Damp.IR.LedgerSink

/-- Two effects-slot lists are disjoint. -/
def slotsDisjoint (s₁ s₂ : List Nat) : Bool :=
  s₁.all fun i => !s₂.contains i

/-- Two adjacent ledger statements can be merged via disjoint effects framing. -/
def canMergeEffects (g₁ g₂ : Expr) (rs₁ rs₂ : List Var)
    (ops₁ ops₂ : List (Damp.Impact.Op Expr)) : Bool :=
  g₁ == g₂ && rs₁.isEmpty && rs₂.isEmpty && !ops₁.isEmpty && !ops₂.isEmpty &&
    ops₁.length + ops₂.length ≤ maxMergeOps &&
    match LedgerSink.effectsSlots ops₁, LedgerSink.effectsSlots ops₂ with
    | some s₁, some s₂ => slotsDisjoint s₁ s₂
    | _, _ => false

/-- Greedily merge adjacent disjoint effects-only ledger statements. -/
def mergeGo : List Stmt → List Stmt
  | [] => []
  | .ledger g₁ rs₁ ops₁ :: .ledger g₂ rs₂ ops₂ :: rest =>
      if canMergeEffects g₁ g₂ rs₁ rs₂ ops₁ ops₂ then
        mergeGo (.ledger g₁ [] (ops₁ ++ ops₂) :: rest)
      else
        .ledger g₁ rs₁ ops₁ :: mergeGo (.ledger g₂ rs₂ ops₂ :: rest)
  | s :: rest => s :: mergeGo rest
termination_by ss => ss.length

end LedgerEffectsMerge

/-- Merge adjacent same-guard effects-only ledger statements touching disjoint
    effects slots. Runs only in `ledgerMaxPasses` (`--O3 --ledger-opt`). -/
def Circuit.ledgerEffectsMerge (c : Circuit) : Circuit :=
  { c with body := (LedgerEffectsMerge.mergeGo c.body.toList).toArray }

end Damp.IR
