import DampBlaster
import Examples.Vault

/-!
# `Vault`: verifying an imported Damp contract directly via `run%`

Shows that `run%` also works seamlessly on already-defined contracts (here
`Examples.Vault`), including verifying `--O3`-optimized builds (`run% (O3)`).
-/

namespace BlasterExamples.Vault
open Damp DampBlaster Examples.Vault

/-- Only a prover knowing a 32-byte preimage of `owner` can succeed. -/
theorem spend_requires_owner_preimage (amt : Nat) :
    (call% spend [amt]).ensures fun w _ _ =>
      priv w 0 < U8 ∧ priv w 1 < U248 ∧ witnessHash32 w = owner.before w := by
  blaster

/-- `spent` increases by `amt` and never exceeds `limit`. -/
theorem spend_within_limit (amt : Nat) :
    (call% spend [amt]).ensures fun w l _ =>
      spent.after l w = spent.before w + amt ∧
      spent.after l w ≤ limit.before w := by
  blaster

/-- The same property verified on the `--O3`-optimized circuit. -/
theorem spend_within_limit_O3 (amt : Nat) :
    (call% (O3) spend [amt]).ensures fun w l _ =>
      spent.after l w = spent.before w + amt ∧
      spent.after l w ≤ limit.before w := by
  blaster

/-- Any positive spend strictly increases `spent`. -/
theorem spend_strictly_increases_pos (amt : Nat) :
    (call% spend [amt]).ensuresWhen (fun _ => 0 < amt) fun w l _ =>
      spent.before w < spent.after l w := by
  blaster

/-- `owner` and `limit` are immutable under `spend`. -/
theorem spend_roles_immutable (amt : Nat) :
    (call% spend [amt]).ensures fun w l _ =>
      owner.unchanged l w ∧ limit.unchanged l w := by
  blaster

/-- The private witness `key` is never disclosed in the on-chain public transcript. -/
theorem spend_key_never_disclosed (amt : Nat) :
    (call% spend [amt]).neverDiscloses := by
  blaster

/-- Liveness: given a valid owner preimage and `spent + amt ≤ limit`, `spend` succeeds. -/
theorem spend_can_succeed (amt : Nat) :
    (call% spend [amt]).succeedsWith
      (fun w =>
        amt < U16 ∧
        priv w 0 < U8 ∧
        priv w 1 < U248 ∧
        witnessHash32 w = owner.before w ∧
        spent.before w + amt < U64 ∧
        spent.before w + amt ≤ limit.before w ∧
        limit.before w < U32 ∧
        pub w 0 = witnessHash32Hi w ∧
        pub w 1 = witnessHash32Lo w ∧
        pub w 2 = spent.before w + amt ∧
        pub w 3 = limit.before w)
      (fun w l _ => spent.after l w = spent.before w + amt) := by
  blaster

theorem spend_inputCount : (zkir% spend).inputCount = 1 := rfl

/-- Multi-transaction trace invariant: over any sequence of `spend` calls starting from
    `spent ≤ limit`, `owner` and `limit` remain immutable, `spent` never decreases, and
    `spent ≤ limit` holds at the end. -/
theorem spend_trace_invariant (st : ChainState)
    (txs : List (ZkirCircuit × List Nat × (Query → Nat))) :
    spent.inState st ≤ limit.inState st →
    (∀ tx ∈ txs, tx.1 = zkir% spend ∧ World.WF tx.2.2) →
    owner.inState (runCalls (schema_of% Examples.Vault.ledgerFields) st txs) = owner.inState st ∧
    limit.inState (runCalls (schema_of% Examples.Vault.ledgerFields) st txs) = limit.inState st ∧
    spent.inState st ≤ spent.inState (runCalls (schema_of% Examples.Vault.ledgerFields) st txs) ∧
    spent.inState (runCalls (schema_of% Examples.Vault.ledgerFields) st txs) ≤
      limit.inState (runCalls (schema_of% Examples.Vault.ledgerFields) st txs) := by
  induction txs generalizing st with
  | nil =>
      intro hle _
      exact ⟨rfl, rfl, Nat.le_refl _, hle⟩
  | cons tx rest ih =>
      obtain ⟨circ, inputs, world⟩ := tx
      intro hle hall
      obtain ⟨hcirc, hw⟩ := hall (circ, inputs, world) (by simp)
      subst hcirc
      have hrest : ∀ t ∈ rest, t.1 = zkir% spend ∧ World.WF t.2.2 := fun t ht => hall t (by simp [ht])
      simp only [runCalls]
      cases inputs with
      | nil =>
          rw [execute_length_ne (by rw [spend_inputCount]; simp)]
          exact ih st hle hrest
      | cons amt ds =>
          cases ds with
          | cons a2 ds2 =>
              rw [execute_length_ne (by rw [spend_inputCount]; simp)]
              exact ih st hle hrest
          | nil =>
              have hlim := spend_within_limit amt (withLedger world st) (withLedger_WF hw)
              have hrole := spend_roles_immutable amt (withLedger world st) (withLedger_WF hw)
              dsimp only [CircuitCall.run] at hlim hrole
              generalize hr : execute (schema_of% Examples.Vault.ledgerFields) (zkir% spend) [amt] (withLedger world st) = r at hlim hrole ⊢
              cases r with
              | success ow outs =>
                  simp only [Result.onSuccess] at hlim hrole
                  let st' := ChainState.applyOverlay st ow (withLedger world st)
                  have h0 : owner.inState st' = owner.inState st := by
                    simpa [st', Damp.Cell.inState, Damp.Cell.unchanged, Damp.Cell.after, Damp.Cell.before,
                      ChainState.applyOverlay, withLedger, World.cell] using hrole.1
                  have h1 : limit.inState st' = limit.inState st := by
                    simpa [st', Damp.Cell.inState, Damp.Cell.unchanged, Damp.Cell.after, Damp.Cell.before,
                      ChainState.applyOverlay, withLedger, World.cell] using hrole.2
                  have h2 : spent.inState st' = spent.inState st + amt := by
                    simpa [st', Damp.Counter.inState, Damp.Counter.after, Damp.Counter.before,
                      ChainState.applyOverlay, withLedger, World.cell] using hlim.1
                  have hle' : spent.inState st' ≤ limit.inState st' := by
                    rw [h1]; simpa [st', Damp.Counter.inState, Damp.Counter.after,
                      Damp.Cell.before, ChainState.applyOverlay, withLedger, World.cell] using hlim.2
                  obtain ⟨ih0, ih1, ih2, ihle⟩ := ih st' hle' hrest
                  refine ⟨ih0.trans h0, ih1.trans h1, ?_, ihle⟩
                  have hinc : spent.inState st ≤ spent.inState st' := by omega
                  exact Nat.le_trans hinc ih2
              | fail | unsupported => exact ih st hle hrest

end BlasterExamples.Vault
