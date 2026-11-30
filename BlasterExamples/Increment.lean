import Damp
import DampBlaster

/-!
# `Increment`: live single-file verification

Define the contract and verify behavioral properties directly below each circuit.
Try commenting out `require (delta >. 0)` in `inc`: Lean immediately marks
`inc_strictly_increases` and the `#blaster` check as `❌ Falsified` with a
counterexample (`delta: 0`).
-/

namespace BlasterExamples.Increment
open Damp DampBlaster

ledger
  count : Counter

circuit inc (delta : Uint16) : Uint64 := do
  require (delta >. 0) "delta must be positive"
  count.increment (disclose delta)
  count.read

/-- Every successful `inc` call strictly increases `count` by `delta` and returns it. -/
theorem inc_strictly_increases (delta : Nat) :
    (call% inc [delta]).ensures fun w l outs =>
      count.before w < count.after l w ∧
      count.after l w = count.before w + delta ∧
      outs = [count.after l w] := by
  blaster

/-- `inc` rejects `delta = 0`. -/
theorem inc_rejects_zero :
    (call% inc [0]).alwaysFails := by
  blaster

/-- Liveness: `inc` succeeds whenever `0 < delta < U16`, no `u64` overflow occurs,
    and `pub 0` supplies the new counter value. -/
theorem inc_can_succeed (delta : Nat) :
    (call% inc [delta]).succeedsWith
      (fun w =>
        0 < delta ∧ delta < U16 ∧
        count.before w + delta < U64 ∧
        pub w 0 = count.before w + delta)
      (fun w l outs =>
        count.after l w = count.before w + delta ∧
        outs = [count.before w + delta]) := by
  blaster

/- Live `#blaster` check right below the circuit. -/
#blaster [∀ delta, (call% inc [delta]).ensures fun w l _ => count.before w < count.after l w]

circuit incByOne : Uint64 := do
  count.increment 1
  count.read

/-- Every successful `incByOne` call increases `count` by 1 and returns it. -/
theorem incByOne_strictly_increases :
    (call% incByOne).ensures fun w l outs =>
      count.before w < count.after l w ∧
      count.after l w = count.before w + 1 ∧
      outs = [count.after l w] := by
  blaster

/-! ## Multi-transaction trace properties (Lean induction over `blaster` lemmas) -/

theorem inc_inputCount : (zkir% inc).inputCount = 1 := rfl

/-- Across any sequence of `inc` calls, `count` never decreases. -/
theorem inc_trace_monotone (st : ChainState) (txs : List (ZkirCircuit × List Nat × (Query → Nat))) :
    (∀ tx ∈ txs, tx.1 = zkir% inc ∧ World.WF tx.2.2) →
    count.inState st ≤ count.inState (runCalls schema% st txs) := by
  induction txs generalizing st with
  | nil => intro _; exact Nat.le_refl _
  | cons tx rest ih =>
      obtain ⟨circ, inputs, world⟩ := tx
      intro hall
      obtain ⟨hcirc, hw⟩ := hall (circ, inputs, world) (by simp)
      subst hcirc
      have hrest : ∀ t ∈ rest, t.1 = zkir% inc ∧ World.WF t.2.2 :=
        fun t h => hall t (by simp [h])
      simp only [runCalls]
      cases inputs with
      | nil =>
          rw [execute_length_ne (by rw [inc_inputCount]; simp)]
          exact ih st hrest
      | cons delta ds =>
          cases ds with
          | cons d2 ds2 =>
              rw [execute_length_ne (by rw [inc_inputCount]; simp)]
              exact ih st hrest
          | nil =>
              have hstep := inc_strictly_increases delta (withLedger world st) (withLedger_WF hw)
              dsimp only [CircuitCall.run] at hstep
              generalize hr : execute schema% (zkir% inc) [delta] (withLedger world st) = r at hstep ⊢
              cases r with
              | success ow outs =>
                  simp only [Result.onSuccess] at hstep
                  have hlt : count.inState st < count.inState (ChainState.applyOverlay st ow (withLedger world st)) := by
                    simpa [Damp.Counter.inState, Damp.Counter.after, Damp.Counter.before,
                      ChainState.applyOverlay, withLedger, World.cell] using hstep.1
                  exact Nat.le_trans (Nat.le_of_lt hlt) (ih _ hrest)
              | fail | unsupported => exact ih st hrest

/-- If a sequence of valid `inc` calls starts with a succeeding call, `count` strictly increases. -/
theorem inc_trace_strictly_increases (st : ChainState)
    (tx : ZkirCircuit × List Nat × (Query → Nat))
    (rest : List (ZkirCircuit × List Nat × (Query → Nat))) :
    tx.1 = zkir% inc → World.WF tx.2.2 →
    (∃ ow outs, execute schema% (zkir% inc) tx.2.1 (withLedger tx.2.2 st) = .success ow outs) →
    (∀ t ∈ rest, t.1 = zkir% inc ∧ World.WF t.2.2) →
    count.inState st < count.inState (runCalls schema% st (tx :: rest)) := by
  intro hcirc hw ⟨ow, outs, hsuc⟩ hrest
  obtain ⟨circ, inputs, world⟩ := tx
  simp only at hcirc hw hsuc
  subst hcirc
  cases inputs with
  | nil =>
      rw [execute_length_ne (by rw [inc_inputCount]; simp)] at hsuc
      cases hsuc
  | cons delta ds =>
      cases ds with
      | cons d2 ds2 =>
          rw [execute_length_ne (by rw [inc_inputCount]; simp)] at hsuc
          cases hsuc
      | nil =>
          have hstep := inc_strictly_increases delta (withLedger world st) (withLedger_WF hw)
          dsimp only [CircuitCall.run] at hstep
          simp only [runCalls, hsuc]
          rw [hsuc] at hstep
          simp only [Result.onSuccess] at hstep
          have hlt : count.inState st < count.inState (ChainState.applyOverlay st ow (withLedger world st)) := by
            simpa [Damp.Counter.inState, Damp.Counter.after, Damp.Counter.before,
              ChainState.applyOverlay, withLedger, World.cell] using hstep.1
          exact Nat.lt_of_lt_of_le hlt (inc_trace_monotone _ rest hrest)

end BlasterExamples.Increment
