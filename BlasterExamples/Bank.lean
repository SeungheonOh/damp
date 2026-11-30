import Damp
import DampBlaster

/-!
# `Bank`: live access control, pausing, minting, self-transfer conservation, and traces

Each circuit is verified directly below its definition using `run%` and named
ledger field accessors (`admin.before`, `paused.after`, `balances.after`, ...).
-/

namespace BlasterExamples.Bank
open Damp DampBlaster

ledger
  admin : Cell (Bytes 32)
  paused : Cell Boolean
  totalSupply : Cell Uint64
  balances : Map Uint16 Uint64

witness callerKey : Bytes 32

circuit setPaused (flag : Boolean) : Unit := do
  const h := disclose (persistentHash (← callerKey))
  require (h ==. (← admin.read)) "not admin"
  paused.write (disclose flag)

/-- Only an admin preimage can change `paused`; `admin`, `totalSupply`, and all
    balances are unchanged. -/
theorem setPaused_only_admin (flag k : Nat) :
    (call% setPaused [flag]).ensures fun w l _ =>
      priv w 0 < U8 ∧
      priv w 1 < U248 ∧
      witnessHash32 w = admin.before w ∧
      paused.after l w = flag ∧
      admin.unchanged l w ∧
      totalSupply.unchanged l w ∧
      balances.unchangedAt l w k := by
  blaster

circuit mint (to : Uint16) (amt : Uint32) : Unit := do
  require (!.(← paused.read)) "paused"
  const h := disclose (persistentHash (← callerKey))
  require (h ==. (← admin.read)) "not admin"
  require (amt >. 0) "zero mint"
  let toD := disclose to
  let has ← balances.member toD
  const cur ← if% has then balances.lookup toD else pure (0 : Uint64)
  const nextBal ← (cur + (amt.widen : Uint64)).castTo 18446744073709551615
  const sup ← totalSupply.read
  const nextSup ← (sup + (amt.widen : Uint64)).castTo 18446744073709551615
  balances.insert toD (disclose nextBal)
  totalSupply.write (disclose nextSup)

/-- `mint` requires `!paused` and an admin preimage, strictly increases both
    `totalSupply` and `balances[to]`, and leaves every other account untouched. -/
theorem mint_only_admin_unpaused (to amt other : Nat) :
    (call% mint [to, amt]).ensures fun w l _ =>
      paused.before w = 0 ∧
      witnessHash32 w = admin.before w ∧
      0 < amt ∧
      totalSupply.before w < totalSupply.after l w ∧
      totalSupply.after l w = totalSupply.before w + amt ∧
      balances.hasAfter l w to = true ∧
      balances.after l w to = balances.beforeOrZero w to + amt ∧
      (other ≠ to → balances.unchangedAt l w other) ∧
      admin.unchanged l w ∧
      paused.unchanged l w := by
  blaster

circuit transfer (fromAcc : Uint16) (toAcc : Uint16) (amt : Uint32) : Unit := do
  require (!.(← paused.read)) "paused"
  let fromD := disclose fromAcc
  let toD := disclose toAcc
  require (← balances.member fromD) "unknown sender"
  const fromBal ← balances.lookup fromD
  const newFrom ← fromBal.sub (amt.widen : Uint64)
  balances.insert fromD (disclose newFrom)
  let toHas ← balances.member toD
  const toBal ← if% toHas then balances.lookup toD else pure (0 : Uint64)
  const newTo ← (toBal + (amt.widen : Uint64)).castTo 18446744073709551615
  balances.insert toD (disclose newTo)

/-- `transfer` requires `!paused`, preserves `admin`/`paused`/`totalSupply`, updates
    distinct sender/recipient exactly, preserves balance on self-transfer, and leaves
    unrelated accounts unchanged. -/
theorem transfer_conserves_and_frames (fromAcc toAcc amt other : Nat) :
    (call% transfer [fromAcc, toAcc, amt]).ensures fun w l _ =>
      paused.before w = 0 ∧
      balances.hasBefore w fromAcc = true ∧
      amt ≤ balances.before w fromAcc ∧
      admin.unchanged l w ∧
      paused.unchanged l w ∧
      totalSupply.unchanged l w ∧
      (fromAcc = toAcc →
        balances.after l w fromAcc = balances.before w fromAcc) ∧
      (fromAcc ≠ toAcc →
        balances.after l w fromAcc = balances.before w fromAcc - amt ∧
        balances.after l w toAcc = balances.beforeOrZero w toAcc + amt) ∧
      (other ≠ fromAcc → other ≠ toAcc →
        balances.unchangedAt l w other) := by
  blaster

/- Non-vacuity: each call can succeed (falsifying `alwaysFails` exhibits inputs and a
   world where it does), so the `ensures` above are not about runs that never succeed. -/
#blaster (solve-result: 1) [∀ flag, (call% setPaused [flag]).alwaysFails]
#blaster (solve-result: 1) [∀ to amt, (call% mint [to, amt]).alwaysFails]
#blaster (solve-result: 1) [∀ fromAcc toAcc amt, (call% transfer [fromAcc, toAcc, amt]).alwaysFails]

/-- While `paused = 1`, `mint` cannot succeed. -/
theorem paused_blocks_mint (to amt : Nat) :
    (call% mint [to, amt]).alwaysFailsWhen (fun w => paused.before w = 1) := by
  blaster

/-- While `paused = 1`, `transfer` cannot succeed. -/
theorem paused_blocks_transfer (fromAcc toAcc amt : Nat) :
    (call% transfer [fromAcc, toAcc, amt]).alwaysFailsWhen (fun w => paused.before w = 1) := by
  blaster

/-! ## Multi-circuit trace invariant -/

theorem setPaused_inputCount : (zkir% setPaused).inputCount = 1 := rfl
theorem mint_inputCount : (zkir% mint).inputCount = 2 := rfl
theorem transfer_inputCount : (zkir% transfer).inputCount = 3 := rfl

/-- Over any sequence of `setPaused`, `mint`, and `transfer` calls where no
    transaction holds a preimage of `admin`, `admin`, `paused`, and `totalSupply`
    never change. -/
theorem trace_no_admin_preserves_paused_and_supply (st : ChainState)
    (txs : List (ZkirCircuit × List Nat × (Query → Nat))) :
    (∀ tx ∈ txs,
      (tx.1 = zkir% setPaused ∨ tx.1 = zkir% mint ∨ tx.1 = zkir% transfer) ∧
      World.WF tx.2.2 ∧
      World.witnessHash32 tx.2.2 ≠ admin.inState st) →
    admin.inState (runCalls schema% st txs) = admin.inState st ∧
    paused.inState (runCalls schema% st txs) = paused.inState st ∧
    totalSupply.inState (runCalls schema% st txs) = totalSupply.inState st := by
  induction txs generalizing st with
  | nil => intro _; exact ⟨rfl, rfl, rfl⟩
  | cons tx rest ih =>
      obtain ⟨circ, inputs, world⟩ := tx
      intro hall
      obtain ⟨hkind, hw, hnoadm⟩ := hall (circ, inputs, world) (by simp)
      have hrest : ∀ t ∈ rest,
          (t.1 = zkir% setPaused ∨ t.1 = zkir% mint ∨ t.1 = zkir% transfer) ∧
          World.WF t.2.2 ∧
          World.witnessHash32 t.2.2 ≠ admin.inState st :=
        fun t ht => hall t (by simp [ht])
      simp only [runCalls]
      have hwl := withLedger_WF (st := st) hw
      rcases hkind with rfl | rfl | rfl
      · -- setPaused
        cases inputs with
        | nil =>
            rw [execute_length_ne (by rw [setPaused_inputCount]; simp)]; exact ih st hrest
        | cons flag ds =>
            cases ds with
            | cons d2 ds2 =>
                rw [execute_length_ne (by rw [setPaused_inputCount]; simp)]; exact ih st hrest
            | nil =>
                have hsp := setPaused_only_admin flag 0 (withLedger world st) hwl
                dsimp only [CircuitCall.run] at hsp
                generalize hr : execute schema% (zkir% setPaused) [flag] (withLedger world st) = r at hsp ⊢
                cases r with
                | success ow outs =>
                    simp only [Result.onSuccess] at hsp
                    exfalso; apply hnoadm
                    simpa [DampBlaster.witnessHash32, World.witnessHash32, Damp.Cell.before, Damp.Cell.inState,
                      withLedger, World.phash, World.cell] using hsp.2.2.1
                | fail | unsupported => exact ih st hrest
      · -- mint
        cases inputs with
        | nil =>
            rw [execute_length_ne (by rw [mint_inputCount]; simp)]; exact ih st hrest
        | cons to ds =>
            cases ds with
            | nil =>
                rw [execute_length_ne (by rw [mint_inputCount]; simp)]; exact ih st hrest
            | cons amt es =>
                cases es with
                | cons e2 es2 =>
                    rw [execute_length_ne (by rw [mint_inputCount]; simp)]; exact ih st hrest
                | nil =>
                    have hmt := mint_only_admin_unpaused to amt 0 (withLedger world st) hwl
                    dsimp only [CircuitCall.run] at hmt
                    generalize hr : execute schema% (zkir% mint) [to, amt] (withLedger world st) = r at hmt ⊢
                    cases r with
                    | success ow outs =>
                        simp only [Result.onSuccess] at hmt
                        exfalso; apply hnoadm
                        simpa [DampBlaster.witnessHash32, World.witnessHash32, Damp.Cell.before, Damp.Cell.inState,
                          withLedger, World.phash, World.cell] using hmt.2.1
                    | fail | unsupported => exact ih st hrest
      · -- transfer
        cases inputs with
        | nil =>
            rw [execute_length_ne (by rw [transfer_inputCount]; simp)]; exact ih st hrest
        | cons f ds =>
            cases ds with
            | nil =>
                rw [execute_length_ne (by rw [transfer_inputCount]; simp)]; exact ih st hrest
            | cons t es =>
                cases es with
                | nil =>
                    rw [execute_length_ne (by rw [transfer_inputCount]; simp)]; exact ih st hrest
                | cons amt fs =>
                    cases fs with
                    | cons f2 fs2 =>
                        rw [execute_length_ne (by rw [transfer_inputCount]; simp)]; exact ih st hrest
                    | nil =>
                        have htr := transfer_conserves_and_frames f t amt 0 (withLedger world st) hwl
                        dsimp only [CircuitCall.run] at htr
                        generalize hr : execute schema% (zkir% transfer) [f, t, amt] (withLedger world st) = r at htr ⊢
                        cases r with
                        | success ow outs =>
                            simp only [Result.onSuccess] at htr
                            let st' := ChainState.applyOverlay st ow (withLedger world st)
                            have e0 : admin.inState st' = admin.inState st := by
                              simpa [st', Damp.Cell.inState, Damp.Cell.unchanged, Damp.Cell.after, Damp.Cell.before,
                                ChainState.applyOverlay, withLedger, World.cell] using htr.2.2.2.1
                            have e1 : paused.inState st' = paused.inState st := by
                              simpa [st', Damp.Cell.inState, Damp.Cell.unchanged, Damp.Cell.after, Damp.Cell.before,
                                ChainState.applyOverlay, withLedger, World.cell] using htr.2.2.2.2.1
                            have e2 : totalSupply.inState st' = totalSupply.inState st := by
                              simpa [st', Damp.Cell.inState, Damp.Cell.unchanged, Damp.Cell.after, Damp.Cell.before,
                                ChainState.applyOverlay, withLedger, World.cell] using htr.2.2.2.2.2.1
                            have hrest' : ∀ u ∈ rest,
                                (u.1 = zkir% setPaused ∨ u.1 = zkir% mint ∨ u.1 = zkir% transfer) ∧
                                World.WF u.2.2 ∧
                                World.witnessHash32 u.2.2 ≠ admin.inState st' := by
                              intro u hu
                              obtain ⟨a, b, c⟩ := hrest u hu
                              exact ⟨a, b, by rw [e0]; exact c⟩
                            obtain ⟨ih0, ih1, ih2⟩ := ih st' hrest'
                            exact ⟨ih0.trans e0, ih1.trans e1, ih2.trans e2⟩
                        | fail | unsupported => exact ih st hrest

end BlasterExamples.Bank
