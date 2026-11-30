import Damp
import DampBlaster

/-!
# `Privacy`: live semantic non-disclosure & leak detection

Proves relational non-disclosure properties directly below Damp circuits:
1. `proveEligible`: private witness `secretSalary` is never disclosed in the
   on-chain public transcript or outputs (and satisfies termination-sensitive
   noninterference among eligible witnesses; without eligibility, Blaster
   catches the abort channel!).
2. `castVote`: `secretChoice` and `secretSalt` are never disclosed beyond the
   published commitment, and `voteCount` is completely independent of the vote.
3. `maskedDeposit`: semantic non-disclosure *despite* `disclose` — `secret`
   cancels out arithmetically (`(amt + secret) - secret`), so `strongNonDisclosing`
   holds even though the expression passes through `disclose`.
4. `leakyEligible`: passes Damp's syntactic `disclose` lint, yet leaks whether
   `sal ≥ 1000` into the public transcript; Blaster immediately refutes
   non-disclosure with a concrete counterexample.
-/

namespace BlasterExamples.Privacy
open Damp DampBlaster

ledger
  eligibleCount : Counter
  vipCount : Counter
  voteCount : Counter
  commitments : Map Uint16 Field

witness secretSalary : Uint32
witness secretChoice : Uint8
witness secretSalt : Field

/-! ## 1. Threshold check without leaking the secret witness -/

circuit proveEligible (minSalary : Uint32) : Uint64 := do
  require ((← secretSalary) >=. minSalary) "below threshold"
  eligibleCount.increment 1
  eligibleCount.read

/-- `secretSalary` is never disclosed to the public transcript or circuit output. -/
theorem salary_never_disclosed (minSal : Nat) :
    (call% proveEligible [minSal]).neverDiscloses := by
  blaster

/-- Among witnesses that satisfy `minSal ≤ s < U32`, even abort behavior does not
    distinguish two private transcripts (termination-sensitive noninterference). -/
theorem salary_strong_noninterference_when_eligible (minSal : Nat) :
    (call% proveEligible [minSal]).stronglyHidesWhen
      (both fun w => minSal ≤ priv w 0 ∧ priv w 0 < U32) := by
  blaster

/- Without the eligibility assumption, `stronglyHides` fails via the abort
   channel (one witness passes `require` while the other aborts). -/
#blaster (solve-result: 1) [∀ minSal, (call% proveEligible [minSal]).stronglyHides]

/-! ## 2. Private voting behind a hiding commitment -/

circuit castVote (voterId : Uint16) : Uint64 := do
  const choice ← secretChoice
  const salt ← secretSalt
  commitments.insert (disclose voterId) (transientCommit choice.toField salt)
  voteCount.increment 1
  voteCount.read

/-- Nothing about `secretChoice` or `secretSalt` leaks beyond the commitment. -/
theorem vote_hidden_given_commitment (voterId : Nat) :
    (call% castVote [voterId]).neverDisclosesWhen
      (same fun w => thash w [priv w 1, priv w 0]) := by
  blaster

/-- Regardless of what vote or commitment is submitted, `voteCount` is independent
    of the private witness values. -/
theorem vote_count_independent_of_secret (voterId : Nat) :
    (call% castVote [voterId]).relates fun w₁ l₁ _ w₂ l₂ _ =>
      voteCount.after l₁ w₁ = voteCount.after l₂ w₂ := by
  blaster

/-! ## 3. Semantic non-disclosure despite `disclose` -/

circuit maskedDeposit (secret : Uint16) (amt : Uint16) : Uint64 := do
  const combined := amt + secret
  const recovered ← combined.sub secret
  const amt16 ← recovered.castTo 65535
  eligibleCount.increment (disclose amt16)
  eligibleCount.read

/-- `secret` cancels out in `(amt + secret) - secret`, so even though the result
    is passed to `disclose`, `secret` is never disclosed (even termination-sensitively).
    Try replacing `.sub secret` with `.sub (0 : Uint16)` above: Blaster immediately falsifies this! -/
theorem secret_cancelled_never_disclosed (s₁ s₂ amt : Nat) :
    s₁ < U16 → s₂ < U16 →
    (call% maskedDeposit [s₁, amt]).stronglyHides
      (call% maskedDeposit [s₂, amt]) := by
  blaster

/-! ## 4. Live leak detection on a circuit that passes `disclose` lint -/

circuit leakyEligible (minSalary : Uint32) : Uint64 := do
  const sal ← secretSalary
  require (sal >=. minSalary) "below threshold"
  eligibleCount.increment 1
  if% disclose (sal >=. 1000) then vipCount.increment 1
  eligibleCount.read

/- Although `leakyEligible` passes Damp's `disclose` check, Blaster refutes
   non-disclosure and finds two witnesses on opposite sides of `1000`. -/
#blaster (solve-result: 1) [∀ minSal, (call% leakyEligible [minSal]).neverDisclosesOnChain]

/-- Explicit leak witness: `secretSalary = 600` vs `1200` with `minSalary = 500`
    both succeed and produce distinct on-chain transcripts. -/
theorem leak_distinguishes_vip :
    (call% leakyEligible [500]).bothSucceedWith
      (fun w₁ w₂ =>
        priv w₁ 0 = 600 ∧
        priv w₂ 0 = 1200 ∧
        both (fun w => pub w 0 = eligibleCount.before w + 1) w₁ w₂ ∧
        eligibleCount.before w₁ + 1 < U64 ∧
        vipCount.before w₁ + 1 < U64)
      (fun _ l₁ _ _ l₂ _ => l₁.transcript ≠ l₂.transcript) := by
  blaster

end BlasterExamples.Privacy
