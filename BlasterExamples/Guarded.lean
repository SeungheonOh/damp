import Damp
import DampBlaster
import Examples.CryptoHashes

/-!
# `Guarded`: guarded reads, non-boolean asserts, and refusals

A regression test of DampBlaster's circuit semantics (`Mode.circuit`, the default),
in which an `assert e` only constrains `e ≠ 0` and an inactive `private_input` /
`public_input` is an unconstrained cell (`Query.free`).

1. `addBonus` reads its witness only under a guard; `inverse` requires
   `x * i ==. 1`, a non-boolean equality. Two optimizations once made such
   circuits forgeable at `--O3` (the `select g v 0` mask of a guarded read was
   dropped; `assert (x * i)` replaced `assert (x * i == 1)`). With the compiler
   fixed, their properties are `✅ Valid` at every level (`noOpt`, default,
   `O2`, `O3`, with and without `ledgerOpt`); at `O3` `inverse` is emitted with
   `constrain_eq (x * i) 1`, which the model interprets on natives.
2. The pre-fix `--O3` emissions of three such circuits, kept as external ZKIR
   (`BlasterExamples/zkir/*O3.zkir`, from the in-circuit audit's reproducers;
   ledger `total : Cell Field`, `other : Cell Field`): the circuit semantics
   FALSIFIES their properties (a malicious prover can forge them), while the
   `preprocess` semantics (`Mode.preprocess`, what an honest prover's run
   satisfies) says Valid. A verifier using the latter would have passed them.
3. A circuit DampBlaster does not interpret (here a `keccak256`) is refused with
   an error, never verified against a partial model.
-/

namespace BlasterExamples.Guarded
open Damp DampBlaster

ledger
  total : Counter

witness bonus : Uint16
witness inv : Field

circuit addBonus (on : Boolean) : Uint64 := do
  const b ← if% disclose on then bonus else pure 0
  total.increment (disclose b)
  total.read

/-- With the guard off, nothing is added, whatever the prover puts in the
    unconstrained cell of the inactive read. -/
theorem addBonus_off_unchanged :
    (call% addBonus [0]).ensures fun w l _ => total.after l w = total.before w := by
  blaster

/- The same at every other level. -/
#blaster [(call% (noOpt) addBonus [0]).ensures fun w l _ => total.after l w = total.before w]
#blaster [(call% (O2) addBonus [0]).ensures fun w l _ => total.after l w = total.before w]
#blaster [(call% (O3) addBonus [0]).ensures fun w l _ => total.after l w = total.before w]
#blaster [(call% (ledgerOpt) addBonus [0]).ensures fun w l _ => total.after l w = total.before w]
#blaster [(call% (O2 ledgerOpt) addBonus [0]).ensures fun w l _ => total.after l w = total.before w]
#blaster [(call% (O3 ledgerOpt) addBonus [0]).ensures fun w l _ => total.after l w = total.before w]

/-- With the guard on, the bonus read from the private transcript is added. -/
theorem addBonus_on_adds :
    (call% addBonus [1]).ensures fun w l _ => total.after l w = total.before w + priv w 0 := by
  blaster

/-- Liveness companion: the call can succeed with the guard on. -/
theorem addBonus_on_can_succeed :
    (call% addBonus [1]).succeedsWith
      (fun w => priv w 0 < U16 ∧ total.before w + priv w 0 < U64 ∧ pub w 0 = total.before w + priv w 0)
      (fun w l _ => total.after l w = total.before w + priv w 0) := by
  blaster

circuit inverse (x : Field) : Field := do
  const i ← inv
  require (x * i ==. 1) "not invertible"
  return disclose i

/-- `i` is an inverse of `x`. -/
theorem inverse_correct (x : Nat) :
    (call% inverse [x]).ensures fun _ _ outs => ∀ i, outs = [i] → Fr.mul x i = 1 := by
  blaster

/- The same at every other level. -/
#blaster [∀ x, (call% (noOpt) inverse [x]).ensures fun _ _ outs => ∀ i, outs = [i] → Fr.mul x i = 1]
#blaster [∀ x, (call% (O2) inverse [x]).ensures fun _ _ outs => ∀ i, outs = [i] → Fr.mul x i = 1]
#blaster [∀ x, (call% (O3) inverse [x]).ensures fun _ _ outs => ∀ i, outs = [i] → Fr.mul x i = 1]
#blaster [∀ x, (call% (ledgerOpt) inverse [x]).ensures fun _ _ outs => ∀ i, outs = [i] → Fr.mul x i = 1]
#blaster [∀ x, (call% (O2 ledgerOpt) inverse [x]).ensures fun _ _ outs => ∀ i, outs = [i] → Fr.mul x i = 1]
#blaster [∀ x, (call% (O3 ledgerOpt) inverse [x]).ensures fun _ _ outs => ∀ i, outs = [i] → Fr.mul x i = 1]

/-- Liveness companion: an honest inverse succeeds. -/
theorem inverse_can_succeed (x : Nat) :
    (call% inverse [x]).succeedsWith (fun w => x < FR ∧ priv w 0 < FR ∧ Fr.mul x (priv w 0) = 1)
      (fun w _ outs => outs = [priv w 0]) := by
  blaster

/-! ## The pre-fix `--O3` circuits (hand-kept external ZKIR) -/

/- `inverse` (writes `i` to `total`): `private_input i; mul x i; assert`. -/
#zkir_file InverseO3 "BlasterExamples/zkir/inverseO3.zkir"
/- `guarded` (writes the guarded witness to `total`): the read is not masked. -/
#zkir_file GuardedO3 "BlasterExamples/zkir/guardedO3.zkir"
/- `guardedRead` (copies `total`, read under the guard, to `other`): not masked. -/
#zkir_file GuardedReadO3 "BlasterExamples/zkir/guardedReadO3.zkir"

/-- The ledger of the three circuits: `total`, `other`, both `Cell Field`. -/
abbrev fixSchema : List FieldKind := [.cell 1, .cell 1]

/- Circuit semantics: forgeable, `x * i` need only be nonzero (e.g. `x = 2`, `i = 1`). -/
#blaster (solve-result: 1) [∀ x w, World.WF w →
  (execute fixSchema InverseO3 [x] w).onSuccess fun l _ => Fr.mul x (l.cell w 0) = 1]
/- Preprocess semantics: "Valid". -/
#blaster [∀ x w, World.WF w →
  (execute fixSchema InverseO3 [x] w .preprocess).onSuccess fun l _ => Fr.mul x (l.cell w 0) = 1]

/- With the guard off, `total` should become 0: forgeable in the circuit. -/
#blaster (solve-result: 1) [∀ w, World.WF w →
  (execute fixSchema GuardedO3 [0] w).onSuccess fun l _ => l.cell w 0 = 0]
#blaster [∀ w, World.WF w →
  (execute fixSchema GuardedO3 [0] w .preprocess).onSuccess fun l _ => l.cell w 0 = 0]

/- With the guard off, `other` should become 0: forgeable in the circuit. -/
#blaster (solve-result: 1) [∀ w, World.WF w →
  (execute fixSchema GuardedReadO3 [0] w).onSuccess fun l _ => l.cell w 1 = 0]
#blaster [∀ w, World.WF w →
  (execute fixSchema GuardedReadO3 [0] w .preprocess).onSuccess fun l _ => l.cell w 1 = 0]

/-! ## Refusal -/

/-- error: failed to compile 'Examples.CryptoHashes.keccakBytes32' for Blaster: ZKIR instruction "keccak256" is outside DampBlaster's model (native field elements and persistent_hash digests only); refusing the circuit rather than ignoring it -/
#guard_msgs in
example : CircuitCall := call% Examples.CryptoHashes.keccakBytes32 [0, 0]

end BlasterExamples.Guarded
