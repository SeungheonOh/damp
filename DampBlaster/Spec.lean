import DampBlaster.Machine

/-!
# Specification helpers for ZKIR verification theorems
-/

namespace DampBlaster

namespace Result

/-- Holds on every `.success`, trivially true on `.fail` (safety / partial correctness),
    and false on `.unsupported`. -/
def onSuccess (r : Result) (P : LedgerOverlay → List Nat → Prop) : Prop :=
  match r with
  | .success l outs => P l outs
  | .fail => True
  | .unsupported => False

/-- Both succeeds and satisfies `P` (liveness / reachability). -/
def succeedsWith (r : Result) (P : LedgerOverlay → List Nat → Prop) : Prop :=
  match r with
  | .success l outs => P l outs
  | .fail | .unsupported => False

/-- Execution failed (e.g., violated an `assert`, range check, or `popeq`). -/
def isFailure (r : Result) : Prop :=
  match r with
  | .fail => True
  | .success _ _ | .unsupported => False

end Result

theorem execute_length_ne {schema : List FieldKind} {c : ZkirCircuit} {inputs : List Nat}
    {world : Query → Nat} (h : inputs.length ≠ c.inputCount) :
    execute schema c inputs world = .fail := by
  simp [execute, h]

end DampBlaster
