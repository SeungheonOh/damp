import DampBlaster.Spec

/-!
# Relational privacy & semantic non-disclosure combinators

Compares two symbolic executions of a circuit (`r₁`, `r₂`) to prove that private
arguments or witnesses are never disclosed to the on-chain public transcript
(`LedgerOverlay.transcript`), circuit outputs, or (in the strong form) abort behavior.
-/

namespace DampBlaster

namespace World

/-- Two worlds agree on all initial public ledger state and hash functions, while
    prover-supplied `privInput` and `pubInput` transcripts may differ arbitrarily. -/
def samePublic (w₁ w₂ : Query → Nat) : Prop :=
  ∀ q : Query, match q with
    | .privInput _ | .pubInput _ | .free _ => True
    | _ => w₁ q = w₂ q

/-- Two worlds agree on everything (including `pubInput`) except `privInput` and the
    unconstrained cells of inactive reads (`free`).
    Appropriate for termination-sensitive noninterference (`strongNonDisclosing`). -/
def sameExceptPriv (w₁ w₂ : Query → Nat) : Prop :=
  ∀ q : Query, match q with
    | .privInput _ | .free _ => True
    | _ => w₁ q = w₂ q

end World

namespace Result

/-- Termination-insensitive noninterference on the active on-chain public transcript:
    whenever both executions succeed, their active Impact transcripts coincide. -/
def nonDisclosing (r₁ r₂ : Result) : Prop :=
  match r₁, r₂ with
  | .success l₁ _, .success l₂ _ => l₁.transcript = l₂.transcript
  | .unsupported, _ | _, .unsupported => False
  | _, _ => True

/-- Termination-insensitive noninterference on both the active on-chain public
    transcript and the circuit's return values. -/
def nonDisclosingWithOutputs (r₁ r₂ : Result) : Prop :=
  match r₁, r₂ with
  | .success l₁ outs₁, .success l₂ outs₂ =>
      l₁.transcript = l₂.transcript ∧ outs₁ = outs₂
  | .unsupported, _ | _, .unsupported => False
  | _, _ => True

/-- Termination-sensitive noninterference: either both runs fail, or both succeed
    with identical on-chain public transcripts and outputs (rules out abort channels). -/
def strongNonDisclosing (r₁ r₂ : Result) : Prop :=
  match r₁, r₂ with
  | .success l₁ outs₁, .success l₂ outs₂ =>
      l₁.transcript = l₂.transcript ∧ outs₁ = outs₂
  | .fail, .fail => True
  | _, _ => False

/-- Relational postcondition whenever both executions succeed (rejects `.unsupported`). -/
def relates (r₁ r₂ : Result) (P : LedgerOverlay → List Nat → LedgerOverlay → List Nat → Prop) : Prop :=
  match r₁, r₂ with
  | .success l₁ outs₁, .success l₂ outs₂ => P l₁ outs₁ l₂ outs₂
  | .unsupported, _ | _, .unsupported => False
  | _, _ => True

/-- Both executions succeed and satisfy relational postcondition `P`. -/
def bothSucceedWith (r₁ r₂ : Result) (P : LedgerOverlay → List Nat → LedgerOverlay → List Nat → Prop) : Prop :=
  match r₁, r₂ with
  | .success l₁ outs₁, .success l₂ outs₂ => P l₁ outs₁ l₂ outs₂
  | _, _ => False

end Result

end DampBlaster
