import DampBlaster.Field

/-!
# Execution environment and ledger/crypto oracle

Initial ledger state, cryptographic hashes, and prover-supplied private/public
inputs are all queried through a single function `world : Query → Nat` (never stored
inside a structure, since Blaster translates direct function variables to SMT).
-/

namespace DampBlaster

/-- A question the ZKIR or Impact VM asks of the external environment. -/
inductive Query where
  /-- Atom `atomIdx` of top-level `Cell` or `Counter` at `slot`. -/
  | cellAtom (slot : Nat) (atomIdx : Nat)
  /-- Nonzero iff `key` is present in `Map`/`Set` at `slot`. -/
  | mapHas (slot : Nat) (key : Nat)
  /-- Atom `atomIdx` of the value stored at `key` in `Map` at `slot`. -/
  | mapAtom (slot : Nat) (key : Nat) (atomIdx : Nat)
  /-- Number of entries in `Map`/`Set` at `slot`. -/
  | mapSize (slot : Nat)
  /-- Transient (Poseidon) hash over native field elements. -/
  | thash (xs : List Nat)
  /-- Low 31 bytes (< 2^248) of persistent (SHA-256) hash. -/
  | phashLo (alignCode : Nat) (xs : List Nat)
  /-- Top byte (< 2^8) of persistent (SHA-256) hash. -/
  | phashHi (alignCode : Nat) (xs : List Nat)
  /-- The `idx`-th `private_input` value supplied by the prover. -/
  | privInput (idx : Nat)
  /-- The `idx`-th `public_input` value claimed by the prover. -/
  | pubInput (idx : Nat)
  /-- The value of the `private_input` or `public_input` writing register `reg`
      when its guard is off. The circuit leaves that cell unconstrained (only
      `preprocess` sets it to 0), so a malicious prover chooses it freely. -/
  | free (reg : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- Every element of a list is a canonical field element (`< FR`). -/
def AllFr : List Nat → Prop
  | [] => True
  | x :: xs => x < FR ∧ AllFr xs

namespace World

/-- Every oracle answer fits its domain. -/
def WF (world : Query → Nat) : Prop :=
  ∀ q : Query, match q with
    | .privInput _ => world q < FR
    | .pubInput _ => world q < FR
    | .free _ => world q < FR
    | .thash _ => world q < FR
    | .phashLo _ _ => world q < U248
    | .phashHi _ _ => world q < U8
    | _ => True

/-- Single-atom `Cell` or `Counter` at `slot` in the initial ledger state. -/
def cell (world : Query → Nat) (slot : Nat) : Nat :=
  world (.cellAtom slot 0)

/-- Multi-atom `Cell` (e.g. `Bytes 32` as `[hi, lo]`, or `Bytes 32` packed) at `slot`. -/
def cellAtoms : (Query → Nat) → Nat → Nat → List Nat
  | _, _, 0 => []
  | world, slot, 1 => [world (.cellAtom slot 0)]
  | world, slot, 2 => [world (.cellAtom slot 0), world (.cellAtom slot 1)]
  | world, slot, n => (List.range n).map (fun i => world (.cellAtom slot i))

/-- Membership in `Map` at `slot` in the initial ledger state. -/
def mapHas (world : Query → Nat) (slot key : Nat) : Bool :=
  decide (world (.mapHas slot key) ≠ 0)

/-- Single-atom `Map` value at `(slot, key)` in the initial ledger state. -/
def mapVal (world : Query → Nat) (slot key : Nat) : Nat :=
  world (.mapAtom slot key 0)

/-- Number of entries of `Map` at `slot` in the initial ledger state. -/
def mapSize (world : Query → Nat) (slot : Nat) : Nat :=
  world (.mapSize slot)

/-- 256-bit persistent hash output reconstructed from `(phashHi, phashLo)`. -/
def phash (world : Query → Nat) (alignCode : Nat) (xs : List Nat) : Nat :=
  world (.phashHi alignCode xs) * U248 + world (.phashLo alignCode xs)

/-- Idealized collision resistance for `persistent_hash` at a given alignment code. -/
def PhashInjective (world : Query → Nat) (alignCode : Nat) : Prop :=
  ∀ xs ys,
    world (.phashLo alignCode xs) = world (.phashLo alignCode ys) →
    world (.phashHi alignCode xs) = world (.phashHi alignCode ys) →
    xs = ys

/-- Idealized collision resistance for `transient_hash`. -/
def ThashInjective (world : Query → Nat) : Prop :=
  ∀ xs ys, world (.thash xs) = world (.thash ys) → xs = ys

end World

end DampBlaster
