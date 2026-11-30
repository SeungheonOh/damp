import Damp

/-! The three circuits of the in-circuit audit (`docs/audit.md`, third audit),
built at every level, with the emitted form pinned: an `assert` only on a
value the circuit constrains to 0 or 1 (otherwise `constrain_eq o 1`), and a
witness result or ledger read under a guard reaching the ledger only through
the `cond_select` on that guard. -/
namespace Examples.InCircuit
open Damp Damp.Zkir

ledger
  total : Cell Field
  other : Cell Field

witness inv : Field
witness amount : Field

/-- The caller must supply the inverse of `x`. -/
circuit inverse (x : Field) : Unit := do
  const i ← inv
  require (disclose x * disclose i ==. 1) "not the inverse"
  total.write (disclose i)

/-- Only when `g` holds is the witness asked for an amount; otherwise 0 is written. -/
circuit guarded (g : Boolean) : Unit := do
  const v ← if% disclose g then (do let a ← amount; pure (disclose a)) else pure (0 : Field)
  total.write v

/-- A ledger read under a guard. -/
circuit guardedRead (g : Boolean) : Unit := do
  const v ← if% disclose g then (do let a ← total.read; pure a) else pure (0 : Field)
  other.write v

contract inc

/-- The seven flag sets. -/
private def levels : List (OptLevel × Bool) :=
  [(.none, false), (.default, false), (.full, false), (.max, false),
   (.default, true), (.full, true), (.max, true)]

/-- The emitted instructions of a circuit at a level, or `[]` if it is not built. -/
private def emitted (lvl : OptLevel × Bool) (name : String) : List Instr :=
  match contract.buildCore lvl.1 lvl.2 with
  | .ok (_, srcs) =>
      match srcs.find? (·.1.name == name) with
      | some (_, src) => src.instructions.toList
      | none => []
  | .error _ => []

/-- `inverse`: the product is compared with 1 exactly, never asserted. -/
private def inverseOk (is : List Instr) : Bool :=
  !is.isEmpty &&
  is.all (fun | .assert (.var r) => !is.any (fun | .mul o _ _ => o == r | _ => false) | _ => true) &&
  is.any fun
    | .constrainEq _ (.imm 1) => true
    | .testEq _ _ (.imm 1) => true
    | _ => false

/-- A guarded read is masked: some `cond_select` takes it under its guard. -/
private def masked (is : List Instr) : Bool :=
  is.any fun
    | .privateInput _ r (some g) | .publicInput _ r (some g) =>
        is.any fun
          | .condSelect _ b (.var a) (.imm 0) => a == r && b == g
          | _ => false
    | _ => false

#guard levels.all fun l => inverseOk (emitted l "inverse")
#guard levels.all fun l => masked (emitted l "guarded")
#guard levels.all fun l => masked (emitted l "guardedRead")
-- Every one of them passes the in-circuit check (`Emit.circuit` runs it).
#guard levels.all fun l =>
  ["inverse", "guarded", "guardedRead"].all fun n => !(emitted l n).isEmpty

end Examples.InCircuit
