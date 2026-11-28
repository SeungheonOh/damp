import Damp
import Damp.Optimize.LedgerEffectsMerge

/-! Checks on `Circuit.ledgerEffectsMerge`, run by the build. -/
namespace Examples.OptLedgerEffectsMerge
open Damp Damp.IR Damp.Impact

private def effSlotOp (slot : Nat) (kVar : Var) : List (Op Expr) :=
  [ .swap 0, .idx true true [⟨[.bytes 1], [.const slot]⟩],
    .push false ⟨[.bytes 32], [.const 0, .var kVar]⟩, .pushNull false, .ins true 2, .swap 0 ]

private def cDisjoint : Circuit where
  name := "disjoint"
  args := []
  inputs := [{ name := "a", var := 0, range := none }, { name := "b", var := 1, range := none }]
  body := #[
    .ledger (.const 1) [] (effSlotOp 2 0),
    .ledger (.const 1) [] (effSlotOp 1 1)
  ]
  result := .tuple []
  outputs := []

#guard match cDisjoint.ledgerEffectsMerge.body.toList with
  | [.ledger _ []
      [ .swap 0, .idx true true [⟨[.bytes 1], [.const 2]⟩],
        .push false ⟨[.bytes 32], [.const 0, .var 0]⟩, .pushNull false, .ins true 2, .swap 0,
        .swap 0, .idx true true [⟨[.bytes 1], [.const 1]⟩],
        .push false ⟨[.bytes 32], [.const 0, .var 1]⟩, .pushNull false, .ins true 2, .swap 0 ]] => true
  | _ => false

private def cOverlap : Circuit where
  name := "overlap"
  args := []
  inputs := [{ name := "a", var := 0, range := none }, { name := "b", var := 1, range := none }]
  body := #[
    .ledger (.const 1) [] (effSlotOp 2 0),
    .ledger (.const 1) [] (effSlotOp 2 1)
  ]
  result := .tuple []
  outputs := []

#guard match cOverlap.ledgerEffectsMerge.body.toList with
  | [.ledger _ [] _, .ledger _ [] _] => true
  | _ => false

end Examples.OptLedgerEffectsMerge
