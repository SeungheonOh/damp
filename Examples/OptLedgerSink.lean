import Damp
import Damp.Optimize.LedgerSink

/-! Checks on `Circuit.ledgerSink`, run by the build. -/
namespace Examples.OptLedgerSink
open Damp Damp.IR Damp.Impact

private def c : Circuit where
  name := "t"
  args := []
  inputs := [{ name := "a", var := 0, range := none }]
  body := #[
    .bind 1 "x" (.add (.var 0) (.const 1)),
    .ledger (.const 1) [] [.idx false true [⟨[.bytes 1], [.const 2]⟩], .push true ⟨[.field], [.var 1]⟩, .ins true 1],
    .bind 2 "y" (.add (.var 0) (.const 2)),
    .ledger (.const 1) [] [.idx false true [⟨[.bytes 1], [.const 2]⟩], .push true ⟨[.field], [.var 2]⟩, .ins true 1]
  ]
  result := .tuple []
  outputs := []

#guard match c.ledgerSink.body.toList with
  | [.bind 1 .., .bind 2 .., .ledger .., .ledger ..] => true
  | _ => false

private def cAssertWitness : Circuit where
  name := "aw"
  args := []
  inputs := [{ name := "a", var := 0, range := none }]
  body := #[
    .ledger (.const 1) [] [
      .swap 0, .idx true true [⟨[.bytes 1], [.const 2]⟩],
      .push false ⟨[.bytes 32], [.const 0, .var 0]⟩, .pushNull false, .ins true 2, .swap 0
    ],
    .assert (.eq (.var 0) (.const 5)) "ok",
    .witness (.const 1) "createZswapOutput" [.var 0] [(1, none)] (.prim .field),
    .ledger (.const 1) [] [
      .swap 0, .idx true true [⟨[.bytes 1], [.const 1]⟩],
      .push false ⟨[.bytes 32], [.const 0, .var 1]⟩, .pushNull false, .ins true 2, .swap 0
    ]
  ]
  result := .tuple []
  outputs := []

#guard match cAssertWitness.ledgerSink.body.toList with
  | [.assert .., .witness .., .ledger _ [] _, .ledger _ [] _] => true
  | _ => false

-- Sink an effects-only ledger op past a state-read (`isNonEffects`) ledger op.
private def cEffOverNonEff : Circuit where
  name := "eon"
  args := []
  inputs := [{ name := "a", var := 0, range := none }]
  body := #[
    .ledger (.const 1) [] [
      .swap 0, .idx true true [⟨[.bytes 1], [.const 2]⟩],
      .push false ⟨[.bytes 32], [.const 0, .var 0]⟩, .pushNull false, .ins true 2, .swap 0
    ],
    .ledger (.const 1) [1] [
      .dup 0,
      .idx true false [⟨[.bytes 1], [.const 0]⟩],
      .popeq false [.field] [.var 1]
    ],
    .ledger (.const 1) [] [
      .swap 0, .idx true true [⟨[.bytes 1], [.const 1]⟩],
      .push false ⟨[.bytes 32], [.const 0, .var 0]⟩, .pushNull false, .ins true 2, .swap 0
    ]
  ]
  result := .tuple []
  outputs := []

#guard match cEffOverNonEff.ledgerSink.body.toList with
  | [.ledger _ [1] _, .ledger _ [] _, .ledger _ [] _] => true
  | _ => false

end Examples.OptLedgerSink
