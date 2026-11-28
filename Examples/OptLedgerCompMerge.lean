import Damp
import Damp.Optimize.LedgerCompMerge

/-! Checks on `Circuit.ledgerCompMerge`, run by the build. -/
namespace Examples.OptLedgerCompMerge
open Damp Damp.IR Damp.Impact

private def ops : List (Op Expr) := [.push false ⟨[.bytes 8], [.var 1]⟩, .ins false 1]

private def c : Circuit where
  name := "t"
  args := []
  inputs := [{ name := "b", var := 0, range := none }, { name := "v", var := 1, range := none }]
  body := #[
    .constrain (.var 0) .bool,
    .bind 2 "nb" (.select (.var 0) (.const 0) (.const 1)),
    .ledger (.var 0) [] ops,
    .ledger (.var 2) [] ops
  ]
  result := .tuple []
  outputs := []

#guard match c.ledgerCompMerge.body.toList with
  | [.constrain (.var 0) .bool,
     .bind 2 "nb" (.select (.var 0) (.const 0) (.const 1)),
     .ledger (.const 1) [] _] => true
  | _ => false

end Examples.OptLedgerCompMerge
