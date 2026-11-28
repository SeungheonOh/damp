import Damp
import Damp.Optimize.LedgerBatchPath

/-! Checks on `Circuit.ledgerBatchPath`, run by the build. -/
namespace Examples.OptLedgerBatchPath
open Damp Damp.IR Damp.Impact

private def k0 : Aligned Expr := ⟨[.bytes 1], [.const 1]⟩

private def c : Circuit where
  name := "t"
  args := []
  inputs := []
  body := #[
    .ledger (.const 1) []
      [.idx false true [k0], .addi (.const 5), .ins true 1,
       .idx false true [k0], .subi (.const 2), .ins true 1]
  ]
  result := .tuple []
  outputs := []

#guard match c.ledgerBatchPath.body.toList with
  | [.ledger _ [] [.idx false true [_], .addi (.const 5), .subi (.const 2), .ins true 1]] => true
  | _ => false

end Examples.OptLedgerBatchPath
