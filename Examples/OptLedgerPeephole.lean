import Damp.Optimize.LedgerPeephole
import Damp.Proofs.Optimize.LedgerPeephole

namespace Examples.OptLedgerPeephole

open Damp.IR Damp.Impact

private def c1 : Circuit :=
  let k : Aligned Expr := ⟨[.bytes 1], [.const 7]⟩
  let kv : Aligned Expr := ⟨[.bytes 1], [.const 150]⟩
  { name := "t1"
    args := []
    inputs := []
    result := .tuple []
    outputs := []
    body := #[
      .ledger (.const 1) [] [
        .push false k,
        .push true k,
        .ins false 1,
        .swap 0,
        .swap 0,
        .push false k,
        .push true kv,
        .ins false 1,
        .idx false true [⟨[.bytes 1], [.const 3]⟩],
        .addi (.const 1),
        .ins true 1,
        .push false k,
        .push true kv,
        .ins false 1
      ]
    ] }

#guard match c1.ledgerPeephole.body.toList with
  | [.ledger _ [] ops'] => ops'.length == 9
  | _ => false

private def cJump : Circuit :=
  let k : Aligned Expr := ⟨[.bytes 1], [.const 1]⟩
  { name := "tJump"
    args := []
    inputs := []
    result := .tuple []
    outputs := []
    body := #[
      .ledger (.const 1) [] [
        .push false k,
        .branch 2,
        .swap 0,
        .swap 0,
        .pop,
        .swap 0,
        .swap 0
      ]
    ] }

#guard match cJump.ledgerPeephole.body.toList with
  | [.ledger _ [] ops'] =>
      ops'.length == 5 &&
      match ops' with
      | [.push false _, .branch 2, .swap 0, .swap 0, .pop] => true
      | _ => false
  | _ => false

#guard c1.checkLedger.toBool && c1.ledgerPeephole.checkLedger.toBool &&
  cJump.checkLedger.toBool && cJump.ledgerPeephole.checkLedger.toBool

#check Damp.IR.Circuit.ledgerPeephole_soundLedger
#check Damp.IR.Circuit.ledgerPeephole_checkLedger

end Examples.OptLedgerPeephole