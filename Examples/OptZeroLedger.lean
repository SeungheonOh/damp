import Damp
import Damp.Optimize.ZeroLedger

/-! Checks on `Circuit.zeroLedgerPhash` and `Circuit.deadZeroLedger`, run by the build. -/
namespace Examples.OptZeroLedger
open Damp Damp.IR Damp.Impact Damp.Zkir

private def al : List AlignAtom := [.bytes 32]

private def mk (ins : List Input) (body : List Stmt) : Circuit where
  name := "t"
  args := []
  inputs := ins
  body := body.toArray
  result := .tuple []
  outputs := []

-- Zero-guarded ledger statement replaces phash and total vars with 0 + range checks, preserving active ledgers.
private def inactivePhash : Circuit := mk
  [{ name := "x", var := 0, range := none },
   { name := "y", var := 1, range := none }]
  [
    .constrain (.var 0) (.bits 254),
    .constrain (.var 1) (.bits 248),
    .bind 2 "z" (.const 0),
    .ledger (.var 2) [] [.push true ⟨[.bytes 32], [.phash false al [.var 0, .var 1], .var 1]⟩],
    .ledger (.const 1) [3] [.ins false 1]
  ]

#guard match inactivePhash.zeroLedgerPhash.body.toList with
  | [.constrain (.var 0) (.bits 254),
     .constrain (.var 1) (.bits 248),
     .bind 2 "z" (.const 0),
     .constrain (.var 0) (.bits 8),
     .ledger (.var 2) [] [.push true ⟨[.bytes 32], [.const 0, .const 0]⟩],
     .ledger (.const 1) [3] [.ins false 1]] => true
  | _ => false

-- deadZeroLedger drops total zero-guarded empty-read ledger statements and preserves active ones.
private def deadZero : Circuit := mk
  [{ name := "x", var := 0, range := none }]
  [
    .constrain (.var 0) (.bits 64),
    .bind 1 "z" (.const 0),
    .ledger (.var 1) [] [.push true ⟨[.bytes 8], [.var 0]⟩],
    .ledger (.const 1) [2] [.ins false 1]
  ]

#guard match deadZero.deadZeroLedger.body.toList with
  | [.constrain (.var 0) (.bits 64), .bind 1 "z" (.const 0), .ledger (.const 1) [2] [.ins false 1]] => true
  | _ => false

end Examples.OptZeroLedger
