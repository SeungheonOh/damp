import Damp
import Damp.Optimize.BackwardCheck

/-! Checks on `Circuit.backwardCheck`, run by the build. -/
namespace Examples.OptBackwardCheck
open Damp Damp.IR

private def c : Circuit where
  name := "t"
  args := []
  inputs := [{ name := "x", var := 0, range := none }]
  body := #[
    .constrain (.var 0) (.bits 128),
    .assert (.eq (.var 0) (.const 5)) "ok",
    .constrain (.var 0) (.bits 64),
    .constrain (.var 0) (.bits 8)
  ]
  result := .tuple []
  outputs := [(.var 0, .native)]

#guard match c.backwardCheck.body.toList with
  | [.assert (.eq (.var 0) (.const 5)) "ok", .constrain (.var 0) (.bits 8)] => true
  | _ => false

private def cGuardWitness : Circuit where
  name := "gw"
  args := []
  inputs := [{ name := "g", var := 0, range := none }]
  body := #[
    .witness (.var 0) "w" [] [(1, none)] (.prim .field),
    .assert (.var 0) "g=1"
  ]
  result := .tuple []
  outputs := [(.var 1, .native)]

/- A witness's guard is not strengthened: where `g` is 0 the call fails at the
   assert, and `w` must not be asked first. -/
#guard match cGuardWitness.backwardCheck.body.toList with
  | [.witness (.var 0) "w" [] [(1, none)] (.prim .field), .assert (.var 0) "g=1"] => true
  | _ => false

private def cGuardLedger : Circuit where
  name := "gl"
  args := []
  inputs := [{ name := "g", var := 0, range := none }]
  body := #[
    .ledger (.var 0) [1] [.ckpt],
    .constrain (.add (.var 0) (.const (-1))) .zero
  ]
  result := .tuple []
  outputs := [(.var 1, .native)]

-- A ledger statement with a program keeps its guard: the ledger could refuse
-- the program where the guard is 0, before the later check fails.
#guard match cGuardLedger.backwardCheck.body.toList with
  | [.ledger (.var 0) [1] [.ckpt], .constrain (.add (.var 0) (.const (-1))) .zero] => true
  | _ => false

private def cGuardLedgerEmpty : Circuit where
  name := "gle"
  args := []
  inputs := [{ name := "g", var := 0, range := none }]
  body := #[
    .ledger (.var 0) [] [],
    .constrain (.add (.var 0) (.const (-1))) .zero
  ]
  result := .tuple []
  outputs := []

-- With nothing to run, the guard is strengthened.
#guard match cGuardLedgerEmpty.backwardCheck.body.toList with
  | [.ledger (.const 1) [] [], .constrain (.add (.var 0) (.const (-1))) .zero] => true
  | _ => false

private def cGuardEqDef : Circuit where
  name := "ged"
  args := []
  inputs := [{ name := "x", var := 0, range := none }]
  body := #[
    .bind 1 "is2" (.eq (.var 0) (.const 2)),
    .witness (.var 1) "w" [] [(2, none)] (.prim .field),
    .constrain (.add (.var 0) (.const (-2))) .zero
  ]
  result := .tuple []
  outputs := [(.var 2, .native)]

#guard match cGuardEqDef.backwardCheck.body.toList with
  | [.bind 1 .., .witness (.var 1) "w" [] [(2, none)] (.prim .field), .constrain ..] => true
  | _ => false

end Examples.OptBackwardCheck
