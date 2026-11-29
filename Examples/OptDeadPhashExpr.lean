import Damp
import Damp.Optimize.DeadPhashExpr

/-! Checks on `Circuit.deadPhashExpr`, run by the build. -/
namespace Examples.OptDeadPhashExpr
open Damp Damp.IR Damp.Zkir

private def c : Circuit where
  name := "t"
  args := []
  inputs := [{ name := "a", var := 0, range := none },
             { name := "b", var := 1, range := none },
             { name := "k", var := 2, range := none }]
  body := #[
    .constrain (.var 0) (.bits 254),
    .constrain (.var 1) (.bits 248),
    .bind 3 "dead" (.eq (.var 2) (.phash false [.bytes 32] [.var 0, .var 1])),
    .bind 4 "out" (.add (.var 2) (.const 1))
  ]
  result := .tuple []
  outputs := [(.var 4, .native)]

#guard match c.deadPhashExpr.body.toList with
  | [.constrain (.var 0) (.bits 254),
     .constrain (.var 1) (.bits 248),
     .constrain (.var 0) (.bits 8),
     .bind 4 "out" (.add (.var 2) (.const 1))] => true
  | _ => false

end Examples.OptDeadPhashExpr
