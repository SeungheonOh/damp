import Damp
import Damp.Optimize.ShareDivmod

/-! Checks on `Circuit.shareDivmod`, run by the build. -/
namespace Examples.OptShareDivmod
open Damp Damp.IR

private def c : Circuit where
  name := "t"
  args := []
  inputs := [{ name := "b", var := 0, range := some .bool },
             { name := "x", var := 1, range := none },
             { name := "y", var := 2, range := none }]
  body := #[
    .bind 3 "h1" (.hash [.const 1, .var 1]),
    .bind 4 "d1" (.divmod false 248 (.var 3)),
    .bind 5 "h2" (.hash [.const 1, .var 2]),
    .bind 6 "d2" (.divmod false 248 (.var 5)),
    .bind 7 "r" (.select (.var 0) (.var 4) (.var 6))
  ]
  result := .tuple []
  outputs := [(.var 7, .native)]

#guard match c.shareDivmod.body.toList with
  | [_, _, _, _, .bind 7 "r" (.divmod false 248 (.hash [.const 1, .select (.var 0) (.var 1) (.var 2)]))] => true
  | _ => false

#guard (c.shareDivmodOpt.body.size <= c.body.size)

end Examples.OptShareDivmod
