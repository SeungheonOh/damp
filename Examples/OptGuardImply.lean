import Damp
import Damp.Optimize.GuardImply

/-! Checks on `Circuit.guardImply`, run by the build. -/
namespace Examples.OptGuardImply
open Damp Damp.IR

-- Guard-implied equality folding:
-- v1 = select g x y; constrain (v1 - y) == 0; v2 = select (eq x y) g 0 -> g
private def c1 : Circuit where
  name := "gi1"
  args := []
  inputs := [
    { name := "x", var := 1, range := none },
    { name := "y", var := 2, range := none },
    { name := "g_raw", var := 3, range := none }
  ]
  body := #[
    .bind 0 "" (.eq (.var 3) (.const 1)),
    .bind 4 "" (.select (.var 0) (.var 1) (.var 2)),
    .constrain (.add (.var 4) (.neg (.var 2))) .zero,
    .bind 5 "" (.eq (.var 1) (.var 2)),
    .bind 6 "" (.select (.var 5) (.var 0) (.const 0))
  ]
  result := .tuple []
  outputs := [(.var 6, .native)]

#guard match c1.guardImply.outputs.map Prod.fst with
  | [.var 0] => true
  | _ => false

-- Double-guarded difference simplification:
-- s = select g y 0; constrain ((select g x s) - s) == 0 -> constrain ((select g x y) - y) == 0
private def c2 : Circuit where
  name := "gi2"
  args := []
  inputs := [
    { name := "g", var := 0, range := none },
    { name := "x", var := 1, range := none },
    { name := "y", var := 2, range := none }
  ]
  body := #[
    .bind 3 "" (.select (.var 0) (.var 2) (.const 0)),
    .bind 4 "" (.select (.var 0) (.var 1) (.var 3)),
    .constrain (.add (.var 4) (.neg (.var 3))) .zero
  ]
  result := .tuple []
  outputs := [(.const 0, .native)]

#guard match c2.guardImply.body.toList.getLast? with
  | some (.constrain (.add (.select (.var 0) (.var 1) (.var 2)) (.neg (.var 2))) .zero) => true
  | _ => false

-- Symmetric guarded equality and negated-guard select folding:
-- v0 bit, g1 = select v0 0 1; constrain (select v0 x y - y) == 0 -> v0 = 1 => x = y
-- then select v0 x y -> y and select g1 y x -> x
private def c3 : Circuit where
  name := "gi3"
  args := []
  inputs := [
    { name := "g", var := 0, range := some .bool },
    { name := "x", var := 1, range := none },
    { name := "y", var := 2, range := none }
  ]
  body := #[
    .constrain (.var 0) .bool,
    .bind 3 "" (.select (.var 0) (.const 0) (.const 1)),
    .constrain (.add (.select (.var 0) (.var 1) (.var 2)) (.neg (.var 2))) .zero,
    .bind 4 "" (.select (.var 0) (.var 1) (.var 2)),
    .bind 5 "" (.select (.var 3) (.var 2) (.var 1))
  ]
  result := .tuple [.prim .field, .prim .field]
  outputs := [(.var 4, .native), (.var 5, .native)]

#guard match c3.guardImply.outputs.map Prod.fst with
  | [.var 2, .var 2] => true
  | _ => false

-- Tautological self-subtraction constraint is dropped
private def c4 : Circuit where
  name := "gi4"
  args := []
  inputs := [{ name := "x", var := 0, range := none }]
  body := #[.constrain (.add (.var 0) (.neg (.var 0))) .zero]
  result := .tuple []
  outputs := []

#guard c4.guardImply.body.isEmpty

-- Outer select is dropped when the zero-selected arm is zero under the guard polarity (coracle.guess)
private def c5 : Circuit where
  name := "gi5"
  args := []
  inputs := [{ name := "g", var := 0, range := some .bool }, { name := "x", var := 1, range := none }]
  body := #[
    .constrain (.var 0) .bool,
    .constrain (.add (.select (.var 0) (.var 1) (.const 3)) (.const (-3))) .zero,
    .constrain (.select (.var 0) (.const 0)
      (.mul (.add (.var 1) (.const (-3))) (.add (.var 1) (.const (-1))))) .zero
  ]
  result := .tuple []
  outputs := []

#guard match c5.guardImply.body.toList with
  | [.constrain (.var 0) .bool, _, .constrain (.mul _ _) .zero] => true
  | _ => false

end Examples.OptGuardImply
