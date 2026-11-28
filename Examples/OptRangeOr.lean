import Damp
import Damp.Optimize.RangeOr

/-! Checks on `Circuit.rangeOr`, run by the build. -/
namespace Examples.OptRangeOr
open Damp Damp.IR

private def c : Circuit where
  name := "t"
  args := []
  inputs := [{ name := "x", var := 0, range := none }]
  body := #[
    .bind 1 "e1" (.eq (.var 0) (.const 1)),
    .bind 2 "e2" (.eq (.var 0) (.const 2)),
    .bind 3 "o1" (.select (.var 1) (.const 1) (.var 2)),
    .bind 4 "e3" (.eq (.var 0) (.const 3)),
    .bind 5 "o2" (.select (.var 3) (.const 1) (.var 4)),
    .bind 6 "e4" (.eq (.var 0) (.const 4)),
    .bind 7 "o3" (.select (.var 5) (.const 1) (.var 6)),
    .assert (.var 7) "bad"
  ]
  result := .tuple []
  outputs := []

#guard match c.rangeOr.body.toList.reverse with
  | .constrain (.add (.var 0) (.const (-1))) (.below 4 3) :: _ => true
  | _ => false

private def c2 : Circuit where
  name := "t2"
  args := []
  inputs := [{ name := "x", var := 0, range := none }]
  body := #[
    .bind 1 "e1" (.eq (.var 0) (.const 1)),
    .bind 2 "e2" (.eq (.var 0) (.const 2)),
    .bind 3 "o1" (.select (.var 1) (.const 1) (.var 2)),
    .bind 4 "e3" (.eq (.var 0) (.const 3)),
    .bind 5 "o2" (.select (.var 3) (.const 1) (.var 4)),
    .bind 6 "d4" (.add (.var 0) (.const (-4))),
    .bind 7 "z" (.select (.var 5) (.const 0) (.var 6)),
    .constrain (.var 7) .zero
  ]
  result := .tuple []
  outputs := []

#guard match c2.rangeOr.body.toList.reverse with
  | .constrain (.add (.var 0) (.const (-1))) (.below 4 3) :: _ => true
  | _ => false

private def cGuardedSelect : Circuit where
  name := "tGuardedSelect"
  args := []
  inputs := [{ name := "g", var := 0, range := some .bool }, { name := "x", var := 1, range := none }]
  body := #[
    .constrain (.var 0) .bool,
    .bind 2 "gx" (.select (.var 0) (.var 1) (.const 0)),
    .bind 3 "e1" (.eq (.var 2) (.const 1)),
    .bind 4 "e2" (.eq (.var 2) (.const 2)),
    .bind 5 "o1" (.select (.var 3) (.const 1) (.var 4)),
    .bind 6 "e3" (.eq (.var 2) (.const 3)),
    .bind 7 "o2" (.select (.var 5) (.const 1) (.var 6)),
    .bind 8 "e4" (.eq (.var 1) (.const 4)),
    .bind 9 "o3" (.select (.var 7) (.const 1) (.var 8)),
    .assert (.select (.var 0) (.var 9) (.const 1)) "bad"
  ]
  result := .tuple []
  outputs := []

#guard match cGuardedSelect.rangeOr.body.toList.reverse with
  | .constrain (.select (.var 0) (.add (.var 1) (.const (-1))) (.const 0)) (.below 4 3) :: _ => true
  | _ => false

end Examples.OptRangeOr
