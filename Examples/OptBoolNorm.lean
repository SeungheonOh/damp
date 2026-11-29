import Damp
import Damp.Optimize.BoolNorm

/-! Checks on `Circuit.boolNorm` (normalizing boolean negations `select c 0 1`
when `c` is known to be 0 or 1). -/
namespace Examples.OptBoolNorm
open Damp Damp.IR

private def mk (n : Nat) (body : List Stmt) (outputs : List Expr) : Circuit where
  name := "t"
  args := []
  inputs := (List.range n).map fun v => { name := s!"x{v}", var := v, range := none }
  body := body.toArray
  result := .tuple []
  outputs := outputs.map (·, .native)

def observe (c : Circuit) (inputs : List Fr) : Option (List Nat) :=
  (c.run Crypto.prims inputs [] []).map fun o => o.outputs.map (·.val)

-- Double negation cancels when condition is boolean.
private def dblNeg := mk 1
  [.constrain (.var 0) .bool]
  [.select (.select (.var 0) (.const 0) (.const 1)) (.const 0) (.const 1)]
#guard (Circuit.boolNorm dblNeg).outputs.map Prod.fst == [.var 0]
#guard observe (Circuit.boolNorm dblNeg) [0] == some [0]
#guard observe (Circuit.boolNorm dblNeg) [1] == some [1]
#guard observe (Circuit.boolNorm dblNeg) [2] == none

-- `select (!c) a b` becomes `select c b a`.
private def selNeg := mk 3
  [.constrain (.var 0) .bool]
  [.select (.select (.var 0) (.const 0) (.const 1)) (.var 1) (.var 2)]
#guard (Circuit.boolNorm selNeg).outputs.map Prod.fst == [.select (.var 0) (.var 2) (.var 1)]
#guard observe (Circuit.boolNorm selNeg) [0, 10, 20] == observe selNeg [0, 10, 20]
#guard observe (Circuit.boolNorm selNeg) [1, 10, 20] == observe selNeg [1, 10, 20]

-- `(!a) == (!b)` becomes `a == b` (e.g. `(x != 0) == (y != 0)`).
private def eqNegNeg := mk 2
  []
  [.eq (.select (.eq (.var 0) (.const 0)) (.const 0) (.const 1))
       (.select (.eq (.var 1) (.const 0)) (.const 0) (.const 1))]
#guard (Circuit.boolNorm eqNegNeg).outputs.map Prod.fst == [.eq (.eq (.var 0) (.const 0)) (.eq (.var 1) (.const 0))]
#guard observe (Circuit.boolNorm eqNegNeg) [0, 0] == observe eqNegNeg [0, 0]
#guard observe (Circuit.boolNorm eqNegNeg) [0, 5] == observe eqNegNeg [0, 5]
#guard observe (Circuit.boolNorm eqNegNeg) [3, 5] == observe eqNegNeg [3, 5]

-- `(!c) == 1` becomes `c == 0` and `(!c) == 0` becomes `c == 1`.
private def eqNegOne := mk 1
  [.constrain (.var 0) .bool]
  [.eq (.select (.var 0) (.const 0) (.const 1)) (.const 1),
   .eq (.const 0) (.select (.var 0) (.const 0) (.const 1))]
#guard (Circuit.boolNorm eqNegOne).outputs.map Prod.fst == [.eq (.var 0) (.const 0), .eq (.var 0) (.const 1)]
#guard observe (Circuit.boolNorm eqNegOne) [0] == observe eqNegOne [0]
#guard observe (Circuit.boolNorm eqNegOne) [1] == observe eqNegOne [1]

-- Side condition: when `c` is NOT known to be boolean, nothing is rewritten.
private def notBool := mk 1
  []
  [.select (.select (.var 0) (.const 0) (.const 1)) (.const 0) (.const 1)]
#guard (Circuit.boolNorm notBool).outputs == notBool.outputs
#guard observe (Circuit.boolNorm notBool) [2] == none

-- `Defs`-resolved negation: `select (var 1) a b` where `var 1 := select (var 0) 0 1`.
private def boundNeg := mk 3
  [.constrain (.var 0) .bool,
   .bind 1 "not_c" (.select (.var 0) (.const 0) (.const 1))]
  [.select (.var 1) (.var 1) (.var 2),
   .select (.var 1) (.const 0) (.const 1),
   .eq (.var 1) (.const 1)]
#guard (Circuit.boolNorm boundNeg).outputs.map Prod.fst ==
  [.select (.var 0) (.var 2) (.var 1), .var 0, .eq (.var 0) (.const 0)]
#guard observe (Circuit.boolNorm boundNeg) [0, 10, 20] == observe boundNeg [0, 10, 20]
#guard observe (Circuit.boolNorm boundNeg) [1, 10, 20] == observe boundNeg [1, 10, 20]

end Examples.OptBoolNorm
