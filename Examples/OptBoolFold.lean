import Damp
import Damp.Optimize.BoolFold

/-! Checks on `Circuit.boolFold` (boolean-01 constraint collapse and known-bit
equality / conditional folding). -/
namespace Examples.OptBoolFold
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

-- Collapse `test_eq(x, 0); select(eq, 0, x - 1) == 0` into `constrain x bool` and fold `eq x 1` / `select (eq x 0) 0 1`.
private def status01 := mk 1
  [.bind 1 "is0" (.eq (.var 0) (.const 0)),
   .bind 2 "m1" (.add (.var 0) (.const (-1))),
   .bind 3 "chk" (.select (.var 1) (.const 0) (.var 2)),
   .constrain (.var 3) .zero,
   .bind 4 "is1" (.eq (.var 0) (.const 1)),
   .bind 5 "not0" (.select (.var 1) (.const 0) (.const 1))]
  [.var 4, .var 5, .eq (.var 0) (.const 1), .eq (.var 0) (.const 0)]

#guard match (Circuit.boolFold status01).body.toList with
  | [.bind 1 "is0" (.eq (.var 0) (.const 0)),
     .bind 2 "m1" (.add (.var 0) (.const (-1))),
     .bind 3 "chk" (.select (.var 1) (.const 0) (.var 2)),
     .constrain (.var 0) .bool,
     .bind 4 "is1" (.var 0),
     .bind 5 "not0" (.var 0)] => true
  | _ => false
#guard (Circuit.boolFold status01).outputs.map Prod.fst ==
  [.var 4, .var 5, .var 0, .select (.var 0) (.const 0) (.const 1)]
#guard observe (Circuit.boolFold status01) [0] == observe status01 [0]
#guard observe (Circuit.boolFold status01) [1] == observe status01 [1]
#guard observe (Circuit.boolFold status01) [2] == none

-- Collapse `select (eq x 1) 0 x == 0`.
private def sel101 := mk 1
  [.constrain (.select (.eq (.var 0) (.const 1)) (.const 0) (.var 0)) .zero]
  [.eq (.var 0) (.const 0)]
#guard match (Circuit.boolFold sel101).body.toList with
  | [.constrain (.var 0) .bool] => true
  | _ => false
#guard (Circuit.boolFold sel101).outputs.map Prod.fst == [.select (.var 0) (.const 0) (.const 1)]
#guard observe (Circuit.boolFold sel101) [0] == some [1]
#guard observe (Circuit.boolFold sel101) [1] == some [0]
#guard observe (Circuit.boolFold sel101) [3] == none

-- Collapse `add (select (eq x 0) 1 x) (-1) == 0` into `constrain x .bool`.
private def addStatus01 := mk 1
  [.bind 1 "is0" (.eq (.var 0) (.const 0)),
   .bind 2 "s" (.select (.var 1) (.const 1) (.var 0)),
   .constrain (.add (.var 2) (.const (-1))) .zero]
  [.eq (.var 0) (.const 1)]

#guard match (Circuit.boolFold addStatus01).body.toList with
  | [_, _, .constrain (.var 0) .bool] => true
  | _ => false
#guard (Circuit.boolFold addStatus01).outputs.map Prod.fst == [.var 0]
#guard observe (Circuit.boolFold addStatus01) [0] == some [0]
#guard observe (Circuit.boolFold addStatus01) [1] == some [1]
#guard observe (Circuit.boolFold addStatus01) [2] == none

-- Collapse nested `select g (select g x 0) (select (!g) y 0)` inside a `.ledger` operand.
private def ledgerNested := mk 3
  [.constrain (.var 0) .bool,
   .bind 3 "ng" (.select (.var 0) (.const 0) (.const 1)),
   .bind 4 "t" (.select (.var 0) (.var 1) (.const 0)),
   .bind 5 "f" (.select (.var 3) (.var 2) (.const 0)),
   .ledger (.const 1) [] [.addi (.select (.var 0) (.var 4) (.var 5))]]
  []

#guard match (Circuit.boolFold ledgerNested).body.toList with
  | [_, _, _, _, .ledger (.const 1) [] [.addi (.select (.var 0) (.var 1) (.var 2))]] => true
  | _ => false
#guard (Circuit.boolFold ledgerNested).checkLedger.toBool == true

-- Factor shared operand out of `select c (op ...) (op ...)`.
private def factorSel := mk 4
  [.bind 4 "a" (.select (.var 0) (.add (.var 1) (.var 3)) (.add (.var 2) (.var 3))),
   .bind 5 "m" (.select (.var 0) (.mul (.var 1) (.var 2)) (.mul (.var 3) (.var 1))),
   .bind 6 "e" (.select (.var 0) (.eq (.var 1) (.const 4)) (.eq (.var 2) (.const 2))),
   .bind 7 "e2" (.select (.var 0) (.eq (.var 1) (.const 5)) (.eq (.const 5) (.var 2))),
   .bind 8 "n" (.select (.var 0) (.neg (.var 1)) (.neg (.var 2)))]
  [.var 4, .var 5, .var 6, .var 7, .var 8]

#guard match (Circuit.boolFold factorSel).body.toList with
  | [.bind 4 "a" (.add (.select (.var 0) (.var 1) (.var 2)) (.var 3)),
     .bind 5 "m" (.mul (.select (.var 0) (.var 2) (.var 3)) (.var 1)),
     .bind 6 "e" (.select (.var 0) (.eq (.var 1) (.const 4)) (.eq (.var 2) (.const 2))),
     .bind 7 "e2" (.eq (.select (.var 0) (.var 1) (.var 2)) (.const 5)),
     .bind 8 "n" (.neg (.select (.var 0) (.var 1) (.var 2)))] => true
  | _ => false
#guard observe (Circuit.boolFold factorSel) [1, 10, 20, 30] == observe factorSel [1, 10, 20, 30]
#guard observe (Circuit.boolFold factorSel) [0, 10, 20, 5] == observe factorSel [0, 10, 20, 5]

-- Normalize `.witness` guard and arguments.
private def witFold := mk 1
  [.constrain (.var 0) .bool,
   .witness (.select (.eq (.var 0) (.const 0)) (.const 0) (.const 1)) "w"
     [.eq (.var 0) (.const 1)] [] (.prim .field)]
  [.var 0]

#guard match (Circuit.boolFold witFold).body.toList with
  | [_, .witness (.var 0) "w" [.var 0] [] _] => true
  | _ => false

-- Collapse `select (eq x 0) 0 x` → `x`.
private def eqSelectRedundant := mk 2
  [.bind 2 "c" (.eq (.var 0) (.const 0)),
   .bind 3 "r" (.select (.var 2) (.const 0) (.var 0))]
  [.var 3, .select (.eq (.var 1) (.var 0)) (.var 1) (.var 0)]

#guard match (Circuit.boolFold eqSelectRedundant).body.toList with
  | [.bind 2 "c" _, .bind 3 "r" (.var 0)] => true
  | _ => false
#guard observe (Circuit.boolFold eqSelectRedundant) [0, 5] == some [0, 0]
#guard observe (Circuit.boolFold eqSelectRedundant) [7, 5] == some [7, 7]
#guard observe (Circuit.boolFold eqSelectRedundant) [5, 5] == some [5, 5]

-- Lower `assert (select (eq x 1) 1 (eq x 2))` and guarded `or_eq` into polynomial zero constraints.
private def orEqAssertCircuit := mk 3
  [.constrain (.var 0) .bool,
   .assert (.select (.eq (.var 1) (.const 1)) (.const 1) (.eq (.var 1) (.const 2))) "or2",
   .assert (.select (.var 0)
     (.select (.eq (.var 2) (.const 10)) (.const 1) (.eq (.var 2) (.const 20))) (.const 1)) "gor"]
  [.var 1, .var 2]

#guard match (Circuit.boolFold orEqAssertCircuit).body.toList with
  | [.constrain (.var 0) .bool,
     .constrain (.mul _ _) .zero,
     .constrain (.mul (.var 0) (.mul _ _)) .zero] => true
  | _ => false
#guard observe (Circuit.boolFold orEqAssertCircuit) [1, 1, 10] == some [1, 10]
#guard observe (Circuit.boolFold orEqAssertCircuit) [1, 2, 20] == some [2, 20]
#guard observe (Circuit.boolFold orEqAssertCircuit) [0, 2, 99] == some [2, 99]
#guard observe (Circuit.boolFold orEqAssertCircuit) [1, 3, 10] == none
#guard observe (Circuit.boolFold orEqAssertCircuit) [1, 1, 99] == none

-- Collapse `select g 0 (select x 0 1) == 0` and `select g (select x 0 1) 0 == 0` into assertions.
private def guardedNotZeroCircuit := mk 3
  [.constrain (.var 0) .bool,
   .constrain (.var 1) .bool,
   .constrain (.var 2) .bool,
   .constrain (.select (.var 0) (.const 0) (.select (.var 1) (.const 0) (.const 1))) .zero,
   .constrain (.select (.var 0) (.select (.var 2) (.const 0) (.const 1)) (.const 0)) .zero]
  [.var 0, .var 1, .var 2]

#guard match (Circuit.boolFold guardedNotZeroCircuit).body.toList with
  | [_, _, _, .assert (.select (.var 0) (.const 1) (.var 1)) _,
              .assert (.select (.var 0) (.var 2) (.const 1)) _] => true
  | _ => false
#guard observe (Circuit.boolFold guardedNotZeroCircuit) [0, 1, 0] == some [0, 1, 0]
#guard observe (Circuit.boolFold guardedNotZeroCircuit) [0, 0, 0] == none
#guard observe (Circuit.boolFold guardedNotZeroCircuit) [1, 0, 1] == some [1, 0, 1]
#guard observe (Circuit.boolFold guardedNotZeroCircuit) [1, 0, 0] == none

end Examples.OptBoolFold
