import Damp
import Damp.Optimize.AssertSplit
import Damp.Optimize.AssertZero

/-! Checks on `Circuit.assertSplit` (`Damp/Optimize/AssertSplit.lean`), run by the build. -/
namespace Examples.OptAssertSplit
open Damp Damp.IR

private def mk (n : Nat) (body : List Stmt) (outputs : List Expr) : Circuit where
  name := "t"
  args := []
  inputs := (List.range n).map fun v => { name := s!"x{v}", var := v, range := none }
  body := body.toArray
  result := .tuple []
  outputs := outputs.map (·, .native)

private def shape (c : Circuit) : String :=
  String.ofList (c.body.toList.map fun | .assert .. => 'S' | .constrain .. => 'C' | .bind .. => 'B' | _ => 'O')

-- Conjunction splits into two assertions, which `assertZero` turns into `constrain_eq`.
private def conj : Circuit :=
  mk 4 [.assert (.select (.eq (.var 0) (.var 1)) (.eq (.var 2) (.var 3)) (.const 0)) "a"] []

#guard shape conj.assertSplit == "CC"
#guard shape conj.assertSplit.assertZero == "CC"
#guard conj.assertSplit.run Crypto.prims [5, 5, 7, 7] [] [] == conj.run Crypto.prims [5, 5, 7, 7] [] []
#guard conj.assertSplit.run Crypto.prims [5, 6, 7, 7] [] [] == none
#guard conj.assertSplit.run Crypto.prims [5, 5, 7, 8] [] [] == none

-- `select a 0 1` becomes `constrain a zero` with no leftover `assert 1`.
private def negAssert : Circuit :=
  mk 1 [.assert (.select (.var 0) (.const 0) (.const 1)) "n"] []

#guard shape negAssert.assertSplit == "C"
#guard negAssert.assertSplit.run Crypto.prims [0] [] [] == negAssert.run Crypto.prims [0] [] []
#guard (negAssert.assertSplit.run Crypto.prims [0] [] []).isSome
#guard negAssert.assertSplit.run Crypto.prims [1] [] [] == none
#guard negAssert.assertSplit.run Crypto.prims [2] [] [] == none

-- `select a 0 b` becomes `constrain a zero` followed by `assert b`.
private def negAnd : Circuit :=
  mk 2 [.assert (.select (.var 0) (.const 0) (.var 1)) "na"] []

#guard shape negAnd.assertSplit == "CS"
#guard negAnd.assertSplit.run Crypto.prims [0, 1] [] [] == negAnd.run Crypto.prims [0, 1] [] []
#guard negAnd.assertSplit.run Crypto.prims [1, 1] [] [] == none
#guard negAnd.assertSplit.run Crypto.prims [0, 2] [] [] == none

-- Bound conjunctions split through `Defs`, unless rebound first.
private def boundConj : Circuit :=
  mk 2
    [ .bind 5 "c" (.select (.var 0) (.var 1) (.const 0))
    , .assert (.var 5) "bc" ]
    []

#guard shape boundConj.assertSplit == "BSS"
#guard boundConj.assertSplit.run Crypto.prims [1, 1] [] [] == boundConj.run Crypto.prims [1, 1] [] []
#guard boundConj.assertSplit.run Crypto.prims [1, 0] [] [] == none
#guard boundConj.assertSplit.run Crypto.prims [2, 1] [] [] == none

private def reboundVar : Circuit :=
  mk 3
    [ .bind 5 "c" (.select (.var 0) (.var 1) (.const 0))
    , .bind 5 "c'" (.var 2)
    , .assert (.var 5) "rb" ]
    []

#guard shape reboundVar.assertSplit == "BBS"
#guard reboundVar.assertSplit.run Crypto.prims [1, 1, 0] [] [] == none
#guard reboundVar.assertSplit.run Crypto.prims [0, 0, 1] [] [] == reboundVar.run Crypto.prims [0, 0, 1] [] []

-- Equality assertions lower to `constrain ... .zero` even through `Defs`.
private def eqViaDef : Circuit := mk 2
  [.bind 2 "eq" (.eq (.var 0) (.var 1)),
   .assert (.var 2) "eq"]
  [.const 0]
#guard match (Circuit.assertSplit eqViaDef).body.toList with
  | [.bind 2 "eq" e1, .constrain e2 .zero] =>
      e1 == .eq (.var 0) (.var 1) && e2 == .add (.var 0) (.neg (.var 1))
  | _ => false
#guard (Circuit.assertSplit eqViaDef).run Crypto.prims [5, 5] [] [] == eqViaDef.run Crypto.prims [5, 5] [] []
#guard (Circuit.assertSplit eqViaDef).run Crypto.prims [5, 6] [] [] == eqViaDef.run Crypto.prims [5, 6] [] []

-- Guarded equality, conjunction, and negation lower to zero constraints / split guarded checks.
private def guardedCases : Circuit := mk 4
  [.constrain (.var 0) .bool,
   .constrain (.var 1) .bool,
   .assert (.select (.var 0) (.select (.eq (.var 2) (.var 3)) (.select (.var 1) (.const 0) (.const 1)) (.const 0)) (.const 1)) "imp"]
  [.const 0]
#guard match (Circuit.assertSplit guardedCases).body.toList with
  | [.constrain c0 .bool, .constrain c1 .bool, .constrain e1 .zero, .constrain e2 .zero] =>
      c0 == .var 0 && c1 == .var 1 &&
        e1 == .mul (.var 0) (.add (.var 2) (.neg (.var 3))) &&
        e2 == .mul (.var 0) (.var 1)
  | _ => false
#guard (Circuit.assertSplit guardedCases).run Crypto.prims [0, 1, 7, 9] [] [] == guardedCases.run Crypto.prims [0, 1, 7, 9] [] []
#guard (Circuit.assertSplit guardedCases).run Crypto.prims [1, 0, 7, 7] [] [] == guardedCases.run Crypto.prims [1, 0, 7, 7] [] []
#guard (Circuit.assertSplit guardedCases).run Crypto.prims [1, 1, 7, 7] [] [] == guardedCases.run Crypto.prims [1, 1, 7, 7] [] []
#guard (Circuit.assertSplit guardedCases).run Crypto.prims [1, 0, 7, 9] [] [] == guardedCases.run Crypto.prims [1, 0, 7, 9] [] []

-- Negated-guard (`select g 1 body`) conjunction and negation assertions lower as well.
private def negGuardedCases : Circuit := mk 4
  [.constrain (.var 0) .bool,
   .constrain (.var 1) .bool,
   .assert (.select (.var 0) (.const 1) (.select (.eq (.var 2) (.var 3)) (.select (.var 1) (.const 0) (.const 1)) (.const 0))) "imp"]
  [.const 0]
#guard match (Circuit.assertSplit negGuardedCases).body.toList with
  | [.constrain c0 .bool, .constrain c1 .bool, .constrain e1 .zero, .constrain e2 .zero] =>
      c0 == .var 0 && c1 == .var 1 &&
        e1 == .select (.var 0) (.const 0) (.add (.var 2) (.neg (.var 3))) &&
        e2 == .select (.var 0) (.const 0) (.var 1)
  | _ => false
#guard (Circuit.assertSplit negGuardedCases).run Crypto.prims [1, 1, 7, 9] [] [] == negGuardedCases.run Crypto.prims [1, 1, 7, 9] [] []
#guard (Circuit.assertSplit negGuardedCases).run Crypto.prims [0, 0, 7, 7] [] [] == negGuardedCases.run Crypto.prims [0, 0, 7, 7] [] []
#guard (Circuit.assertSplit negGuardedCases).run Crypto.prims [0, 1, 7, 7] [] [] == negGuardedCases.run Crypto.prims [0, 1, 7, 7] [] []
#guard (Circuit.assertSplit negGuardedCases).run Crypto.prims [0, 0, 7, 9] [] [] == negGuardedCases.run Crypto.prims [0, 0, 7, 9] [] []

end Examples.OptAssertSplit
