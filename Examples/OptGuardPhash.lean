import Damp
import Damp.Optimize.GuardPhash

/-! Checks on `Circuit.guardPhash` (`Damp/Optimize/GuardPhash.lean`), run by the build. -/
namespace Examples.OptGuardPhash
open Damp Damp.IR Damp.Impact Damp.Zkir

private def al : List AlignAtom := [.bytes 32, .bytes 32]
private def dom1 : Expr := .const 1
private def dom2 : Expr := .const 2

private def wrHash (g : Expr) (a b d : Expr) : Stmt :=
  .ledger g [] [.push true ⟨[.bytes 32], [.phash true al [a, b, d], .phash false al [a, b, d]]⟩, .ins false 1]

private def mk (body : List Stmt) : Circuit where
  name := "t"
  args := []
  inputs := [{ name := "g", var := 0, range := none },
             { name := "a", var := 1, range := none },
             { name := "b", var := 2, range := none }]
  body := body.toArray
  result := .tuple []
  outputs := []

private def exprHasSelect : Expr → Bool
  | .select .. => true
  | .add a b | .mul a b | .lt _ a b | .eq a b => exprHasSelect a || exprHasSelect b
  | .neg a | .disclose a | .divmod _ _ a => exprHasSelect a
  | .hash xs | .phash _ _ xs => xs.any exprHasSelect
  | .var _ | .const _ | .invalid _ => false
  | .zop _ args => args.any exprHasSelect

private def hasSelect (c : Circuit) : Bool :=
  c.body.toList.any fun
    | .ledger _ _ ops => ops.any fun op => (op.encode Expr.const).any exprHasSelect
    | _ => false

-- Positive guard: `select g a 0` is unwrapped when `a` was already hashed at the same width.
private def cPos := mk [
  wrHash (.const 1) (.var 1) (.var 2) dom1,
  .bind 10 "sa" (.select (.var 0) (.var 1) (.const 0)),
  .bind 11 "sb" (.select (.var 0) (.var 2) (.const 0)),
  wrHash (.var 0) (.var 10) (.var 11) dom2]
#guard hasSelect cPos.guardPhash == false

-- Complementary guard: `select g 0 a` is unwrapped under `select g 0 1` (`!g`).
private def cNeg := mk [
  wrHash (.const 1) (.var 1) (.var 2) dom1,
  .bind 9 "ng" (.select (.var 0) (.const 0) (.const 1)),
  .bind 10 "sa" (.select (.var 0) (.const 0) (.var 1)),
  .bind 11 "sb" (.select (.var 0) (.const 0) (.var 2)),
  wrHash (.var 9) (.var 10) (.var 11) dom2]
#guard hasSelect cNeg.guardPhash == false

-- Side condition: without a prior hash guaranteeing `a` fits `Bytes<32>`, nothing changes.
private def cNoPrior := mk [
  wrHash (.var 0) (.select (.var 0) (.var 1) (.const 0)) (.select (.var 0) (.var 2) (.const 0)) dom2]
#guard hasSelect cNoPrior.guardPhash == true

-- Mismatched guard stays untouched.
private def cMismatch := mk [
  wrHash (.const 1) (.var 1) (.var 2) dom1,
  wrHash (.const 1) (.select (.var 0) (.var 1) (.const 0)) (.select (.var 0) (.var 2) (.const 0)) dom2]
#guard hasSelect cMismatch.guardPhash == true

-- Semantic equivalence on guard = 0, guard = 1, and out-of-range inputs.
private def same (c : Circuit) (xs : List Int) : Bool :=
  let vs := xs.map (Fr.ofInt ·)
  c.run Crypto.prims vs [] [] == c.guardPhash.run Crypto.prims vs [] []
#guard same cPos [0, 5, 7]
#guard same cPos [1, 5, 7]
#guard same cPos [0, 300, 7]
#guard same cNeg [0, 5, 7]
#guard same cNeg [1, 5, 7]

end Examples.OptGuardPhash
