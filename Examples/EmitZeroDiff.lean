import Damp
import Damp.Compile.Emit

/-! Checks on `Emit.zeroDiff` (`constrain (a + -b) zero` emitted as a single
`constrain_eq a b` without `neg` or `add`). -/
namespace Examples.EmitZeroDiff
open Damp Damp.IR

private def mk (n : Nat) (body : List Stmt) (outputs : List Expr) : Circuit where
  name := "t"
  args := []
  inputs := (List.range n).map fun v => { name := s!"x{v}", var := v, range := none }
  body := body.toArray
  result := .tuple []
  outputs := outputs.map (·, .native)

private def diffCirc := mk 2
  [.constrain (.add (.var 0) (.neg (.var 1))) .zero]
  [.var 0]

#guard match Emit.circuit diffCirc with
  | .ok src =>
      match src.instructions.toList with
      | [.constrainEq (.var ⟨"x0", 0⟩) (.var ⟨"x1", 1⟩), .output [.var ⟨"x0", 0⟩]] => true
      | _ => false
  | .error _ => false

#guard match Emit.circuit diffCirc with
  | .ok src =>
      (src.run Crypto.prims [5, 5] [] []).isSome && (src.run Crypto.prims [5, 6] [] []).isNone
  | .error _ => false

-- Combined with `AssertZero` (`--O2`): `assert (a == b)` emits a single `constrain_eq a b`.
private def eqCirc := mk 2
  [.assert (.eq (.var 0) (.var 1)) "eq"]
  [.var 0]

#guard match Emit.circuit eqCirc.optimizeFull with
  | .ok src =>
      match src.instructions.toList with
      | [.constrainEq (.var ⟨"x0", 0⟩) (.var ⟨"x1", 1⟩), .output [.var ⟨"x0", 0⟩]] => true
      | _ => false
  | .error _ => false

end Examples.EmitZeroDiff
