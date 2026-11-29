import Damp
import Damp.Compile.Emit

/-! Field elements the emitter cannot tell are native.

A variable bound by `bindVal` may hold a typed value, so the emitter does not
take it for a field element even when it holds one. Where a native operation
needs one, it emits a check (`Emit.coerce`) and never refuses the circuit. The
optimizer reduces `t * 1`, `t + 0`, `select 1 t 5` and the like to a bare `t`;
these circuits must compile, and give what the circuit gives, at every level. -/
namespace Examples.EmitNative
open Damp Damp.IR Damp.Zkir

private def mk (body : Array Stmt) (out : Expr) : Circuit :=
  { name := "t", args := [], inputs := [{ name := "a", var := 0, range := none }],
    body := body, result := default, outputs := [(out, .native)] }

/-- `t` holds the field element 1, in a variable that may hold a typed value. -/
private def one : Stmt := .bindVal 1 "t" (.zop .testEq [.var 0, .var 0])

/-- `t` holds the input, in a variable that may hold a typed value. -/
private def copy : Stmt := .bindVal 1 "t" (.zop .copy [.var 0])

/-- A scalar: a typed value, where the IR has no field element. -/
private def scalar : Stmt := .bindVal 1 "t" (.zop .jubjubScalarFromNative [.var 0])

/-- The circuit compiles at this level, has a value on input 3, and the emitted
    program gives that value. -/
private def okAt (c : Circuit) (l : OptLevel) : Bool :=
  match Emit.circuit (buildPass l c) with
  | .ok src =>
      let r := c.run Crypto.prims [3] [] []
      r.isSome && src.run Crypto.prims [3] [] [] == r
  | .error _ => false

private def ok (c : Circuit) : Bool := [OptLevel.none, .default, .full, .max].all (okAt c)

#guard ok (mk #[one, .bind 2 "x" (.mul (.var 1) (.const 1))] (.var 2))
#guard ok (mk #[one, .bind 2 "x" (.add (.var 1) (.const 0))] (.var 2))
#guard ok (mk #[one, .bind 2 "x" (.select (.const 1) (.var 1) (.const 5))] (.var 2))
#guard ok (mk #[one, .bind 2 "x" (.disclose (.add (.var 1) (.const 0)))] (.add (.var 2) (.const 0)))
#guard ok (mk #[copy, .bind 2 "x" (.mul (.var 1) (.const 1))] (.var 2))
#guard ok (mk #[copy] (.add (.var 1) (.const 0)))

/-! Each place a check may be needed: both operands of an operation uncertain,
a negation, a comparison of two expressions, a guard and an operand that no
instruction looks at. -/

#guard ok (mk #[copy, .bind 2 "x" (.add (.var 1) (.var 1))] (.var 2))
#guard ok (mk #[copy, .bind 2 "x" (.mul (.var 1) (.var 1))] (.var 2))
#guard ok (mk #[copy, .bind 2 "x" (.eq (.var 1) (.var 1))] (.var 2))
#guard ok (mk #[copy, .bind 2 "x" (.neg (.var 1))] (.var 2))
#guard ok (mk #[copy, .bind 2 "x" (.select (.const 0) (.var 1) (.var 1))] (.var 2))
#guard ok (mk #[copy, .constrain (.add (.var 1) (.neg (.var 1))) .zero] (.const 7))
#guard okAt (mk #[copy, .witness (.var 1) "w" [] [] default] (.const 7)) .none
#guard okAt (mk #[copy, .ledger (.var 1) [] []] (.const 7)) .none
#guard okAt (mk #[copy, .ledger (.const 0) [] [.addi (.var 1)]] (.const 7)) .none

/-- A check is one `mul` by 1, and only where the operand is not certainly native. -/
private def checks (c : Circuit) : Nat :=
  match Emit.circuitCore c with
  | .ok src => (src.instructions.filter fun | .mul _ _ (.imm 1) => true | _ => false).size
  | .error _ => 0

#guard checks (mk #[copy, .bind 2 "x" (.var 1)] (.var 2)) == 1
#guard checks (mk #[copy, .bind 2 "x" (.add (.var 1) (.var 1))] (.var 2)) == 1
#guard checks (mk #[copy, .bind 2 "x" (.add (.var 1) (.var 0))] (.var 2)) == 0
#guard checks (mk #[.bind 2 "x" (.zop .inv [.var 0])] (.var 2)) == 0
#guard checks (mk #[copy, .bind 2 "x" (.zop .inv [.var 1])] (.var 2)) == 1

/-- On a typed value the circuit has no value, and neither has the emitted program. -/
private def failsBoth (c : Circuit) : Bool :=
  match Emit.circuitCore c with
  | .ok src =>
      (c.run Crypto.prims [3] [] []).isNone && (src.run Crypto.prims [3] [] []).isNone
  | .error _ => false

#guard failsBoth (mk #[scalar, .bind 2 "x" (.var 1)] (.var 2))
#guard failsBoth (mk #[scalar, .bind 2 "x" (.add (.var 1) (.var 1))] (.var 2))
#guard failsBoth (mk #[scalar, .bind 2 "x" (.neg (.var 1))] (.var 2))
#guard failsBoth (mk #[scalar, .constrain (.add (.var 1) (.neg (.var 1))) .zero] (.const 7))
#guard failsBoth (mk #[scalar, .witness (.var 1) "w" [] [] default] (.const 7))
#guard failsBoth (mk #[scalar, .ledger (.var 1) [] []] (.const 7))
#guard failsBoth (mk #[scalar, .ledger (.const 0) [] [.addi (.var 1)]] (.const 7))
#guard failsBoth (mk #[scalar] (.var 1))

end Examples.EmitNative
