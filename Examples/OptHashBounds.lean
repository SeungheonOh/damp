import Damp
import Damp.Optimize.HashBounds

/-! Checks on `Circuit.hashBounds` (`Damp/Optimize/HashBounds.lean`), run by the build. -/
namespace Examples.OptHashBounds
open Damp Damp.IR Damp.Zkir

private def al32 : List AlignAtom := [.bytes 32]
private def al8 : List AlignAtom := [.bytes 8]

private def mk (n : Nat) (body : List Stmt) (outputs : List Expr) : Circuit where
  name := "t"
  args := []
  inputs := (List.range n).map fun v => { name := s!"x{v}", var := v, range := none }
  body := body.toArray
  result := .tuple []
  outputs := outputs.map (·, .native)

private def hasConstrain : Circuit → Bool
  | c => c.body.any fun | .constrain .. => true | _ => false

-- Post-phash `constrain_bits 8`, `constrain_bits 248`, and guarded `select c 0 v` checks are dropped.
private def postPhash : Circuit :=
  mk 3
    [ .bind 10 "h" (.phash false al32 [.var 0, .var 1])
    , .constrain (.var 0) (.bits 8)
    , .constrain (.var 1) (.bits 248)
    , .bind 11 "b" (.eq (.var 2) (.const 0))
    , .constrain (.select (.var 11) (.const 0) (.var 0)) (.bits 8)
    , .constrain (.select (.var 11) (.const 0) (.var 1)) (.bits 248) ]
    [.var 10]

#guard !hasConstrain postPhash.hashBounds
#guard postPhash.hashBounds.run Crypto.prims [5, 9, 0] [] [] == postPhash.run Crypto.prims [5, 9, 0] [] []
#guard postPhash.hashBounds.run Crypto.prims [5, 9, 1] [] [] == postPhash.run Crypto.prims [5, 9, 1] [] []
#guard postPhash.hashBounds.run Crypto.prims [Fr.ofNat 300, 9, 0] [] [] == none

-- Self-comparison `lt bits a a` folds to 0 when `a` fits `bits` and is total.
private def selfLt : Circuit :=
  mk 1
    [ .bind 10 "h" (.phash false al8 [.var 0])
    , .bind 11 "c" (.lt 64 (.var 0) (.var 0)) ]
    [.var 11]

#guard (selfLt.hashBounds.body.toList.any fun | .bind 11 _ (.const 0) => true | _ => false)
#guard selfLt.hashBounds.run Crypto.prims [42] [] [] == selfLt.run Crypto.prims [42] [] []
#guard selfLt.hashBounds.run Crypto.prims [Fr.ofNat (2 ^ 65)] [] [] == none

-- Side conditions: rebound variable loses its hash bound; non-bit select condition is not dropped.
private def rebound : Circuit :=
  mk 2
    [ .bind 10 "h" (.phash false al32 [.var 0, .var 1])
    , .bind 0 "r" (.var 1)
    , .constrain (.var 0) (.bits 8) ]
    [.var 10]

#guard hasConstrain rebound.hashBounds
#guard rebound.hashBounds.run Crypto.prims [5, Fr.ofNat 300] [] [] == none

private def badBit : Circuit :=
  mk 3
    [ .bind 10 "h" (.phash false al8 [.var 0])
    , .constrain (.select (.var 2) (.const 0) (.var 0)) (.bits 64) ]
    [.var 10]

#guard hasConstrain badBit.hashBounds
#guard badBit.hashBounds.run Crypto.prims [5, 0, 2] [] [] == none

-- A witness result under the guard of a hashed `.select` arm learns no bound: off-circuit it
-- is 0 when the guard is 0, but the circuit leaves it free, and only the selected value is
-- range-checked by the hash. So `lt 64 v v` stays.
private def guardSelPhash : Circuit :=
  mk 1
    [ .constrain (.var 0) .bool
    , .witness (.var 0) "r" [] [(1, none)] (.prim .field)
    , .bind 2 "ng" (.select (.var 0) (.const 0) (.const 1))
    , .witness (.var 2) "b" [] [(3, none)] (.prim .field)
    , .bind 10 "h" (.phash false al8 [.select (.var 0) (.var 1) (.var 3)])
    , .bind 11 "cmp" (.lt 64 (.var 1) (.var 1)) ]
    [.var 11]

#guard (guardSelPhash.hashBounds.body.toList.any fun | .bind 11 _ (.lt ..) => true | _ => false)
#guard guardSelPhash.hashBounds.run Crypto.prims [1] [7, 0] [] == guardSelPhash.run Crypto.prims [1] [7, 0] []

end Examples.OptHashBounds
