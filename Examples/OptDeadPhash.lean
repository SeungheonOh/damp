import Damp
import Damp.Optimize.DeadPhash

/-! Checks on `Circuit.deadPhash` (replacing dead `persistent_hash` bindings
with their byte-alignment range checks at `--O3`). -/
namespace Examples.OptDeadPhash
open Damp Damp.IR

private def mk (n : Nat) (body : List Stmt) (outputs : List Expr) : Circuit where
  name := "t"
  args := []
  inputs := (List.range n).map fun v => { name := s!"x{v}", var := v, range := none }
  body := body.toArray
  result := .tuple []
  outputs := outputs.map (·, .native)

private def b32 : List Zkir.AlignAtom := [.bytes 32]
private def big : Fr := Fr.ofNat (2 ^ 248)
private def ok : Fr := Fr.ofNat 12345

def observe (p : Zkir.Prims) (c : Circuit) (inputs : List Fr) : Option (List Nat) :=
  (c.run p inputs [] []).map fun o => o.outputs.map (·.val)

private def hasPhash (c : Circuit) : Bool :=
  c.body.toList.any fun | .bind _ _ (.phash ..) => true | _ => false

-- Dead `phash` on unbounded inputs becomes two range checks (8 bits and 248 bits), no phash left.
private def deadTwo := mk 2
  [.bind 2 "h" (.phash false b32 [.var 1, .var 0])]
  []
#guard !(hasPhash (Circuit.deadPhash deadTwo))
#guard match (Circuit.deadPhash deadTwo).body.toList with
  | [.constrain (.var 1) (.bits 8), .constrain (.var 0) (.bits 248)] => true
  | _ => false
#guard observe Crypto.prims (Circuit.deadPhash deadTwo) [ok, 1] == observe Crypto.prims deadTwo [ok, 1]
#guard observe Crypto.prims (Circuit.deadPhash deadTwo) [big, 1] == none
#guard observe Crypto.prims (Circuit.deadPhash deadTwo) [1, Fr.ofNat 256] == none

-- When one input is already known to fit, only the remaining slot's check is emitted.
private def partialKnown := mk 2
  [.constrain (.var 1) (.bits 8), .bind 2 "h" (.phash false b32 [.var 1, .var 0])]
  []
#guard match (Circuit.deadPhash partialKnown).body.toList with
  | [.constrain (.var 1) (.bits 8), .constrain (.var 0) (.bits 248)] => true
  | _ => false

-- When all inputs are known to fit, the dead `phash` disappears completely.
private def allKnown := mk 2
  [.constrain (.var 1) (.bits 8), .constrain (.var 0) (.bits 248),
   .bind 2 "h" (.phash false b32 [.var 1, .var 0])]
  []
#guard match (Circuit.deadPhash allKnown).body.toList with
  | [.constrain (.var 1) (.bits 8), .constrain (.var 0) (.bits 248)] => true
  | _ => false

-- Live `phash` stays.
private def live := mk 2
  [.bind 2 "h" (.phash false b32 [.var 1, .var 0])]
  [.var 2]
#guard hasPhash (Circuit.deadPhash live)

-- `.compress` alignment or short input list cannot be dropped (always fails).
private def badShape := mk 1
  [.bind 1 "h" (.phash false b32 [.var 0])]
  []
#guard hasPhash (Circuit.deadPhash badShape)
#guard observe Crypto.prims (Circuit.deadPhash badShape) [1] == none

-- Non-total input (`lt` on unbounded inputs) keeps the `phash`.
private def nonTotal := mk 2
  [.bind 2 "h" (.phash false [.field] [.lt 8 (.var 0) (.var 1)])]
  []
#guard hasPhash (Circuit.deadPhash nonTotal)
#guard observe Crypto.prims (Circuit.deadPhash nonTotal) [big, 1] == none

end Examples.OptDeadPhash
