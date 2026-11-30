/-
Ledger-level dead stores: drop a cell write that a later cell write of the same
key overwrites, with nothing between that touches the ledger.

A write `push false k; push true v; ins false 1` under the constant guard 1,
with a constant key `k` and a value of one field element whose expression
cannot fail (`Expr.total []` of `Simplify`), or of constants that fit their
alignment as one atom (`droppableValue`), is dropped when the next ledger statement, after
any number of bindings, assertions, range checks and calls of the runtime's
built-in witnesses (`builtinWitness`: not a user's witness, which may read the
contract state, so would see the dropped write (`stateWitness`), and not a
cross-contract call, which a call that fails at the dropped write never makes) (at most
`deadStoreWindow` statements), is a cell write of the same key, also under the
constant guard 1. Only what the dropped write would have left can differ, and
the second write replaces it; a failure of the first write (the key does not
fit the state, the state has no such slot) is a failure of the second on the
same state.
A checkpoint (`Kernel.checkpoint`, the statement `[ckpt]`) is a ledger statement, so it
ends the search like any other: a write before a checkpoint is what the guaranteed part
of the transaction leaves, and is never dropped because of a write after it.
Typed statements: a typed witness call is a witness call, and typed bindings,
unpackings and equality constraints are passed like bindings; a typed ledger
statement ends the search. A variable that may hold a typed value does not make
a value expression total.

After `Circuit.ledgerReuse` has forwarded the reads between such writes, this
is the remaining pattern of `pm_19287` (a cell written, read back, written).

Not a `Pass.Sound` pass: it sends fewer ledger statements. It is
`Pass.SoundLedger` (`Damp/Proofs/Optimize/LedgerDeadStore.lean`).
-/
import Damp.Optimize.HashRanges
import Damp.Optimize.LedgerReuse
import Damp.Optimize.Simplify

namespace Damp.IR
open Damp.Impact

def Expr.isConst : Expr → Bool
  | .const _ => true
  | _ => false

/-- How far ahead the pass looks for the overwriting write. -/
def deadStoreWindow : Nat := 64

/-- A written value whose write the pass may drop: one field element whose
    expression cannot fail (`Expr.total []`), or constants that fit their
    alignment as one atom of at most 32 bytes (`constAV`, computed here: the
    VM stores exactly that value, and a Merkle-tree slot would accept it).
    `typed` are the variables that may hold a typed value (`Circuit.typedVars`). -/
def droppableValue (typed : List Var) (v : Aligned Expr) : Bool :=
  (match v with
   | ⟨[.field], [e]⟩ => e.total [] typed
   | _ => false) ||
  (match constAV v with
   | some vv => vv.toHash.isSome
   | none => false)

/-- The key of a write the pass may drop. -/
def droppableWrite? (typed : List Var) : Stmt → Option (Aligned Expr)
  | .ledger (.const 1) [] [.push false k, .push true v, .ins false 1] =>
      if k.vals.all Expr.isConst && droppableValue typed v then some k else none
  | _ => none

/-- The next ledger statement, within `fuel` statements, is a cell write of `k`
    under the constant guard 1. -/
def overwrites (k : Aligned Expr) : Nat → List Stmt → Bool
  | 0, _ => false
  | _, [] => false
  | n + 1, s :: rest =>
      match s with
      | .ledger (.const 1) [] [.push false k', .push true _, .ins false 1] => alignedSame k' k
      | .ledger .. => false
      -- a cross-contract call is asked of another contract: the dropped write, if
      -- the ledger refused it, would have ended the call before the question
      | .witness _ name _ _ _ => !stateWitness name && builtinWitness name && overwrites k n rest
      -- a typed ledger statement may read the dropped write
      | .ledgerTyped .. => false
      | .witnessTyped _ name _ _ _ => !stateWitness name && builtinWitness name && overwrites k n rest
      | .bindVal .. | .constrainEq .. | .unpack .. => overwrites k n rest
      | _ => overwrites k n rest

def deadStoreGo (typed : List Var) : List Stmt → List Stmt
  | [] => []
  | s :: rest =>
      match droppableWrite? typed s with
      | some k => if overwrites k deadStoreWindow rest then deadStoreGo typed rest else s :: deadStoreGo typed rest
      | none => s :: deadStoreGo typed rest

/-- Drop cell writes that the next ledger statement overwrites (see the file header). -/
def Circuit.ledgerDeadStore (c : Circuit) : Circuit :=
  { c with body := (deadStoreGo c.typedVars c.body.toList).toArray }

end Damp.IR
