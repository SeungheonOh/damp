import Damp
import Damp.Optimize.LedgerQueryReuse
import Damp.Ledger.Merkle

/-! Checks on `Circuit.ledgerNormPushCell` and `Circuit.ledgerQueryReuse`, run by the build. -/
namespace Examples.OptLedgerQueryReuse
open Damp Damp.IR Damp.Impact Damp.Ledger

private def one : Expr := .const 1
private def k0 : Aligned Expr := fieldKey 0
private def k1 : Aligned Expr := fieldKey 1

private def mk (n : Nat) (body : List Stmt) (outputs : List Expr) : Circuit where
  name := "t"
  args := []
  inputs := (List.range n).map fun v => { name := s!"x{v}", var := v, range := none }
  body := body.toArray
  result := .tuple []
  outputs := outputs.map (·, .native)

private def shape (c : Circuit) : String :=
  String.ofList (c.body.toList.map fun | .ledger .. => 'L' | .bind .. => 'B' | .constrain .. => 'C' | .witness .. => 'W' | _ => 'A')

-- `ledgerNormPushCell` rewrites `.pushState s (.cell v)` to `.push s v`.
private def pushCellSt : Stmt :=
  .ledger one [] [.pushState true (.cell ⟨[.field], [.var 0]⟩), .pushState false (.cell k0)]

#guard
  match (mk 1 [pushCellSt] []).ledgerNormPushCell.body[0]! with
  | .ledger g [] [.push true ⟨al1, [.var 0]⟩, .push false k] =>
      (g == one) && (al1 == [.field]) && (k.align == k0.align) && (k.vals == k0.vals)
  | _ => false

-- Branching read-only query ops (like `branch` + `pop` / `pushNull` + `popeq`) deduplicated across statements.
private def roBranchOps (v : Var) (cp : Bool) : List (Op Expr) :=
  [.dup 0, .idx false false [k0], .dup 0, .type, .push false ⟨[.bytes 1], [.const 1]⟩, .eq,
   .branch 2, .pop, .pushNull false, .popeq cp [.field] [.var v]]

private def qSt (g : Expr) (v : Var) (cp : Bool) : Stmt :=
  .ledger g [v] (roBranchOps v cp)

private def wrSt (g : Expr) (e : Expr) : Stmt :=
  .ledger g [] [.push false k1, .push true ⟨[.field], [e]⟩, .ins false 1]

-- Two identical branching queries deduplicated even when `popeq` cached flags differ (`false` vs `true`).
#guard shape (mk 0 [qSt one 10 false, qSt one 11 true] [.var 10, .var 11]).ledgerQueryReuse == "LB"

-- Deduplication persists across a witness (`createZswapOutput` or user witness).
#guard shape (mk 0 [qSt one 10 false, .witness one "createZswapOutput" [] [] (.tuple []), qSt one 11 true] [.var 11]).ledgerQueryReuse == "LWB"

-- Guarded query after an unconditional one emits `.constrain g .bool` and `.select`.
#guard shape (mk 1 [qSt one 10 false, qSt (.var 0) 11 true] [.var 11]).ledgerQueryReuse == "LCB"

-- Identical guarded queries omit `.constrain` / `.select`.
#guard shape (mk 1 [qSt (.var 0) 10 false, qSt (.var 0) 11 true] [.var 11]).ledgerQueryReuse == "LB"

-- A state write clears the query cache.
#guard shape (mk 1 [qSt one 10 false, wrSt one (.var 0), qSt one 11 true] [.var 11]).ledgerQueryReuse == "LLL"

-- A checkpoint clears the query cache, alone or inside a longer program: a query after it is not
-- answered from one before it (its `popeq` is what checks the state in the part after the checkpoint).
#guard shape (mk 0 [qSt one 10 false, .ledger one [] [.ckpt], qSt one 11 true] [.var 11]).ledgerQueryReuse == "LLL"
#guard shape (mk 0 [qSt one 10 false, .ledger one [12] (roBranchOps 12 false ++ [.ckpt]), qSt one 11 true]
  [.var 11]).ledgerQueryReuse == "LLL"
-- Two queries after the checkpoint are still deduplicated.
#guard shape (mk 0 [qSt one 10 false, .ledger one [] [.ckpt], qSt one 11 true, qSt one 12 true]
  [.var 11, .var 12]).ledgerQueryReuse == "LLLB"
-- A query with a `ckpt` no run reaches is not a read-only query either (`noCkpt`).
#guard LedgerQueryReuse.isReadOnlyQuery (roBranchOps 10 false)
#guard !LedgerQueryReuse.isReadOnlyQuery ([.jmp 1, .ckpt] ++ roBranchOps 10 false)

-- Reassigning a query result variable invalidates that cache entry.
#guard shape (mk 1 [qSt one 10 false, .bind 10 "" (.var 0), qSt one 11 true] [.var 11]).ledgerQueryReuse == "LBL"

end Examples.OptLedgerQueryReuse
