/-
Batch consecutive updates to the same top-level container path inside a ledger
statement (`--O3 --ledger-opt`, `Pass.SoundLedger`).

Turns a chain of `m ≥ 2` updates:
  `idx false true [k]; body₁; ins true 1; idx false true [k]; body₂; ins true 1; ...; tail`
into a single walk in and out:
  `idx false true [k]; body₁; body₂; ...; ins true 1; tail`
when `k` is a constant aligned key (`constAV k`), there are no jumps in the
program, and `tail` contains no cache-sensitive instructions.
-/
import Damp.Optimize.LedgerReuse
import Damp.Optimize.LedgerFrame
import Damp.Optimize.LedgerDeadStore

namespace Damp.IR
open Damp.Impact

namespace LedgerBatchPath

/-- A pure constant aligned key whose VM representation `AV` succeeds. -/
def isConstKey (k : Aligned Expr) : Bool :=
  k.vals.all Expr.isConst && (constAV k).isSome

/-- Whether an Impact program contains no control-flow jumps. -/
def noJumps (ops : List (Op Expr)) : Bool :=
  ops.all fun
    | .branch _ | .jmp _ => false
    | _ => true

/-- Whether an instruction ignores the VM read cache and entry cache keys
    and performs no control-flow jump (`popeq` ignores `cached` in `Vm.lean`). -/
def opCacheSafe : Op Expr → Bool
  | .idx true .. | .ins true _ | .rem true | .idxStack _ | .concatCached _
  | .branch _ | .jmp _ => false
  | _ => true

/-- Conservative check that none of `ops` touch cache entries or jump. -/
def tailCacheSafe (ops : List (Op Expr)) : Bool := ops.all opCacheSafe

/-- Recognize one child-update body accepted by Rule C preservation across disjoint paths. -/
def isSimpleChildBody : List (Op Expr) → Bool
  | [.addi _] | [.subi _] => true
  | [.push false _, .push true _, .ins false 1] => true
  | _ => false

/-- Tail condition under which changing cache keys at the top container cannot affect
    observable VM behavior: every op is cache-safe except self-contained
    `idx false true [k']; simpleBody; ins true 1` blocks (which populate the cache key
    they check right before `ins true 1`). -/
def ruleCTailSafe : List (Op Expr) → Bool
  | [] => true
  | .idx false true [_] :: op1 :: .ins true 1 :: rest =>
      isSimpleChildBody [op1] && ruleCTailSafe rest
  | .idx false true [_] :: op1 :: op2 :: op3 :: .ins true 1 :: rest =>
      isSimpleChildBody [op1, op2, op3] && ruleCTailSafe rest
  | op :: rest => opCacheSafe op && ruleCTailSafe rest

/-- Match a single top-level child update `[idx false true [k]] ++ body ++ [ins true 1]`. -/
def matchHead : List (Op Expr) → Option (Aligned Expr × List (Op Expr) × List (Op Expr))
  | .idx false true [k] :: .addi e :: .ins true 1 :: rest =>
      if isConstKey k then some (k, [.addi e], rest) else none
  | .idx false true [k] :: .subi e :: .ins true 1 :: rest =>
      if isConstKey k then some (k, [.subi e], rest) else none
  | .idx false true [k] :: .push false mk :: .push true mv :: .ins false 1 :: .ins true 1 :: rest =>
      if isConstKey k then some (k, [.push false mk, .push true mv, .ins false 1], rest) else none
  | _ => none

/-- Peel zero or more additional contiguous updates to the same constant key `k`. -/
def peelSame (k : Aligned Expr) : Nat → List (Op Expr) → Nat × List (Op Expr) × List (Op Expr)
  | 0, ops => (0, [], ops)
  | fuel + 1, ops =>
      match matchHead ops with
      | some (k', b, rest) =>
          if alignedSame k k' then
            let (n, bs, tail) := peelSame k fuel rest
            (n + 1, b ++ bs, tail)
          else (0, [], ops)
      | none => (0, [], ops)

/-- Collapse maximal chains of `≥ 2` updates to the same constant top-level key
    when followed by a cache-insensitive suffix. -/
def batchOps : Nat → List (Op Expr) → List (Op Expr)
  | 0, ops => ops
  | _ + 1, [] => []
  | fuel + 1, ops@(op :: rest) =>
      match matchHead ops with
      | some (k, b1, after1) =>
          let (n, bs, tail) := peelSame k fuel after1
          if 1 ≤ n && ruleCTailSafe tail then
            .idx false true [k] :: (b1 ++ bs ++ [.ins true 1] ++ tail)
          else op :: batchOps fuel rest
      | none => op :: batchOps fuel rest

/-- Rewrite one statement. -/
def batchStmt : Stmt → Stmt
  | .ledger g rs ops =>
      if ops.length ≤ 10000 && noJumps ops then
        .ledger g rs (batchOps ops.length ops)
      else .ledger g rs ops
  | s => s

end LedgerBatchPath

/-- Batch repeated updates to the same top-level container key within ledger statements. -/
def Circuit.ledgerBatchPath (c : Circuit) : Circuit :=
  { c with body := (c.body.toList.map LedgerBatchPath.batchStmt).toArray }

end Damp.IR
