/-
Intra-statement dead-store hoist-and-drop inside `.ledger` Impact programs
(`--O3 --ledger-opt`, `Pass.SoundLedger`, `Pass.KeepsLedger`).

Rewrites straight-line (`noJumps ops = true`, `ops.length ≤ 10000`) Impact
programs inside `.ledger` statements at stack depth `3` (top-level container
entry at stack top):

When a write `W1 = [push false k, push true v1, ins false 1]` to a constant key
`kv` is followed by zero or more disjoint writes/child-updates and a later
write `W2 = [push false k, push true v2, ins false 1]` to the same constant key
`kv`, followed by a `ruleCTailSafe` suffix `tail`, hoist `v2` into `W1` and drop
`W2`:
  `W1(k, v1); M; W2(k, v2); tail`  →  `W1(k, v2); M; tail`.

`M` is made of the recognised writes and child updates only; anything else between the
two writes, a `ckpt` in particular, stops the scan (a checkpoint records the contract
state with `v1` in it). A `ckpt` before `W1` or in `tail` is no obstacle.

Hoisting `v2` into `W1`'s slot (instead of dropping `W1`) preserves missing-key
insertion order on `SV.map` and `SV.bmt` across intermediate writes `M` to
disjoint keys, as well as eliminating the redundant `.push` / `.ins` ops.
-/
import Damp.Optimize.LedgerBatchPath
import Damp.Optimize.LedgerPeephole

namespace Damp.IR
open Damp.Impact Damp.Ledger

namespace LedgerIntraDeadStore

/-- Construct a constant `u64`-aligned literal cell expression. -/
def u64Aligned (n : Nat) : Aligned Expr :=
  ⟨[.bytes 8], [.const (Int.ofNat n)]⟩

/-- Check if an aligned operand is a constant `u64` value. -/
def constU64? (a : Aligned Expr) : Option Nat :=
  (constAV a).bind AV.toU64

/-- Check if an expression is a constant valid `addi`/`subi` immediate (`< 2^32`). -/
def constImm? : Expr → Option Nat
  | .const c => immOf (Fr.ofInt c)
  | _ => none

/-- Scan past zero or more disjoint writes / disjoint simple child updates after
    an initial write to constant key `kv` with value `vv1`, looking for an
    overwriting write `W2(k, v2)` followed by a `ruleCTailSafe` tail. On success,
    returns `some (v2, tailWithM)` where `tailWithM` keeps the intermediate
    disjoint ops `M` and `tail` with `W2` removed. -/
def findAndDropOverwrite (kv vv1 : AV) : List (Op Expr) → Option (Aligned Expr × List (Op Expr))
  | .push false k2 :: .push true v2 :: .ins false 1 :: tail =>
      match constAV k2 with
      | some kv2 =>
          if kv2 == kv then
            match constAV v2 with
            | some vv2 =>
                if (vv1.toHash.isSome == vv2.toHash.isSome) && LedgerBatchPath.ruleCTailSafe tail then
                  some (v2, tail)
                else
                  none
            | none => none
          else if LedgerPeephole.disjointKey kv kv2 then
            (findAndDropOverwrite kv vv1 tail).map fun (vf, tail') =>
              (vf, .push false k2 :: .push true v2 :: .ins false 1 :: tail')
          else
            none
      | none => none
  | .idx false true [k'] :: op1 :: .ins true 1 :: tail =>
      if LedgerBatchPath.isSimpleChildBody [op1] then
        match constAV k' with
        | some kv' =>
            if LedgerPeephole.disjointKey kv kv' then
              (findAndDropOverwrite kv vv1 tail).map fun (vf, tail') =>
                (vf, .idx false true [k'] :: op1 :: .ins true 1 :: tail')
            else
              none
        | none => none
      else
        none
  | .idx false true [k'] :: op1 :: op2 :: op3 :: .ins true 1 :: tail =>
      if LedgerBatchPath.isSimpleChildBody [op1, op2, op3] then
        match constAV k' with
        | some kv' =>
            if LedgerPeephole.disjointKey kv kv' then
              (findAndDropOverwrite kv vv1 tail).map fun (vf, tail') =>
                (vf, .idx false true [k'] :: op1 :: op2 :: op3 :: .ins true 1 :: tail')
            else
              none
        | none => none
      else
        none
  | _ => none

/-- Scan past zero or more disjoint writes / disjoint simple child updates after
    an initial constant `u64` write to key `kv` with value `c`, looking for a
    constant-immediate counter step (`idx false true [k2]; addi/subi d; ins c2 1`)
    on the same key `kv` followed by a `ruleCTailSafe` tail. On success, folds
    to `u64Aligned (c ± d)` and removes the counter step. -/
def findAndFoldCounter (kv : AV) (c : Nat) : List (Op Expr) → Option (Aligned Expr × List (Op Expr))
  | .idx false true [k2] :: .addi dExpr :: .ins c2 1 :: tail =>
      if constAV k2 == some kv then
        match constImm? dExpr with
        | some d =>
            if c + d < 2 ^ 64 && LedgerBatchPath.ruleCTailSafe tail then
              some (u64Aligned (c + d), tail)
            else none
        | none => none
      else
        match constAV k2 with
        | some kv2 =>
            if c2 && LedgerPeephole.disjointKey kv kv2 then
              (findAndFoldCounter kv c tail).map fun (vf, tail') =>
                (vf, .idx false true [k2] :: .addi dExpr :: .ins true 1 :: tail')
            else none
        | none => none
  | .idx false true [k2] :: .subi dExpr :: .ins c2 1 :: tail =>
      if constAV k2 == some kv then
        match constImm? dExpr with
        | some d =>
            if d ≤ c && LedgerBatchPath.ruleCTailSafe tail then
              some (u64Aligned (c - d), tail)
            else none
        | none => none
      else
        match constAV k2 with
        | some kv2 =>
            if c2 && LedgerPeephole.disjointKey kv kv2 then
              (findAndFoldCounter kv c tail).map fun (vf, tail') =>
                (vf, .idx false true [k2] :: .subi dExpr :: .ins true 1 :: tail')
            else none
        | none => none
  | .push false k2 :: .push true v2 :: .ins false 1 :: tail =>
      match constAV k2 with
      | some kv2 =>
          if kv2 != kv && LedgerPeephole.disjointKey kv kv2 then
            (findAndFoldCounter kv c tail).map fun (vf, tail') =>
              (vf, .push false k2 :: .push true v2 :: .ins false 1 :: tail')
          else none
      | none => none
  | .idx false true [k'] :: op1 :: .ins true 1 :: tail =>
      if LedgerBatchPath.isSimpleChildBody [op1] then
        match constAV k' with
        | some kv' =>
            if LedgerPeephole.disjointKey kv kv' then
              (findAndFoldCounter kv c tail).map fun (vf, tail') =>
                (vf, .idx false true [k'] :: op1 :: .ins true 1 :: tail')
            else none
        | none => none
      else none
  | .idx false true [k'] :: op1 :: op2 :: op3 :: .ins true 1 :: tail =>
      if LedgerBatchPath.isSimpleChildBody [op1, op2, op3] then
        match constAV k' with
        | some kv' =>
            if LedgerPeephole.disjointKey kv kv' then
              (findAndFoldCounter kv c tail).map fun (vf, tail') =>
                (vf, .idx false true [k'] :: op1 :: op2 :: op3 :: .ins true 1 :: tail')
            else none
        | none => none
      else none
  | _ => none

/-- Iteratively hoist overwriting top-level constant-key writes (or fold constant
    `u64` counter steps) into the earlier write slot and drop the redundant later op. -/
def hoistDeadOps (depth : Option Nat) : Nat → List (Op Expr) → List (Op Expr)
  | 0, ops => ops
  | _ + 1, [] => []
  | fuel + 1, .push false k :: .push true v1 :: .ins false 1 :: rest =>
      let tryHoist : Option (List (Op Expr)) :=
        if depth == some 3 then
          match constAV k, constAV v1 with
          | some kv, some vv1 =>
              let found :=
                match findAndDropOverwrite kv vv1 rest with
                | some res => some res
                | none =>
                    match vv1.toU64 with
                    | some c => findAndFoldCounter kv c rest
                    | none => none
              found.map fun (v2, rest') =>
                hoistDeadOps (some 3) fuel (.push false k :: .push true v2 :: .ins false 1 :: rest')
          | _, _ => none
        else
          none
      match tryHoist with
      | some out => out
      | none =>
          .push false k :: hoistDeadOps (LedgerPeephole.stepDepth depth (.push false k)) fuel
            (.push true v1 :: .ins false 1 :: rest)
  | fuel + 1, op :: rest =>
      op :: hoistDeadOps (LedgerPeephole.stepDepth depth op) fuel rest

/-- Rewrite one statement (preserving non-emptiness and straight-line preconditions). -/
def hoistDeadStmt : Stmt → Stmt
  | .ledger g rs ops =>
      if ops.length ≤ 10000 && LedgerBatchPath.noJumps ops then
        let ops' := hoistDeadOps (some 3) ops.length ops
        if ops'.isEmpty && !ops.isEmpty then .ledger g rs ops else .ledger g rs ops'
      else
        .ledger g rs ops
  | s => s

end LedgerIntraDeadStore

/-- Hoist-and-drop intra-statement overwriting writes in `.ledger` VM programs (`--O3 --ledger-opt`). -/
def Circuit.ledgerIntraDeadStore (c : Circuit) : Circuit :=
  { c with body := (c.body.toList.map LedgerIntraDeadStore.hoistDeadStmt).toArray }

end Damp.IR
