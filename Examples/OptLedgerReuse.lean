import Damp
import Damp.Optimize.LedgerReuse
import Damp.Ledger.Merkle

/-! Checks on the opt-in ledger pass `Circuit.ledgerReuse`, run by the build.

The pass is proved sound against the modelled ledger in
`Damp/Proofs/Optimize/LedgerReuse.lean` (`Circuit.ledgerReuse_soundLedger :
Pass.SoundLedger Circuit.ledgerReuse`). These checks show each rewrite firing,
each side condition stopping it, and runs through the executor against the VM
model (`oracles merkleHooks`) leaving the same outputs and ledger state. -/
namespace Examples.OptLedgerReuse
open Damp Damp.IR Damp.Impact Damp.Ledger

private def key (i : Nat) : Aligned Expr := fieldKey i
private def one : Expr := .const 1

/-- `Cell.read` of field `i` (alignment `field`) into `v`, under `g`. -/
private def rd (g : Expr) (i v : Nat) : Stmt :=
  .ledger g [v] [.dup 0, .idx false false [key i], .popeq false [.field] [.var v]]
/-- A lookup of the commitment `x0` in the context's `com_indices` (slot 1). -/
private def ctxIdx (v : Nat) : Stmt :=
  .ledger one [v] [.dup 2, .idx true false [key 1, ⟨[.bytes 32], [.const 0, .var 0]⟩],
    .popeq true [.bytes 8] [.var v]]
/-- A cached read of the call context's slot 0 (32 bytes, two limbs) into `v`, `v+1`. -/
private def ctx (v : Nat) : Stmt :=
  .ledger one [v, v + 1] [.dup 2, .idx true false [key 0], .popeq true [.bytes 32] [.var v, .var (v + 1)]]
/-- `Cell.write` of `e` (alignment `field`) to field `i`, under `g`. -/
private def wr (g : Expr) (i : Nat) (e : Expr) : Stmt :=
  .ledger g [] [.push false (key i), .push true ⟨[.field], [e]⟩, .ins false 1]

private def mk (n : Nat) (body : List Stmt) (outputs : List Expr) : Circuit where
  name := "t"
  args := []
  inputs := (List.range n).map fun v => { name := s!"x{v}", var := v, range := none }
  body := body.toArray
  result := .tuple []
  outputs := outputs.map (·, .native)

/-- One letter per statement: `L` ledger, `B` binding, `W` witness, `A` other. -/
private def shape (c : Circuit) : String :=
  String.ofList (c.body.toList.map fun | .ledger .. => 'L' | .bind .. => 'B' | .witness .. => 'W' | _ => 'A')

private def after (c : Circuit) : String := shape c.ledgerReuse

/-! ### The rewrites fire -/

-- A repeated read of a field becomes a binding.
#guard after (mk 0 [rd one 1 10, rd one 1 11] [.var 10, .var 11]) == "LB"
-- A read after a write of the same field binds the written operand.
#guard after (mk 1 [wr one 1 (.var 0), rd one 1 10] [.var 10]) == "LB"
-- A read, a write of the same field, a read: the second read takes the written value.
#guard after (mk 1 [rd one 1 10, wr one 1 (.add (.var 10) (.var 0)), rd one 1 11] [.var 11]) == "LLB"
-- A read of the call context survives writes of the contract state.
#guard after (mk 1 [ctx 10, wr one 1 (.var 0), ctx 12] [.var 12]) == "LLBB"
-- a lookup in the context's slot 1 (`com_indices`) is not kept across `createZswapOutput`: the
-- runtime's `createZswapOutput` adds to it (`ctxWitness`, `keepsAcrossWitness`); slot 0 (the address) is.
-- A contract call is isolated from the caller's ledger (`CallIsolated`), so it keeps every fact.
#guard after (mk 1 [ctxIdx 10, .witness one "createZswapOutput" [.var 0] [] (.tuple []), ctxIdx 12] [.var 12]) ==
  "LWL"
#guard after (mk 1 [ctxIdx 10, .witness one "call:I.c" [.var 0] [] (.tuple []), ctxIdx 12] [.var 12]) == "LWB"
#guard after (mk 1 [ctxIdx 10, .witness one "w" [.var 0] [] (.tuple []), ctxIdx 12] [.var 12]) == "LWB"
#guard after (mk 1 [ctx 10, .witness one "createZswapOutput" [.var 0] [] (.tuple []), ctx 12] [.var 12]) == "LWBB"
-- a fact about the contract state survives them (`createZswapOutput` changes only call-context slot 1)
#guard after (mk 0 [rd one 1 10, .witness one "createZswapOutput" [] [] (.tuple []), rd one 1 11] [.var 11]) == "LWB"
-- Reads of other fields in between do not stop it.
#guard after (mk 0 [rd one 1 10, rd one 2 11, rd one 1 12] [.var 12]) == "LLB"
-- The same guard (a variable) on both reads.
#guard after (mk 1 [rd (.var 0) 1 10, rd (.var 0) 1 11] [.var 11]) == "LB"

/-! ### The side conditions stop it -/

-- A write of the field in between, with an operand too wide to forward (two atoms): the read stays.
#guard after (mk 1 [rd one 1 10,
    .ledger one [] [.push false (key 1), .push true ⟨[.field, .field], [.var 0, .var 0]⟩, .ins false 1],
    rd one 1 11] [.var 11]) == "LLL"
-- Any other ledger statement (here a counter increment of the same field) forgets state facts.
#guard after (mk 0 [rd one 1 10, .ledger one [] [.idx false true [key 1], .addi (.const 1), .ins true 1],
    rd one 1 11] [.var 11]) == "LLL"
-- A read under a guard does not answer a later read under another guard.
#guard after (mk 1 [rd (.var 0) 1 10, rd one 1 11] [.var 11]) == "LL"
#guard after (mk 1 [rd one 1 10, rd (.var 0) 1 11] [.var 11]) == "LL"
-- A guard whose variable is rebound in between.
#guard after (mk 1 [rd (.var 0) 1 10, .bind 0 "g" (.const 1), rd (.var 0) 1 11] [.var 11]) == "LBL"
-- A read whose earlier answer variable is rebound in between (by a witness).
#guard after (mk 0 [rd one 1 10, .witness one "w" [] [(10, none)] (.prim .field), rd one 1 11] [.var 11]) == "LWL"
-- A key whose variable is rebound in between.
#guard after (mk 1 [.ledger one [10] [.dup 0, .idx false false [⟨[.field], [.var 0]⟩], .popeq false [.field] [.var 10]],
    .bind 0 "k" (.const 5),
    .ledger one [11] [.dup 0, .idx false false [⟨[.field], [.var 0]⟩], .popeq false [.field] [.var 11]]] [.var 11]) == "LBL"
-- A cached `idx` on the contract state is not a plain read (it can miss the cache and fail).
#guard after (mk 0 [rd one 1 10, .ledger one [11] [.dup 0, .idx true false [key 1], .popeq false [.field] [.var 11]]]
    [.var 11]) == "LL"
-- A write of a byte string over 31 bytes (two limbs) is not forwarded.
#guard after (mk 2 [.ledger one [] [.push false (key 1), .push true ⟨[.bytes 40], [.var 0, .var 1]⟩, .ins false 1],
    .ledger one [10, 11] [.dup 0, .idx false false [key 1], .popeq false [.bytes 40] [.var 10, .var 11]]]
    [.var 10]) == "LL"
-- A written operand larger than `maxExprSize` is not copied.
#guard after (mk 1 [wr one 1 ((List.range 20).foldl (fun e _ => .add e (.var 0)) (.var 0)), rd one 1 10]
    [.var 10]) == "LL"

/-! ### Runs through the executor against the VM model -/

private def σ₀ : LedgerState where
  context := .array [.cell ⟨[.bytes 32], [12345]⟩, .null, .cell (AV.ofU64 7)]
  effects := .array (List.replicate 9 (.map []))
  state := .array [.null, .cell ⟨[.field], [3]⟩, .cell ⟨[.field], [4]⟩]

private def noWitness : String → List Fr → Unit → Option (List Fr × Unit) := fun _ _ _ => none

/-- The executor's outputs, private transcript and final ledger state, printed. -/
private def run (c : Circuit) (inputs : List Nat) : String :=
  match Exec.run Crypto.prims (oracles merkleHooks (Exec.liftWitness noWitness)) c (inputs.map Fr.ofNat) () σ₀ with
  | none => "fails"
  | some r => reprStr (r.outputs.map (·.val), r.priv.map (·.val), r.ledger.state, r.ledger.context, r.ledger.effects, r.ledger.ckpts)

private def same (c : Circuit) (inputs : List Nat) : Bool := run c inputs == run c.ledgerReuse inputs

private def c1 := mk 1 [rd one 1 10, wr one 2 (.add (.var 10) (.var 0)), rd one 2 11, rd one 1 12, ctx 13, ctx 15]
  [.var 11, .var 12, .var 13, .var 16]
-- the write of field 2 leaves what the pass knows of field 1 (frame reasoning, `frameKeeps`)
#guard after c1 == "LLBBLBB"
#guard same c1 [5]
#guard run c1 [5] != "fails"
-- a checkpoint between a write and a read of the field: the read stays. Its `popeq` is the only
-- thing in the part after the checkpoint that checks the field still holds what was written, so
-- no fact is carried across a statement with a `ckpt` (`keepsFactExt`). The executor's model does
-- not see where a read stands (answering it would leave the same run, checkpoint log included),
-- so these checks, not a theorem, are what holds the rule
private def ck : Stmt := .ledger one [] [.ckpt]
private def cK := mk 1 [wr one 1 (.var 0), ck, rd one 1 10, wr one 2 (.var 10)] [.var 10]
#guard after cK == "LLLL"
#guard same cK [5]
#guard run cK [5] != "fails"
-- nor a repeated read, nor a read of the call context (which no request changes)
#guard after (mk 0 [rd one 1 10, ck, rd one 1 11] [.var 10, .var 11]) == "LLL"
#guard after (mk 1 [ctx 10, ck, ctx 12] [.var 12]) == "LLL"
-- a `ckpt` inside a longer program (after `ledgerMerge`) is the same barrier
#guard after (mk 1 [rd one 1 10, .ledger one [] [.push false (key 2), .push true ⟨[.field], [.var 0]⟩, .ins false 1,
  .ckpt], rd one 1 11] [.var 10, .var 11]) == "LLL"
-- within one part the reads are answered as before, on either side of the checkpoint
private def cK2 := mk 1 [wr one 1 (.var 0), rd one 1 10, ck, rd one 1 11, rd one 1 12, wr one 2 (.var 12), rd one 2 13]
  [.var 10, .var 11, .var 12, .var 13]
#guard after cK2 == "LBLLBLB"
#guard same cK2 [5]
-- the extended pass has the same barrier
#guard shape cK.ledgerReuseMax == "LLLL"
#guard shape cK2.ledgerReuseMax == "LBLLBLB"
-- a guard off: the reads are zeros, on both sides
private def c2 := mk 1 [rd (.var 0) 1 10, rd (.var 0) 1 11, wr (.var 0) 2 (.var 11), rd (.var 0) 2 12]
  [.var 10, .var 11, .var 12]
#guard after c2 == "LBLB"
#guard same c2 [0]
#guard same c2 [1]
-- a guard that is not a boolean: both fail
#guard same c2 [2]
#guard run c2 [2] == "fails"
-- a read of a missing field fails, and still fails when its repetition is dropped
private def c3 := mk 0 [rd one 7 10, rd one 7 11] [.var 11]
#guard after c3 == "LB"
#guard run c3 [] == "fails"
#guard same c3 []

/-! ### Size: a chain of 32 write-read pairs grows by a bounded amount per read -/

private def chain (n : Nat) : Circuit :=
  mk 1 ((List.range n).flatMap fun i => [wr one 1 (.add (.var (100 + i)) (.var 0)), rd one 1 (101 + i)])
    [.var (100 + n)]

private def nodes (c : Circuit) : Nat :=
  c.body.toList.foldl (fun n s => n + match s with
    | .bind _ _ e => e.size
    | .ledger _ _ ops => 8 * ops.length
    | _ => 1) 0

#guard after (chain 32) == String.ofList ((List.range 32).flatMap fun _ => ['L', 'B'])
#guard nodes (chain 32).ledgerReuse ≤ nodes (chain 32)
#guard same (chain 32) [3]

-- an unguarded context read answers a later guarded context read
private def cgCtx (g : Expr) (v : Nat) : Stmt :=
  .ledger g [v, v + 1] [.dup 2, .idx true false [key 0], .popeq true [.bytes 32] [.var v, .var (v + 1)]]
private def cg := mk 1 [ctx 10, cgCtx (.var 0) 12, rd (.var 0) 1 14] [.var 12, .var 13, .var 14]
#guard after cg == "LBBL"
#guard same cg [0]
#guard same cg [1]
#guard same cg [2]

-- an unguarded state read answers a later boolean-guarded state read (`Defs.resolve` of `eq`)
private def sgBool := mk 1 [rd one 1 10, .bind 20 "g" (.eq (.var 0) (.const 1)), rd (.var 20) 1 11] [.var 10, .var 11]
#guard after sgBool == "LBB"
#guard same sgBool [0]
#guard same sgBool [1]

-- a guarded state read answers a later read under a strengthened conjunction guard `select c g 0`
private def sgConj := mk 2
  [ rd (.var 0) 1 10
  , .bind 20 "c" (.eq (.var 1) (.const 1))
  , .bind 21 "g" (.select (.var 20) (.var 0) (.const 0))
  , rd (.var 21) 1 11 ]
  [.var 10, .var 11]
#guard after sgConj == "LBBB"
#guard same sgConj [0, 0]
#guard same sgConj [0, 1]
#guard same sgConj [1, 0]
#guard same sgConj [1, 1]
#guard same sgConj [2, 1]

/-! ### `Circuit.ledgerReuseMax`: uncached outer `.ins false 1` map-insert & complementary-guard preservation -/

private def afterMax (c : Circuit) : String := shape c.ledgerReuseMax

private def sameMax (c : Circuit) (inputs : List Nat) : Bool :=
  run c inputs == run c.ledgerReuseMax inputs

-- Uncached outer `.ins false 1` map-insert (e.g. from uncached nested insert) is forwarded by
-- `ledgerReuseMax`, while `ledgerReuse` leaves the subsequent read intact.
private def mapInsUncached : Circuit :=
  mk 1
    [ .ledger one [] [.idx false true [key 1], .push false (key 2), .push true ⟨[.field], [.var 0]⟩, .ins false 1, .ins false 1]
    , .ledger one [10] [.dup 0, .idx false false [key 1], .idx false false [key 2], .popeq false [.field] [.var 10]] ]
    [.var 10]

#guard after mapInsUncached == "LL"
#guard afterMax mapInsUncached == "LB"

-- A state fact under guard `g` survives a ledger write under the complementary guard `!g`,
-- so a later read under `g` still hits in `ledgerReuseMax` (`ledgerReuse` drops it).
private def compGuardReuse : Circuit :=
  mk 1
    [ .bind 20 "notg" (.select (.var 0) (.const 0) (.const 1))
    , rd (.var 0) 1 10
    , wr (.var 20) 1 (.var 0)
    , rd (.var 0) 1 11 ]
    [.var 10, .var 11]

#guard after compGuardReuse == "BLLL"
#guard afterMax compGuardReuse == "BLLB"
#guard sameMax compGuardReuse [0]
#guard sameMax compGuardReuse [1]
#guard sameMax compGuardReuse [2]

-- Unconditional counter-step tracking in `ledgerReuseMax`:
-- writing u64 `5`, incrementing by `2`, and reading yields `[7]` directly.
private def wrU64 (i : Nat) (e : Expr) : Stmt :=
  .ledger one [] [.push false (key i), .push true ⟨[.bytes 8], [e]⟩, .ins false 1]

private def rdU64 (g : Expr) (i v : Nat) : Stmt :=
  .ledger g [v] [.dup 0, .idx false false [key i], .popeq false [.bytes 8] [.var v]]

private def incU64 (i : Nat) (d : Expr) : Stmt :=
  .ledger one [] [.idx false true [key i], .addi d, .ins true 1]

private def counterTrackMax : Circuit :=
  mk 0 [wrU64 1 (.const 5), incU64 1 (.const 2), rdU64 one 1 10] [.var 10]

#guard after counterTrackMax == "LLL"
#guard afterMax counterTrackMax == "LLB"
#guard sameMax counterTrackMax []

-- Zero-constrained `var 0 - 1` promotes a guarded state fact to unconditional in `ledgerReuseMax`.
private def constrainRefineMax : Circuit :=
  mk 1
    [ rd (.var 0) 1 10
    , .constrain (.add (.var 0) (.const (-1))) .zero
    , rd one 1 11 ]
    [.var 11]

#guard after constrainRefineMax == "LAL"
#guard afterMax constrainRefineMax == "LAB"
#guard sameMax constrainRefineMax [0]
#guard sameMax constrainRefineMax [1]

end Examples.OptLedgerReuse
