/-
Straight-line peepholes for ledger Impact programs
(`--ledger-opt --O3`, `Pass.SoundLedger`).

Rewrites straight-line (`noJumps ops = true`, `ops.length ≤ 10000`) Impact
programs inside `.ledger` statements:

* **Rule A**: `push false k :: push true v :: ins c n :: rest` →
  `push true k :: dup 0 :: ins c n :: rest` when `alignedSame k v && 1 ≤ n`.
  (`ins` reads only the value of the key, ignoring strength; replacing the
  second multi-field constant `push` with a 1-field `dup 0` saves ZKIR rows.)
* **Rule B**: `swap 0 :: swap 0 :: rest` → `rest` when the tracked stack depth
  at that point is at least `2`.
* **Rule C**: Drop an idempotent top-level cell write
  `push false k :: push true v :: ins false 1 :: rest` at stack depth `1` when
  `(kv, vv)` is already known present at the top container and `tailCacheSafe rest`.
-/
import Damp.Optimize.LedgerBatchPath

namespace Damp.IR
open Damp.Impact Damp.Ledger

namespace LedgerPeephole

/-- Conservative key disjointness across `.map` (`AV`), `.array` (`toU8`),
    and `.bmt` (`toU64`). -/
def disjointKey (a b : AV) : Bool :=
  (a != b) &&
  (match a.toU8, b.toU8 with | some x, some y => x != y | _, _ => true) &&
  (match a.toU64, b.toU64 with | some x, some y => x != y | _, _ => true)

/-- Minimum stack depth required for one non-jump instruction not to underflow,
    and net change in stack depth when it succeeds (`op` is assumed non-jump). -/
def opStackEffect : Op Expr → Nat × Int
  | .lt | .eq | .add | .sub | .and | .or | .member | .rem _ | .concat _ | .concatCached _
  | .idxStack _ => (2, -1)
  | .type | .size | .neg | .root | .addi _ | .subi _ => (1, 0)
  | .log | .pop | .popeq _ _ _ => (1, -1)
  | .push _ _ | .pushNull _ | .pushState _ _ => (0, 1)
  | .dup n => (n + 1, 1)
  | .swap n => (n + 2, 0)
  | .idx _ pushPath path => (1, if pushPath then (2 * path.length : Int) else 0)
  | .ins _ n => (2 * n + 1, -(2 * n : Int))
  | .ckpt => (0, 0)
  | .branch _ | .jmp _ => (0, 0)

/-- Advance tracked exact stack depth across one non-jump instruction. -/
def stepDepth (depth : Option Nat) (op : Op Expr) : Option Nat :=
  match op, depth with
  | .branch _, _ | .jmp _, _ => none
  | _, none => none
  | _, some d =>
      let (req, delta) := opStackEffect op
      if req ≤ d then
        let next : Int := (d : Int) + delta
        if 0 ≤ next then some next.toNat else none
      else none

/-- Recognize one child-update body accepted by Rule C preservation across disjoint paths. -/
abbrev isSimpleChildBody : List (Op Expr) → Bool := LedgerBatchPath.isSimpleChildBody

/-- Tail condition under which changing cache keys at the top container cannot affect
    observable VM behavior: every op is cache-safe except self-contained
    `idx false true [k']; simpleBody; ins true 1` blocks (which populate the cache key
    they check right before `ins true 1`). -/
abbrev ruleCTailSafe : List (Op Expr) → Bool := LedgerBatchPath.ruleCTailSafe

/-- Straight-line peephole pass parameterized by `fuel`. -/
def peepOps (depth : Option Nat) (known : List (AV × AV)) : Nat → List (Op Expr) → List (Op Expr)
  | 0, ops => ops
  | _ + 1, [] => []
  | fuel + 1, ops =>
      match ops with
      | .swap 0 :: .swap 0 :: rest =>
          let ok : Bool := match depth with | some d => 2 ≤ d | none => false
          if ok then
            peepOps depth known fuel rest
          else
            .swap 0 :: peepOps (stepDepth depth (.swap 0)) [] fuel (.swap 0 :: rest)
      | .push false k :: .push true v :: .ins c n :: rest =>
          let doneRuleC : Option (List (Op Expr)) :=
            if !c && n == 1 && depth == some 3 && ruleCTailSafe rest then
              match constAV k, constAV v with
              | some kv, some vv =>
                  if known.any (fun p => p.1 == kv && p.2 == vv) then
                    some (peepOps (some 3) known fuel rest)
                  else
                    let known' := (kv, vv) :: known.filter (fun p => disjointKey kv p.1)
                    if alignedSame k v then
                      some (.push true k :: .dup 0 :: .ins false 1 :: peepOps (some 3) known' fuel rest)
                    else
                      some (.push false k :: .push true v :: .ins false 1 :: peepOps (some 3) known' fuel rest)
              | _, _ => none
            else none
          match doneRuleC with
          | some out => out
          | none =>
              if alignedSame k v && 1 ≤ n then
                let d' := stepDepth (stepDepth (stepDepth depth (.push true k)) (.dup 0)) (.ins c n)
                .push true k :: .dup 0 :: .ins c n :: peepOps d' [] fuel rest
              else
                let d' := stepDepth (stepDepth (stepDepth depth (.push false k)) (.push true v)) (.ins c n)
                .push false k :: .push true v :: .ins c n :: peepOps d' [] fuel rest
      | .idx false true [k'] :: body =>
          let tryChild : Option (List (Op Expr)) :=
            match depth, constAV k' with
            | some 3, some kv' =>
                match body with
                | op1 :: .ins true 1 :: rest =>
                    if isSimpleChildBody [op1] then
                      let known' := known.filter (fun p => disjointKey kv' p.1)
                      some (.idx false true [k'] :: op1 :: .ins true 1 :: peepOps (some 3) known' fuel rest)
                    else none
                | op1 :: op2 :: op3 :: .ins true 1 :: rest =>
                    if isSimpleChildBody [op1, op2, op3] then
                      let known' := known.filter (fun p => disjointKey kv' p.1)
                      some (.idx false true [k'] :: op1 :: op2 :: op3 :: .ins true 1 ::
                        peepOps (some 3) known' fuel rest)
                    else none
                | _ => none
            | _, _ => none
          match tryChild with
          | some out => out
          | none =>
              let d' := stepDepth depth (.idx false true [k'])
              .idx false true [k'] :: peepOps d' [] fuel body
      | op :: rest =>
          op :: peepOps (stepDepth depth op) [] fuel rest
      | [] => []

/-- Join two conservative lower-bound stack depths (`none` = unreachable). -/
def joinMinDepth : Option Nat → Option Nat → Option Nat
  | none, y => y
  | x, none => x
  | some a, some b => some (min a b)

/-- Conservative lower bound on stack depth after one non-jump instruction,
    given initial stack depth at least `d`. -/
def stepMinDepth (d : Nat) : Op Expr → Nat
  | .push _ _ | .pushNull _ | .pushState _ _ | .dup _ => d + 1
  | .swap _ | .type | .size | .neg | .root | .addi _ | .subi _ | .ckpt => d
  | .idx _ pushPath path => if pushPath then d + 2 * path.length else d
  | .pop | .log | .popeq _ _ _ | .lt | .eq | .add | .sub | .and | .or | .member | .rem _
  | .concat _ | .concatCached _ | .idxStack _ => d - 1
  | .ins _ n => d - 2 * n
  | .branch _ | .jmp _ => 0

/-- Absorb any pending forward jumps whose remaining skip count is `0` into `curD`. -/
def drainPending (curD : Option Nat) : List (Nat × Nat) → Option Nat × List (Nat × Nat)
  | [] => (curD, [])
  | (dist, d) :: ps =>
      let (curD', ps') := drainPending curD ps
      if dist == 0 then (joinMinDepth curD' (some d), ps') else (curD', (dist, d) :: ps')

/-- Advance pending forward jump distances by one instruction. -/
def decPending (pending : List (Nat × Nat)) : List (Nat × Nat) :=
  pending.map fun (dist, d) => (dist - 1, d)

/-- Jump-safe `swap 0 :: swap 0` elimination for programs containing `.branch`/`.jmp`.
    Tracks a conservative lower bound on reachable stack depth and pending forward jump
    targets `(remainingSkips, targetMinDepth)`. A `swap 0 :: swap 0` pair is dropped only
    when `pending.isEmpty` (no earlier jump can land on or jump past the pair) and the
    current reachable stack depth is at least `2`. -/
def dropJumpSafeSwap0 (curD : Option Nat) (pending : List (Nat × Nat)) :
    Nat → List (Op Expr) → List (Op Expr)
  | 0, ops => ops
  | _ + 1, [] => []
  | fuel + 1, ops =>
      let (curD, pending) := drainPending curD pending
      match ops with
      | [] => []
      | .swap 0 :: .swap 0 :: rest =>
          let ok : Bool :=
            pending.isEmpty && match curD with | some d => 2 ≤ d | none => false
          if ok then
            dropJumpSafeSwap0 curD [] fuel rest
          else
            let nextD := curD.map (fun d => stepMinDepth d (.swap 0))
            .swap 0 :: dropJumpSafeSwap0 nextD (decPending pending) fuel (.swap 0 :: rest)
      | op :: rest =>
          let (nextD, nextPending) :=
            match curD with
            | none => (none, decPending pending)
            | some d =>
                match op with
                | .jmp k => (none, (k, d) :: decPending pending)
                | .branch k => (some (d - 1), (k, d - 1) :: decPending pending)
                | _ => (some (stepMinDepth d op), decPending pending)
          op :: dropJumpSafeSwap0 nextD nextPending fuel rest

/-- Rewrite one statement (keeping non-empty programs non-empty so `rs.isEmpty && ops.isEmpty` agrees). -/
def peepStmt : Stmt → Stmt
  | .ledger g rs ops =>
      if ops.length ≤ 10000 then
        let ops' :=
          if LedgerBatchPath.noJumps ops then peepOps (some 3) [] ops.length ops
          else dropJumpSafeSwap0 (some 3) [] ops.length ops
        if ops'.isEmpty && !ops.isEmpty then .ledger g rs ops else .ledger g rs ops'
      else .ledger g rs ops
  | s => s

end LedgerPeephole

/-- Apply straight-line peepholes to ledger VM programs (`--ledger-opt --O3`). -/
def Circuit.ledgerPeephole (c : Circuit) : Circuit :=
  { c with body := (c.body.toList.map LedgerPeephole.peepStmt).toArray }

end Damp.IR