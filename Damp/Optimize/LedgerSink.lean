/-
Sink `.ledger` statements past independent statements (`--O3 --ledger-opt`, `Pass.SoundLedger`).

Moves a `.ledger g rs ops` statement below immediately following:
- `.bind v _ e` where `e` reads nothing in `rs` and `v` is disjoint from `g`, `ops`, `rs`;
- `.assert cond _` / `.constrain e _` reading nothing in `rs`;
- `.witness wg name args outs _` of one of the runtime's built-in witnesses (`builtinWitness`:
  not a user's witness, not a cross-contract call, `Stmt.asksWitness`) with disjoint variables
  when either `isolatedWitness name` or `rs.isEmpty && isEffectsOnly ops` (since under
  `WitnessesOK` no witness reads or writes `l.effects`, and an effects-only Impact program only
  reads and writes `l.effects`). A ledger statement may be refused; sunk past a user's witness
  or a cross-contract call, it would let a call that fails there ask a question the original
  never asks (`canSink`; `Circuit.ledgerSink_asksSameLedger`);
- a `.ledger` statement whose program does not touch the effects (`isNonEffects`), when the
  moved statement is effects-only. Neither program contains a `ckpt` (the analyses refuse it):
  a checkpoint records the contract state and the effects at its place, so nothing that
  changes either is moved to its other side.
Moving `.ledger` statements together lets `LedgerEffectsMerge`, `LedgerMerge`, and
`LedgerBatchPath` combine consecutive ledger operations across local checks and witnesses.
-/
import Damp.Optimize.Pass
import Damp.Optimize.Simplify
import Damp.Optimize.LedgerFrame
import Damp.Optimize.HashRanges

namespace Damp.IR
open Damp.Impact Damp.Ledger

namespace LedgerSink

/-- Variables mentioned by an Impact instruction (operands and `popeq` results). -/
def opAllVars (op : Op Expr) : List Var :=
  Expr.varsList (op.encode Expr.const)

/-- Variables mentioned by a list of Impact instructions. -/
def opsAllVars (ops : List (Op Expr)) : List Var :=
  ops.flatMap opAllVars

/-- Abstract stack slot classification for effects-only Impact programs. -/
inductive AKind where
  | st
  | ctx
  | eff
  | slotKey (k : Nat)
  | loc
  deriving DecidableEq, Repr

/-- Whether an abstract stack entry is a local/key value (not `st`, `ctx`, or `eff`). -/
def AKind.isLoc : AKind → Bool
  | .loc | .slotKey _ => true
  | _ => false

/-- Extract a constant effects slot index `0..8` from an aligned key operand. -/
def constSlot? (a : Aligned Expr) : Option Nat := do
  let kv ← constAV a
  let k ← kv.toU8
  if k < 9 then some k else none

/-- Pop `n` `isLoc` entries from the stack. -/
def popLocs : Nat → List AKind → Option (List AKind)
  | 0, stk => some stk
  | n + 1, k :: stk => if k.isLoc then popLocs n stk else none
  | _ + 1, [] => none

/-- Pop `n - 1` `(isLoc, isLoc)` pairs and then check the final `(key, cont)` pair of `.ins`. -/
def insLoopEff : Nat → List AKind → Option (List Nat × List AKind)
  | 0, _ => none
  | 1, key :: cont :: stk =>
      match key, cont with
      | .slotKey k, .eff => some ([k], .eff :: stk)
      | _, _ => if key.isLoc && cont.isLoc then some ([], .loc :: stk) else none
  | n + 2, key :: cont :: stk =>
      if key.isLoc && cont.isLoc then insLoopEff (n + 1) stk else none
  | _ + 1, _ => none

/-- Swap stack positions `0` and `n + 1`. -/
def swapEff (n : Nat) (stk : List AKind) : Option (List AKind) := do
  let top ← stk[0]?
  let oth ← stk[n + 1]?
  pure ((stk.set 0 oth).set (n + 1) top)

/-- Check one straight-line effects-only Impact instruction, returning touched slot indices
    and updated abstract stack. -/
def stepEffOp : Op Expr → List AKind → Option (List Nat × List AKind)
  | .swap n, stk => (swapEff n stk).map ([], ·)
  | .dup n, stk =>
      match stk[n]? with
      | some k => if k.isLoc then some ([], k :: stk) else none
      | none => none
  | .pop, k :: stk => if k.isLoc then some ([], stk) else none
  | .push _ a, stk =>
      match constSlot? a with
      | some k => some ([], .slotKey k :: stk)
      | none => some ([], .loc :: stk)
  | .pushNull _, stk | .pushState _ _, stk => some ([], .loc :: stk)
  | .addi _, stk | .subi _, stk | .neg, stk | .type, stk | .size, stk =>
      (popLocs 1 stk).map fun stk' => ([], .loc :: stk')
  | .add, stk | .sub, stk | .lt, stk | .eq, stk | .and, stk | .or, stk
  | .member, stk | .concat _, stk | .concatCached _, stk =>
      (popLocs 2 stk).map fun stk' => ([], .loc :: stk')
  | .idx _ true [slotExpr], .eff :: stk =>
      match constSlot? slotExpr with
      | some k => some ([k], .loc :: .slotKey k :: .eff :: stk)
      | none => none
  | .idx _ false path, k :: stk =>
      if k.isLoc && !path.isEmpty then some ([], .loc :: stk) else none
  | .idxStack [], k1 :: k2 :: stk =>
      if k1.isLoc && k2.isLoc then some ([], .loc :: stk) else none
  | .ins _ n, curr :: stk =>
      if curr.isLoc then insLoopEff n stk else none
  | _, _ => none

/-- Analyze `ops` starting from abstract stack `stk`, checking that every control-flow path
    stays inside `ops`, accesses only `.eff`/`.loc` values, returns `[.st, .eff, .ctx]`, and
    collecting the touched effects slot indices `0..8`. -/
def effectsSlotsGo : List (Op Expr) → List AKind → Option (List Nat)
  | [], stk => if stk == [.st, .eff, .ctx] then some [] else none
  | op :: rest, stk =>
      match op with
      | .branch skip =>
          match stk with
          | cond :: stk' =>
              if cond.isLoc && skip ≤ rest.length then do
                let s1 ← effectsSlotsGo rest stk'
                let s2 ← effectsSlotsGo (rest.drop skip) stk'
                pure (s1 ++ s2)
              else none
          | [] => none
      | .jmp skip =>
          if skip ≤ rest.length then effectsSlotsGo (rest.drop skip) stk else none
      | _ => do
          let (s1, stk') ← stepEffOp op stk
          let s2 ← effectsSlotsGo rest stk'
          pure (s1 ++ s2)
termination_by ops => ops.length
decreasing_by
  all_goals (simp_wf; try omega)

/-- Return the list of effects slots `0..8` touched by `ops` if `ops` has no `popeq`, no `ckpt`
    (`noCkpt`: the statement is moved and merged as a whole, and must record no checkpoint)
    and is purely an effects operation (reading/writing only `l.effects`, preserving
    `l.state`, `l.context`, and returning `[state, effects', context]` with all jumps internal). -/
def effectsSlots (ops : List (Op Expr)) : Option (List Nat) :=
  if ops.any (fun | .popeq .. => true | _ => false) || !noCkpt ops then none
  else effectsSlotsGo ops [.st, .eff, .ctx]

/-- Whether `ops` only reads and modifies `l.effects`. -/
def isEffectsOnly (ops : List (Op Expr)) : Bool :=
  (effectsSlots ops).isSome

/-- Abstract stack slot classification for non-effects Impact programs (preserves `l.effects`). -/
inductive NEKind where
  | eff
  | other
  deriving DecidableEq, Repr

/-- Pop `n` non-effects entries from the abstract stack. -/
def popOthers : Nat → List NEKind → Option (List NEKind)
  | 0, stk => some stk
  | n + 1, .other :: stk => popOthers n stk
  | _ + 1, _ => none

/-- Swap stack positions `0` and `n + 1` in `NEKind` stack. -/
def swapNE (n : Nat) (stk : List NEKind) : Option (List NEKind) := do
  let top ← stk[0]?
  let oth ← stk[n + 1]?
  pure ((stk.set 0 oth).set (n + 1) top)

/-- Check one straight-line non-effects Impact instruction. A `ckpt` is not
    one: it records the effects as they are at that point, so an effects-only
    statement must stay on the side of it where it was written. -/
def stepNonEffOp : Op Expr → List NEKind → Option (List NEKind)
  | .swap n, stk => swapNE n stk
  | .dup n, stk => stk[n]?.map (· :: stk)
  | .pop, stk | .log, stk | .popeq _ _ _, stk => popOthers 1 stk
  | .push _ _, stk | .pushNull _, stk | .pushState _ _, stk => some (.other :: stk)
  | .addi _, stk | .subi _, stk | .neg, stk | .type, stk | .size, stk | .root, stk =>
      (popOthers 1 stk).map (.other :: ·)
  | .add, stk | .sub, stk | .lt, stk | .eq, stk | .and, stk | .or, stk
  | .member, stk | .rem _, stk | .concat _, stk | .concatCached _, stk | .idxStack _, stk =>
      (popOthers 2 stk).map (.other :: ·)
  | .idx _ pushPath path, stk =>
      (popOthers 1 stk).map fun stk' =>
        List.replicate (if pushPath then 2 * path.length + 1 else 1) .other ++ stk'
  | .ins _ n, stk => (popOthers (2 * n + 1) stk).map (.other :: ·)
  | _, _ => none

/-- Analyze `ops` starting from abstract stack `stk`, checking that every control-flow path
    stays internal, never inspects `l.effects` at stack slot `1`, and returns
    `[.other, .eff, .other]`. -/
def nonEffGo : List (Op Expr) → List NEKind → Bool
  | [], stk => stk == [.other, .eff, .other]
  | op :: rest, stk =>
      match op with
      | .branch skip =>
          match stk with
          | .other :: stk' =>
              skip ≤ rest.length && nonEffGo rest stk' && nonEffGo (rest.drop skip) stk'
          | _ => false
      | .jmp skip => skip ≤ rest.length && nonEffGo (rest.drop skip) stk
      | _ =>
          match stepNonEffOp op stk with
          | some stk' => nonEffGo rest stk'
          | none => false
termination_by ops => ops.length
decreasing_by
  all_goals (simp_wf; try omega)

/-- Whether `ops` preserves `l.effects` (only reads/modifies `l.state`/`l.context`) and
    records no checkpoint (`noCkpt`). -/
def isNonEffects (ops : List (Op Expr)) : Bool :=
  noCkpt ops && nonEffGo ops [.other, .eff, .other]

/-- Whether statement `b` can safely float immediately before ledger statement `l`. -/
def canFloatStmt : Stmt → Stmt → Bool
  | .ledger g rs ops, .bind v _ e =>
      e.vars.all (fun u => !rs.contains u) &&
      !g.vars.contains v &&
      !(opsAllVars ops).contains v &&
      !rs.contains v
  | .ledger _ rs _, .assert cond _ =>
      cond.vars.all (fun u => !rs.contains u)
  | .ledger _ rs _, .constrain e _ =>
      e.vars.all (fun u => !rs.contains u)
  | .ledger g rs ops, .witness wg name args outs _ =>
      wg.vars.all (fun u => !rs.contains u) &&
      args.all (fun a => a.vars.all (fun u => !rs.contains u)) &&
      outs.all (fun p => !g.vars.contains p.1 && !(opsAllVars ops).contains p.1 && !rs.contains p.1) &&
      (isolatedWitness name || (rs.isEmpty && isEffectsOnly ops))
  | .ledger g1 rs1 ops1, .ledger _ rs2 ops2 =>
      rs1.isEmpty &&
      rs2.all (fun v => !g1.vars.contains v && !(opsAllVars ops1).contains v) &&
      isEffectsOnly ops1 &&
      isNonEffects ops2
  | _, _ => false

/-- Whether `l` may sink past `b`: `canFloatStmt`, and `b` asks no user's
    witness and makes no cross-contract call (`Stmt.asksWitness`). A ledger
    statement may be refused (a decrement below zero, a mint past 2^64): in a
    call that fails there, the original asks nothing after it, so a question
    asked before it would be a question the original never asks. -/
def canSink (l b : Stmt) : Bool :=
  canFloatStmt l b && !b.asksWitness

/-- Sink one statement `l` past immediately following independent statements. -/
def bubbleLedger (l : Stmt) : List Stmt → List Stmt
  | [] => [l]
  | b :: rest =>
      if canSink l b then b :: bubbleLedger l rest
      else l :: b :: rest

/-- Sink every `.ledger` statement bottom-up past following independent statements. -/
def sinkGo : List Stmt → List Stmt
  | [] => []
  | s :: rest =>
      let rest' := sinkGo rest
      match s with
      | .ledger .. => bubbleLedger s rest'
      | _ => s :: rest'

end LedgerSink

/-- Sink `.ledger` statements below subsequent independent statements
    (`--O3 --ledger-opt`, `Pass.SoundLedger`). -/
def Circuit.ledgerSink (c : Circuit) : Circuit :=
  { c with body := (LedgerSink.sinkGo c.body.toList).toArray }

end Damp.IR
