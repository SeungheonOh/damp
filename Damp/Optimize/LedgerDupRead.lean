/-
Deduplicate consecutive identical read-only ledger lookup blocks inside `.ledger`
statements (`--O3 --ledger-opt`, `Pass.SoundLedger`).

When a single `.ledger` statement executes two identical read-only blocks back
to back at zero ambient jump depth:
  `.dup 0 :: body ++ [.popeq c₁ al vs₁]`
  `.dup 0 :: body ++ [.popeq c₂ al vs₂]`
where `body` only touches stack entries strictly above the container on top
before `dup 0`, uses no `idx` with `pushPath = true` or `idxStack`, no writes,
and no `popeq`, and every forward `branch`/`jmp` inside `body` stays inside
`body` with deterministic stack height returning `1` at `body.length`:
1. The first block visits only cache paths inside the top container (leaving
   its stack value identical and every visited cache path marked `contains`).
2. Re-running `.dup 0 :: body` hits those exact cache entries without mutating
   the cache further and produces the exact same top cell `v` on the stack.
3. Dropping the second block (and dropping `vs₂` from the statement's read
   list, replacing them with `.bind v₂ none (.var v₁)` copies after the
   `.ledger` statement) leaves the VM state, cache, stack, ledger state, and
   witness/private/return values identical, removing a redundant Impact
   control-flow/read block and reducing public inputs (`pub`).
-/
import Damp.Optimize.Pass
import Damp.Optimize.LedgerCompMerge
import Damp.IR.LedgerCheck

namespace Damp.IR
open Damp.Impact
open Damp.Zkir (AlignAtom)
open Damp.Ledger (atomWidth)

namespace LedgerDupRead

/-- Forward skip count of an Impact instruction. -/
def opSkip : Op Expr → Nat
  | .branch n | .jmp n => n
  | _ => 0

/-- Field-element width of a `popeq` alignment. -/
def alignWidth (al : List AlignAtom) : Nat := (al.map atomWidth).sum

/-- Stack requirement and signed height delta for read-only instructions that
    inspect only the top stack entries and never mutate containers or record reads.
    Allows `.idx _ false _` (literal-path read, cache-idempotent once visited)
    and rejects writes, `popeq`, `idx _ true _`, `idxStack`, `log`, `ckpt`, `pushState`. -/
def pureOpEffect : Op Expr → Option (Nat × Int)
  | .dup n => some (n + 1, 1)
  | .swap n => some (n + 2, 0)
  | .idx _ false _ => some (1, 0)
  | .push _ _ | .pushNull _ => some (0, 1)
  | .pop => some (1, -1)
  | .type | .size | .neg | .root | .addi _ | .subi _ => some (1, 0)
  | .lt | .eq | .and | .or | .add | .sub | .member | .concat _ | .concatCached _ => some (2, -1)
  | _ => none

private def listSet {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, n + 1, v => x :: listSet xs n v

private def mergeDepth (ds : List (Option Nat)) (idx d : Nat) : Option (List (Option Nat)) :=
  match ds[idx]? with
  | some none => some (listSet ds idx (some d))
  | some (some d') => if d == d' then some ds else none
  | none => none

private def computeGo (len : Nat) : Nat → List (Op Expr) → List (Option Nat) → Option (List (Option Nat))
  | _, [], ds => some ds
  | i, op :: ops, ds =>
      match ds[i]? with
      | some none => computeGo len (i + 1) ops ds
      | some (some d) =>
          match op with
          | .branch skip =>
              if decide (1 ≤ d) && decide (i + 1 + skip ≤ len) then do
                let ds1 ← mergeDepth ds (i + 1) (d - 1)
                let ds2 ← mergeDepth ds1 (i + 1 + skip) (d - 1)
                computeGo len (i + 1) ops ds2
              else none
          | .jmp skip =>
              if decide (i + 1 + skip ≤ len) then do
                let ds1 ← mergeDepth ds (i + 1 + skip) d
                computeGo len (i + 1) ops ds1
              else none
          | _ =>
              match pureOpEffect op with
              | some (req, delta) =>
                  if decide (req ≤ d) && decide ((0 : Int) ≤ (d : Int) + delta) then do
                    let ds1 ← mergeDepth ds (i + 1) ((d : Int) + delta).toNat
                    computeGo len (i + 1) ops ds1
                  else none
              | none => none
      | none => none

/-- Compute candidate stack depths at every position in `body` starting with `[dup 0]` (`depth = 1`). -/
def computeDepths (body : List (Op Expr)) : Option (List (Option Nat)) :=
  computeGo body.length 0 body (some 1 :: List.replicate body.length none)

/-- Pointwise depth check for a single instruction at index `i`. -/
def validOpAt (len : Nat) (ds : List (Option Nat)) (i : Nat) (op : Op Expr) : Bool :=
  match ds[i]? with
  | some none => true
  | some (some d) =>
      match op with
      | .branch skip =>
          decide (1 ≤ d) && decide (i + 1 + skip ≤ len) &&
            (ds[i + 1]? == some (some (d - 1))) &&
            (ds[i + 1 + skip]? == some (some (d - 1)))
      | .jmp skip =>
          decide (i + 1 + skip ≤ len) &&
            (ds[i + 1 + skip]? == some (some d))
      | _ =>
          match pureOpEffect op with
          | some (req, delta) =>
              decide (req ≤ d) && decide ((0 : Int) ≤ (d : Int) + delta) &&
                (ds[i + 1]? == some (some ((d : Int) + delta).toNat))
          | none => false
  | none => false

def validOpsFrom (len : Nat) (ds : List (Option Nat)) : Nat → List (Op Expr) → Bool
  | _, [] => true
  | i, op :: ops => validOpAt len ds i op && validOpsFrom len ds (i + 1) ops

/-- Independent validator of a depth table for `body`: guarantees any execution entering
    at `i = 0` with `top.length = 1` exits cleanly at `body.length` with `top'.length = 1`
    without inspecting `base` or emitting `reads`. -/
def validDepths (body : List (Op Expr)) (ds : List (Option Nat)) : Bool :=
  (ds.length == body.length + 1) &&
    (ds[0]? == some (some 1)) &&
    (ds[body.length]? == some (some 1)) &&
    validOpsFrom body.length ds 0 body

/-- Validate `body` and return its verified depth table if valid. -/
def checkReadBody (body : List (Op Expr)) : Option (List (Option Nat)) :=
  match computeDepths body with
  | some ds => if validDepths body ds then some ds else none
  | none => none

/-- Split an op list at the first `.popeq`. -/
def splitAtPopeq : List (Op Expr) → Option (List (Op Expr) × Bool × List AlignAtom × List Expr × List (Op Expr))
  | [] => none
  | .popeq c al res :: rest => some ([], c, al, res, rest)
  | op :: rest =>
      match splitAtPopeq rest with
      | some (body, c, al, res, tail) => some (op :: body, c, al, res, tail)
      | none => none

/-- Extract variable names when every expression is a plain `.var`. -/
def exprVars? : List Expr → Option (List Var)
  | [] => some []
  | .var v :: es => (exprVars? es).map (v :: ·)
  | _ => none

/-- Match two consecutive identical read-only blocks when no prior jump is active (`remSkip == 0`).
    The block has no `ckpt` (`noCkpt`; `pureOpEffect` has none, so no run reaches one anyway): the
    read that is dropped and the one that answers it are on the same side of every checkpoint. -/
def matchDupBlock (ops : List (Op Expr)) : Option (List (Op Expr) × List Var × List (Var × Var)) :=
  match ops with
  | .dup 0 :: rest₁ =>
      match splitAtPopeq rest₁ with
      | some (body₁, c₁, al₁, es₁, .dup 0 :: rest₂) =>
          match splitAtPopeq rest₂ with
          | some (body₂, _c₂, al₂, es₂, after₂) =>
              if LedgerCompMerge.sameOps body₁ body₂ && (al₁ == al₂) && (checkReadBody body₁).isSome &&
                  noCkpt body₁ then
                match exprVars? es₁, exprVars? es₂ with
                | some vs₁, some vs₂ =>
                    if vs₁.length == alignWidth al₁ && vs₂.length == alignWidth al₁ then
                      some (.dup 0 :: body₁ ++ [.popeq c₁ al₁ es₁] ++ after₂, vs₂, vs₁.zip vs₂)
                    else none
                | _, _ => none
              else none
          | _ => none
      | _ => none
  | _ => none

/-- Deduplicate consecutive identical read-only blocks across `ops`.
    Returns `(ops', droppedVars, copyPairs)` where `copyPairs` gives `(keptVar, droppedVar)`. -/
def dedupOps (remSkip : Nat) : Nat → List (Op Expr) → List (Op Expr) × List Var × List (Var × Var)
  | 0, ops => (ops, [], [])
  | _ + 1, [] => ([], [], [])
  | fuel + 1, ops =>
      match remSkip with
      | 0 =>
          match matchDupBlock ops with
          | some (opsNext, dropped, copies) =>
              let (opsFinal, droppedMore, copiesMore) := dedupOps 0 fuel opsNext
              (opsFinal, dropped ++ droppedMore, copies ++ copiesMore)
          | none =>
              match ops with
              | [] => ([], [], [])
              | op :: rest =>
                  let (rest', dropped, copies) := dedupOps (opSkip op) fuel rest
                  (op :: rest', dropped, copies)
      | _ =>
          match ops with
          | [] => ([], [], [])
          | op :: rest =>
              let (rest', dropped, copies) := dedupOps (max (remSkip - 1) (opSkip op)) fuel rest
              (op :: rest', dropped, copies)

/-- Check that every `.popeq` result list has the exact width of its alignment. -/
def popeqWidthsOk (ops : List (Op Expr)) : Bool :=
  ops.all fun
    | .popeq _ al r => r.length == alignWidth al
    | _ => true

/-- Rewrite a single statement if it is a well-formed `.ledger` with duplicate read blocks.
    `typed` are the variables that may hold a typed value (`Circuit.typedVars`): the copies
    must be `bindable`. A typed ledger statement is kept as it is. -/
def dedupStmt (typed : List Var) : Stmt → List Stmt
  | .ledger g rs ops =>
      if (IR.ledgerProblem rs ops).isNone && popeqWidthsOk ops then
        let (ops', dropped, copies) := dedupOps 0 ops.length ops
        if dropped.isEmpty || !bindable typed dropped (copies.map fun (v₁, _) => .var v₁) then
          [.ledger g rs ops]
        else
          .ledger g (rs.filter fun v => !dropped.contains v) ops' ::
            copies.map fun (v₁, v₂) => .bind v₂ "" (.var v₁)
      else [.ledger g rs ops]
  | s => [s]

end LedgerDupRead

/-- Deduplicate consecutive identical read-only ledger blocks inside `.ledger` statements. -/
def Circuit.ledgerDupRead (c : Circuit) : Circuit :=
  { c with body := (c.body.toList.flatMap (LedgerDupRead.dedupStmt c.typedVars)).toArray }

end Damp.IR
