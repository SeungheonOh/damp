/-
Normalize literal cell pushes in Impact (`Circuit.ledgerNormPushCell`) and
reuse identical read-only ledger queries across statements (`Circuit.ledgerQueryReuse`).

1. `Circuit.ledgerNormPushCell` rewrites `.pushState s (.cell v)` to `.push s v`,
   exposing identical cell pushes to `ledgerReuse`, `ledgerQueryReuse`, and
   peepholes (`Pass.SoundLedger`).
2. `Circuit.ledgerQueryReuse` validates read-only `.ledger` blocks via a
   forward control-flow / stack-depth check (`isReadOnlyQuery`): starting and
   ending at stack depth `0` above `[q.state, q.effects, q.context]`, every
   instruction inspects only the top container or `q.state` (`.dup n` with
   `n ≤ d`, no writes, no `idx _ true _`, no `idxStack`, no `pushState`, and all
   forward `branch`/`jmp` targets stay inside the block with matching stack depth).
   Such a query preserves `q` unchanged for any well-formed `LedgerState`, and a
   subsequent structurally equivalent query with the same guard (or after an
   unconditional `const 1` query) reuses the cached result variables directly,
   dropping the duplicate `.ledger` block (`Pass.SoundLedger`).
-/
import Damp.Optimize.Pass
import Damp.Optimize.LedgerCompMerge
import Damp.IR.LedgerCheck

namespace Damp.IR
open Damp.Impact
open Damp.Zkir (AlignAtom)

namespace LedgerQueryReuse

/-- Normalize `.pushState s (.cell v)` to `.push s v`. -/
def normPushCellOp : Op Expr → Op Expr
  | .pushState s (.cell v) => .push s v
  | op => op

/-- Normalize cell state pushes inside `.ledger` statements. -/
def normPushCellStmt : Stmt → Stmt
  | .ledger g rs ops => .ledger g rs (ops.map normPushCellOp)
  | s => s

/-- Variables read by an instruction after blanking `.popeq` results. -/
def opBlankVars (op : Op Expr) : List Var :=
  Expr.varsList (op.blank.encode Expr.const)

/-- Variables read by a sequence of instructions after blanking `.popeq` results. -/
def opsBlankVars (ops : List (Op Expr)) : List Var :=
  ops.flatMap opBlankVars

/-- Stack requirement and signed height delta (above `initStack q`) for read-only
    query instructions that inspect only the top entries and `q.state`. -/
def roOpEffect : Op Expr → Option (Nat × Int)
  | .dup n => some (n, 1)
  | .swap n => some (n + 2, 0)
  | .idx _ false _ => some (1, 0)
  | .push _ _ | .pushNull _ => some (0, 1)
  | .pop | .popeq _ _ _ => some (1, -1)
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
              match roOpEffect op with
              | some (req, delta) =>
                  if decide (req ≤ d) && decide ((0 : Int) ≤ (d : Int) + delta) then do
                    let ds1 ← mergeDepth ds (i + 1) ((d : Int) + delta).toNat
                    computeGo len (i + 1) ops ds1
                  else none
              | none => none
      | none => none

/-- Compute candidate extra stack depths above `initStack` starting and ending at `0`. -/
def computeQueryDepths (ops : List (Op Expr)) : Option (List (Option Nat)) :=
  computeGo ops.length 0 ops (some 0 :: List.replicate ops.length none)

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
          match roOpEffect op with
          | some (req, delta) =>
              decide (req ≤ d) && decide ((0 : Int) ≤ (d : Int) + delta) &&
                (ds[i + 1]? == some (some ((d : Int) + delta).toNat))
          | none => false
  | none => false

def validOpsFrom (len : Nat) (ds : List (Option Nat)) : Nat → List (Op Expr) → Bool
  | _, [] => true
  | i, op :: ops => validOpAt len ds i op && validOpsFrom len ds (i + 1) ops

/-- Independent validator of a query depth table: guarantees every execution entering
    at `i = 0` with `top = []` terminates at `ops.length` with `top' = []` while
    never reading or modifying `q.effects` or `q.context`. -/
def validQueryDepths (ops : List (Op Expr)) (ds : List (Option Nat)) : Bool :=
  (ds.length == ops.length + 1) &&
    (ds[0]? == some (some 0)) &&
    (ds[ops.length]? == some (some 0)) &&
    validOpsFrom ops.length ds 0 ops

/-- Validate `ops` as a pure read-only query and return its verified depth table. -/
def checkQueryDepths (ops : List (Op Expr)) : Option (List (Option Nat)) :=
  match computeQueryDepths ops with
  | some ds => if validQueryDepths ops ds then some ds else none
  | none => none

/-- Check whether `ops` is a verified read-only query above `initStack q`, with no `ckpt`
    among its instructions. No run of a verified query reaches a `ckpt` (`roOpEffect` has
    none); `noCkpt` also refuses one that no run reaches, so that a query answered from an
    earlier one never has a `ckpt` between the two, even on paper. -/
def isReadOnlyQuery (ops : List (Op Expr)) : Bool :=
  (checkQueryDepths ops).isSome && noCkpt ops

/-- Structural query equivalence: identical non-`popeq` ops and matching
    `popeq` alignment and result arity (ignoring `cached` flag and result exprs). -/
def sameQueryOp : Op Expr → Op Expr → Bool
  | .popeq _ al₁ es₁, .popeq _ al₂ es₂ => (al₁ == al₂) && (es₁.length == es₂.length)
  | op₁, op₂ => LedgerCompMerge.sameOp op₁ op₂

/-- Structural equivalence on instruction sequences. -/
def sameQueryOps : List (Op Expr) → List (Op Expr) → Bool
  | [], [] => true
  | op₁ :: ops₁, op₂ :: ops₂ => sameQueryOp op₁ op₂ && sameQueryOps ops₁ ops₂
  | _, _ => false

/-- Cached read-only ledger query entry. -/
structure QEntry where
  guard : Expr
  rs : List Var
  ops : List (Op Expr)
  vars : List Var
  deriving Repr

/-- True iff `vs` shares no variable with `bs`. -/
def varDisjoint (vs bs : List Var) : Bool :=
  !vs.any bs.contains

/-- Check that result bindings neither clobber cached results nor variables in `g`. -/
def safePairs (g : Expr) (rs₁ rs₂ : List Var) : Bool :=
  rs₁.length == rs₂.length && !rs₂.any (fun v => rs₁.contains v || g.vars.contains v)

/-- Find a matching cached query, preferring an exact guard match over `const 1`. -/
def findEntry (ops : List (Op Expr)) (g : Expr) (rs : List Var) (cache : List QEntry) : Option QEntry :=
  match cache.find? fun e => sameQueryOps e.ops ops && (e.guard == g) && safePairs g e.rs rs with
  | some e => some e
  | none => cache.find? fun e => sameQueryOps e.ops ops && (e.guard == .const 1) && safePairs g e.rs rs

/-- Replacement statements for a hit against cached entry `e`. -/
def hitStmts (e : QEntry) (g : Expr) (rs : List Var) : List Stmt :=
  if e.guard == g then
    (e.rs.zip rs).map fun (v₁, v₂) => .bind v₂ "" (.var v₁)
  else
    .constrain g .bool :: (e.rs.zip rs).map fun (v₁, v₂) => .bind v₂ "" (.select g (.var v₁) (.const 0))

/-- Filter cached entries whose live variables are untouched by `binds`. -/
def keepDisjoint (cache : List QEntry) (binds : List Var) : List QEntry :=
  cache.filter fun e => varDisjoint e.vars binds

/-- Forward scan deduplicating identical read-only `.ledger` queries across statements.
    `typed` are the variables that may hold a typed value (`Circuit.typedVars`): a hit is
    taken only when its bindings are `bindable`. A typed ledger statement may write
    anything, so the cache is emptied at it. -/
def go (typed : List Var) (cache : List QEntry) : List Stmt → List Stmt
  | [] => []
  | stmt :: rest =>
      match stmt with
      | .ledger g rs ops =>
          if (IR.ledgerProblem rs ops).isNone && !ops.isEmpty && isReadOnlyQuery ops then
            match (findEntry ops g rs cache).filter fun e =>
                bindable typed rs (e.rs.map fun v => if e.guard == g then .var v else .select g (.var v) (.const 0)) with
            | some e => hitStmts e g rs ++ go typed (keepDisjoint cache rs) rest
            | none =>
                let entry : QEntry := { guard := g, rs, ops, vars := g.vars ++ rs ++ opsBlankVars ops }
                let cache' := if varDisjoint g.vars rs then entry :: keepDisjoint cache rs else keepDisjoint cache rs
                stmt :: go typed cache' rest
          else
            stmt :: go typed [] rest
      | .ledgerTyped .. => stmt :: go typed [] rest
      | _ => stmt :: go typed (keepDisjoint cache stmt.binds) rest

end LedgerQueryReuse

/-- Normalize `.pushState s (.cell v)` to `.push s v` across `.ledger` statements. -/
def Circuit.ledgerNormPushCell (c : Circuit) : Circuit :=
  { c with body := c.body.map LedgerQueryReuse.normPushCellStmt }

/-- Deduplicate identical read-only `.ledger` queries across statements (`--O3 --ledger-opt`). -/
def Circuit.ledgerQueryReuse (c : Circuit) : Circuit :=
  { c with body := (LedgerQueryReuse.go c.typedVars [] c.body.toList).toArray }

end Damp.IR
