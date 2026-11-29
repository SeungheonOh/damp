/-
Merge adjacent identical empty-read ledger blocks under complementary guards
(`--O3 --ledger-opt`, `Pass.SoundLedger`).

When a circuit executes:
  `.ledger g₁ [] ops`
  `.ledger g₂ [] ops`
with `!ops.isEmpty`, `Bounds.isBit f g₁`, `Bounds.totalB f g₁`, and
`D.isNot g₂ g₁ || D.isNot g₁ g₂`, exactly one of `g₁` and `g₂` is `1` and
the other is `0`. The inactive statement evaluates `ops` (which must all be
`isSome`) and declares zeros without querying the ledger oracle, while the
active one runs `O.ledger req σ` and declares `vals`. Running
`.ledger (.const 1) [] ops` once executes the same oracle call (against the
same `ledger` state and operands), preserves `obs` identically, and removes an
entire redundant guarded Impact block + request!
-/
import Damp.Optimize.MergeChecks
import Damp.Optimize.Bounds
import Damp.Optimize.LedgerReuse

namespace Damp.IR
open Damp.Impact

namespace LedgerCompMerge

/-- Syntactic equality on `Aligned Expr` lists. -/
def samePath : List (Aligned Expr) → List (Aligned Expr) → Bool
  | [], [] => true
  | x :: xs, y :: ys => alignedSame x y && samePath xs ys
  | _, _ => false

/-- Syntactic equality on `Op Expr`. -/
def sameOp : Op Expr → Op Expr → Bool
  | .lt, .lt | .eq, .eq | .type, .type | .size, .size | .and, .and | .or, .or
  | .neg, .neg | .log, .log | .root, .root | .pop, .pop | .add, .add | .sub, .sub
  | .member, .member | .ckpt, .ckpt => true
  | .popeq c a r, .popeq c' a' r' => c == c' && a == a' && r == r'
  | .addi e, .addi e' | .subi e, .subi e' => e == e'
  | .push s v, .push s' v' => s == s' && alignedSame v v'
  | .pushNull s, .pushNull s' => s == s'
  | .rem c, .rem c' => c == c'
  | .dup n, .dup n' | .swap n, .swap n' | .branch n, .branch n' | .jmp n, .jmp n'
  | .concat n, .concat n' | .concatCached n, .concatCached n' => n == n'
  | .idx c pp p, .idx c' pp' p' => c == c' && pp == pp' && samePath p p'
  | .ins c n, .ins c' n' => c == c' && n == n'
  | .idxStack p, .idxStack p' => samePath p p'
  | _, _ => false

/-- Syntactic equality on `List (Op Expr)`. -/
def sameOps : List (Op Expr) → List (Op Expr) → Bool
  | [], [] => true
  | x :: xs, y :: ys => sameOp x y && sameOps xs ys
  | _, _ => false

/-- Merge adjacent complementary empty-read identical-ops `.ledger` statements. -/
def mergeGo (D : Defs) (f : Bounds.UB) : List Stmt → List Stmt
  | [] => []
  | s₁ :: s₂ :: rest =>
      match s₁, s₂ with
      | .ledger g₁ [] ops₁, .ledger g₂ [] ops₂ =>
          if sameOps ops₁ ops₂ && !ops₁.isEmpty && Bounds.isBit f g₁ && Bounds.totalB f g₁ &&
              (D.isNot g₂ g₁ || D.isNot g₁ g₂) then
            let m : Stmt := .ledger (.const 1) [] ops₁
            m :: mergeGo (D.after m) (Bounds.stmt f m).2 rest
          else
            s₁ :: mergeGo (D.after s₁) (Bounds.stmt f s₁).2 (s₂ :: rest)
      | _, _ => s₁ :: mergeGo (D.after s₁) (Bounds.stmt f s₁).2 (s₂ :: rest)
  | [s] => [s]

end LedgerCompMerge

/-- Merge adjacent identical empty-read ledger statements under complementary guards
    (`--O3 --ledger-opt`, `Pass.SoundLedger`). -/
def Circuit.ledgerCompMerge (c : Circuit) : Circuit :=
  { c with body := (LedgerCompMerge.mergeGo [] (Bounds.init c.inputs []) c.body.toList).toArray }

end Damp.IR
