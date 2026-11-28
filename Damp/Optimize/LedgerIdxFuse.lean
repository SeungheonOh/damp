/-
Fuse consecutive same-cached non-pushPath `idx` instructions inside `.ledger`
statements (`--O3 --ledger-opt`, `Pass.SoundLedger`, `Pass.KeepsLedger`).

When a ledger VM program executes two adjacent literal-path `.idx c false p₁`
and `.idx c false p₂` instructions with `remSkip == 0`, same `cached` flag `c`,
`1 ≤ p₁.length`, `1 ≤ p₂.length`, and `p₁.length + p₂.length ≤ 16`:
1. Both instructions have `stackReq = 1` and neither pushes path entries.
2. Walking `p₁` then `p₂` updates the cache and top stack entry identically to
   walking `p₁ ++ p₂` in a single `.idx c false (p₁ ++ p₂)` instruction.
3. Merging adjacent `.idx` hops removes Impact instructions and public inputs.
-/
import Damp.Optimize.Pass
import Damp.Optimize.LedgerDupRead

namespace Damp.IR
open Damp.Impact

namespace LedgerIdxFuse

/-- Fuse consecutive same-cached `idx _ false _` pairs when not under an active skip (`remSkip == 0`). -/
def fuseOps (remSkip : Nat) : Nat → List (Op Expr) → List (Op Expr)
  | 0, ops => ops
  | _ + 1, [] => []
  | fuel + 1, ops =>
      match remSkip with
      | 0 =>
          match ops with
          | .idx c1 false p1 :: .idx c2 false p2 :: rest =>
              if c1 == c2 && 1 ≤ p1.length && 1 ≤ p2.length && p1.length + p2.length ≤ 16 then
                fuseOps 0 fuel (.idx c1 false (p1 ++ p2) :: rest)
              else
                .idx c1 false p1 :: fuseOps 0 fuel (.idx c2 false p2 :: rest)
          | op :: rest => op :: fuseOps (LedgerDupRead.opSkip op) fuel rest
          | [] => []
      | _ =>
          match ops with
          | op :: rest => op :: fuseOps (max (remSkip - 1) (LedgerDupRead.opSkip op)) fuel rest
          | [] => []

/-- Fuse consecutive `idx` instructions in a single statement. -/
def fuseStmt : Stmt → Stmt
  | .ledger g rs ops => .ledger g rs (fuseOps 0 ops.length ops)
  | s => s

end LedgerIdxFuse

/-- Fuse consecutive same-cached literal-path `idx` instructions in ledger VM programs (`--O3 --ledger-opt`). -/
def Circuit.ledgerIdxFuse (c : Circuit) : Circuit :=
  { c with body := (c.body.toList.map LedgerIdxFuse.fuseStmt).toArray }

end Damp.IR