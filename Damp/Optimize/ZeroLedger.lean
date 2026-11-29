/-
Simplify and eliminate ledger statements under guards statically known to be `0`
(`D.resolve g == .const 0`).

1. `Circuit.zeroLedgerPhash` (`--O3`, `Pass.SoundFor Crypto.prims`):
   Inside a ledger statement guarded by `g` with `D.resolve g == .const 0`,
   the ledger instruction is inactive (`active = false`): operand values are
   discarded and replaced with zeros; only whether every operand evaluates
   (`isSome`) matters. Therefore:
   * any operand `phash _ al xs` with valid shape, total args (`totalBList f xs`),
     and variables disjoint from `reads` can be replaced by `.const 0` preceded by
     `deadPhashChecks f al xs` (the byte-slot range checks not already in `f`);
   * any total expression (`totalB f e`) whose variables do not mention `reads`
     can be replaced by `.const 0` (preserving `ledgerProblem`).

2. `Circuit.deadZeroLedger` (`--O3 --ledger-opt`, `Pass.SoundLedger`):
   A `.ledger g [] ops` statement with `D.resolve g == .const 0` whose operands
   all certainly evaluate (`Bounds.totalB f`) reads nothing (`reads = []`), touches
   neither private state nor ledger state, and never fails; it can be dropped
   completely.
-/
import Damp.Optimize.DeadPhash
import Damp.Optimize.MergeChecks

namespace Damp.IR

namespace ZeroLedger

/-- Replace an expression in an inactive ledger operand (`active = false`) with `.const 0`
    when its evaluation domain is statically checkable (`totalB` or `deadPhashChecks`),
    never rewriting variables in `reads` (so `popeq` results stay intact). -/
def zeroExpr (f : Bounds.UB) (reads : List Var) : Expr → Expr
  | .const k => .const k
  | e@(.phash _ al xs) =>
      if alignShapeOk al xs && Bounds.totalBList f xs && (Expr.varsList xs).all (!reads.contains ·)
      then .const 0 else e
  | e =>
      if Bounds.totalB f e && e.vars.all (!reads.contains ·) then .const 0 else e

/-- Range checks needed before replacing `e` with `.const 0` in an inactive ledger operand. -/
def zeroExprChecks (f : Bounds.UB) (reads : List Var) : Expr → List Stmt
  | .phash _ al xs =>
      if alignShapeOk al xs && Bounds.totalBList f xs && (Expr.varsList xs).all (!reads.contains ·)
      then deadPhashChecks f al xs else []
  | _ => []

/-- Rewrite inactive (`D.resolve g == .const 0`) ledger operands, hoisting any required
    alignment range checks before the statement. -/
def zeroLedgerPhashGo (D : Defs) (f : Bounds.UB) : List Stmt → List Stmt
  | [] => []
  | s :: rest =>
      let tail := zeroLedgerPhashGo (D.after s) (Bounds.stmt f s).2 rest
      match s with
      | .ledger g reads ops =>
          if D.resolve g == .const 0 && !(reads.isEmpty && ops.isEmpty) then
            let ops' := ops.map (·.map (zeroExpr f reads))
            if (IR.ledgerProblem reads ops').isNone then
              let checks := (ops.flatMap (·.encode Expr.const)).flatMap (zeroExprChecks f reads)
              checks ++ .ledger g reads ops' :: tail
            else s :: tail
          else s :: tail
      | _ => s :: tail

/-- Drop `.ledger g [] ops` statements whose guard resolves to `0` and whose operands all
    certainly evaluate (`Bounds.totalB f`). -/
def deadZeroLedgerGo (D : Defs) (f : Bounds.UB) : List Stmt → List Stmt
  | [] => []
  | s :: rest =>
      let tail := deadZeroLedgerGo (D.after s) (Bounds.stmt f s).2 rest
      match s with
      | .ledger g [] ops =>
          if D.resolve g == .const 0 && !ops.isEmpty &&
              ops.all (fun op => (op.encode Expr.const).all (Bounds.totalB f)) then
            tail
          else s :: tail
      | _ => s :: tail

end ZeroLedger

/-- Replace persistent hashes and total operands inside zero-guarded `.ledger`
    statements with `.const 0` and alignment checks (`--O3`). -/
def Circuit.zeroLedgerPhash (c : Circuit) : Circuit :=
  { c with body := (ZeroLedger.zeroLedgerPhashGo [] (Bounds.init c.inputs []) c.body.toList).toArray }

/-- Eliminate zero-guarded empty-read `.ledger` statements whose operands are total
    (`--O3 --ledger-opt`). -/
def Circuit.deadZeroLedger (c : Circuit) : Circuit :=
  { c with body := (ZeroLedger.deadZeroLedgerGo [] (Bounds.init c.inputs []) c.body.toList).toArray }

end Damp.IR
