/-
Backward range/check elimination (`--O3`, `Pass.Sound`).

Drops an earlier `.constrain (.var v) r` when a later local check (an assert
or constrain before any non-local statement or rebind of `v`) fails whenever
`r.holds (env v) = false`; drops a witness result's range check the same way;
and sets to 1 the guard of a ledger statement with no program that a later
check requires to be 1.
-/
import Damp.Optimize.Pass
import Damp.Optimize.HashRanges
import Damp.Optimize.MergeChecks
import Damp.IR.Semantics

namespace Damp.IR

namespace BackwardCheck

/-- Whether a statement is local (no witness oracle or ledger oracle side effects). -/
def isLocalStmt : Stmt → Bool
  | .bind .. | .assert .. | .constrain .. => true
  | _ => false

/-- Whether `r₁.holds x = true` implies `r₂.holds x = true` for all `x : Fr`. -/
def rangeImplies : Range → Range → Bool
  | r₁, r₂ =>
      if r₁ == r₂ then true
      else match r₁, r₂ with
      | .zero, r => r.holds 0
      | .bool, .bits w => decide (1 ≤ w ∧ w < Zkir.frBits)
      | .bits w₁, .bits w₂ => decide (w₁ ≤ w₂ ∧ w₂ < Zkir.frBits)
      | .below _ w₁, .bits w₂ => decide (w₁ ≤ w₂ ∧ w₂ < Zkir.frBits)
      | _, _ => false

/-- Whether a later check `t` succeeding implies `r.holds (env v) = true`. -/
def checkImpliesVar (v : Var) (r : Range) : Stmt → Bool
  | .assert (.eq (.var u) (.const k)) _ => u == v && r.holds (Fr.ofInt k)
  | .assert (.eq (.const k) (.var u)) _ => u == v && r.holds (Fr.ofInt k)
  | .constrain (.var u) r' => u == v && rangeImplies r' r
  | .constrain (.add (.var u) (.const c)) .zero => u == v && r.holds (-(Fr.ofInt c))
  | .constrain (.add (.const c) (.var u)) .zero => u == v && r.holds (-(Fr.ofInt c))
  | _ => false

/-- Scan forward over `rest` until a non-local statement or a rebind of `v`:
    returns `true` if some pure check guarantees `r.holds (env v) = true`. -/
def laterImplies (v : Var) (r : Range) : List Stmt → Bool
  | [] => false
  | t :: rest =>
      if !isLocalStmt t then false
      else if checkImpliesVar v r t then true
      else if t.binds.contains v then false
      else laterImplies v r rest

/-- Drop inline range checks on `.witness` outputs whose variables satisfy `r.holds 0`
    and are guaranteed to fail a later local check before any rebind or non-local statement. -/
def dropWitnessRanges (rest : List Stmt) : List (Var × Option Range) → List (Var × Option Range)
  | [] => []
  | (v, some r) :: tail =>
      let ok := r.holds 0 && !tail.any (fun p => p.1 == v) && laterImplies v r rest
      (v, if ok then none else some r) :: dropWitnessRanges rest tail
  | (v, none) :: tail => (v, none) :: dropWitnessRanges rest tail

/-- Whether a later check `t` succeeding implies `g.eval = some 1`. -/
def checkImpliesGuard1 (g : Expr) : Stmt → Bool
  | .assert cond _ =>
      cond == g || match cond with
      | .eq a (.const k) => a == g && Fr.ofInt k == 1
      | .eq (.const k) a => a == g && Fr.ofInt k == 1
      | _ => false
  | .constrain (.add a (.const c)) .zero => a == g && Fr.ofInt c == -(1 : Fr)
  | .constrain (.add (.const c) a) .zero => a == g && Fr.ofInt c == -(1 : Fr)
  | _ => false

/-- Scan forward over `rest` until a non-local statement or a rebind of any variable in `g.vars`:
    returns `true` if some pure check guarantees `g.eval = some 1`. -/
def laterImpliesGuard1 (g : Expr) : List Stmt → Bool
  | [] => false
  | t :: rest =>
      if !isLocalStmt t then false
      else if checkImpliesGuard1 g t then true
      else if g.vars.any (fun u => t.binds.contains u) then false
      else laterImpliesGuard1 g rest

/-- Match `x == c` or `c == x` where `x == a` and `Fr.ofInt c == k`. -/
def isEqConstMatch (a : Expr) (k : Fr) : Expr → Bool
  | .eq x (.const c) => x == a && Fr.ofInt c == k
  | .eq (.const c) x => x == a && Fr.ofInt c == k
  | _ => false

/-- Match `x + c` or `c + x` where `x == a` and `Fr.ofInt c == -k`. -/
def isAddNegConstMatch (a : Expr) (k : Fr) : Expr → Bool
  | .add x (.const c) => x == a && Fr.ofInt c == -k
  | .add (.const c) x => x == a && Fr.ofInt c == -k
  | _ => false

/-- Whether a later check `t` succeeding implies `a.eval = some k`. -/
def checkImpliesEqConst (a : Expr) (k : Fr) : Stmt → Bool
  | .assert cond _ => isEqConstMatch a k cond
  | .constrain e .zero => isAddNegConstMatch a k e || (e == a && k == 0)
  | _ => false

/-- Scan forward over `rest` until a non-local statement or a rebind of any variable in `a.vars`:
    returns `true` if some pure check guarantees `a.eval = some k`. -/
def laterImpliesEqConst (a : Expr) (k : Fr) : List Stmt → Bool
  | [] => false
  | t :: rest =>
      if !isLocalStmt t then false
      else if checkImpliesEqConst a k t then true
      else if a.vars.any (fun u => t.binds.contains u) then false
      else laterImpliesEqConst a k rest

/-- Recognize a guard resolving through `D` to `a == k` or `k == a`. -/
def guardEqTarget? (D : Defs) (g : Expr) : Option (Expr × Fr) :=
  match D.resolve g with
  | .eq a (.const k) => some (a, Fr.ofInt k)
  | .eq (.const k) a => some (a, Fr.ofInt k)
  | _ => none

/-- Check whether guard `g` (which is not already `.const 1`) is implied equal to `1`
    either directly or via `D.resolve g = (a == k)` before any output/read rebind in `bound`. -/
def canStrengthenGuard (D : Defs) (g : Expr) (bound : List Var) (rest : List Stmt) : Bool :=
  g != .const 1 &&
    ((g.vars.all (fun u => !bound.contains u) && laterImpliesGuard1 g rest) ||
      match guardEqTarget? D g with
      | some (a, k) => a.vars.all (fun u => !bound.contains u) && laterImpliesEqConst a k rest
      | none => false)

/-- Drop `.constrain (.var v) r` and redundant `.witness` inline range checks implied by a later local check,
    and strengthen the guards of `.ledger` statements with nothing to run (`ops = []`) implied equal
    to `1` by a later local check. A witness's guard is not strengthened: where it is 0 the call fails
    at the later check, and the witness would be asked first. Nor is the guard of a ledger statement
    with a program: the ledger may refuse a program (a decrement below zero), and where the guard is 0
    the call would then fail at a refusal of a statement the original never runs, instead of at the
    later check with its message. (What a ledger statement run in a call that fails sends the ledger
    is not observable: the call's ledger programs run on a copy of the contract's state, which the
    failing call discards.) -/
def backwardCheckGo (D : Defs) : List Stmt → List Stmt
  | [] => []
  | s :: rest =>
      let D' := D.after s
      match s with
      | .constrain (.var v) r =>
          if laterImplies v r rest then backwardCheckGo D' rest
          else s :: backwardCheckGo D' rest
      | .witness g name args outs hint =>
          .witness g name args (dropWitnessRanges rest outs) hint :: backwardCheckGo D' rest
      | .ledger g rs ops =>
          let g' := if ops.isEmpty && canStrengthenGuard D g rs rest then .const 1 else g
          .ledger g' rs ops :: backwardCheckGo D' rest
      | _ => s :: backwardCheckGo D' rest

end BackwardCheck

/-- Drop variable range checks implied by later local assertions or constraints (`--O3`, `Pass.Sound`). -/
def Circuit.backwardCheck (c : Circuit) : Circuit :=
  { c with body := (BackwardCheck.backwardCheckGo [] c.body.toList).toArray }

end Damp.IR
