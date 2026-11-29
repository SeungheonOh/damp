/-
Push `select c (divmod q b a1) (divmod q b a2)` into
`divmod q b (shareHashD D c a1 a2)` while resolving variable definitions
(`Defs`), so complementary branches computing `divmod` of `transient_hash`es
(as emitted by `ledgerReuse` / `assertSplit`) collapse to a single hash and a
single `divmod` (`--O3`, `Pass.Sound`).
-/
import Damp.Optimize.ShareHashes
import Damp.Optimize.Choose
import Damp.Optimize.Simplify
import Damp.Optimize.Forward
import Damp.Compile.Emit

namespace Damp.IR

namespace ShareDivmod

/-- Merge `hash as` and `hash bs` under `c` when both operands resolve to `hash`
    lists of the same length differing in at most 8 places. -/
def shareHashD (D : Defs) (c x1 x2 : Expr) : Expr :=
  match D.resolve x1, D.resolve x2 with
  | .hash as, .hash bs =>
      if as.length == bs.length && !(Expr.sameList as bs) && diffCount as bs ≤ 8 then
        .hash (zipSel c as bs)
      else .select c x1 x2
  | _, _ => .select c x1 x2

/-- Push `select` into matching `divmod` or `hash` arms while resolving `Defs`. -/
def shareSelectD (D : Defs) (c a b : Expr) : Expr :=
  match D.resolve a, D.resolve b with
  | .divmod q bits x1, .divmod q' bits' x2 =>
      if q == q' && bits == bits' && !(x1 == x2) then
        .divmod q bits (shareHashD D c x1 x2)
      else .select c a b
  | .hash as, .hash bs =>
      if as.length == bs.length && !(Expr.sameList as bs) && diffCount as bs ≤ 8 then
        .hash (zipSel c as bs)
      else .select c a b
  | _, _ => .select c a b

mutual
/-- Rewrite expressions bottom-up using `shareSelectD D`. -/
def rw (D : Defs) : Expr → Expr
  | .add a b => .add (rw D a) (rw D b)
  | .mul a b => .mul (rw D a) (rw D b)
  | .neg a => .neg (rw D a)
  | .lt n a b => .lt n (rw D a) (rw D b)
  | .eq a b => .eq (rw D a) (rw D b)
  | .select c a b => shareSelectD D (rw D c) (rw D a) (rw D b)
  | .hash xs => .hash (rwList D xs)
  | .phash h al xs => .phash h al (rwList D xs)
  | .divmod q n a => .divmod q n (rw D a)
  | .disclose a => .disclose (rw D a)
  | e => e

def rwList (D : Defs) : List Expr → List Expr
  | [] => []
  | x :: xs => rw D x :: rwList D xs
end

/-- Rewrite one statement and update `Defs`. -/
def stmt (D : Defs) (s : Stmt) : Stmt × Defs :=
  let D' := D.after s
  match s with
  | .bind v hint e => (.bind v hint (rw D e), D')
  | .assert c msg => (.assert (rw D c) msg, D')
  | .constrain e r => (.constrain (rw D e) r, D')
  | .ledger g [] ops =>
      let st' : Stmt := .ledger (rw D g) [] (ops.map (·.map (rw D)))
      if st'.ledgerProblem.isNone then (st', D') else (s, D')
  | st => (st, D')

/-- Rewrite a list of statements in order, returning the final `Defs`. -/
def stmts (D : Defs) : List Stmt → List Stmt × Defs
  | [] => ([], D)
  | s :: rest =>
      let (s', D') := stmt D s
      let (rest', Dend) := stmts D' rest
      (s' :: rest', Dend)

mutual
def exprCost : Expr → Nat
  | .add a b | .mul a b | .eq a b => 1 + exprCost a + exprCost b
  | .neg a | .disclose a => exprCost a
  | .lt _ a b => 10 + exprCost a + exprCost b
  | .select c a b => 1 + exprCost c + exprCost a + exprCost b
  | .hash xs => 19 + listCost xs
  | .phash _ _ xs => 4000 + listCost xs
  | .divmod _ _ a => 141 + exprCost a
  | .zop _ args => 1 + listCost args
  | .var _ | .const _ | .invalid _ => 0

def listCost : List Expr → Nat
  | [] => 0
  | x :: xs => exprCost x + listCost xs
end

def opCost (op : Impact.Op Expr) : Nat :=
  listCost (op.encode Expr.const)

def stmtCost : Stmt → Nat
  | .bind _ _ e => 1 + exprCost e
  | .assert c _ => 1 + exprCost c
  | .constrain e r =>
      let rc := match r with
        | .zero => 0 | .bool => 1 | .bits n => if n == 0 then 0 else (n + 3) / 4
        | .below _ w => 10 + if w == 0 then 0 else (w + 3) / 4
      1 + rc + exprCost e
  | .witness g _ args _ _ => 1 + exprCost g + listCost args
  | .ledger g _ ops | .ledgerTyped g _ ops => 1 + exprCost g + (ops.map opCost).sum
  | .bindVal _ _ e | .unpack _ e _ => 1 + exprCost e
  | .constrainEq a b => 1 + exprCost a + exprCost b
  | .witnessTyped g _ args _ _ => 1 + exprCost g + listCost args

def instrCost : Zkir.Instr → Nat
  | .persistentHash .. => 3741
  | .divModPowerOfTwo .. => 144
  | .transientHash .. => 20
  | .constrainBits _ n => if n == 0 then 0 else (n + 3) / 4
  | .lessThan .. => 10
  | .testEq .. => 2
  | .impact _ xs => 1 + xs.length
  | _ => 1

def emittedCost (c : Circuit) : Option Nat :=
  match Emit.circuit c with
  | .ok src => some (src.instructions.foldl (fun acc i => acc + instrCost i) 0)
  | .error _ => none

def emitsCheaper (a b : Circuit) : Bool :=
  match emittedCost a, emittedCost b with
  | some x, some y => x < y
  | _, _ => false

end ShareDivmod

/-- Collapse `select c (divmod q b (hash as)) (divmod q b (hash bs))` across
    bindings using `Defs` (`--O3`, `Pass.Sound`). -/
def Circuit.shareDivmod (c : Circuit) : Circuit :=
  let (body', Dend) := ShareDivmod.stmts [] c.body.toList
  { c with body := body'.toArray, outputs := c.mapNativeOutputs (ShareDivmod.rw Dend) }

/-- Keep `c.shareDivmod.simplify` only when the emitted ZKIR weighted row/instruction cost strictly decreases. -/
def Circuit.shareDivmodOpt : Pass :=
  Pass.choose (fun c => c.shareDivmod.simplify) id ShareDivmod.emitsCheaper

/-- Keep `c.shareDivmod.forward.simplify` only when the emitted ZKIR weighted cost strictly decreases. -/
def Circuit.shareDivmodFwdOpt : Pass :=
  Pass.choose (fun c => c.shareDivmod.forward.simplify) id ShareDivmod.emitsCheaper

end Damp.IR
