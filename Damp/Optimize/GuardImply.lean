/-
Guard-implied equality propagation and double-guarded difference simplification
(`--O3`, `Pass.Sound`, `Pass.KeepsLedger`).

1. From `.constrain e .zero` resolving to:
   * `select g a b - b == 0` (with `b` negated directly or via constant `-k`),
   * `g * (a - b) == 0`, or
   * `select g (a - b) 0 == 0`,
   and from `.assert (select g (eq a b) 1) _`, record the guard-implied
   equality `(g, a, b)` (`g = 1 → ∃ v, a = v ∧ b = v`).

2. When `hasImply imp g lhs rhs`, `Bounds.isBit f g`, and `lhs, rhs` are total:
   * `select (eq lhs rhs) g 0` → `g`
   * `select g (eq lhs rhs) 0` → `g`
   * `mul g (eq lhs rhs)` / `mul (eq lhs rhs) g` → `g`

3. For `.constrain e .zero` resolving to `(select g x s) - s` (commuted) where `s`
   resolves to `select g y 0` with `y` total, rewrite to `.constrain (.add (.select g x y) (.neg y)) .zero`
   (eliminating the intermediate zero-guarded select).
-/
import Damp.Optimize.Bounds
import Damp.Optimize.MergeChecks

namespace Damp.IR

namespace GuardImply

/-- A guard-implied equality fact `(g, a, b)`: when `g` evaluates to `1`, `a` and `b`
    both evaluate to the same field element. -/
abbrev Implies := List (Expr × Expr × Expr)

/-- Forget facts referencing variables bound by `vs`. -/
def forgetImplies (vs : List Var) (imp : Implies) : Implies :=
  imp.filter fun (g, a, b) =>
    g.vars.all (fun u => !vs.contains u) &&
    a.vars.all (fun u => !vs.contains u) &&
    b.vars.all (fun u => !vs.contains u)

/-- Whether `(g, a, b)` (or `(g, b, a)`) is implied in `imp`. -/
def hasImply (imp : Implies) (g a b : Expr) : Bool :=
  imp.any fun (g', x, y) => g' == g && ((x == a && y == b) || (x == b && y == a))

/-- Recognize `.eq lhs rhs` modulo `Defs`. -/
def asEq? (D : Defs) (e : Expr) : Option (Expr × Expr) :=
  match D.resolve e with
  | .eq lhs rhs => some (lhs, rhs)
  | _ => none

/-- Check whether `e` resolves to `.const 0`. -/
def isZeroExpr (D : Defs) (e : Expr) : Bool :=
  match D.resolve e with
  | .const k => Fr.ofInt k == 0
  | _ => false

/-- Match `a - b` up to operand order when `nb` resolves to `.neg b` or `.const nk`. -/
def matchNegPair (D : Defs) (a nb : Expr) : Option (Expr × Expr) :=
  match D.resolve nb with
  | .neg b => some (a, b)
  | .const nk => some (a, canon (- Fr.ofInt nk))
  | _ => none

/-- Match `a - b` modulo `Defs`. -/
def matchSub? (D : Defs) (e : Expr) : Option (Expr × Expr) :=
  match D.resolve e with
  | .add p1 p2 =>
      match matchNegPair D p1 p2 with
      | some r => some r
      | none => matchNegPair D p2 p1
  | _ => none

/-- Match `(select g a b) + nb` equating `a` and `b` when `g = 1`. -/
def matchSelSub? (D : Defs) (s nb : Expr) : Option (Expr × Expr × Expr) :=
  match D.resolve s with
  | .select g a b =>
      match D.resolve nb with
      | .neg b' => if b == b' || D.resolve b == D.resolve b' then some (g, a, b) else none
      | .const nk =>
          match D.resolve b with
          | .const k => if Fr.ofInt k + Fr.ofInt nk == 0 then some (g, a, b) else none
          | _ => none
      | _ => none
  | _ => none

/-- Extract guard-implied equality facts true after `s` succeeds. -/
def extractFacts (D : Defs) : Stmt → Implies
  | .constrain e .zero =>
      match D.resolve e with
      | .add p1 p2 =>
          match matchSelSub? D p1 p2 with
          | some r => [r]
          | none =>
              match matchSelSub? D p2 p1 with
              | some r => [r]
              | none => []
      | .mul p1 p2 =>
          match matchSub? D p2 with
          | some (a, b) => [(p1, a, b)]
          | none =>
              match matchSub? D p1 with
              | some (a, b) => [(p2, a, b)]
              | none => []
      | .select g d (.const k0) =>
          if Fr.ofInt k0 == 0 then
            match matchSub? D d with
            | some (a, b) => [(g, a, b)]
            | none => []
          else []
      | _ => []
  | .assert e _ =>
      match D.resolve e with
      | .select g c (.const k1) =>
          if Fr.ofInt k1 == 1 then
            match asEq? D c with
            | some (a, b) => [(g, a, b)]
            | none => []
          else []
      | _ => []
  | _ => []

/-- Whether `imp` records `(g', x, y)` where `c` is the negation of `g'` (so `c = 0 → x = y`). -/
def hasImplyNeg (D : Defs) (imp : Implies) (c a b : Expr) : Bool :=
  imp.any fun (g', x, y) =>
    (D.isNot c g' || D.isNot g' c) && ((x == a && y == b) || (x == b && y == a))

/-- Fold `mul g (eq lhs rhs)` to `g` when `g` is a bit and `g = 1 → lhs = rhs`. -/
def foldMulEq (D : Defs) (f : Bounds.UB) (imp : Implies) (g eqe : Expr) : Option Expr :=
  if Bounds.isBit f g then
    match asEq? D eqe with
    | some (lhs, rhs) =>
        if Bounds.totalB f lhs && Bounds.totalB f rhs && hasImply imp g lhs rhs then
          some g
        else none
    | none => none
  else none

mutual
/-- Rewrite guarded equalities and variable aliases inside expressions. -/
def rwExpr (D : Defs) (f : Bounds.UB) (imp : Implies) : Expr → Expr
  | .var v =>
      match D.resolve (.var v) with
      | .var u => .var u
      | _ => .var v
  | .add a b => .add (rwExpr D f imp a) (rwExpr D f imp b)
  | .mul a b =>
      let a' := rwExpr D f imp a
      let b' := rwExpr D f imp b
      match foldMulEq D f imp a' b' with
      | some g => g
      | none =>
          match foldMulEq D f imp b' a' with
          | some g => g
          | none => .mul a' b'
  | .neg a => .neg (rwExpr D f imp a)
  | .lt bits a b => .lt bits (rwExpr D f imp a) (rwExpr D f imp b)
  | .eq a b => .eq (rwExpr D f imp a) (rwExpr D f imp b)
  | .select c a b =>
      let c' := rwExpr D f imp c
      let a' := rwExpr D f imp a
      let b' := rwExpr D f imp b
      if Bounds.isBit f c' && Bounds.totalB f c' && Bounds.totalB f a' && Bounds.totalB f b' &&
          hasImply imp c' a' b' then b'
      else if Bounds.isBit f c' && Bounds.totalB f c' && Bounds.totalB f a' && Bounds.totalB f b' &&
          hasImplyNeg D imp c' a' b' then a'
      else if isZeroExpr D b' then
        match asEq? D c' with
        | some (lhs, rhs) =>
            if Bounds.isBit f a' && Bounds.totalB f lhs && Bounds.totalB f rhs &&
                hasImply imp a' lhs rhs then a'
            else .select c' a' b'
        | none =>
            match asEq? D a' with
            | some (lhs, rhs) =>
                if Bounds.isBit f c' && Bounds.totalB f lhs && Bounds.totalB f rhs &&
                    hasImply imp c' lhs rhs then c'
                else .select c' a' b'
            | none => .select c' a' b'
      else .select c' a' b'
  | .hash xs => .hash (rwExprList D f imp xs)
  | .phash h al xs => .phash h al (rwExprList D f imp xs)
  | .divmod q bits a => .divmod q bits (rwExpr D f imp a)
  | .disclose a => .disclose (rwExpr D f imp a)
  | e => e

/-- Rewrite expressions in a list. -/
def rwExprList (D : Defs) (f : Bounds.UB) (imp : Implies) : List Expr → List Expr
  | [] => []
  | x :: xs => rwExpr D f imp x :: rwExprList D f imp xs
end

/-- Match `(select g x s) + (neg s)` where `s` resolves to `select g y 0` with `y` total. -/
def matchDoublePair (D : Defs) (f : Bounds.UB) (p1 p2 : Expr) : Option Expr :=
  match D.resolve p1, D.resolve p2 with
  | .select g x s, .neg s' =>
      if s == s' || D.resolve s == D.resolve s' then
        match D.resolve s with
        | .select g' y (.const k0) =>
            if g' == g && Fr.ofInt k0 == 0 && Bounds.totalB f y then
              some (.add (.select g x y) (.neg y))
            else none
        | _ => none
      else none
  | _, _ => none

/-- Simplify double-guarded zero difference constraints `(select g x (select g y 0)) - (select g y 0) == 0`. -/
def rwDoubleGuarded (D : Defs) (f : Bounds.UB) (e : Expr) : Expr :=
  match D.resolve e with
  | .add p1 p2 =>
      match matchDoublePair D f p1 p2 with
      | some e' => e'
      | none =>
          match matchDoublePair D f p2 p1 with
          | some e' => e'
          | none => e
  | _ => e

/-- Rewrite expression `e`, keeping it unchanged if either `e` or the result mentions any of `rs`. -/
def rwSafe (D : Defs) (f : Bounds.UB) (imp : Implies) (rs : List Var) (e : Expr) : Expr :=
  let e' := rwExpr D f imp e
  if e.vars.all (!rs.contains ·) && e'.vars.all (!rs.contains ·) then e' else e

/-- Rewrite non-`popeq` Impact instruction operands safely with respect to read variables `rs`. -/
def rwOp (D : Defs) (f : Bounds.UB) (imp : Implies) (rs : List Var) : Impact.Op Expr → Impact.Op Expr
  | .popeq c a r => .popeq c a r
  | op => op.map (rwSafe D f imp rs)

/-- Check whether `e` is known to evaluate to `0` whenever `g = 1`. -/
def impliedZeroAux : Nat → Defs → Implies → Expr → Expr → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, D, imp, g, e =>
      match e with
      | .const k => Fr.ofInt k == 0
      | .add a b =>
          (match matchNegPair D a b with
           | some (x, y) => x == y || hasImply imp g x y
           | none => false) ||
          (match matchNegPair D b a with
           | some (x, y) => x == y || hasImply imp g x y
           | none => false)
      | .mul a b => impliedZeroAux fuel D imp g a || impliedZeroAux fuel D imp g b
      | .var v =>
          match D.resolve (.var v) with
          | .var _ => false
          | e' => impliedZeroAux fuel D imp g e'
      | _ => false

def impliedZero (D : Defs) (imp : Implies) (g e : Expr) : Bool :=
  impliedZeroAux 8 D imp g e

/-- Check whether `e` is known to evaluate to `0` whenever `g = 0`. -/
def impliedZeroNegAux : Nat → Defs → Implies → Expr → Expr → Bool
  | 0, _, _, _, _ => false
  | fuel + 1, D, imp, g, e =>
      match e with
      | .const k => Fr.ofInt k == 0
      | .add a b =>
          (match matchNegPair D a b with
           | some (x, y) => x == y || hasImplyNeg D imp g x y
           | none => false) ||
          (match matchNegPair D b a with
           | some (x, y) => x == y || hasImplyNeg D imp g x y
           | none => false)
      | .mul a b => impliedZeroNegAux fuel D imp g a || impliedZeroNegAux fuel D imp g b
      | .var v =>
          match D.resolve (.var v) with
          | .var _ => false
          | e' => impliedZeroNegAux fuel D imp g e'
      | _ => false

def impliedZeroNeg (D : Defs) (imp : Implies) (g e : Expr) : Bool :=
  impliedZeroNegAux 8 D imp g e

/-- Recognize a trivially satisfied zero constraint `0 = 0` or `a - a = 0` when `a` is total. -/
def isTautZero (f : Bounds.UB) : Expr → Bool
  | .const k => Fr.ofInt k == 0
  | .add a (.neg b) => a == b && Bounds.totalB f a
  | .add (.neg b) a => a == b && Bounds.totalB f a
  | _ => false

/-- Drop an outer zero-selecting `select` when the selected arm is implied zero under that guard polarity. -/
def rwZeroSel (D : Defs) (f : Bounds.UB) (imp : Implies) : Expr → Expr
  | .select g a b =>
      if Bounds.isBit f g && Bounds.totalB f g then
        if isZeroExpr D a && Bounds.totalB f b && impliedZero D imp g b then b
        else if isZeroExpr D b && Bounds.totalB f a && impliedZeroNeg D imp g a then a
        else .select g a b
      else .select g a b
  | e => e

/-- Rewrite one statement (`none` drops a tautological constraint) and advance `(D, f, imp)`. -/
def stepStmt (D : Defs) (f : Bounds.UB) (imp : Implies) (st : Stmt) :
    Option Stmt × Defs × Bounds.UB × Implies :=
  let st' : Option Stmt := match st with
    | .bind v hint e => some (.bind v hint (rwExpr D f imp e))
    | .assert cond msg => some (.assert (rwExpr D f imp cond) msg)
    | .constrain e r =>
        let e1 := rwExpr D f imp e
        match r with
        | .zero =>
            let e2 := rwZeroSel D f imp (rwDoubleGuarded D f e1)
            if isTautZero f e2 then none else some (.constrain e2 .zero)
        | _ => some (.constrain e1 r)
    | .ledger g rs ops =>
        let g' := rwExpr D f imp g
        let ops' := ops.map (rwOp D f imp rs)
        let ops'' := if (IR.ledgerProblem rs ops').isNone then ops' else ops
        some (.ledger g' rs ops'')
    | s => some s
  let stAdv := st'.getD st
  let D' := D.after stAdv
  let f' := (Bounds.stmt f st).2
  let imp' := extractFacts D st ++ forgetImplies st.binds imp
  (st', D', f', imp')

/-- Rewrite a list of statements, returning rewritten outputs state as well. -/
def go : Defs → Bounds.UB → Implies → List Stmt → List Stmt × Defs × Bounds.UB × Implies
  | D, f, imp, [] => ([], D, f, imp)
  | D, f, imp, s :: rest =>
      let (sOpt, D', f', imp') := stepStmt D f imp s
      let (rest', Dend, fend, impEnd) := go D' f' imp' rest
      let body' := match sOpt with | some s' => s' :: rest' | none => rest'
      (body', Dend, fend, impEnd)

end GuardImply

/-- Fold guard-implied equalities and simplify double-guarded difference constraints
    (`--O3`, `Pass.Sound`, `Pass.KeepsLedger`). -/
def Circuit.guardImply (c : Circuit) : Circuit :=
  let (body', Dend, fend, impEnd) := GuardImply.go [] (Bounds.init c.inputs []) [] c.body.toList
  { c with body := body'.toArray,
           outputs := c.mapNativeOutputs (GuardImply.rwExpr Dend fend impEnd) }

end Damp.IR
