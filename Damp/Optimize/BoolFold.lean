/-
Boolean 0/1 constraint folding and known-bit equality normalization (`--O3`, `Pass.Sound`, `Pass.KeepsLedger`).

1. Statement-level collapse on `.constrain e .zero`:
   * `select (eq x 0) 0 (x - 1) == 0` → `constrain x .bool`
   * `select (eq x 1) 0 x == 0`       → `constrain x .bool`
   * `mul x (x - 1) == 0`             → `constrain x .bool`
   When collapsed, `Bounds.UB` immediately records `Bounds.isBit` for `x`.

2. Expression-level normalization when `Bounds.isBit f x`:
   * `eq x 1` / `eq 1 x` → `x`
   * `eq x 0` / `eq 0 x` → `select x 0 1`
   * `select (select c0 0 1) a b` → `c0` (when `a = 0, b = 1`) or `select c0 b a`
   * `select (eq c0 0) a b`       → `c0` (when `a = 0, b = 1`) or `select c0 b a`
   * `select (eq c0 1) a b`       → `select c0 0 1` (when `a = 0, b = 1`) or `select c0 a b`
   Resolving conditions through `Defs` handles comparisons and negations bound
   before `constrain x .bool` was discovered.
-/
import Damp.Optimize.Bounds
import Damp.Optimize.MergeChecks
import Damp.Optimize.AssertZero

namespace Damp.IR

namespace BoolFold

/-- Whether `k : Int` represents `-1` in `Fr`. -/
def isNegOneInt (k : Int) : Bool :=
  Fr.ofInt k == -(1 : Fr)

/-- Recognize `x + (-1)` or `(-1) + x` modulo `Defs`. -/
def asSubOne? (D : Defs) (e : Expr) : Option Expr :=
  match D.resolve e with
  | .add a (.const k) => if isNegOneInt k then some a else none
  | .add (.const k) a => if isNegOneInt k then some a else none
  | _ => none

/-- Recognize `eq x k` or `eq k x` modulo `Defs` for constant `k`. -/
def asEqConst? (D : Defs) (e : Expr) (target : Fr) : Option Expr :=
  match D.resolve e with
  | .eq a (.const k) => if Fr.ofInt k == target then some a else none
  | .eq (.const k) a => if Fr.ofInt k == target then some a else none
  | _ => none

/-- Recognize `add s (const (-1))` from `select (eq x 0) 1 x`. -/
def matchAddBool01 (D : Defs) (s : Expr) (k : Int) : Option Expr :=
  if !isNegOneInt k then none
  else match D.resolve s with
  | .select c (.const k1) d =>
      if Fr.ofInt k1 != 1 then none
      else match asEqConst? D c 0 with
      | some x => if d == x || D.resolve d == D.resolve x then some x else none
      | none => none
  | _ => none

/-- Recognize a boolean-01 constraint `.constrain e .zero` equivalent to `.constrain x .bool`. -/
def matchBool01 (D : Defs) (e : Expr) : Option Expr :=
  match D.resolve e with
  | .select c (.const k0) d =>
      if Fr.ofInt k0 != 0 then none
      else match asEqConst? D c 0, asSubOne? D d with
      | some x, some x' => if x == x' then some x else none
      | _, _ =>
          match asEqConst? D c 1 with
          | some x => if d == x then some x else none
          | none => none
  | .add a (.const k) => matchAddBool01 D a k
  | .add (.const k) b => matchAddBool01 D b k
  | _ => none

/-- Simplify `eq a b` using known-bit bounds. -/
def rwEq (f : Bounds.UB) (a b : Expr) : Expr :=
  match b with
  | .const k =>
      if Bounds.isBit f a then
        if Fr.ofInt k == 1 then a
        else if Fr.ofInt k == 0 then .select a (.const 0) (.const 1)
        else .eq a b
      else .eq a b
  | _ =>
      match a with
      | .const k =>
          if Bounds.isBit f b then
            if Fr.ofInt k == 1 then b
            else if Fr.ofInt k == 0 then .select b (.const 0) (.const 1)
            else .eq a b
          else .eq a b
      | _ => .eq a b

/-- Simplify `select c a b` against a condition resolving to negation or bit comparison. -/
def rwSelectCore (c0 : Expr) (neg : Bool) (a b : Expr) : Expr :=
  if neg then
    if a == .const 0 && b == .const 1 then c0 else .select c0 b a
  else
    .select c0 a b

/-- Factor a shared operand out of `select c (mk x1 x2) (mk y1 y2)` for commutative `mk`. -/
def factorCommOp (c : Expr) (mk : Expr → Expr → Expr) (x1 x2 y1 y2 fallback : Expr) : Expr :=
  if x2 == y2 then mk (.select c x1 y1) x2
  else if x1 == y1 then mk x1 (.select c x2 y2)
  else if x1 == y2 then mk (.select c x2 y1) x1
  else if x2 == y1 then mk (.select c x1 y2) x2
  else fallback

/-- Unconditionally factor matching outer operations (`neg`, `add`, `mul`, `eq`) out of `select`. -/
def factorSelect (c a b : Expr) : Expr :=
  match a, b with
  | .neg x, .neg y => .neg (.select c x y)
  | .add x1 x2, .add y1 y2 => factorCommOp c .add x1 x2 y1 y2 (.select c a b)
  | .mul x1 x2, .mul y1 y2 => factorCommOp c .mul x1 x2 y1 y2 (.select c a b)
  | .eq x1 x2, .eq y1 y2 => factorCommOp c .eq x1 x2 y1 y2 (.select c a b)
  | _, _ => .select c a b

/-- Factor a resulting `select` if it has `.select c a b` at top level. -/
def factorResult : Expr → Expr
  | .select c a b => factorSelect c a b
  | e => e

/-- Check whether `e` directly is a negation/comparison of a known bit. -/
def matchCondExpr? (f : Bounds.UB) : Expr → Option (Expr × Bool)
  | .select c0 a b =>
      if a == .const 0 && b == .const 1 && Bounds.isBit f c0 then some (c0, true) else none
  | .eq x (.const k) =>
      if Bounds.isBit f x then
        if Fr.ofInt k == 0 then some (x, true)
        else if Fr.ofInt k == 1 then some (x, false)
        else none
      else none
  | .eq (.const k) x =>
      if Bounds.isBit f x then
        if Fr.ofInt k == 0 then some (x, true)
        else if Fr.ofInt k == 1 then some (x, false)
        else none
      else none
  | _ => none

/-- Collapse nested `select` true arm when outer condition `c` is a known bit. -/
def collapseTrue (D : Defs) (f : Bounds.UB) (c a : Expr) : Expr :=
  if Bounds.isBit f c then
    match D.resolve a with
    | .select c2 t2 e2 =>
        if (c == c2 || D.resolve c == D.resolve c2) && Bounds.totalB f e2 then t2
        else if (D.isNot c c2 || D.isNot c2 c) && Bounds.totalB f t2 then e2
        else a
    | _ => a
  else a

/-- Collapse nested `select` false arm when outer condition `c` is a known bit. -/
def collapseFalse (D : Defs) (f : Bounds.UB) (c b : Expr) : Expr :=
  if Bounds.isBit f c then
    match D.resolve b with
    | .select c2 t2 e2 =>
        if (c == c2 || D.resolve c == D.resolve c2) && Bounds.totalB f t2 then e2
        else if (D.isNot c c2 || D.isNot c2 c) && Bounds.totalB f e2 then t2
        else b
    | _ => b
  else b

/-- Collapse `select (eq u v) a b → b` when `{D.resolve u, D.resolve v} = {D.resolve a, D.resolve b}`
    and `Bounds.totalB f a` ensures dropping `a`'s direct branch cannot mask an eval failure. -/
def matchEqSelect? (D : Defs) (f : Bounds.UB) (c a b : Expr) : Option Expr :=
  if !Bounds.totalB f a then none
  else
    match D.resolve c with
    | .eq u v =>
        let ru := D.resolve u
        let rv := D.resolve v
        let ra := D.resolve a
        let rb := D.resolve b
        if (ru == ra && rv == rb) || (ru == rb && rv == ra) then some b else none
    | _ => none

/-- Simplify `select c a b` against `eq u v`, nested selects, direct form, and `D.resolve c`. -/
def rwSelect (D : Defs) (f : Bounds.UB) (c a b : Expr) : Expr :=
  let a' := collapseTrue D f c a
  let b' := collapseFalse D f c b
  match matchEqSelect? D f c a' b' with
  | some e => e
  | none =>
      match matchCondExpr? f c with
      | some (c0, neg) => factorResult (rwSelectCore c0 neg a' b')
      | none =>
          match matchCondExpr? f (D.resolve c) with
          | some (c0, neg) => factorResult (rwSelectCore c0 neg a' b')
          | none => factorSelect c a' b'

mutual
/-- Rewrite an expression bottom-up under `D` and `f`. -/
def rw (D : Defs) (f : Bounds.UB) : Expr → Expr
  | .add a b => .add (rw D f a) (rw D f b)
  | .mul a b => .mul (rw D f a) (rw D f b)
  | .neg a => .neg (rw D f a)
  | .lt bits a b => .lt bits (rw D f a) (rw D f b)
  | .eq a b => rwEq f (rw D f a) (rw D f b)
  | .select c a b => rwSelect D f (rw D f c) (rw D f a) (rw D f b)
  | .hash xs => .hash (rwList D f xs)
  | .phash h al xs => .phash h al (rwList D f xs)
  | .divmod q bits a => .divmod q bits (rw D f a)
  | .disclose a => .disclose (rw D f a)
  | e => e

def rwList (D : Defs) (f : Bounds.UB) : List Expr → List Expr
  | [] => []
  | x :: xs => rw D f x :: rwList D f xs
end

/-- Drop entries of `D` that bind or reference any variable in `rs`. -/
def forgetDefs (rs : List Var) (D : Defs) : Defs :=
  D.filter fun (v, e) => !rs.contains v && e.vars.all (!rs.contains ·)

/-- Drop bounds of `f` for any variable in `rs`. -/
def forgetUB (rs : List Var) (f : Bounds.UB) : Bounds.UB :=
  f.filter fun (v, _) => !rs.contains v

/-- Rewrite one Impact instruction's input expressions, leaving `.popeq` results untouched. -/
def rwOp (D : Defs) (f : Bounds.UB) : Impact.Op Expr → Impact.Op Expr
  | .popeq c al r => .popeq c al r
  | op => op.map (rw D f)

/-- Convert an equality-disjunction tree `((eq a b) || ...)` into a product of `eqDiff`s. -/
def orEqDiff? (D : Defs) : Nat → Expr → Option Expr
  | 0, _ => none
  | fuel + 1, e =>
      match D.resolve e with
      | .eq a b => some (eqDiff a b)
      | .select lhs (.const k) rhs =>
          if Fr.ofInt k == 1 then do
            let d1 ← orEqDiff? D fuel lhs
            let d2 ← orEqDiff? D fuel rhs
            pure (.mul d1 d2)
          else none
      | _ => none

private def hasOrSelect (D : Defs) (e : Expr) : Bool :=
  match D.resolve e with
  | .select _ _ _ => true
  | _ => false

/-- Lower an `.assert` condition of a (possibly guarded) disjunction of equalities
    into an equivalent `.constrain e' .zero` constraint expression. -/
def matchOrEq (D : Defs) (f : Bounds.UB) (c : Expr) : Option Expr :=
  match D.resolve c with
  | .select lhs (.const k) rhs =>
      if Fr.ofInt k == 1 then
        match orEqDiff? D 6 lhs, orEqDiff? D 6 rhs with
        | some d1, some d2 => some (.mul d1 d2)
        | _, some prod =>
            if hasOrSelect D rhs then some (.select lhs (.const 0) prod) else none
        | _, _ => none
      else none
  | .select g body (.const k) =>
      if Fr.ofInt k == 1 && hasOrSelect D body then
        match orEqDiff? D 6 body with
        | some prod => some (if Bounds.isBit f g then .mul g prod else .select g prod (.const 0))
        | none => none
      else none
  | _ => none

/-- Recognize `.select x (.const 0) (.const 1)` through `D.resolve`, returning `x`. -/
def asNotExpr? (D : Defs) (t : Expr) : Option Expr :=
  match D.resolve t with
  | .select x (.const k0) (.const k1) =>
      if Fr.ofInt k0 == 0 && Fr.ofInt k1 == 1 then some x else none
  | _ => none

/-- Recognize guarded negated-bit constraints `select g 0 (select x 0 1) = 0` or
    `select g (select x 0 1) 0 = 0` for bit-bounded `g, x`, collapsing to
    `.assert (select g 1 x)` / `.assert (select g x 1)`. -/
def matchGuardedNotZero (D : Defs) (f : Bounds.UB) (e : Expr) : Option Expr :=
  match D.resolve e with
  | .select g (.const k) t =>
      if Fr.ofInt k == 0 then
        match asNotExpr? D t with
        | some x => if Bounds.isBit f g && Bounds.isBit f x then some (.select g (.const 1) x) else none
        | none => none
      else none
  | .select g t (.const k) =>
      if Fr.ofInt k == 0 then
        match asNotExpr? D t with
        | some x => if Bounds.isBit f g && Bounds.isBit f x then some (.select g x (.const 1)) else none
        | none => none
      else none
  | _ => none

/-- Rewrite one statement, collapsing boolean-01 constraints, lowering `or_eq` assertions,
    and normalizing expressions. Witness statements are untouched; ledger statements
    normalize guard and non-popeq ops if the result stays ledger-well-formed. Typed
    statements are kept as they are. -/
def stmt (D : Defs) (f : Bounds.UB) (st : Stmt) : Stmt × Defs × Bounds.UB :=
  match st with
  | .constrain e .zero =>
      match matchBool01 D e with
      | some x =>
          let st' := Stmt.constrain (rw D f x) .bool
          (st', D.after st', (Bounds.stmt f st').2)
      | none =>
          match matchGuardedNotZero D f e with
          | some c' =>
              let st' := Stmt.assert (rw D f c') ""
              (st', D.after st, (Bounds.stmt f st).2)
          | none =>
              let st' := Stmt.constrain (rw D f e) .zero
              (st', D.after st, (Bounds.stmt f st).2)
  | .bind v hint e =>
      let st' := Stmt.bind v hint (rw D f e)
      (st', D.after st', (Bounds.stmt f st').2)
  | .assert c msg =>
      match matchOrEq D f c with
      | some e' => (.constrain (rw D f e') .zero, D.after st, (Bounds.stmt f st).2)
      | none => (.assert (rw D f c) msg, D.after st, (Bounds.stmt f st).2)
  | .constrain e r =>
      (.constrain (rw D f e) r, D.after st, (Bounds.stmt f st).2)
  | .ledger g rs ops =>
      let D' := forgetDefs rs D
      let f' := forgetUB rs f
      let g' := rw D f g
      let ops' := ops.map (rwOp D' f')
      let st' := if (IR.ledgerProblem rs ops').isNone then Stmt.ledger g' rs ops' else st
      (st', D.after st, (Bounds.stmt f st).2)
  | .witness g name args outs shape =>
      (.witness (rw D f g) name (args.map (rw D f)) outs shape, D.after st, (Bounds.stmt f st).2)
  | .bindVal .. | .constrainEq .. | .unpack .. | .witnessTyped .. | .ledgerTyped .. =>
      (st, D.after st, (Bounds.stmt f st).2)

/-- Rewrite a list of statements, returning final `Defs` and `Bounds.UB`. -/
def stmts (D : Defs) (f : Bounds.UB) : List Stmt → List Stmt × Defs × Bounds.UB
  | [] => ([], D, f)
  | s :: rest =>
      let (s', D', f') := stmt D f s
      let (rest', Dend, fend) := stmts D' f' rest
      (s' :: rest', Dend, fend)

end BoolFold

/-- Collapse boolean 0/1 checks and fold known-bit comparisons (`--O3`, `Pass.Sound`). -/
def Circuit.boolFold (c : Circuit) : Circuit :=
  let (body', Dend, fend) := BoolFold.stmts [] (Bounds.init c.inputs []) c.body.toList
  { c with body := body'.toArray, outputs := c.mapNativeOutputs (BoolFold.rw Dend fend) }

end Damp.IR
