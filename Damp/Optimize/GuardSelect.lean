/-
Guard-implied conditional simplification and complementary guarded equality merging
(`--O3`, `Pass.Sound`, `Pass.KeepsLedger`).

1. **`guardSimp`**: Inside a bit-guarded expression `mul b e` (`b` true),
   `select b e 0` (`b` true), or `select b 0 e` (`b` false), any linear
   subexpression `select c y z` (under `add` / `neg`) whose condition resolves
   to `b` and whose both arms are total simplifies directly to the active arm
   `y` (or `z`). When the guard is inactive, the total `y`/`z` preserves exact
   failure behavior while the outer guard zeros/discards the value.

2. **`mergeGuardedEq`**: Pairs of complementary guarded zero constraints
   (`mul g (a - c) = 0` / `select g (a - c) 0 = 0` with `select g 0 (a' - c') = 0`)
   sharing one side (`c = c'`, `a = a'`, etc.) with total guard and operands
   collapse into a single constraint `constrain ((select g tArm fArm) - common) zero`.
-/
import Damp.Optimize.Simplify
import Damp.Optimize.Bounds
import Damp.Optimize.MergeChecks

namespace Damp.IR

namespace GuardSelect

/-- Variables known to evaluate to `0` when a guard expression is `0` (`pos = true`)
    or `1` (`pos = false`). -/
abbrev GuardZero := List (Var × Expr × Bool)

/-! ## Sub-pass A: `guardSimp` -/

/-- Check whether variable `v` is recorded in `GZ` as zero when `g` is `0` (`pos = true`)
    or `1` (`pos = false`). -/
def checkGZ (D : Defs) (GZ : GuardZero) (g : Expr) (pos : Bool) (v : Var) : Bool :=
  GZ.any fun (w, g0, p0) =>
    w == v &&
      ((p0 == pos && D.resolve g0 == D.resolve g) ||
       (p0 != pos && (D.isNot g0 g || D.isNot g g0)))

/-- Inherit `GuardZero` facts for `v = select c 0 1` when `D.resolve c` tests `x == 0`. -/
def gzInherit (D : Defs) (kept : GuardZero) (v : Var) (c : Expr) : GuardZero :=
  match D.resolve c with
  | .eq (.var x) (.const k) | .eq (.const k) (.var x) =>
      if k == 0 then
        kept.filterMap fun (w, g0, p0) =>
          if w == x && !g0.vars.contains v then some (v, g0, p0) else none
      else []
  | _ => []

/-- Update `GuardZero` facts after executing `s`. Only a binding of a `select`
    adds facts: the circuit's `cond_select` forces its value. The results of a
    witness call or ledger read whose guard is 0 are 0 off-circuit, but the
    synthesized circuit ignores the guard of `private_input`/`public_input` and
    leaves those cells free, so no fact is recorded for them: removing the
    `select g v 0` that masks such a result would let the prover choose it. -/
def gzAfter (D : Defs) (GZ : GuardZero) (s : Stmt) : GuardZero :=
  let bs := s.binds
  let kept := GZ.filter fun (w, g, _) => !bs.contains w && g.vars.all (!bs.contains ·)
  let added := match s with
    | .bind v _ (.select c a b) =>
        let inherited := if a == .const 0 && b == .const 1 then gzInherit D kept v c else []
        let base :=
          if !c.vars.contains v then
            (if b == .const 0 then [(v, c, true)] else []) ++
            (if a == .const 0 then [(v, c, false)] else [])
          else []
        inherited ++ base
    | _ => []
  added ++ kept

/-- Whether `e` certainly evaluates to `some 0` whenever `g` is `0` (`pos = true`)
    or `1` (`pos = false`). -/
def exprZeroWhen (D : Defs) (f : Bounds.UB) (GZ : GuardZero) (g : Expr) (pos : Bool) : Expr → Bool
  | .const k => k == 0
  | .var v => checkGZ D GZ g pos v
  | .neg x | .disclose x => exprZeroWhen D f GZ g pos x
  | .add a b => exprZeroWhen D f GZ g pos a && exprZeroWhen D f GZ g pos b
  | .mul a b =>
      (exprZeroWhen D f GZ g pos a && Bounds.totalB f b) ||
      (exprZeroWhen D f GZ g pos b && Bounds.totalB f a)
  | .select d t e =>
      if e == .const 0 && Bounds.totalB f d && Bounds.totalB f t &&
          ((pos && D.resolve d == D.resolve g) || (!pos && (D.isNot d g || D.isNot g d))) then true
      else if t == .const 0 && Bounds.totalB f d && Bounds.totalB f e &&
          ((!pos && D.resolve d == D.resolve g) || (pos && (D.isNot d g || D.isNot g d))) then true
      else if t == .const 0 && e == .const 1 then
        match D.resolve d with
        | .eq (.var x) (.const k) | .eq (.const k) (.var x) => k == 0 && checkGZ D GZ g pos x
        | _ => false
      else
        Bounds.isBit f d && Bounds.totalB f d &&
          exprZeroWhen D f GZ g pos t && exprZeroWhen D f GZ g pos e
  | _ => false

mutual
/-- Replace `select c y z` under arithmetic, boolean, `disclose`, `divmod`, `hash`, or unrelated
    `select` expressions whose condition resolves to `b` with `y` (`pos = true`) or `z`
    (`pos = false`), provided `y` and `z` are `Bounds.totalB f`. -/
def assumeBit (D : Defs) (f : Bounds.UB) (b : Expr) (pos : Bool) : Expr → Expr
  | .add x y => .add (assumeBit D f b pos x) (assumeBit D f b pos y)
  | .mul x y => .mul (assumeBit D f b pos x) (assumeBit D f b pos y)
  | .neg x => .neg (assumeBit D f b pos x)
  | .eq x y => .eq (assumeBit D f b pos x) (assumeBit D f b pos y)
  | .disclose x => .disclose (assumeBit D f b pos x)
  | .divmod q bits x => .divmod q bits (assumeBit D f b pos x)
  | .hash xs => .hash (assumeBitList D f b pos xs)
  | .select c y z =>
      if D.resolve c == D.resolve b && Bounds.totalB f y && Bounds.totalB f z then
        if pos then y else z
      else
        let c' := match c with | .eq _ _ => assumeBit D f b pos c | _ => c
        .select c' (assumeBit D f b pos y) (assumeBit D f b pos z)
  | e =>
      match D.resolve e with
      | .select c y z =>
          if D.resolve c == D.resolve b && Bounds.totalB f y && Bounds.totalB f z then
            if pos then y else z
          else e
      | _ => e

/-- Map `assumeBit` across an argument list. -/
def assumeBitList (D : Defs) (f : Bounds.UB) (b : Expr) (pos : Bool) : List Expr → List Expr
  | [] => []
  | e :: es => assumeBit D f b pos e :: assumeBitList D f b pos es
end

mutual
/-- Simplify guard-implied conditionals and guard-zero selects bottom-up inside an expression. -/
def rwGuard (D : Defs) (f : Bounds.UB) (GZ : GuardZero) : Expr → Expr
  | .add a b => .add (rwGuard D f GZ a) (rwGuard D f GZ b)
  | .mul a b =>
      let a' := rwGuard D f GZ a
      let b' := rwGuard D f GZ b
      if Bounds.isBit f a' then .mul a' (assumeBit D f a' true b')
      else if Bounds.isBit f b' then .mul (assumeBit D f b' true a') b'
      else .mul a' b'
  | .neg a => .neg (rwGuard D f GZ a)
  | .lt bits a b => .lt bits (rwGuard D f GZ a) (rwGuard D f GZ b)
  | .eq a b => .eq (rwGuard D f GZ a) (rwGuard D f GZ b)
  | .select c a b =>
      let c' := rwGuard D f GZ c
      let a' := rwGuard D f GZ a
      let b' := rwGuard D f GZ b
      if b' == .const 0 && Bounds.isBit f c' && Bounds.totalB f c' && exprZeroWhen D f GZ c' true a' then
        a'
      else if a' == .const 0 && Bounds.isBit f c' && Bounds.totalB f c' && exprZeroWhen D f GZ c' false b' then
        b'
      else if Bounds.isBit f c' then
        .select c' (assumeBit D f c' true a') (assumeBit D f c' false b')
      else .select c' a' b'
  | .hash xs => .hash (rwGuardList D f GZ xs)
  | .phash h al xs => .phash h al (rwGuardList D f GZ xs)
  | .divmod q bits a => .divmod q bits (rwGuard D f GZ a)
  | .disclose a => .disclose (rwGuard D f GZ a)
  | e => e

def rwGuardList (D : Defs) (f : Bounds.UB) (GZ : GuardZero) : List Expr → List Expr
  | [] => []
  | x :: xs => rwGuard D f GZ x :: rwGuardList D f GZ xs
end

mutual
/-- Inline single-step bit-select bindings `v := select (var b) (const c1) (const c2)`
    inside witness argument expressions so unused negated-bit bindings prune cleanly. -/
def inlineBitSel (D : Defs) : Expr → Expr
  | .var v =>
      match D.lookup v with
      | some e@(.select (.var _) (.const _) (.const _)) => e
      | _ => .var v
  | .add a b => .add (inlineBitSel D a) (inlineBitSel D b)
  | .mul a b => .mul (inlineBitSel D a) (inlineBitSel D b)
  | .neg a => .neg (inlineBitSel D a)
  | .lt bits a b => .lt bits (inlineBitSel D a) (inlineBitSel D b)
  | .eq a b => .eq (inlineBitSel D a) (inlineBitSel D b)
  | .select c a b => .select (inlineBitSel D c) (inlineBitSel D a) (inlineBitSel D b)
  | .hash xs => .hash (inlineBitSelList D xs)
  | .phash h al xs => .phash h al (inlineBitSelList D xs)
  | .divmod q bits a => .divmod q bits (inlineBitSel D a)
  | .disclose a => .disclose (inlineBitSel D a)
  | e => e
def inlineBitSelList (D : Defs) : List Expr → List Expr
  | [] => []
  | x :: xs => inlineBitSel D x :: inlineBitSelList D xs
end

/-- Simplify one witness argument under its guard `g` (which is `1` whenever `args` is evaluated),
    inlining single-step bit-select bindings so dead bit bindings prune downstream. -/
def rwWitnessArg (D : Defs) (f : Bounds.UB) (GZ : GuardZero) (g a : Expr) : Expr :=
  let a0 := inlineBitSel D a
  let a1 := rwGuard D f GZ a0
  if Bounds.isBit f g then
    let a2 := assumeBit D f g true a1
    match D.resolve g with
    | .select b (.const 0) (.const 1) =>
        if Bounds.isBit f b && Bounds.totalB f b then assumeBit D f b false a2 else a2
    | _ => a2
  else a1

/-- Rewrite one statement with `rwGuard`, normalizing witness guards/args and leaving ledger statements untouched. -/
def simpStmt (D : Defs) (f : Bounds.UB) (GZ : GuardZero) (st : Stmt) : Stmt × Defs × Bounds.UB × GuardZero :=
  let D' := D.after st
  let f' := (Bounds.stmt f st).2
  let GZ' := gzAfter D GZ st
  match st with
  | .bind v hint e => (.bind v hint (rwGuard D f GZ e), D', f', GZ')
  | .assert c msg => (.assert (rwGuard D f GZ c) msg, D', f', GZ')
  | .constrain e r => (.constrain (rwGuard D f GZ e) r, D', f', GZ')
  | .witness g name args outs shape =>
      let g' := rwGuard D f GZ g
      (.witness g' name (args.map (rwWitnessArg D f GZ g')) outs shape, D', f', GZ')
  | s => (s, D', f', GZ')

/-- Rewrite a list of statements with `guardSimp`. -/
def simpStmts (D : Defs) (f : Bounds.UB) (GZ : GuardZero) : List Stmt → List Stmt × Defs × Bounds.UB × GuardZero
  | [] => ([], D, f, GZ)
  | s :: rest =>
      let (s', D', f', GZ') := simpStmt D f GZ s
      let (rest', Dend, fend, GZend) := simpStmts D' f' GZ' rest
      (s' :: rest', Dend, fend, GZend)

/-- Guard-implied conditional simplification (`guardSimp`). -/
def guardSimp (c : Circuit) : Circuit :=
  let (body', Dend, fend, GZend) := simpStmts [] (Bounds.init c.inputs []) [] c.body.toList
  { c with body := body'.toArray, outputs := c.mapNativeOutputs (rwGuard Dend fend GZend) }

/-! ## Sub-pass B: `mergeGuardedEq` -/

/-- Raw difference patterns `(a, .inl c)` for `a - c` and `(a, .inr k)` for `a + k`. -/
def matchDiff : Expr → Option (Expr × Sum Expr Int)
  | .add a (.neg c) => some (a, .inl c)
  | .add (.neg c) a => some (a, .inl c)
  | .add a (.const k) => some (a, .inr k)
  | .add (.const k) a => some (a, .inr k)
  | _ => none

/-- Convert the right-hand side of `matchDiff` into an expression representing `c` in `a - c`. -/
def diffRhs : Sum Expr Int → Expr
  | .inl c => c
  | .inr k => canon (- Fr.ofInt k)

/-- Decompose a zero-checked difference `a - c` into `(a, c)` without requiring totality. -/
def asDiffRaw (D : Defs) (e : Expr) : Option (Expr × Expr) :=
  (matchDiff (D.resolve e)).map fun (a, rhs) => (a, diffRhs rhs)

/-- Decompose a zero-checked difference `a - c` into total `(a, c)` where
    `e = 0 ↔ a = c`. -/
def asDiff (D : Defs) (f : Bounds.UB) (e : Expr) : Option (Expr × Expr) :=
  match matchDiff (D.resolve e) with
  | some (a, .inl c) => if Bounds.totalB f a && Bounds.totalB f c then some (a, c) else none
  | some (a, .inr k) => if Bounds.totalB f a then some (a, canon (- Fr.ofInt k)) else none
  | none => none

/-- Extract `(guard, activeWhenOne, diff)` from a guarded zero-constraint, ensuring
    `guard` is `Bounds.isBit f` and `Bounds.totalB f`. -/
def asGuardedEqShape (D : Defs) (f : Bounds.UB) : Stmt → Option (Expr × Bool × Expr)
  | .constrain e .zero =>
      match D.resolve e with
      | .mul g d =>
          if Bounds.isBit f g && Bounds.totalB f g then some (g, true, d)
          else if Bounds.isBit f d && Bounds.totalB f d then some (d, true, g)
          else none
      | .select g d (.const 0) =>
          if Bounds.isBit f g && Bounds.totalB f g then some (g, true, d) else none
      | .select g (.const 0) d =>
          if Bounds.isBit f g && Bounds.totalB f g then some (g, false, d) else none
      | _ => none
  | _ => none

/-- Match one select-arm equality `.select g aSel bSel == other`. -/
def asSelectDiffArm (D : Defs) (f : Bounds.UB) (raw : Bool) (g aSel bSel other : Expr) :
    Option (Bool × Expr × Expr) :=
  if Bounds.isBit f g && Bounds.totalB f g then
    if (bSel == other || D.resolve bSel == D.resolve other) &&
        (raw || (Bounds.totalB f aSel && Bounds.totalB f other)) then
      some (true, aSel, other)
    else if (aSel == other || D.resolve aSel == D.resolve other) &&
        (raw || (Bounds.totalB f bSel && Bounds.totalB f other)) then
      some (false, bSel, other)
    else none
  else none

/-- Match both sides being selects on the same bit guard `g` sharing one arm. -/
def asSelectDiffBoth (D : Defs) (f : Bounds.UB) (raw : Bool) (e₁ e₂ : Expr) :
    Option (Expr × Bool × Expr × Expr) :=
  match D.resolve e₁, D.resolve e₂ with
  | .select g₁ a₁ b₁, .select g₂ a₂ b₂ =>
      if D.resolve g₁ == D.resolve g₂ && Bounds.isBit f g₁ && Bounds.totalB f g₁ then
        if b₁ == b₂ && Bounds.totalB f b₁ && (raw || (Bounds.totalB f a₁ && Bounds.totalB f a₂)) then
          some (g₁, true, a₁, a₂)
        else if a₁ == a₂ && Bounds.totalB f a₁ && (raw || (Bounds.totalB f b₁ && Bounds.totalB f b₂)) then
          some (g₁, false, b₁, b₂)
        else none
      else none
  | _, _ => none

/-- Recognize `.constrain (e₁ - e₂) .zero` where `e₁`/`e₂` are guarded selects sharing one arm. -/
def asSelectDiffEq (D : Defs) (f : Bounds.UB) (raw : Bool) : Stmt → Option (Expr × Bool × Expr × Expr)
  | .constrain e .zero => do
      let (e₁, e₂) ← asDiffRaw D e
      asSelectDiffBoth D f raw e₁ e₂ <|>
        (match D.resolve e₁ with
         | .select g₁ a₁ b₁ => (asSelectDiffArm D f raw g₁ a₁ b₁ e₂).map fun (pos, x, y) => (g₁, pos, x, y)
         | _ => none) <|>
        (match D.resolve e₂ with
         | .select g₂ a₂ b₂ => (asSelectDiffArm D f raw g₂ a₂ b₂ e₁).map fun (pos, x, y) => (g₂, pos, y, x)
         | _ => none)
  | _ => none

/-- Classify a guarded equality zero-constraint `(guard, activeWhenOne, lhs, rhs)`,
    allowing non-total operands when `raw = true`. -/
def asGuardedEqWith (D : Defs) (f : Bounds.UB) (raw : Bool) (s : Stmt) :
    Option (Expr × Bool × Expr × Expr) :=
  ((asGuardedEqShape D f s).bind fun (g, pos, d) =>
    (if raw then asDiffRaw D d else asDiff D f d).map fun (a, c) => (g, pos, a, c)) <|>
  asSelectDiffEq D f raw s

/-- Classify a guarded equality zero-constraint `(guard, activeWhenOne, lhs, rhs)`.
    Guarantees `guard` is `Bounds.isBit f` and `Bounds.totalB f`. -/
def asGuardedEq (D : Defs) (f : Bounds.UB) (s : Stmt) : Option (Expr × Bool × Expr × Expr) :=
  asGuardedEqWith D f false s

/-- Pick `(tArm, fArm, common)` when two equality pairs `(a1, c1)` and `(a2, c2)` share one side. -/
def sharedEqArms (pos1 : Bool) (a1 c1 a2 c2 : Expr) : Option (Expr × Expr × Expr) :=
  let mk := fun x1 x2 common =>
    let (tArm, fArm) := if pos1 then (x1, x2) else (x2, x1)
    some (tArm, fArm, common)
  if c1 == c2 then mk a1 a2 c1
  else if a1 == a2 then mk c1 c2 a1
  else if a1 == c2 then mk c1 a2 a1
  else if c1 == a2 then mk a1 c2 c1
  else none

/-- Try to merge two complementary guarded `eq` zero-constraints `mul g (eq a c) = 0` / `select`. -/
def mergeGuardedEqCmp (D : Defs) (f : Bounds.UB) (raw : Bool) (s t : Stmt) : Option Stmt := do
  let (g1, pos1, d1) ← asGuardedEqShape D f s
  let (g2, pos2, d2) ← asGuardedEqShape D f t
  if !(D.resolve g1 == D.resolve g2 && pos1 != pos2) then none
  else match D.resolve d1, D.resolve d2 with
  | .eq a1 c1, .eq a2 c2 =>
      if raw || (Bounds.totalB f a1 && Bounds.totalB f c1 && Bounds.totalB f a2 && Bounds.totalB f c2) then
        let (tArm, fArm, common) ← sharedEqArms pos1 a1 c1 a2 c2
        pure (.constrain (.eq (.select g1 tArm fArm) common) .zero)
      else none
  | _, _ => none

/-- Try to merge two complementary guarded equality constraints (`raw = true` permits
    non-total equality operands on local spans). -/
def mergeGuardedPairWith (D : Defs) (f : Bounds.UB) (raw : Bool) (s t : Stmt) : Option Stmt :=
  (do
    let (g1, pos1, a1, c1) ← asGuardedEqWith D f raw s
    let (g2, pos2, a2, c2) ← asGuardedEqWith D f raw t
    if !(D.resolve g1 == D.resolve g2 && pos1 != pos2) then none
    else if (a1 == a2 && c1 == c2) || (a1 == c2 && c1 == a2) then
      pure (.constrain (.add a1 (.neg c1)) .zero)
    else
      let (tArm, fArm, common) ← sharedEqArms pos1 a1 c1 a2 c2
      pure (.constrain (.add (.select g1 tArm fArm) (.neg common)) .zero)) <|>
  mergeGuardedEqCmp D f raw s t

/-- Normalize a constant difference `(a, c)` via `asDiffRaw D d`, checking equality up to orientation. -/
def sameDiffExpr (D : Defs) (a c d : Expr) : Bool :=
  match asDiffRaw D d with
  | some (a', c') => (a' == a && c' == c) || (a' == c && c' == a)
  | none => false

/-- Match `s` (`if g₁ == pos₁ then a₁ = c₁` at `D`) paired with `t` (`if g₂ == pos₂ then (x * y) = 0` at `Dt`)
    where one factor matches `(a₁, c₁)`, collapsing both into `constrain (matched * select g₁ 1 other) zero`. -/
def mergeGuardedEqMul (D Dt : Defs) (f : Bounds.UB) (bound : List Var) (s t : Stmt) : Option Stmt := do
  let (g1, pos1, a1, c1) ← asGuardedEqWith D f false s
  let (g2, pos2, d2) ← asGuardedEqShape Dt f t
  if !(D.resolve g1 == D.resolve g2 && pos1 != pos2) then none
  else
    match Dt.resolve d2 with
    | .mul x y =>
        let rx := Dt.resolve x
        let ry := Dt.resolve y
        let pair? : Option (Expr × Expr) :=
          if sameDiffExpr Dt a1 c1 x then some (rx, ry)
          else if sameDiffExpr Dt a1 c1 y then some (ry, rx)
          else none
        let (matched, other) ← pair?
        if !(Bounds.totalB f matched && Bounds.totalB f other &&
            (g2.vars ++ matched.vars ++ other.vars).all (fun v => !bound.contains v)) then
          none
        else
          let (tArm, fArm) := if pos1 then (.const 1, other) else (other, .const 1)
          pure (.constrain (.mul matched (.select g1 tArm fArm)) .zero)
    | _ => none

/-- Merge two complementary guarded constraints at `(D, Dt, f)` with intervening bound vars `bound`. -/
def mergePartnerAt (D Dt : Defs) (f : Bounds.UB) (bound : List Var) (s t : Stmt) : Option Stmt :=
  (if t.checkVars.all (fun v => !bound.contains v) then mergeGuardedPairWith D f true s t else none) <|>
  mergeGuardedEqMul D Dt f bound s t

/-- Try to merge two complementary guarded equality constraints. -/
def mergeGuardedPair (D : Defs) (f : Bounds.UB) (s t : Stmt) : Option Stmt :=
  mergeGuardedPairWith D f false s t

/-- Find a later partner for check `s`, threading `Dt` across intervening bindings. -/
def findPartner (D : Defs) (f : Bounds.UB) (s : Stmt) :
    Defs → List Var → List Stmt → Option (Stmt × List Stmt)
  | _, _, [] => none
  | Dt, bound, t :: ts =>
      let later := fun (_ : Unit) =>
        (findPartner D f s (Dt.after t) (bound ++ t.binds) ts).map fun r => (r.1, t :: r.2)
      match mergePartnerAt D Dt f bound s t with
      | some m => some (m, ts)
      | none => later ()

/-- Merge complementary guarded equality constraints across a list of statements. -/
def mergeGo : Nat → Defs → Bounds.UB → List Stmt → List Stmt
  | 0, _, _, l => l
  | _ + 1, _, _, [] => []
  | n + 1, D, f, s :: rest =>
      if s.isCheck then
        match findPartner D f s D [] rest with
        | some (m, rest') => m :: mergeGo n D f rest'
        | none => s :: mergeGo n D (Bounds.stmt f s).2 rest
      else s :: mergeGo n (D.after s) (Bounds.stmt f s).2 rest

/-- Complementary guarded equality merging (`mergeGuardedEq`). -/
def mergeGuardedEq (c : Circuit) : Circuit :=
  { c with body := (mergeGo c.body.size [] (Bounds.init c.inputs []) c.body.toList).toArray }

/-- Variables read by a statement. -/
def stmtReadVars : Stmt → List Var
  | .bind _ _ e | .assert e _ | .constrain e _ => e.vars
  | .witness g _ args _ _ => g.vars ++ (args.flatMap Expr.vars)
  | .ledger g _ ops =>
      g.vars ++ (ops.flatMap fun op =>
        ((op.mapM (m := StateM (List Var)) fun e => do modify (· ++ e.vars); pure e).run []).2)
  | .bindVal _ _ e | .unpack _ e _ => e.vars
  | .constrainEq a b => a.vars ++ b.vars
  | .witnessTyped g _ args _ _ => g.vars ++ (args.flatMap Expr.vars)
  | .ledgerTyped g _ ops =>
      g.vars ++ (ops.flatMap fun op =>
        ((op.mapM (m := StateM (List Var)) fun e => do modify (· ++ e.vars); pure e).run []).2)

private def recordUsedVar (acc : List Var × List Var) (v : Var) : List Var × List Var :=
  if acc.1.contains v then
    (acc.1, if acc.2.contains v then acc.2 else v :: acc.2)
  else (v :: acc.1, acc.2)

/-- Variables referenced more than once in `c.body` or `c.outputs`. -/
def multiUsedVars (c : Circuit) : List Var :=
  let s1 := c.body.foldl (fun acc st => (stmtReadVars st).foldl recordUsedVar acc) ([], [])
  let s2 := c.outputs.foldl (fun acc e => e.1.vars.foldl recordUsedVar acc) s1
  s2.2

def isMulMulti (D : Defs) (multi : List Var) (s : Stmt) (d : Expr) : Bool :=
  match s with
  | .constrain e .zero =>
      match D.resolve e with
      | .mul _ _ => match d with | .var v => multi.contains v | _ => false
      | _ => false
  | _ => false

/-- Whether `e` contains any hash node (`.hash` or `.phash`); an opaque `.zop` counts as one. -/
def hasHashExpr : Expr → Bool
  | .hash _ | .phash .. | .zop .. => true
  | .neg a | .disclose a | .divmod _ _ a => hasHashExpr a
  | .add a b | .mul a b | .lt _ a b | .eq a b => hasHashExpr a || hasHashExpr b
  | .select c a b => hasHashExpr c || hasHashExpr a || hasHashExpr b
  | .var _ | .const _ | .invalid _ => false

/-- Whether `e` or its resolved definition contains any hash node. -/
def hasHashResolved (D : Defs) (e : Expr) : Bool :=
  hasHashExpr e || hasHashExpr (D.resolve e)

/-- Rewrite a single remaining guarded equality `.constrain e .zero` (`mul` or `select`)
    on `a - c` or `a + k` (`a != c`) into `add (select g ...) (neg c / const k)`.
    When `skipHash` is true, skip rewriting when a resolved operand contains a hash. -/
def simpGuardedStmt (skipHash : Bool) (D : Defs) (f : Bounds.UB) (multi : List Var) (s : Stmt) : Option Stmt := do
  let (g, pos, d) ← asGuardedEqShape D f s
  if isMulMulti D multi s d then none
  else
    let (a, rhs) ← matchDiff (D.resolve d)
    match rhs with
    | .inl c =>
        if a == c then none
        else if skipHash && hasHashExpr c then
          if hasHashExpr a then none
          else
            let (tArm, fArm) := if pos then (c, a) else (a, c)
            some (.constrain (.add (.select g tArm fArm) (.neg a)) .zero)
        else
          let (tArm, fArm) := if pos then (a, c) else (c, a)
          some (.constrain (.add (.select g tArm fArm) (.neg c)) .zero)
    | .inr k =>
        let ck := canon (- Fr.ofInt k)
        if a == ck then none
        else
          let (tArm, fArm) := if pos then (a, ck) else (ck, a)
          some (.constrain (.add (.select g tArm fArm) (.const k)) .zero)

/-- Linearly simplify remaining single guarded equalities across `l`. -/
def simpGuardedGo (skipHash : Bool) (multi : List Var) : Defs → Bounds.UB → List Stmt → List Stmt
  | _, _, [] => []
  | D, f, s :: rest =>
      let s' := (simpGuardedStmt skipHash D f multi s).getD s
      s' :: simpGuardedGo skipHash multi (D.after s) (Bounds.stmt f s).2 rest

/-- Simplify remaining unmerged guarded equalities (`simpGuardedEq`). -/
def simpGuardedEq (skipHash : Bool) (c : Circuit) : Circuit :=
  let multi := multiUsedVars c
  { c with body := (simpGuardedGo skipHash multi [] (Bounds.init c.inputs []) c.body.toList).toArray }

end GuardSelect

/-- Guard-implied conditional simplification and complementary guarded equality merging (`--O3`). -/
def Circuit.guardSelect (c : Circuit) : Circuit :=
  GuardSelect.mergeGuardedEq (GuardSelect.guardSimp c)

/-- Single guarded equality simplification (`--O3 --ledger-opt`). -/
def Circuit.simpGuardedEq (c : Circuit) : Circuit :=
  GuardSelect.simpGuardedEq false c

/-- Single guarded equality simplification preserving hash operands (`--O3`). -/
def Circuit.simpGuardedEqNoHash (c : Circuit) : Circuit :=
  GuardSelect.simpGuardedEq true c

end Damp.IR