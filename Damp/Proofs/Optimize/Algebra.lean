/-
Soundness of `Circuit.algebra` (`Damp/Optimize/Algebra.lean`).

* The generic vehicle: rewriting every expression of a circuit with a function
  that preserves `Expr.eval` exactly leaves `Circuit.run` and `Exec.run`
  unchanged, not just their observable parts (`Circuit.mapExprs_run`,
  `Circuit.mapExprs_exec`), so it is a sound pass (`Circuit.mapExprs_sound`);
  and it keeps `checkLedger` (`Circuit.mapExprs_checkLedger`), whatever the
  function. The function may be chosen from the circuit's `typedVars`, and
  then has to preserve `Expr.eval` only where every other variable is native
  (`EvalPreservingOn`, `Circuit.mapExprs_soundOn`).
* The rewrite `Expr.algebra typed` preserves `Expr.eval` exactly where every
  variable outside `typed` is native (`Expr.algebra_eval`).
  Linear normalization is proved through a denotation of linear forms
  (`Algebra.D`): each operation on linear forms preserves it, and the rebuilt
  expression evaluates to it.

The field identities needed (commutativity, associativity, distributivity,
negation) are proved here from the definition of `Fr`, without `ring`.
-/
import Damp.Optimize.Algebra
import Damp.Proofs.Optimize.Sound

namespace Damp.IR.Algebra
open Damp.Zkir (Prims)

/-! ## Field identities -/

theorem fr_add_comm (a b : Fr) : a + b = b + a := by
  apply Fr.ext
  show (a.val + b.val) % Fr.modulus = (b.val + a.val) % Fr.modulus
  rw [Nat.add_comm]

theorem fr_mul_comm (a b : Fr) : a * b = b * a := by
  apply Fr.ext
  show (a.val * b.val) % Fr.modulus = (b.val * a.val) % Fr.modulus
  rw [Nat.mul_comm]

theorem fr_add_assoc (a b c : Fr) : a + b + c = a + (b + c) := by
  apply Fr.ext
  show ((a.val + b.val) % Fr.modulus + c.val) % Fr.modulus =
    (a.val + (b.val + c.val) % Fr.modulus) % Fr.modulus
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]

theorem fr_mul_assoc (a b c : Fr) : a * b * c = a * (b * c) := by
  apply Fr.ext
  show ((a.val * b.val) % Fr.modulus * c.val) % Fr.modulus =
    (a.val * ((b.val * c.val) % Fr.modulus)) % Fr.modulus
  rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]

theorem fr_mul_add (a b c : Fr) : a * (b + c) = a * b + a * c := by
  apply Fr.ext
  show (a.val * ((b.val + c.val) % Fr.modulus)) % Fr.modulus =
    ((a.val * b.val) % Fr.modulus + (a.val * c.val) % Fr.modulus) % Fr.modulus
  rw [Nat.mul_mod_mod, ← Nat.add_mod, Nat.mul_add]

theorem fr_add_mul (a b c : Fr) : (a + b) * c = a * c + b * c := by
  rw [fr_mul_comm, fr_mul_add, fr_mul_comm c a, fr_mul_comm c b]

theorem fr_add_left_comm (a b c : Fr) : a + (b + c) = b + (a + c) := by
  rw [← fr_add_assoc, fr_add_comm a b, fr_add_assoc]

theorem fr_add_neg (a : Fr) : a + -a = 0 := by
  apply Fr.ext
  show (a.val + (Fr.modulus - a.val) % Fr.modulus) % Fr.modulus = (0 : Fr).val
  rw [Nat.add_mod_mod, Fr.val_zero]
  have h := a.isLt
  rw [show a.val + (Fr.modulus - a.val) = Fr.modulus by omega, Nat.mod_self]

theorem fr_neg_add (a : Fr) : -a + a = 0 := by rw [fr_add_comm, fr_add_neg]

/-- An additive inverse is the negation. -/
theorem fr_eq_neg_of_add {b x : Fr} (h : b + x = 0) : b = -x := by
  calc b = b + (x + -x) := by rw [fr_add_neg, Fr.add_zero]
    _ = (b + x) + -x := by rw [fr_add_assoc]
    _ = -x := by rw [h, Fr.zero_add]

theorem fr_neg_one_add_one : (-1 : Fr) + 1 = 0 := by decide

theorem fr_neg_one_mul (x : Fr) : (-1 : Fr) * x = -x := by
  apply fr_eq_neg_of_add
  calc (-1 : Fr) * x + x = (-1) * x + 1 * x := by rw [Fr.one_mul]
    _ = ((-1) + 1) * x := by rw [fr_add_mul]
    _ = 0 := by rw [fr_neg_one_add_one, Fr.zero_mul]

theorem fr_neg_inj {x y : Fr} (h : -x = -y) : x = y := by
  rw [← Fr.neg_neg x, h, Fr.neg_neg]

/-- `x + a = b` exactly when `x = b - a`. -/
theorem fr_add_eq_iff (x a b : Fr) : x + a = b ↔ x = b - a := by
  show x + a = b ↔ x = b + -a
  constructor
  · intro h
    rw [← h, fr_add_assoc, fr_add_neg, Fr.add_zero]
  · intro h
    rw [h, fr_add_assoc, fr_neg_add, Fr.add_zero]

/-- With `k · i = 1`, `k · x = c` exactly when `x = i · c`. -/
theorem fr_mul_eq_iff {k i : Fr} (hk : k * i = 1) (x c : Fr) : k * x = c ↔ x = i * c := by
  constructor
  · intro h
    rw [← h, ← fr_mul_assoc, fr_mul_comm i k, hk, Fr.one_mul]
  · intro h
    rw [h, ← fr_mul_assoc, hk, Fr.one_mul]

/-! ## Option plumbing -/

theorem obind_some {α β : Type} (x : α) (f : α → Option β) : (some x).bind f = f x := rfl

/-! ## Linear forms: the denotation -/

section Lin
variable (p : Prims) (env : Env) {typed : List Var}

/-- `k + Σ c·a`: fails exactly when one of the atoms does. -/
def D (k : Fr) : List (Fr × Expr) → Option Fr
  | [] => some k
  | t :: ts => do
      let x ← t.2.eval p env
      let y ← D k ts
      pure (t.1 * x + y)

theorem D_nil (k : Fr) : D p env k [] = some k := rfl

theorem D_cons (k : Fr) (c : Fr) (a : Expr) (ts : List (Fr × Expr)) :
    D p env k ((c, a) :: ts) = (a.eval p env).bind fun x => (D p env k ts).bind fun y => some (c * x + y) := rfl

theorem D_shift (k k' : Fr) : ∀ ts : List (Fr × Expr), D p env (k + k') ts = (D p env k' ts).map (k + ·)
  | [] => rfl
  | (c, a) :: ts => by
      rw [D_cons, D_cons, D_shift k k' ts]
      cases a.eval p env <;> cases D p env k' ts <;> simp [fr_add_left_comm]

theorem D_append (k1 k2 : Fr) : ∀ ts1 ts2 : List (Fr × Expr),
    D p env (k1 + k2) (ts1 ++ ts2) =
      (D p env k1 ts1).bind fun y1 => (D p env k2 ts2).bind fun y2 => some (y1 + y2)
  | [], ts2 => by
      rw [List.nil_append, D_shift, D_nil]
      cases D p env k2 ts2 <;> rfl
  | (c, a) :: ts1, ts2 => by
      rw [List.cons_append, D_cons, D_cons, D_append k1 k2 ts1 ts2]
      cases a.eval p env <;> cases D p env k1 ts1 <;> cases D p env k2 ts2 <;> simp [fr_add_assoc]

/-- Terms with the same denotation can be swapped in front of others. -/
theorem D_prefix (k : Fr) {xs ys : List (Fr × Expr)} (h : ∀ k', D p env k' xs = D p env k' ys)
    (zs : List (Fr × Expr)) : D p env k (xs ++ zs) = D p env k (ys ++ zs) := by
  have h1 := D_append p env 0 k xs zs
  have h2 := D_append p env 0 k ys zs
  rw [Fr.zero_add] at h1 h2
  rw [h1, h2, h 0]

theorem D_scale (c k : Fr) : ∀ ts : List (Fr × Expr),
    D p env (c * k) (ts.map fun t => (c * t.1, t.2)) = (D p env k ts).map (c * ·)
  | [] => rfl
  | (d, a) :: ts => by
      rw [List.map_cons, D_cons, D_cons, D_scale c k ts]
      cases a.eval p env <;> cases D p env k ts <;> simp [fr_mul_add, fr_mul_assoc]

theorem D_snoc (k : Fr) (c : Fr) (a : Expr) : ∀ ts : List (Fr × Expr),
    D p env k (ts ++ [(c, a)]) = (a.eval p env).bind fun z => (D p env k ts).bind fun y => some (c * z + y)
  | [] => rfl
  | (c', a') :: ts => by
      rw [List.cons_append, D_cons, D_cons, D_snoc k c a ts]
      cases a.eval p env <;> cases a'.eval p env <;> cases D p env k ts <;> simp [fr_add_left_comm]

theorem D_insert (t : Fr × Expr) : ∀ (acc : List (Fr × Expr)) (k : Fr),
    D p env k (insertTerm t acc) = D p env k (acc ++ [t])
  | [], _ => rfl
  | (c', a') :: rest, k => by
      obtain ⟨c, a⟩ := t
      simp only [insertTerm]
      split
      · rename_i h
        have h' : a' = a := eq_of_beq h
        subst h'
        rw [List.cons_append, D_cons, D_cons, D_snoc]
        cases a'.eval p env <;> cases D p env k rest <;> simp [fr_add_mul, fr_add_assoc]
      · rw [List.cons_append, D_cons, D_cons, D_insert (c, a) rest k]

theorem D_combine (k : Fr) : ∀ (ts acc : List (Fr × Expr)),
    D p env k (combine acc ts) = D p env k (acc ++ ts)
  | [], acc => by simp [combine]
  | t :: ts, acc => by
      rw [combine, D_combine k ts, D_prefix p env k (D_insert p env t acc), List.append_assoc,
        List.singleton_append]

theorem D_filter (hn : Env.NativesExcept env typed) (k : Fr) :
    ∀ ts : List (Fr × Expr), D p env k (ts.filter (keepTerm typed)) = D p env k ts
  | [] => rfl
  | (c, a) :: ts => by
      rw [List.filter_cons]
      split
      · rw [D_cons, D_cons, D_filter hn k ts]
      · rename_i h
        have h' : c = 0 ∧ a.total [] typed = true := by simpa [keepTerm] using h
        obtain ⟨hc, ht⟩ := h'
        obtain ⟨x, hx⟩ := Expr.total_eval p env [] typed (boolsHold_nil env) hn a ht
        rw [D_cons, D_filter hn k ts, hx, hc]
        cases D p env k ts <;> simp [Fr.zero_mul, Fr.zero_add]

theorem term_eval (t : Fr × Expr) : (term t).eval p env = (t.2.eval p env).map (t.1 * ·) := by
  obtain ⟨c, a⟩ := t
  simp only [term]
  split
  · rename_i h; subst h
    cases a.eval p env <;> simp [Fr.one_mul]
  · split
    · rename_i _ h; subst h
      simp only [Expr.eval_neg]
      cases a.eval p env <;> simp [fr_neg_one_mul]
    · simp only [Expr.eval_mul, canon_eval]
      cases a.eval p env <;> simp

theorem sumTerms_eval : ∀ ts : List (Fr × Expr), (sumTerms ts).eval p env = D p env 0 ts
  | [] => rfl
  | [t] => by
      rw [sumTerms, term_eval]
      obtain ⟨c, a⟩ := t
      rw [D_cons, D_nil]
      cases a.eval p env <;> simp [Fr.add_zero]
  | t :: t' :: ts => by
      show Expr.eval p env (.add (term t) (sumTerms (t' :: ts))) = _
      rw [Expr.eval_add, term_eval, sumTerms_eval (t' :: ts)]
      obtain ⟨c, a⟩ := t
      rw [D_cons p env 0 c a (t' :: ts)]
      cases a.eval p env <;> cases D p env 0 (t' :: ts) <;> simp

theorem mkSum_eval (ts : List (Fr × Expr)) (k : Fr) : (mkSum ts k).eval p env = D p env k ts := by
  simp only [mkSum]
  split
  · rename_i h
    rw [List.isEmpty_iff] at h
    subst h
    exact canon_eval p env k
  · split
    · rename_i _ h; subst h; exact sumTerms_eval p env ts
    · have h := D_shift p env k 0 ts
      rw [Fr.add_zero] at h
      rw [h, Expr.eval_add, sumTerms_eval, canon_eval]
      cases D p env 0 ts <;> simp [fr_add_comm]

theorem Lin.rebuild_eval (hn : Env.NativesExcept env typed) (L : Lin) :
    (L.rebuild typed).eval p env = D p env L.k L.ts := by
  rw [Lin.rebuild, mkSum_eval, D_filter p env hn, D_combine, List.nil_append]

/-- A linear form and a rewritten expression, both meaning `e`. -/
structure Good (q : Lin × Expr) (e : Expr) : Prop where
  den : D p env q.1.k q.1.ts = e.eval p env
  eval : q.2.eval p env = e.eval p env

variable {p env}

theorem fin_eval (hn : Env.NativesExcept env typed) {q : Lin × Expr} {e : Expr} (h : Good p env q e) :
    (fin typed q).eval p env = e.eval p env := by
  simp only [fin]
  split
  · rw [Lin.rebuild_eval p env hn, h.den]
  · exact h.eval

theorem atomOf_good {e' e : Expr} (h : e'.eval p env = e.eval p env) : Good p env (atomOf e') e where
  den := by
    show D p env 0 [(1, e')] = _
    rw [D_cons, D_nil, ← h]
    cases e'.eval p env <;> simp [Fr.one_mul, Fr.add_zero]
  eval := h

theorem linAdd_good {qa qb : Lin × Expr} {a b : Expr} (ha : Good p env qa a) (hb : Good p env qb b) :
    Good p env (linAdd qa qb) (.add a b) where
  den := by
    show D p env (qa.1.k + qb.1.k) (qa.1.ts ++ qb.1.ts) = _
    rw [D_append, ha.den, hb.den, Expr.eval_add]; rfl
  eval := by
    show Expr.eval p env (.add qa.2 qb.2) = _
    simp only [Expr.eval_add, ha.eval, hb.eval]

theorem linNeg_good {qa : Lin × Expr} {a : Expr} (ha : Good p env qa a) :
    Good p env (linNeg qa) (.neg a) where
  den := by
    show D p env (-1 * qa.1.k) (qa.1.ts.map fun t => (-1 * t.1, t.2)) = _
    rw [D_scale, ha.den, Expr.eval_neg]
    cases a.eval p env <;> simp [fr_neg_one_mul]
  eval := by
    show Expr.eval p env (.neg qa.2) = _
    simp only [Expr.eval_neg, ha.eval]

theorem linMul_good (hn : Env.NativesExcept env typed) {qa qb : Lin × Expr} {a b : Expr}
    (ha : Good p env qa a) (hb : Good p env qb b) : Good p env (linMul typed a b qa qb) (.mul a b) := by
  unfold linMul
  split
  · rename_i k
    constructor
    · show D p env (Fr.ofInt k * qb.1.k) (qb.1.ts.map fun t => (Fr.ofInt k * t.1, t.2)) = _
      rw [D_scale, hb.den]
      simp only [Expr.eval_mul, Expr.eval_const]
      cases b.eval p env <;> rfl
    · show Expr.eval p env (.mul (.const k) qb.2) = _
      simp only [Expr.eval_mul, hb.eval]
  · rename_i k _
    constructor
    · show D p env (Fr.ofInt k * qa.1.k) (qa.1.ts.map fun t => (Fr.ofInt k * t.1, t.2)) = _
      rw [D_scale, ha.den]
      simp only [Expr.eval_mul, Expr.eval_const]
      cases a.eval p env <;> simp [fr_mul_comm]
    · show Expr.eval p env (.mul qa.2 (.const k)) = _
      simp only [Expr.eval_mul, ha.eval]
  · exact atomOf_good (by simp only [Expr.eval_mul, fin_eval hn ha, fin_eval hn hb])

/-! ## Comparisons -/

theorem ofBool_decide_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    Fr.ofBool (decide P) = Fr.ofBool (decide Q) := by
  rw [decide_eq_decide.mpr h]

theorem eqOne_eval {e orig : Expr} (horig : orig.eval p env = (Expr.eq e (.const 1)).eval p env) :
    (eqOne e orig).eval p env = (Expr.eq e (.const 1)).eval p env := by
  simp only [eqOne]
  split
  · rename_i hb
    simp only [Expr.eval_eq, Expr.eval_const]
    cases he : e.eval p env with
    | none => rfl
    | some x =>
        rcases Expr.isBool_eval p env [] (boolsHold_nil env) e x hb he with h | h <;> subst h <;> decide
  · exact horig

theorem eqOne_eval' {e orig : Expr} (horig : orig.eval p env = (Expr.eq (.const 1) e).eval p env) :
    (eqOne e orig).eval p env = (Expr.eq (.const 1) e).eval p env := by
  simp only [eqOne]
  split
  · rename_i hb
    simp only [Expr.eval_eq, Expr.eval_const]
    cases he : e.eval p env with
    | none => rfl
    | some x =>
        rcases Expr.isBool_eval p env [] (boolsHold_nil env) e x hb he with h | h <;> subst h <;> decide
  · exact horig

theorem eqScaled_eval (k c : Int) (x orig : Expr)
    (horig : orig.eval p env = (Expr.eq (.mul (.const k) x) (.const c)).eval p env) :
    (eqScaled k c x orig).eval p env = orig.eval p env := by
  simp only [eqScaled]
  split
  · rename_i hk
    rw [horig]
    simp only [Expr.eval_eq, Expr.eval_mul, Expr.eval_const, canon_eval]
    cases x.eval p env with
    | none => rfl
    | some v => exact congrArg some (ofBool_decide_congr (fr_mul_eq_iff hk v _)).symm
  · rfl

theorem mkEqA_eval (a b : Expr) : (mkEqA a b).eval p env = (Expr.eq a b).eval p env := by
  unfold mkEqA
  split
  · rename_i x k c
    simp only [Expr.eval_eq, Expr.eval_add, Expr.eval_const, canon_eval]
    cases x.eval p env with
    | none => rfl
    | some v => exact congrArg some (ofBool_decide_congr (fr_add_eq_iff v _ _).symm)
  · rename_i c x k
    simp only [Expr.eval_eq, Expr.eval_add, Expr.eval_const, canon_eval]
    cases x.eval p env with
    | none => rfl
    | some v =>
        exact congrArg some (ofBool_decide_congr
          (eq_comm.trans ((fr_add_eq_iff v _ _).symm.trans eq_comm)))
  · rename_i x y
    simp only [Expr.eval_eq, Expr.eval_neg]
    cases x.eval p env with
    | none => rfl
    | some u =>
      cases y.eval p env with
      | none => rfl
      | some v => exact congrArg some (ofBool_decide_congr ⟨fun h => h ▸ rfl, fr_neg_inj⟩)
  · rename_i k x c
    exact eqScaled_eval k c x _ rfl
  · rename_i x k c _
    refine eqScaled_eval k c x _ ?_
    simp only [Expr.eval_eq, Expr.eval_mul, Expr.eval_const]
    cases x.eval p env with
    | none => rfl
    | some v => exact congrArg some (by rw [fr_mul_comm])
  · exact eqOne_eval rfl
  · exact eqOne_eval' rfl
  · rfl

/-! ## Conditionals -/

/-- `select c (select c a b) d` is `select c a d` when `b` cannot fail. -/
theorem select_then_eval (hn : Env.NativesExcept env typed) (c a b d : Expr) (hb : b.total [] typed = true) :
    (Expr.select c (.select c a b) d).eval p env = (Expr.select c a d).eval p env := by
  obtain ⟨y, hy⟩ := Expr.total_eval p env [] typed (boolsHold_nil env) hn b hb
  simp only [Expr.eval_select, hy]
  cases c.eval p env <;> cases a.eval p env <;> cases d.eval p env <;> simp
  rename_i x _ _
  cases asBool x <;> simp
  rename_i bc
  cases bc <;> rfl

/-- `select c a (select c b d)` is `select c a d` when `b` cannot fail. -/
theorem select_else_eval (hn : Env.NativesExcept env typed) (c a b d : Expr) (hb : b.total [] typed = true) :
    (Expr.select c a (.select c b d)).eval p env = (Expr.select c a d).eval p env := by
  obtain ⟨y, hy⟩ := Expr.total_eval p env [] typed (boolsHold_nil env) hn b hb
  simp only [Expr.eval_select, hy]
  cases c.eval p env <;> cases a.eval p env <;> cases d.eval p env <;> simp
  rename_i x _ _
  cases asBool x <;> simp
  rename_i bc
  cases bc <;> rfl

theorem selElse_eval (hn : Env.NativesExcept env typed) (c a b : Expr) :
    (selElse typed c a b).eval p env = (Expr.select c a b).eval p env := by
  unfold selElse
  split
  · rename_i c' b1 d
    split
    · rename_i h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1
      exact (select_else_eval hn c' a b1 d h2).symm
    · rfl
  · rfl

/-- `select c c 0` and `select c 1 c` are `c` when `c` is 0 or 1. -/
theorem select_self_eval (c a b : Expr) (hc : c.isBool [] = true)
    (h : (a = c ∧ b = .const 0) ∨ (a = .const 1 ∧ b = c)) :
    c.eval p env = (Expr.select c a b).eval p env := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;> simp only [Expr.eval_select, Expr.eval_const] <;>
  · cases he : c.eval p env with
    | none => rfl
    | some x =>
        rcases Expr.isBool_eval p env [] (boolsHold_nil env) c x hc he with h | h <;> subst h <;> decide

theorem mkSelectA_eval (hn : Env.NativesExcept env typed) (c a b : Expr) :
    (mkSelectA typed c a b).eval p env = (Expr.select c a b).eval p env := by
  unfold mkSelectA
  split
  · rename_i h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact select_self_eval c a b h.2 (Or.inl h.1)
  · split
    · rename_i _ h
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact select_self_eval c a b h.2 (Or.inr h.1)
    · split
      · rename_i c' a1 b1 _ _
        split
        · rename_i h
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨h1, h2⟩ := h
          subst h1
          rw [selElse_eval hn, select_then_eval hn c' a1 b1 b h2]
        · exact selElse_eval hn _ _ _
      · exact selElse_eval hn c a b

/-! ## The rewrite -/

mutual
theorem algL_good (hn : Env.NativesExcept env typed) : ∀ e : Expr, Good p env (algL typed e) e
  | .var v => atomOf_good rfl
  | .const k => ⟨rfl, rfl⟩
  | .invalid m => atomOf_good rfl
  | .zop op args => atomOf_good rfl
  | .add a b => by rw [algL]; exact linAdd_good (algL_good hn a) (algL_good hn b)
  | .neg a => by rw [algL]; exact linNeg_good (algL_good hn a)
  | .mul a b => by rw [algL]; exact linMul_good hn (algL_good hn a) (algL_good hn b)
  | .lt n a b => by
      rw [algL]
      exact atomOf_good (by
        simp only [Expr.eval_lt, fin_eval hn (algL_good hn a), fin_eval hn (algL_good hn b)])
  | .eq a b => by
      rw [algL]
      exact atomOf_good (by
        rw [mkEqA_eval]
        simp only [Expr.eval_eq, fin_eval hn (algL_good hn a), fin_eval hn (algL_good hn b)])
  | .select c a b => by
      rw [algL]
      exact atomOf_good (by
        rw [mkSelectA_eval hn]
        simp only [Expr.eval_select, fin_eval hn (algL_good hn c), fin_eval hn (algL_good hn a),
          fin_eval hn (algL_good hn b)])
  | .divmod q n a => by
      rw [algL]
      exact atomOf_good (by simp only [Expr.eval_divmod, fin_eval hn (algL_good hn a)])
  | .hash xs => by
      rw [algL]
      exact atomOf_good (by simp only [Expr.eval_hash, algList_eval hn xs])
  | .phash h al xs => by
      rw [algL]
      exact atomOf_good (by simp only [Expr.eval_phash, algList_eval hn xs])
  | .disclose e => by
      rw [algL]
      exact atomOf_good (by simp only [Expr.eval_disclose, fin_eval hn (algL_good hn e)])
theorem algList_eval (hn : Env.NativesExcept env typed) :
    ∀ xs : List Expr, Expr.evalList p env (algList typed xs) = Expr.evalList p env xs
  | [] => rfl
  | x :: xs => by
      rw [algList]
      simp only [Expr.evalList, fin_eval hn (algL_good hn x), algList_eval hn xs]
end

end Lin

end Damp.IR.Algebra


/-! ## The generic vehicle -/

namespace Damp.IR
open Damp.Zkir (Prims Outcome IrType)

section Vehicle

/-- `f` preserves evaluation exactly, failures included. -/
def EvalPreserving (f : Expr → Expr) : Prop :=
  ∀ (p : Prims) (env : Env) (e : Expr), (f e).eval p env = e.eval p env

/-- `f` preserves evaluation at `p` exactly, failures included, wherever every
    variable outside `typed` holds a native value. -/
def EvalPreservingOn (p : Prims) (typed : List Var) (f : Expr → Expr) : Prop :=
  ∀ env : Env, Env.NativesExcept env typed → ∀ e : Expr, (f e).eval p env = e.eval p env

variable {f : Expr → Expr} {p : Prims} {typed : List Var}

theorem EvalPreserving.on (hf : EvalPreserving f) (p : Prims) (typed : List Var) :
    EvalPreservingOn p typed f := fun env _ e => hf p env e

/-! What follows from `f` preserving evaluation in one environment. -/

theorem Expr.keepLeaves_eval_of {env : Env} (hf : ∀ e, (f e).eval p env = e.eval p env) (e : Expr) :
    (Expr.keepLeaves f e).eval p env = e.eval p env := by
  cases e <;> first | rfl | exact hf _

theorem evalList_map_of {env : Env} (hf : ∀ e, (f e).eval p env = e.eval p env) :
    ∀ xs : List Expr, Expr.evalList p env (xs.map f) = Expr.evalList p env xs
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, Expr.evalList, hf x, evalList_map_of hf xs]

theorem request_map_of {env : Env} (hf : ∀ e, (f e).eval p env = e.eval p env) :
    ∀ ops : List (Impact.Op Expr), Exec.request p env (ops.map (·.map f)) = Exec.request p env ops
  | [] => rfl
  | op :: ops => by
      simp only [List.map_cons, Exec.request]
      rw [Exec.Op.mapM_map f (Expr.eval p env) (Expr.eval p env) hf op, request_map_of hf ops]

theorem ledgerGroups_map_of {env : Env} (hf : ∀ e, (f e).eval p env = e.eval p env)
    (hc : ∀ k, f (.const k) = .const k) (active : Bool) :
    ∀ ops : List (Impact.Op Expr), ledgerGroups p env active (ops.map (·.map f)) = ledgerGroups p env active ops
  | [] => rfl
  | op :: ops => by
      simp only [List.map_cons, ledgerGroups]
      rw [Op.encode_map f hc, evalList_map_of hf, ledgerGroups_map_of hf hc active ops]

theorem Expr.keepLeaves_eval (hf : EvalPreserving f) : EvalPreserving (Expr.keepLeaves f) :=
  fun p env => Expr.keepLeaves_eval_of (hf p env)

theorem Expr.keepLeaves_evalOn (hf : EvalPreservingOn p typed f) :
    EvalPreservingOn p typed (Expr.keepLeaves f) :=
  fun env hn => Expr.keepLeaves_eval_of (hf env hn)

theorem Expr.keepLeaves_const (k : Int) : Expr.keepLeaves f (.const k) = .const k := rfl

theorem evalList_map (hf : EvalPreserving f) (p : Prims) (env : Env) :
    ∀ xs : List Expr, Expr.evalList p env (xs.map f) = Expr.evalList p env xs :=
  evalList_map_of (hf p env)

/-- Two lists of ledger instructions that behave the same in every respect a
    ledger statement looks at, at `p` and wherever every variable outside
    `typed` holds a native value. -/
structure OpsSame (p : Prims) (typed : List Var) (ops' ops : List (Impact.Op Expr)) : Prop where
  empty : ops'.isEmpty = ops.isEmpty
  request : ∀ env, Env.NativesExcept env typed → Exec.request p env ops' = Exec.request p env ops
  groups : ∀ env active, Env.NativesExcept env typed →
    ledgerGroups p env active ops' = ledgerGroups p env active ops

theorem OpsSame.refl (ops : List (Impact.Op Expr)) : OpsSame p typed ops ops :=
  ⟨rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem OpsSame.map (hf : EvalPreservingOn p typed f) (hc : ∀ k, f (.const k) = .const k)
    (ops : List (Impact.Op Expr)) : OpsSame p typed (ops.map (·.map f)) ops where
  empty := by cases ops <;> rfl
  request env hn := request_map_of (hf env hn) ops
  groups env active hn := ledgerGroups_map_of (hf env hn) hc active ops

/-- The instructions `Stmt.mapExprs` puts in a ledger statement: the rewritten
    ones or the original ones, whatever decides. -/
theorem OpsSame.mapExprs (hf : EvalPreservingOn p typed f) (hc : ∀ k, f (.const k) = .const k)
    (keep : Bool) (ops : List (Impact.Op Expr)) :
    OpsSame p typed (if keep then ops.map (·.map f) else ops) ops := by
  split
  · exact OpsSame.map hf hc ops
  · exact OpsSame.refl ops

theorem Stmt.mapExprs_ledger (reads : List Var) (guard : Expr) (ops : List (Impact.Op Expr)) :
    Stmt.mapExprs f (.ledger guard reads ops) =
      .ledger (f guard) reads
        (if (IR.ledgerProblem reads (ops.map (·.map f))).isNone then ops.map (·.map f) else ops) := rfl

/-- The reads of a typed ledger statement whose `typedDefs` are in `typed`:
    each is native or bound to a variable in `typed`. -/
theorem Stmt.ledgerTyped_reads_typed {guard : Expr} {reads : List (Var × IrType × List Var)}
    {ops : List (Impact.Op Expr)}
    (hsub : ∀ v ∈ (Stmt.ledgerTyped guard reads ops).typedDefs, v ∈ typed) :
    ∀ v ty ev, (v, ty, ev) ∈ reads →
      (match ty with | .wire .native => none | _ => some v) = none ∨ v ∈ typed := by
  intro v ty ev hm
  cases ty with
  | wire wt => cases wt with
    | native => exact Or.inl rfl
    | _ => exact Or.inr (hsub v (List.mem_filterMap.mpr ⟨_, hm, rfl⟩))
  | bytes _ => exact Or.inr (hsub v (List.mem_filterMap.mpr ⟨_, hm, rfl⟩))

/-- A statement with its expressions rewritten runs exactly as the original. -/
theorem Stmt.mapExprs_exec (hf : EvalPreservingOn p typed f) (hc : ∀ k, f (.const k) = .const k)
    (s : RunState) (hn : Env.NativesExcept s.env typed) (st : Stmt)
    (hsub : ∀ v ∈ st.typedDefs, v ∈ typed) : (st.mapExprs f).exec p s = st.exec p s := by
  have hfe := hf s.env hn
  cases st with
  | bind | assert | constrain | witness | witnessTyped =>
      simp only [Stmt.mapExprs, Stmt.exec, hfe]
  | bindVal | constrainEq | unpack => rfl
  | ledger guard reads ops | ledgerTyped guard reads ops =>
      have h := fun keep => OpsSame.mapExprs hf hc keep ops
      simp only [Stmt.mapExprs, Stmt.exec, hfe, (h _).empty, Option.bind_eq_bind]
      refine Option.bind_congr fun g _ => ?_
      split
      · rfl
      · refine Option.bind_congr fun active _ => Option.bind_congr fun r hr => ?_
        obtain ⟨env, pub⟩ := r
        have hn' : Env.NativesExcept env typed := by
          first
          | exact readAll_nativesExcept _ _ _ hn hr
          | exact readLedgerTyped_nativesExcept _ _ _ hn (Stmt.ledgerTyped_reads_typed hsub) hr
        simp only [(h _).groups env active hn']

/-- The executor runs a statement with its expressions rewritten exactly as the original. -/
theorem Stmt.mapExprs_step (hf : EvalPreservingOn p typed f) (hc : ∀ k, f (.const k) = .const k)
    {ω σ : Type} (O : Exec.Oracles ω σ) (s : Exec.State ω σ) (hn : Env.NativesExcept s.env typed)
    (st : Stmt) (hsub : ∀ v ∈ st.typedDefs, v ∈ typed) :
    Exec.step p O s (st.mapExprs f) = Exec.step p O s st := by
  have hfe := hf s.env hn
  cases st with
  | bind | assert | constrain | witnessTyped => simp only [Stmt.mapExprs, Exec.step, hfe]
  | witness guard name args outs shape =>
      simp only [Stmt.mapExprs, Exec.step, hfe, evalList_map_of hfe]
  | bindVal | constrainEq | unpack => rfl
  | ledger guard reads ops | ledgerTyped guard reads ops =>
      have h := fun keep => OpsSame.mapExprs hf hc keep ops
      simp only [Stmt.mapExprs, Exec.step, hfe, (h _).empty, (h _).request s.env hn, Option.bind_eq_bind]
      refine Option.bind_congr fun g _ => ?_
      split
      · rfl
      · refine Option.bind_congr fun active _ => ?_
        split
        · refine Option.bind_congr fun req _ => Option.bind_congr fun r _ => ?_
          obtain ⟨vals, ledger⟩ := r
          refine Option.bind_congr fun env ha => ?_
          have hn' : Env.NativesExcept env typed := by
            first
            | exact Exec.assign_nativesExcept _ _ _ hn ha
            | exact Exec.assignLedgerTyped_nativesExcept _ _ _ hn (Stmt.ledgerTyped_reads_typed hsub) ha
          simp only [(h _).groups env true hn']
        · refine Option.bind_congr fun r ha => ?_
          first
          | simp only [(h _).groups r false (Exec.assign_nativesExcept _ _ _ hn ha)]
          | simp only [(h _).groups r.1 false
              (readLedgerTyped_nativesExcept _ _ _ hn (Stmt.ledgerTyped_reads_typed hsub) ha)]

theorem execAll_mapExprs (hf : EvalPreservingOn p typed f) (hc : ∀ k, f (.const k) = .const k) :
    ∀ (stmts : List Stmt) (s : RunState), Env.NativesExcept s.env typed →
      (∀ st ∈ stmts, ∀ v ∈ st.typedDefs, v ∈ typed) →
      execAll p (stmts.map (Stmt.mapExprs f)) s = execAll p stmts s
  | [], _, _, _ => rfl
  | st :: rest, s, hn, hsub => by
      have hst := hsub st List.mem_cons_self
      simp only [List.map_cons, execAll, Stmt.mapExprs_exec hf hc s hn st hst, Option.bind_eq_bind]
      exact Option.bind_congr fun s' hs' =>
        execAll_mapExprs hf hc rest s' (Stmt.exec_nativesExcept hn hst hs')
          fun st' hm => hsub st' (List.mem_cons_of_mem _ hm)

theorem steps_mapExprs (hf : EvalPreservingOn p typed f) (hc : ∀ k, f (.const k) = .const k)
    {ω σ : Type} (O : Exec.Oracles ω σ) :
    ∀ (stmts : List Stmt) (s : Exec.State ω σ), Env.NativesExcept s.env typed →
      (∀ st ∈ stmts, ∀ v ∈ st.typedDefs, v ∈ typed) →
      Exec.steps p O (stmts.map (Stmt.mapExprs f)) s = Exec.steps p O stmts s
  | [], _, _, _ => rfl
  | st :: rest, s, hn, hsub => by
      have hst := hsub st List.mem_cons_self
      simp only [List.map_cons, Exec.steps, Stmt.mapExprs_step hf hc O s hn st hst, Option.bind_eq_bind]
      exact Option.bind_congr fun s' hs' =>
        steps_mapExprs hf hc O rest s' (Exec.step_nativesExcept hn hst hs')
          fun st' hm => hsub st' (List.mem_cons_of_mem _ hm)

/-- Rewriting every expression with a function that preserves evaluation where
    the circuit's variables outside `typedVars` are native does not change a
    run at all. -/
theorem Circuit.mapExprs_runOn {c : Circuit} (hf : EvalPreservingOn p c.typedVars f)
    (inputs priv pub : List Fr) : (c.mapExprs f).run p inputs priv pub = c.run p inputs priv pub := by
  have hk := Expr.keepLeaves_evalOn hf
  simp only [Circuit.run, Circuit.mapExprs, Circuit.mapNativeOutputs, Array.toList_map, Option.bind_eq_bind]
  refine Option.bind_congr fun env he => ?_
  have hn := c.bindInputs_typedVars he
  rw [execAll_mapExprs hk (fun k => Expr.keepLeaves_const k) _ _ hn c.typedDefs_typedVars]
  refine Option.bind_congr fun s hs => ?_
  rw [evalOutputs_mapNativeOutputs p s.env _
    (hk s.env (execAll_nativesExcept _ _ _ hn c.typedDefs_typedVars hs))]

/-- ... nor what the executor does. -/
theorem Circuit.mapExprs_execOn {c : Circuit} (hf : EvalPreservingOn p c.typedVars f) {ω σ : Type}
    (O : Exec.Oracles ω σ) (inputs : List Fr) (private_ : ω) (ledger : σ) :
    Exec.run p O (c.mapExprs f) inputs private_ ledger = Exec.run p O c inputs private_ ledger := by
  have hk := Expr.keepLeaves_evalOn hf
  simp only [Exec.run, Circuit.mapExprs, Circuit.mapNativeOutputs, Array.toList_map, Option.bind_eq_bind]
  refine Option.bind_congr fun env he => ?_
  have hn := c.bindInputs_typedVars he
  rw [steps_mapExprs hk (fun k => Expr.keepLeaves_const k) O _ _ hn c.typedDefs_typedVars]
  refine Option.bind_congr fun s hs => ?_
  rw [evalOutputs_mapNativeOutputs p s.env _
    (hk s.env (Exec.steps_nativesExcept _ _ _ hn c.typedDefs_typedVars hs))]

/-- Rewriting every expression with an evaluation-preserving function does not
    change a run at all. -/
theorem Circuit.mapExprs_run (hf : EvalPreserving f) (p : Prims) (c : Circuit) (inputs priv pub : List Fr) :
    (c.mapExprs f).run p inputs priv pub = c.run p inputs priv pub :=
  Circuit.mapExprs_runOn (hf.on p _) inputs priv pub

/-- Rewriting every expression with an evaluation-preserving function does not
    change what the executor does at all. -/
theorem Circuit.mapExprs_exec (hf : EvalPreserving f) {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (c : Circuit) (inputs : List Fr) (private_ : ω) (ledger : σ) :
    Exec.run p O (c.mapExprs f) inputs private_ ledger = Exec.run p O c inputs private_ ledger :=
  Circuit.mapExprs_execOn (hf.on p _) O inputs private_ ledger

/-- The generic vehicle: rewriting every expression of a circuit with a
    function that preserves `Expr.eval` is a sound pass. -/
theorem Circuit.mapExprs_sound (hf : EvalPreserving f) : Pass.Sound (Circuit.mapExprs f) :=
  ⟨fun p c inputs priv pub => by rw [Circuit.mapExprs_run hf],
   fun p O c inputs private_ ledger => by rw [Circuit.mapExprs_exec hf]⟩

/-- The generic vehicle, with the rewrite chosen from the circuit's
    `typedVars`: it is a sound pass when the rewrite preserves `Expr.eval`
    wherever every other variable is native. -/
theorem Circuit.mapExprs_soundOn {F : List Var → Expr → Expr}
    (hF : ∀ p typed, EvalPreservingOn p typed (F typed)) :
    Pass.Sound fun c => c.mapExprs (F c.typedVars) :=
  ⟨fun p c inputs priv pub => by rw [Circuit.mapExprs_runOn (hF p _)],
   fun p O c inputs private_ ledger => by rw [Circuit.mapExprs_execOn (hF p _)]⟩

/-- A rewritten statement has no ledger problem when the original had none. -/
theorem Stmt.mapExprs_ledgerProblem (g : Expr → Expr) (st : Stmt) (h : st.ledgerProblem = none) :
    (st.mapExprs g).ledgerProblem = none := by
  cases st with
  | ledger guard reads ops | ledgerTyped guard reads ops =>
      simp only [Stmt.mapExprs, Stmt.ledgerProblem] at h ⊢
      split
      · rename_i h'
        exact Option.isNone_iff_eq_none.mp h'
      · exact h
  | _ => rfl

theorem checkLedgerFrom_mapExprs (g : Expr → Expr) (name : String) :
    ∀ (i : Nat) (stmts : List Stmt), checkLedgerFrom name i stmts = .ok () →
      checkLedgerFrom name i (stmts.map (Stmt.mapExprs g)) = .ok ()
  | _, [], _ => rfl
  | i, st :: rest, h => by
      simp only [checkLedgerFrom] at h
      split at h
      · cases h
      · rename_i hn
        simp only [List.map_cons, checkLedgerFrom, Stmt.mapExprs_ledgerProblem g st hn]
        exact checkLedgerFrom_mapExprs g name (i + 1) rest h

/-- Rewriting expressions keeps a circuit's ledger statements well formed,
    whatever the rewrite. -/
theorem Circuit.mapExprs_checkLedger (g : Expr → Expr) (c : Circuit) (h : c.checkLedger = .ok ()) :
    (c.mapExprs g).checkLedger = .ok () := by
  simp only [Circuit.checkLedger, Circuit.mapExprs, Array.toList_map] at h ⊢
  exact checkLedgerFrom_mapExprs _ _ 0 _ h

end Vehicle

end Damp.IR

namespace Damp.IR
open Damp.Zkir (Prims)

/-- The rewrite preserves evaluation exactly, failures included, where every
    variable outside `typed` is native. -/
theorem Expr.alg_eval (p : Prims) (env : Env) {typed : List Var} (hn : Env.NativesExcept env typed)
    (e : Expr) : (e.alg typed).eval p env = e.eval p env :=
  Algebra.fin_eval hn (Algebra.algL_good hn e)

/-- The rewrite, guarded by size, preserves evaluation exactly, failures
    included, where every variable outside `typed` is native. -/
theorem Expr.algebra_eval (p : Prims) (env : Env) {typed : List Var} (hn : Env.NativesExcept env typed)
    (e : Expr) : (e.algebra typed).eval p env = e.eval p env := by
  simp only [Expr.algebra]
  split
  · exact Expr.alg_eval p env hn e
  · rfl

/-- `Circuit.algebra` is sound: for every circuit and input it changes neither
    what a run produces nor what the executor does. -/
theorem Circuit.algebra_sound : Pass.Sound Circuit.algebra :=
  Circuit.mapExprs_soundOn (F := fun typed => Expr.algebra typed) fun p _ env hn e =>
    Expr.algebra_eval p env hn e

/-- `Circuit.algebra` keeps a circuit's ledger statements well formed. -/
theorem Circuit.algebra_checkLedger (c : Circuit) (h : c.checkLedger = .ok ()) :
    (Circuit.algebra c).checkLedger = .ok () :=
  Circuit.mapExprs_checkLedger _ c h

end Damp.IR
