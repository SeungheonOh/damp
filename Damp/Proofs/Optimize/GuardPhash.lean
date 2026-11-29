/-
Soundness of `Circuit.guardPhash` (`Damp/Optimize/GuardPhash.lean`) for
`Damp.Crypto.prims` (`Pass.SoundFor Crypto.prims`) and ledger well-formedness
(`Circuit.guardPhash_checkLedger`).
-/
import Damp.Optimize.GuardPhash
import Damp.Proofs.Optimize.ShareHashes

set_option linter.unusedSimpArgs false

namespace Damp.IR
open Damp.Zkir (Prims AlignAtom)
open Damp.Exec
open Damp.Emit (Agree eval_congr)

/-! ## Alignments and widths -/

theorem alignWidths_fst : ∀ (al : List AlignAtom) (xs : List Expr),
    (alignWidths al xs).map Prod.fst = xs
  | [], xs => by simp [alignWidths, List.map_map, Function.comp_def]
  | .compress :: _, xs => by simp [alignWidths, List.map_map, Function.comp_def]
  | .field :: _, [] => by simp [alignWidths]
  | .field :: al, x :: xs => by simp [alignWidths, alignWidths_fst al xs]
  | .bytes n :: al, xs => by
      unfold alignWidths
      by_cases hshort : xs.length < n / 31 + (if n % 31 ≠ 0 then 1 else 0)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hshort)]
        simp [List.map_map, Function.comp_def]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hshort)]
        by_cases hz : n % 31 = 0
        · simp [hz, List.map_map, Function.comp_def, alignWidths_fst al, List.take_append_drop]
        · cases xs with
          | nil => simp [hz]
          | cons x rest =>
            simp [hz, List.map_map, Function.comp_def, alignWidths_fst al, List.take_append_drop]

theorem alignWidths_length (al : List AlignAtom) (xs : List Expr) :
    (alignWidths al xs).length = xs.length := by
  have := congrArg List.length (alignWidths_fst al xs)
  exact (by simpa using this : (alignWidths al xs).length = xs.length)

theorem evalList_append_eq_some {p : Prims} {env : Env} :
    ∀ {xs ys : List Expr} {zs : List Fr}, Expr.evalList p env (xs ++ ys) = some zs →
      ∃ vs₁ vs₂, Expr.evalList p env xs = some vs₁ ∧ Expr.evalList p env ys = some vs₂ ∧
        zs = vs₁ ++ vs₂
  | [], ys, zs, h => ⟨[], zs, rfl, h, rfl⟩
  | x :: xs, ys, zs, h => by
      simp only [List.cons_append, Expr.evalList, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨v, hv, zs', hzs, rfl⟩ := h
      obtain ⟨vs₁, vs₂, h1, h2, rfl⟩ := evalList_append_eq_some hzs
      exact ⟨v :: vs₁, vs₂, by simp [Expr.evalList, hv, h1], h2, rfl⟩

theorem evalList_map_fst_eq (f : Expr → Option Nat → Expr) {p : Prims} {env : Env}
    (hf : ∀ x ow, (f x ow).eval p env = x.eval p env) :
    ∀ L : List (Expr × Option Nat),
      Expr.evalList p env (L.map fun q => f q.1 q.2) = Expr.evalList p env (L.map Prod.fst)
  | [] => rfl
  | q :: L => by
      simp only [List.map_cons, Expr.evalList, hf q.1 q.2, evalList_map_fst_eq f hf L]

theorem evalList_map_fst_isSome (f : Expr → Option Nat → Expr) {p : Prims} {env : Env}
    (hf : ∀ q : Expr × Option Nat, ((f q.1 q.2).eval p env).isSome = (q.1.eval p env).isSome) :
    ∀ L : List (Expr × Option Nat),
      (Expr.evalList p env (L.map fun q => f q.1 q.2)).isSome =
        (Expr.evalList p env (L.map Prod.fst)).isSome
  | [] => rfl
  | q :: L => by
      have ih := evalList_map_fst_isSome f hf L
      have hq := hf q
      simp only [List.map_cons, Expr.evalList]
      cases h1 : (f q.1 q.2).eval p env <;> cases h2 : q.1.eval p env <;> simp_all <;>
        cases h3 : Expr.evalList p env (L.map fun q => f q.1 q.2) <;>
        cases h4 : Expr.evalList p env (L.map Prod.fst) <;> simp_all

theorem slotsAgree_map_const (f : Expr → Option Nat → Expr) {p : Prims} {env : Env} (w : Nat)
    (hw : ∀ x w vx vy, (f x (some w)).eval p env = some vy → x.eval p env = some vx →
      vx = vy ∨ (vx.val < 2 ^ w ∧ vy.val < 2 ^ w)) :
    ∀ (xs : List Expr) (vs vs' : List Fr),
      Expr.evalList p env xs = some vs →
      Expr.evalList p env (xs.map fun x => f x (some w)) = some vs' →
      ∀ q ∈ (vs.zip vs').map (·, w), q.1.1 = q.1.2 ∨ (q.1.1.val < 2 ^ q.2 ∧ q.1.2.val < 2 ^ q.2)
  | [], vs, vs', h1, h2, q, hq => by
      simp [Expr.evalList] at h1 h2; subst h1; subst h2; simp at hq
  | x :: xs, vs, vs', h1, h2, q, hq => by
      simp only [List.map_cons, Expr.evalList, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h1 h2
      obtain ⟨vx, hvx, rs, hrs, rfl⟩ := h1
      obtain ⟨vy, hvy, rs', hrs', rfl⟩ := h2
      simp only [List.zip_cons_cons, List.map_cons, List.mem_cons] at hq
      rcases hq with rfl | hq
      · exact hw x w vx vy hvy hvx
      · exact slotsAgree_map_const f w hw xs rs rs' hrs hrs' q hq

theorem slotsAgree_zip_take {α : Type} : ∀ (k : Nat) (vs vs' : List α),
    (vs.zip vs').take k = (vs.take k).zip (vs'.take k)
  | 0, _, _ | _ + 1, [], _ | _ + 1, _, [] => by simp
  | k + 1, x :: xs, y :: ys => by simp [slotsAgree_zip_take k xs ys]

theorem slotsAgree_zip_drop {α : Type} : ∀ (k : Nat) (vs vs' : List α),
    (vs.zip vs').drop k = (vs.drop k).zip (vs'.drop k)
  | 0, _, _ | _ + 1, [], _ | _ + 1, _, [] => by simp
  | k + 1, x :: xs, y :: ys => by simp [slotsAgree_zip_drop k xs ys]

theorem slotsAgree_alignWidths (f : Expr → Option Nat → Expr) {p : Prims} {env : Env}
    (hw : ∀ x w vx vy, (f x (some w)).eval p env = some vy → x.eval p env = some vx →
      vx = vy ∨ (vx.val < 2 ^ w ∧ vy.val < 2 ^ w)) :
    ∀ (al : List AlignAtom) (xs : List Expr) (vs vs' : List Fr),
      Expr.evalList p env xs = some vs →
      Expr.evalList p env ((alignWidths al xs).map fun q => f q.1 q.2) = some vs' →
      SlotsAgree al vs vs'
  | [], xs, vs, vs', h1, h2 => by
      have l1 := hr_evalList_length h1
      have l2 := hr_evalList_length h2
      simp only [List.length_map, alignWidths_length] at l2
      exact ⟨by omega, fun q hq => by simp [alignSlots] at hq⟩
  | .compress :: _, xs, vs, vs', h1, h2 => by
      have l1 := hr_evalList_length h1
      have l2 := hr_evalList_length h2
      simp only [List.length_map, alignWidths_length] at l2
      exact ⟨by omega, fun q hq => by simp [alignSlots] at hq⟩
  | .field :: _, [], vs, vs', h1, h2 => by
      simp [Expr.evalList] at h1; simp [alignWidths, Expr.evalList] at h2
      subst h1 h2
      exact ⟨rfl, fun q hq => by simp [alignSlots] at hq⟩
  | .field :: al, x :: xs, vs, vs', h1, h2 => by
      simp only [alignWidths, List.map_cons, Expr.evalList, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h1 h2
      obtain ⟨v, _, rs, hrs, rfl⟩ := h1
      obtain ⟨v', _, rs', hrs', rfl⟩ := h2
      have ih := slotsAgree_alignWidths f hw al xs rs rs' hrs hrs'
      refine ⟨by simp [ih.1], fun q hq => ?_⟩
      simp only [List.zip_cons_cons, alignSlots] at hq
      exact ih.2 q hq
  | .bytes n :: al, xs, vs, vs', h1, h2 => by
      have l1 := hr_evalList_length h1
      have l2 := hr_evalList_length h2
      simp only [List.length_map, alignWidths_length] at l2
      have hlen : vs.length = vs'.length := by omega
      refine ⟨hlen, fun q hq => ?_⟩
      simp only [alignSlots, List.length_zip, ← hlen, Nat.min_self, l1] at hq
      by_cases hshort : xs.length < n / 31 + (if n % 31 ≠ 0 then 1 else 0)
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hshort)] at hq; simp at hq
      rw [ite_eq_right_of_eq_false _ _ (eq_false hshort)] at hq
      by_cases hz : n % 31 = 0
      · simp only [hz, ↓reduceIte] at hq
        have hk : n / 31 ≤ xs.length := by
          simp only [hz, ne_eq, not_true_eq_false, ↓reduceIte, Nat.add_zero, Nat.not_lt] at hshort
          exact hshort
        unfold alignWidths at h2
        rw [ite_eq_right_of_eq_false _ _ (eq_false hshort), ite_eq_left_of_eq_true _ _ (eq_true hz)] at h2
        simp only [List.map_append, List.map_map, Function.comp_def] at h2
        obtain ⟨va, vb, hva, hvb, rfl⟩ := evalList_append_eq_some h2
        have h1' := h1
        rw [← List.take_append_drop (n / 31) xs] at h1'
        obtain ⟨ua, ub, hua, hub, rfl⟩ := evalList_append_eq_some h1'
        have lu : ua.length = n / 31 := by
          have := hr_evalList_length hua
          simpa [List.length_take, Nat.min_eq_left hk] using this
        have lv : va.length = n / 31 := by
          have := hr_evalList_length hva
          simpa [List.length_take, Nat.min_eq_left hk] using this
        rcases List.mem_append.mp hq with hq | hq
        · rw [slotsAgree_zip_take, List.take_append_of_le_length (by omega),
            List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
            List.take_of_length_le (by omega)] at hq
          exact slotsAgree_map_const f 248 hw (xs.take (n / 31)) ua va hua hva q hq
        · rw [slotsAgree_zip_drop, ← lu, List.drop_left, lu, ← lv, List.drop_left] at hq
          exact (slotsAgree_alignWidths f hw al (xs.drop (n / 31)) ub vb hub hvb).2 q hq
      · simp only [hz, ↓reduceIte] at hq
        cases xs with
        | nil =>
          exfalso
          simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte, List.length_nil] at hshort
          omega
        | cons x rest =>
          have hk : n / 31 ≤ rest.length := by
            simp only [hz, ne_eq, not_false_eq_true, ↓reduceIte, List.length_cons, Nat.not_lt] at hshort
            omega
          unfold alignWidths at h2
          rw [ite_eq_right_of_eq_false _ _ (eq_false hshort), ite_eq_right_of_eq_false _ _ (eq_false hz)] at h2
          simp only [List.map_cons, List.map_append, List.map_map, Function.comp_def] at h2
          simp only [Expr.evalList, Option.bind_eq_bind, Option.bind_eq_some_iff,
            Option.pure_def, Option.some.injEq] at h1 h2
          obtain ⟨vx, hvx, us, hus, rfl⟩ := h1
          obtain ⟨vy, hvy, vs_rest, hvs_rest, rfl⟩ := h2
          simp only [List.zip_cons_cons, List.mem_cons] at hq
          rcases hq with rfl | hq
          · exact hw x (8 * (n % 31)) vx vy hvy hvx
          · obtain ⟨va, vb, hva, hvb, rfl⟩ := evalList_append_eq_some hvs_rest
            have hus' := hus
            rw [← List.take_append_drop (n / 31) rest] at hus'
            obtain ⟨ua, ub, hua, hub, rfl⟩ := evalList_append_eq_some hus'
            have lu : ua.length = n / 31 := by
              have := hr_evalList_length hua
              simpa [List.length_take, Nat.min_eq_left hk] using this
            have lv : va.length = n / 31 := by
              have := hr_evalList_length hva
              simpa [List.length_take, Nat.min_eq_left hk] using this
            rcases List.mem_append.mp hq with hq | hq
            · rw [slotsAgree_zip_take, List.take_append_of_le_length (by omega),
                List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
                List.take_of_length_le (by omega)] at hq
              exact slotsAgree_map_const f 248 hw (rest.take (n / 31)) ua va hua hva q hq
            · rw [slotsAgree_zip_drop, ← lu, List.drop_left, lu, ← lv, List.drop_left] at hq
              exact (slotsAgree_alignWidths f hw al (rest.drop (n / 31)) ub vb hub hvb).2 q hq

/-! ## Tracked hash slots -/

/-- Every `(e, w)` in `S` evaluates to a value `< 2 ^ w` in `env`. -/
def SlotsValid (p : Prims) (S : List (Expr × Nat)) (env : Env) : Prop :=
  ∀ e w, (e, w) ∈ S → ∃ v, e.eval p env = some v ∧ v.val < 2 ^ w

theorem SlotsValid.nil (p : Prims) (env : Env) : SlotsValid p [] env := by
  intro e w h; simp at h

/-- A runner whose steps preserve variables outside `binds` and fail on bad hash slots. -/
structure SlotStepOK {S : Type} (p : Prims) (envOf : S → Env) (step : S → Stmt → Option S) : Prop where
  keeps : ∀ st st' t, step st t = some st' → ∀ u, u ∉ t.binds → envOf st' u = envOf st u
  slot : ∀ st t y, y ∈ t.hashSlots → SlotBad p (envOf st) y → step st t = none

theorem exec_slotStepOK : SlotStepOK Crypto.prims (fun st : RunState => st.env) (fun st t => t.exec Crypto.prims st) where
  keeps _ _ t h u hu := Stmt.exec_keeps t h u hu
  slot _st t y hy hb := Stmt.exec_none_of_slot Crypto.prims_alignChecked t y hy hb

theorem step_slotStepOK {ω σ : Type} (O : Exec.Oracles ω σ) :
    SlotStepOK Crypto.prims (fun st : Exec.State ω σ => st.env) (fun st t => Exec.step Crypto.prims O st t) where
  keeps _ _ t h u hu := Stmt.step_keeps t h u hu
  slot _st t y hy hb := Stmt.step_none_of_slot Crypto.prims_alignChecked t y hy hb

theorem SlotsValid.after {S : Type} {p : Prims} {envOf : S → Env} {step : S → Stmt → Option S}
    (hk : SlotStepOK p envOf step) {slots : List (Expr × Nat)} {st st' : S} {t : Stmt}
    (hS : SlotsValid p slots (envOf st)) (h : step st t = some st') :
    SlotsValid p (nextSlots slots t) (envOf st') := by
  intro e w hm
  simp only [nextSlots, List.mem_filter, List.mem_append, Bool.not_eq_true'] at hm
  obtain ⟨hm, hd⟩ := hm
  have hag : Agree e.vars (envOf st') (envOf st) :=
    hr_agree_of_keeps (fun u hu => (hk.keeps st st' t h u hu).symm) hd
  have hpre : ∃ v, e.eval p (envOf st) = some v ∧ v.val < 2 ^ w := by
    rcases hm with hm | hm
    · have hnb : ¬ SlotBad p (envOf st) (e, w) := fun hb => by
        have := hk.slot st t (e, w) hm hb
        rw [this] at h; simp at h
      by_cases he : ∃ v, e.eval p (envOf st) = some v ∧ v.val < 2 ^ w
      · exact he
      · exact absurd (fun v hv hlt => he ⟨v, hv, hlt⟩) hnb
    · exact hS e w hm
  obtain ⟨v, hv, hlt⟩ := hpre
  exact ⟨v, by rw [eval_congr p e hag]; exact hv, hlt⟩

/-! ## Unwrapping guarded hash arguments -/

theorem guardPhashExpr_const (D : Defs) (S : List (Expr × Nat)) (g : Expr) (reads : List Var) (k : Int) :
    guardPhashExpr D S g reads (.const k) = .const k := rfl

theorem asGuardSel_spec {e : Expr} {pos : Bool} {c a : Expr}
    (h : asGuardSel e = some (pos, c, a)) :
    (pos = true ∧ e = .select c a (.const 0)) ∨ (pos = false ∧ e = .select c (.const 0) a) := by
  cases e with
  | select cond x y =>
    simp only [asGuardSel] at h
    split at h
    · rename_i hy
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact Or.inl ⟨rfl, by rw [eq_of_beq hy]⟩
    · split at h
      · rename_i hx
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        exact Or.inr ⟨rfl, by rw [eq_of_beq hx]⟩
      · simp at h
  | _ => simp [asGuardSel] at h

theorem unwrapArg_cases (D : Defs) (S : List (Expr × Nat)) (g : Expr) (reads : List Var)
    (x : Expr) (ow : Option Nat) :
    unwrapArg D S g reads x ow = x ∨
    ∃ w c a pos, ow = some w ∧ unwrapArg D S g reads x (some w) = a ∧
      (∃ w', (a, w') ∈ S ∧ w' ≤ w) ∧
      (∀ u ∈ x.vars, u ∉ reads) ∧ (∀ u ∈ a.vars, u ∉ reads) ∧
      ((pos = true ∧ D.resolve x = .select c a (.const 0) ∧ (D.resolve g = c ∨ D.resolve g = D.resolve c)) ∨
       (pos = false ∧ D.resolve x = .select c (.const 0) a ∧ (D.isNot g c = true ∨ D.isNot g (D.resolve c) = true))) := by
  cases ow with
  | none => left; rfl
  | some w =>
    cases hgs : asGuardSel (D.resolve x) with
    | none => left; simp [unwrapArg, hgs]
    | some pca =>
      obtain ⟨pos, c, a⟩ := pca
      rcases asGuardSel_spec hgs with ⟨rfl, hres⟩ | ⟨rfl, hres⟩
      · by_cases hc : ((D.resolve g == c || D.resolve g == D.resolve c) &&
            S.any (fun (e, w') => e == a && decide (w' ≤ w)) &&
            (x.vars ++ c.vars ++ a.vars).all (fun v => !reads.contains v)) = true
        · have hrew : unwrapArg D S g reads x (some w) = a := by simp only [unwrapArg, hgs, hc, ↓reduceIte]
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true,
            decide_eq_true_eq, List.all_eq_true, List.mem_append, Bool.not_eq_true'] at hc
          obtain ⟨⟨hgc, ⟨e, w'⟩, hmem, heq, hw'⟩, hvars⟩ := hc
          have hmem' : (a, w') ∈ S := by
            have : e = a := heq
            rw [this] at hmem
            exact hmem
          exact Or.inr ⟨w, c, a, true, rfl, hrew, ⟨w', hmem', hw'⟩,
            (fun u hu => by simpa using hvars u (Or.inl (Or.inl hu))),
            (fun u hu => by simpa using hvars u (Or.inr hu)),
            Or.inl ⟨rfl, hres, hgc⟩⟩
        · left; simp only [unwrapArg, hgs, hc, Bool.false_eq_true, ↓reduceIte]
      · by_cases hc : ((D.isNot g c || D.isNot g (D.resolve c)) &&
            S.any (fun (e, w') => e == a && decide (w' ≤ w)) &&
            (x.vars ++ c.vars ++ a.vars).all (fun v => !reads.contains v)) = true
        · have hrew : unwrapArg D S g reads x (some w) = a := by simp only [unwrapArg, hgs, hc, ↓reduceIte]
          simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, beq_iff_eq,
            decide_eq_true_eq, List.all_eq_true, List.mem_append, Bool.not_eq_true'] at hc
          obtain ⟨⟨hgc, ⟨e, w'⟩, hmem, heq, hw'⟩, hvars⟩ := hc
          have hmem' : (a, w') ∈ S := by
            have : e = a := heq
            rw [this] at hmem
            exact hmem
          exact Or.inr ⟨w, c, a, false, rfl, hrew, ⟨w', hmem', hw'⟩,
            (fun u hu => by simpa using hvars u (Or.inl (Or.inl hu))),
            (fun u hu => by simpa using hvars u (Or.inr hu)),
            Or.inr ⟨rfl, hres, hgc⟩⟩
        · left; simp only [unwrapArg, hgs, hc, Bool.false_eq_true, ↓reduceIte]

theorem zero_lt_pow2 (w : Nat) : (0 : Fr).val < 2 ^ w := by
  have : (0 : Fr).val = 0 := rfl
  rw [this]
  exact Nat.pow_pos (by decide)

theorem unwrapArg_spec {D : Defs} {S : List (Expr × Nat)} {env : Env} (hD : D.Valid Crypto.prims env)
    (hS : SlotsValid Crypto.prims S env) {g : Expr} {reads : List Var} {gv : Fr} {b : Bool}
    (hg : g.eval Crypto.prims env = some gv) (hb : asBool gv = some b)
    (env' : Env) (hag : ∀ u, u ∉ reads → env' u = env u) (x : Expr) (ow : Option Nat) :
    (b = true → (unwrapArg D S g reads x ow).eval Crypto.prims env' = x.eval Crypto.prims env') ∧
    ((unwrapArg D S g reads x ow).eval Crypto.prims env').isSome = (x.eval Crypto.prims env').isSome ∧
    (∀ w vx vy, ow = some w → (unwrapArg D S g reads x (some w)).eval Crypto.prims env' = some vy →
      x.eval Crypto.prims env' = some vx →
      b = false → vx = vy ∨ (vx.val < 2 ^ w ∧ vy.val < 2 ^ w)) := by
  rcases unwrapArg_cases D S g reads x ow with h | ⟨w, c, a, pos, rfl, hrew, ⟨w', hmem, hw'⟩, hxv, hav, hkind⟩
  · rw [h]
    refine ⟨fun _ => rfl, rfl, ?_⟩
    intro w₀ vx vy hweq hvy hvx _
    cases ow <;> simp at hweq
    subst hweq
    rw [h] at hvy
    rw [hvx] at hvy
    exact Or.inl (Option.some.inj hvy)
  · rw [hrew]
    obtain ⟨va, hva, hva_lt⟩ := hS a w' hmem
    have hva' : a.eval Crypto.prims env' = some va := by
      rw [eval_congr Crypto.prims a (fun u hu => hag u (hav u hu))]; exact hva
    have hxe : x.eval Crypto.prims env' = some (if b then va else 0) := by
      rw [eval_congr Crypto.prims x (fun u hu => hag u (hxv u hu)), ← Defs.resolve_eval hD x]
      rcases hkind with ⟨_, hres, hgc⟩ | ⟨_, hres, hgc⟩
      · have hce : c.eval Crypto.prims env = some gv := by
          rcases hgc with h1 | h1
          · rw [← h1, Defs.resolve_eval hD]; exact hg
          · rw [← Defs.resolve_eval hD c, ← h1, Defs.resolve_eval hD]; exact hg
        rw [hres]
        cases b <;> simp [hce, hva, hb, Fr.ofInt_zero]
      · have hne : notv (c.eval Crypto.prims env) = some gv := by
          rcases hgc with h1 | h1
          · rw [← eval_not, ← isNot_eval hD h1, hg]
          · rw [← Defs.resolve_eval hD c, ← eval_not, ← isNot_eval hD h1, hg]
        obtain ⟨cv, hcv, hcb⟩ := asBool_notv hne hb
        rw [hres]
        cases b <;> simp [hcv, hva, hcb, Fr.ofInt_zero]
    refine ⟨fun hbt => by subst hbt; simp [hxe, hva'], ?_, ?_⟩
    · rw [hxe, hva']; rfl
    · intro w₀ vx vy hweq hvy hvx hbf
      cases hweq
      rw [hrew] at hvy
      rw [hxe, hbf] at hvx; simp at hvx; subst hvx
      rw [hva'] at hvy; simp at hvy; subst hvy
      right
      exact ⟨zero_lt_pow2 w, Nat.lt_of_lt_of_le hva_lt (Nat.pow_le_pow_right (by decide) hw')⟩

theorem guardPhashExpr_spec {D : Defs} {S : List (Expr × Nat)} {env : Env} (hD : D.Valid Crypto.prims env)
    (hS : SlotsValid Crypto.prims S env) {g : Expr} {reads : List Var} {gv : Fr} {b : Bool}
    (hg : g.eval Crypto.prims env = some gv) (hb : asBool gv = some b)
    (env' : Env) (hag : ∀ u, u ∉ reads → env' u = env u) (e : Expr) :
    (b = true → (guardPhashExpr D S g reads e).eval Crypto.prims env' = e.eval Crypto.prims env') ∧
    (b = false → ((guardPhashExpr D S g reads e).eval Crypto.prims env').isSome = (e.eval Crypto.prims env').isSome) := by
  cases e with
  | phash h al xs =>
    have hsp := fun x ow => unwrapArg_spec hD hS hg hb env' hag x ow
    constructor
    · intro hbt
      simp only [guardPhashExpr, eval_phash]
      rw [evalList_map_fst_eq (unwrapArg D S g reads) (fun x ow => (hsp x ow).1 hbt), alignWidths_fst]
    · intro hbf
      simp only [guardPhashExpr, eval_phash]
      let X := Expr.evalList Crypto.prims env' ((alignWidths al xs).map fun q => unwrapArg D S g reads q.1 q.2)
      let Y := Expr.evalList Crypto.prims env' xs
      have hXY : X.isSome = Y.isSome := by
        dsimp [X, Y]
        rw [evalList_map_fst_isSome (unwrapArg D S g reads) (fun q => (hsp q.1 q.2).2.1), alignWidths_fst]
      apply bind_isSome_transfer hXY
      intro vs' vs hvs' hvs
      have hsa := slotsAgree_alignWidths (unwrapArg D S g reads)
        (fun x w vx vy hvy hvx => (hsp x (some w)).2.2 w vx vy rfl hvy hvx hbf)
        al xs vs vs' hvs hvs'
      exact (phashOf_isSome_transfer hsa h).symm
  | _ => exact ⟨fun _ => rfl, fun _ => rfl⟩

/-! ## Rewriting ledger statements -/

theorem guardPhashStmt_exec {D : Defs} (S : List (Expr × Nat)) (st : RunState)
    (hD : D.Valid Crypto.prims st.env) (hS : SlotsValid Crypto.prims S st.env) :
    ∀ s : Stmt, (guardPhashStmt D S s).exec Crypto.prims st = s.exec Crypto.prims st
  | .ledger g reads ops => by
      simp only [guardPhashStmt]
      split
      · simp only [Stmt.exec, Option.bind_eq_bind]
        cases hg : g.eval Crypto.prims st.env with
        | none => rfl
        | some gv =>
          simp only [Option.bind_some, map_ops_isEmpty]
          split
          · rfl
          cases hb : asBool gv with
          | none => rfl
          | some b =>
            simp only [Option.bind_some]
            cases hr : readAll b st.env (reads.map fun v => (v, none)) st.pub with
            | none => rfl
            | some ep =>
              obtain ⟨env', pub'⟩ := ep
              have hkeep : ∀ u, u ∉ reads → env' u = st.env u := fun u hu =>
                hr_readAll_keeps _ _ _ _ _ hr u (by simpa [List.map_map, Function.comp_def] using hu)
              simp only [Option.bind_some]
              rw [ledgerGroups_congr _ (guardPhashExpr_const D S g reads)
                (fun hbt e => (guardPhashExpr_spec hD hS hg hb env' hkeep e).1 hbt)
                (fun hbf e => (guardPhashExpr_spec hD hS hg hb env' hkeep e).2 hbf)]
      · rfl
  | .bind .. | .assert .. | .constrain .. | .witness .. | .bindVal .. | .constrainEq .. | .unpack ..
  | .witnessTyped .. | .ledgerTyped .. => rfl

theorem guardPhashStmt_step {ω σ : Type} {D : Defs} (S : List (Expr × Nat)) (O : Exec.Oracles ω σ)
    (st : Exec.State ω σ) (hD : D.Valid Crypto.prims st.env) (hS : SlotsValid Crypto.prims S st.env) :
    ∀ s : Stmt, Exec.step Crypto.prims O st (guardPhashStmt D S s) = Exec.step Crypto.prims O st s
  | .ledger g reads ops => by
      simp only [guardPhashStmt]
      split
      · simp only [Exec.step, Option.bind_eq_bind]
        cases hg : g.eval Crypto.prims st.env with
        | none => rfl
        | some gv =>
          simp only [Option.bind_some, map_ops_isEmpty]
          split
          · rfl
          cases hb : asBool gv with
          | none => rfl
          | some b =>
            simp only [Option.bind_some]
            cases b with
            | true =>
              simp only [ite_true]
              rw [request_congr _ (fun e => (guardPhashExpr_spec hD hS hg hb st.env (fun _ _ => rfl) e).1 rfl)]
              cases Exec.request Crypto.prims st.env ops with
              | none => rfl
              | some req =>
                simp only [Option.bind_some]
                cases O.ledger req st.ledger with
                | none => rfl
                | some vl =>
                  obtain ⟨vals, l⟩ := vl
                  simp only [Option.bind_some]
                  cases ha : Exec.assign st.env (reads.map fun v => (v, none)) vals with
                  | none => rfl
                  | some env' =>
                    have hkeep : ∀ u, u ∉ reads → env' u = st.env u := fun u hu =>
                      hr_assign_keeps _ _ _ _ ha u (by simpa [List.map_map, Function.comp_def] using hu)
                    simp only [Option.bind_some]
                    rw [ledgerGroups_congr _ (guardPhashExpr_const D S g reads)
                      (fun hbt e => (guardPhashExpr_spec hD hS hg hb env' hkeep e).1 hbt)
                      (fun hbf e => (guardPhashExpr_spec hD hS hg hb env' hkeep e).2 hbf)]
            | false =>
              simp only [Bool.false_eq_true, ite_false]
              cases ha : Exec.assign st.env (reads.map fun v => (v, none)) (reads.map fun _ => 0) with
              | none => rfl
              | some env' =>
                have hkeep : ∀ u, u ∉ reads → env' u = st.env u := fun u hu =>
                  hr_assign_keeps _ _ _ _ ha u (by simpa [List.map_map, Function.comp_def] using hu)
                simp only [Option.bind_some]
                rw [ledgerGroups_congr _ (guardPhashExpr_const D S g reads)
                  (fun hbt e => (guardPhashExpr_spec hD hS hg hb env' hkeep e).1 hbt)
                  (fun hbf e => (guardPhashExpr_spec hD hS hg hb env' hkeep e).2 hbf)]
      · rfl
  | .bind .. | .assert .. | .constrain .. | .witness .. | .bindVal .. | .constrainEq .. | .unpack ..
  | .witnessTyped .. | .ledgerTyped .. => rfl

/-! ## The pass -/

section Runner
variable {S : Type} {envOf : S → Env} {step : S → Stmt → Option S}

theorem runL_guardPhashGo (hs : StepOK Crypto.prims envOf step) (hk : SlotStepOK Crypto.prims envOf step)
    (hstmt : ∀ (D : Defs) (sl : List (Expr × Nat)) (st : S) (s : Stmt),
      D.Valid Crypto.prims (envOf st) → SlotsValid Crypto.prims sl (envOf st) →
      step st (guardPhashStmt D sl s) = step st s) :
    ∀ (D : Defs) (sl : List (Expr × Nat)) (L : List Stmt) (st : S),
      D.Valid Crypto.prims (envOf st) → SlotsValid Crypto.prims sl (envOf st) →
      runL step (guardPhashGo D sl L) st = runL step L st
  | _, _, [], _, _, _ => rfl
  | D, sl, s :: rest, st, hD, hS => by
      simp only [guardPhashGo, runL, hstmt D sl st s hD hS]
      cases h : step st s with
      | none => rfl
      | some st' =>
        exact runL_guardPhashGo hs hk hstmt (D.after s) (nextSlots sl s) rest st'
          (Defs.valid_after hs hD h) (SlotsValid.after hk hS h)

end Runner

/-- `Circuit.guardPhash` does not change a run with Damp's hash functions. -/
theorem Circuit.guardPhash_run (c : Circuit) (inputs priv pub : List Fr) :
    c.guardPhash.run Crypto.prims inputs priv pub = c.run Crypto.prims inputs priv pub := by
  simp only [Circuit.run, Circuit.guardPhash, List.toList_toArray]
  congr 1; funext env; congr 1
  rw [execAll_eq_runL, execAll_eq_runL,
    runL_guardPhashGo (exec_stepOK _) exec_slotStepOK
      (fun D sl st s hD hS => guardPhashStmt_exec sl st hD hS s)
      _ _ _ _ (Defs.valid_nil _ _) (SlotsValid.nil _ _)]

/-- ... nor what the executor does. -/
theorem Circuit.guardPhash_exec {ω σ : Type} (O : Exec.Oracles ω σ) (c : Circuit)
    (inputs : List Fr) (private_ : ω) (ledger : σ) :
    Exec.run Crypto.prims O c.guardPhash inputs private_ ledger = Exec.run Crypto.prims O c inputs private_ ledger := by
  simp only [Exec.run, Circuit.guardPhash, List.toList_toArray]
  congr 1; funext env; congr 1
  rw [steps_eq_runL, steps_eq_runL,
    runL_guardPhashGo (step_stepOK _ O) (step_slotStepOK O)
      (fun D sl st s hD hS => guardPhashStmt_step sl O st hD hS s)
      _ _ _ _ (Defs.valid_nil _ _) (SlotsValid.nil _ _)]

/-- `Circuit.guardPhash` is sound for Damp's hash functions (`--O3`). -/
theorem Circuit.guardPhash_soundFor : Pass.SoundFor Crypto.prims Circuit.guardPhash :=
  ⟨fun c i pr pu => by rw [Circuit.guardPhash_run], fun O c i w l => by rw [Circuit.guardPhash_exec]⟩

theorem guardPhashStmt_ledgerProblem (D : Defs) (sl : List (Expr × Nat)) :
    ∀ s : Stmt, s.ledgerProblem = none → (guardPhashStmt D sl s).ledgerProblem = none
  | .ledger g reads ops, h => by
      simp only [guardPhashStmt]
      split
      · rename_i hp
        simp only [Stmt.ledgerProblem]
        exact Option.isNone_iff_eq_none.mp hp
      · exact h
  | .bind .., h | .assert .., h | .constrain .., h | .witness .., h | .bindVal .., h | .constrainEq .., h
  | .unpack .., h | .witnessTyped .., h | .ledgerTyped .., h => h

theorem guardPhashGo_ledgerProblem : ∀ (D : Defs) (sl : List (Expr × Nat)) (L : List Stmt),
    (∀ s ∈ L, s.ledgerProblem = none) → ∀ s ∈ guardPhashGo D sl L, s.ledgerProblem = none
  | _, _, [], _ => by simp [guardPhashGo]
  | D, sl, s :: rest, h => by
      intro x hx
      simp only [guardPhashGo, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact guardPhashStmt_ledgerProblem D sl s (h s (by simp))
      · exact guardPhashGo_ledgerProblem (D.after s) (nextSlots sl s) rest
          (fun y hy => h y (by simp [hy])) x hx

/-- Ledger statements remain well formed under `Circuit.guardPhash`. -/
theorem guardPhash_ledgerProblem (c : Circuit) (h : ∀ s ∈ c.body.toList, s.ledgerProblem = none) :
    ∀ s ∈ c.guardPhash.body.toList, s.ledgerProblem = none := by
  simpa [Circuit.guardPhash] using guardPhashGo_ledgerProblem _ _ _ h

end Damp.IR
