/-
Soundness of `Circuit.deadPhash` (`Damp/Optimize/DeadPhash.lean`) for
`Damp.Crypto.prims` (`Pass.SoundFor Crypto.prims`) and ledger well-formedness
(`deadPhash_ledgerProblem`).
-/
import Damp.Optimize.DeadPhash
import Damp.Proofs.Optimize.SoundFor
import Damp.Proofs.Optimize.HashRanges
import Damp.Proofs.Optimize.ShareHashes
import Damp.Proofs.Prune
import Damp.Proofs.Optimize.Bounds

set_option linter.unusedSimpArgs false

namespace Damp.IR
open Damp.Zkir (Prims AlignAtom fitsBits Group)
open Damp.Exec
open Damp.Emit (Agree Agree.mono Agree.left Agree.right Agree.set Agree.set_left
  eval_congr evalList_congr varsList_eq_flatMap stmt_congr annotate annotate_map uses)

private theorem agree_symm {L : List Var} {e₁ e₂ : Env} (h : Agree L e₁ e₂) : Agree L e₂ e₁ :=
  fun v hv => (h v hv).symm

private theorem execAll_app (p : Prims) : ∀ (a b : List Stmt) (s : RunState),
    execAll p (a ++ b) s = (execAll p a s).bind (execAll p b)
  | [], _, _ => rfl
  | st :: a, b, s => by
      simp only [List.cons_append, execAll, Option.bind_eq_bind]
      cases st.exec p s with
      | none => rfl
      | some mid => exact execAll_app p a b mid

/-! ## Alignment shape and slot widths -/

theorem alignShapeOk_length {α β : Type} :
    ∀ (al : List AlignAtom) (xs : List α) (ys : List β),
      xs.length = ys.length → alignShapeOk al xs = alignShapeOk al ys
  | [], _, _, _ => rfl
  | .compress :: _, _, _, _ => rfl
  | .field :: _, [], [], _ => rfl
  | .field :: _, [], _ :: _, h => by simp at h
  | .field :: _, _ :: _, [], h => by simp at h
  | .field :: al, _ :: xs, _ :: ys, h => by
      simp only [alignShapeOk]
      exact alignShapeOk_length al xs ys (by simp at h; omega)
  | .bytes n :: al, xs, ys, h => by
      simp only [alignShapeOk, h]
      congr 1
      exact alignShapeOk_length al _ _ (by simp [h])

theorem alignSlots_lt_255 {α : Type} :
    ∀ (al : List AlignAtom) (xs : List α) (y : α × Nat), y ∈ alignSlots al xs → y.2 < 255
  | [], _, _, h => by simp [alignSlots] at h
  | .compress :: _, _, _, h => by simp [alignSlots] at h
  | .field :: _, [], _, h => by simp [alignSlots] at h
  | .field :: al, _ :: xs, y, h => by
      simp only [alignSlots] at h
      exact alignSlots_lt_255 al xs y h
  | .bytes n :: al, xs, y, h => by
      simp only [alignSlots] at h
      by_cases hlen : xs.length < n / 31 + (if n % 31 ≠ 0 then 1 else 0)
      · simp only [hlen, ite_true, List.not_mem_nil] at h
      simp only [hlen, ite_false] at h
      by_cases hz : n % 31 = 0
      · simp only [hz, ite_true] at h
        rcases List.mem_append.mp h with h | h
        · simp only [List.mem_map] at h
          obtain ⟨_, _, rfl⟩ := h; omega
        · exact alignSlots_lt_255 al _ y h
      · simp only [hz, ite_false] at h
        cases xs with
        | nil => simp at h
        | cons _ r =>
            simp only [List.mem_cons, List.mem_append, List.mem_map] at h
            rcases h with rfl | ⟨_, _, rfl⟩ | h
            · have := Nat.mod_lt n (by decide : 0 < 31); omega
            · omega
            · exact alignSlots_lt_255 al _ y h

theorem binaryRepr_of_alignShapeOk :
    ∀ (al : List AlignAtom) (vs : List Fr),
      alignShapeOk al vs = true →
      (∀ y ∈ alignSlots al vs, y.1.val < 2 ^ y.2) →
      (Crypto.binaryRepr al vs).isSome = true
  | [], _, _, _ => by simp [Crypto.binaryRepr]
  | .compress :: _, _, h, _ => by simp [alignShapeOk] at h
  | .field :: _, [], h, _ => by simp [alignShapeOk] at h
  | .field :: al, v :: vs, h, hf => by
      simp only [alignShapeOk] at h
      simp only [alignSlots] at hf
      have ih := binaryRepr_of_alignShapeOk al vs h hf
      simp only [Crypto.binaryRepr, Crypto.parseAtom, Option.bind_eq_bind, Option.bind_some]
      cases hb : Crypto.binaryRepr al vs <;> simp_all
  | .bytes n :: al, vs, h, hf => by
      simp only [alignShapeOk, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hlen, hrest⟩ := h
      have hlen' : ¬ vs.length < n / 31 + (if n % 31 ≠ 0 then 1 else 0) := by omega
      simp only [alignSlots, hlen', ite_false] at hf
      have hrest_fits : ∀ y ∈ alignSlots al (if n % 31 = 0 then vs.drop (n / 31) else vs.tail.drop (n / 31)),
          y.1.val < 2 ^ y.2 := by
        intro y hy
        by_cases hz : n % 31 = 0
        · simp only [hz, ite_true] at hy hf
          exact hf y (List.mem_append_right _ hy)
        · simp only [hz, ite_false] at hy hf
          cases vs with
          | nil => simp [hz] at hlen
          | cons v0 r =>
              simp only [List.tail_cons] at hy
              exact hf y (List.mem_cons_of_mem _ (List.mem_append_right _ hy))
      have hdrop_eq : (if n % 31 = 0 then vs.drop (n / 31) else vs.tail.drop (n / 31)) =
          vs.drop (n / 31 + (if n % 31 ≠ 0 then 1 else 0)) := by
        by_cases hz : n % 31 = 0
        · simp [hz]
        · cases vs with
          | nil => simp [hz] at hlen
          | cons v0 r => simp [hz, List.drop_succ_cons]
      have hrest' : alignShapeOk al (if n % 31 = 0 then vs.drop (n / 31) else vs.tail.drop (n / 31)) = true := by
        rw [hdrop_eq]; exact hrest
      obtain ⟨bs', hp'⟩ := parseBytesAtom_of_fits hlen'
        (fun hz y hy => by
          simp only [hz, ite_true] at hf
          exact hf (y, 248) (List.mem_append_left _ (List.mem_map.mpr ⟨y, hy, rfl⟩)))
        (fun hz y r he => by
          subst he
          simp only [hz, ite_false] at hf
          refine ⟨hf (y, 8 * (n % 31)) (List.mem_cons_self ..), fun z hz' => ?_⟩
          exact hf (z, 248) (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨z, hz', rfl⟩))))
      have ih := binaryRepr_of_alignShapeOk al _ hrest' hrest_fits
      simp only [Crypto.binaryRepr, Crypto.parseAtom, hp', Option.bind_eq_bind, Option.bind_some]
      cases hb : Crypto.binaryRepr al _ <;> simp_all

/-! ## Reverse slot evaluation -/

theorem evalList_mem_rev {p : Prims} {env : Env} :
    ∀ {xs : List Expr} {vals : List Fr}, Expr.evalList p env xs = some vals →
      ∀ v ∈ vals, ∃ e ∈ xs, e.eval p env = some v
  | [], vals, h, v, hv => by
      simp [Expr.evalList] at h; subst h; simp at hv
  | x :: xs, vals, h, v, hv => by
      simp only [Expr.evalList, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨y, hy, ys, hys, rfl⟩ := h
      simp only [List.mem_cons] at hv
      rcases hv with rfl | hv
      · exact ⟨x, List.mem_cons_self .., hy⟩
      · obtain ⟨e, he, hev⟩ := evalList_mem_rev hys v hv
        exact ⟨e, List.mem_cons_of_mem _ he, hev⟩

theorem evalList_take_slots_rev {p : Prims} {env : Env} {xs : List Expr} {vals : List Fr} (k : Nat)
    (h : Expr.evalList p env xs = some vals) :
    ∀ y ∈ (vals.take k).map (·, 248), ∃ e, e ∈ xs.take k ∧ y.2 = 248 ∧ e.eval p env = some y.1 := by
  intro y hy
  simp only [List.mem_map] at hy
  obtain ⟨v, hv, rfl⟩ := hy
  obtain ⟨e, he, hev⟩ := evalList_mem_rev (hr_evalList_take k h) v hv
  exact ⟨e, he, rfl, hev⟩

theorem alignSlots_eval_rev {p : Prims} {env : Env} :
    ∀ (al : List AlignAtom) (xs : List Expr) (vals : List Fr), Expr.evalList p env xs = some vals →
      ∀ y ∈ alignSlots al vals, ∃ e w, (e, w) ∈ alignSlots al xs ∧ w = y.2 ∧ e.eval p env = some y.1
  | [], _, _, _, _, hy => by simp [alignSlots] at hy
  | .compress :: _, _, _, _, _, hy => by simp [alignSlots] at hy
  | .field :: _, [], vals, h, _, hy => by
      have hl := hr_evalList_length h
      cases vals with
      | nil => simp [alignSlots] at hy
      | cons _ _ => simp at hl
  | .field :: al, x :: xs, vals, h, y, hy => by
      simp only [Expr.evalList, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at h
      obtain ⟨_, _, vs, hvs, rfl⟩ := h
      simp only [alignSlots] at hy ⊢
      exact alignSlots_eval_rev al xs vs hvs y hy
  | .bytes n :: al, xs, vals, h, y, hy => by
      have hl := hr_evalList_length h
      simp only [alignSlots] at hy ⊢
      rw [hl] at hy
      by_cases hlen : xs.length < n / 31 + (if n % 31 ≠ 0 then 1 else 0)
      · simp only [hlen, ↓reduceIte, List.not_mem_nil] at hy
      simp only [hlen, ↓reduceIte] at hy ⊢
      by_cases hz : n % 31 = 0
      · simp only [hz, ↓reduceIte] at hy ⊢
        rcases List.mem_append.mp hy with hy | hy
        · obtain ⟨e, he, hw, hev⟩ := evalList_take_slots_rev (n / 31) h y hy
          exact ⟨e, 248, List.mem_append_left _ (List.mem_map.mpr ⟨e, he, rfl⟩), hw.symm, hev⟩
        · obtain ⟨e, w, he, hw, hev⟩ := alignSlots_eval_rev al _ _ (hr_evalList_drop (n / 31) h) y hy
          exact ⟨e, w, List.mem_append_right _ he, hw, hev⟩
      · simp only [hz, ↓reduceIte] at hy ⊢
        cases xs with
        | nil => simp [hz] at hlen
        | cons x r =>
            simp only [Expr.evalList, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.pure_def, Option.some.injEq] at h
            obtain ⟨u, hu, us, hus, rfl⟩ := h
            simp only [List.mem_cons, List.mem_append] at hy ⊢
            rcases hy with rfl | hy | hy
            · exact ⟨x, 8 * (n % 31), Or.inl rfl, rfl, hu⟩
            · obtain ⟨e, he, hw, hev⟩ := evalList_take_slots_rev (n / 31) hus y hy
              exact ⟨e, 248, Or.inr (Or.inl (List.mem_map.mpr ⟨e, he, rfl⟩)), hw.symm, hev⟩
            · obtain ⟨e, w, he, hw, hev⟩ := alignSlots_eval_rev al _ _ (hr_evalList_drop (n / 31) hus) y hy
              exact ⟨e, w, Or.inr (Or.inr he), hw, hev⟩

/-! ## Range checks for a dead phash -/

theorem range_holds_bits_iff (x : Fr) {w : Nat} (hw : w < 255) :
    Range.holds x (.bits w) = true ↔ x.val < 2 ^ w := by
  simp [Range.holds, fitsBits, Zkir.frBits, hw]

theorem deadPhashChecks_all_lt_255 (f : Bounds.UB) (al : List AlignAtom) (xs : List Expr) :
    ∀ st ∈ deadPhashChecks f al xs, ∃ e w, st = .constrain e (.bits w) ∧ w < 255 := by
  intro st hst
  simp only [deadPhashChecks, List.mem_map, List.mem_filter, Prod.exists] at hst
  obtain ⟨e, w, ⟨hm, _⟩, rfl⟩ := hst
  exact ⟨e, w, rfl, alignSlots_lt_255 al xs (e, w) hm⟩

theorem deadPhashChecks_local (f : Bounds.UB) (al : List AlignAtom) (xs : List Expr) :
    ∀ st ∈ deadPhashChecks f al xs, Exec.Stmt.isLocal st = true := by
  intro st hst
  obtain ⟨e, w, rfl, _⟩ := deadPhashChecks_all_lt_255 f al xs st hst
  rfl

theorem execAll_deadPhashChecks_fwd {e₁ e₂ : Env} {priv pub : List Fr} {groups : List Group}
    {f : Bounds.UB} {al : List AlignAtom} {xs : List Expr} {vals : List Fr}
    (hag : Agree ((deadPhashChecks f al xs).flatMap uses) e₁ e₂)
    (hxs : Expr.evalList Crypto.prims e₁ xs = some vals)
    (hbin : (Crypto.binaryRepr al vals).isSome = true) :
    execAll Crypto.prims (deadPhashChecks f al xs) { env := e₂, priv, pub, groups } =
      some { env := e₂, priv, pub, groups } := by
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hbin
  have hslots := hr_binaryRepr_slots al vals bs hbs
  suffices H : ∀ cs : List Stmt,
      Agree (cs.flatMap uses) e₁ e₂ →
      (∀ st ∈ cs, ∃ e w, st = .constrain e (.bits w) ∧ (e, w) ∈ alignSlots al xs) →
      execAll Crypto.prims cs { env := e₂, priv, pub, groups } = some { env := e₂, priv, pub, groups } by
    apply H (deadPhashChecks f al xs) hag
    intro st hst
    simp only [deadPhashChecks, List.mem_map, List.mem_filter, Prod.exists] at hst
    obtain ⟨e, w, ⟨hm, _⟩, rfl⟩ := hst
    exact ⟨e, w, rfl, hm⟩
  intro cs hcs_ag hcs
  induction cs with
  | nil => rfl
  | cons st rest ih =>
      obtain ⟨e, w, rfl, hm⟩ := hcs st (List.mem_cons_self ..)
      simp only [List.flatMap_cons] at hcs_ag
      obtain ⟨v, hv, hmem⟩ := alignSlots_eval al xs vals hxs (e, w) hm
      have hv₂ : e.eval Crypto.prims e₂ = some v := by
        rw [← eval_congr Crypto.prims e (by simpa [uses] using hcs_ag.left)]; exact hv
      have hlt : v.val < 2 ^ w := hslots (v, w) hmem
      have hw : w < 255 := alignSlots_lt_255 al xs (e, w) hm
      have hst : (Stmt.constrain e (.bits w)).exec Crypto.prims { env := e₂, priv, pub, groups } =
          some { env := e₂, priv, pub, groups } := by
        simp [Stmt.exec, hv₂, (range_holds_bits_iff v hw).mpr hlt]
      simp only [execAll, hst, Option.bind_eq_bind, Option.bind_some]
      exact ih hcs_ag.right (fun s hs => hcs s (List.mem_cons_of_mem _ hs))

theorem execAll_deadPhashChecks_rev {p : Prims} {cs : List Stmt} {s s' : RunState}
    (hcs : ∀ st ∈ cs, ∃ e w, st = .constrain e (.bits w) ∧ w < 255)
    (hrun : execAll p cs s = some s') :
    s' = s ∧ ∀ e w, .constrain e (.bits w) ∈ cs → ∃ x, e.eval p s.env = some x ∧ x.val < 2 ^ w := by
  induction cs generalizing s with
  | nil =>
      simp only [execAll, Option.some.injEq] at hrun
      exact ⟨hrun.symm, fun _ _ h => nomatch h⟩
  | cons st rest ih =>
      obtain ⟨e, w, rfl, hw⟩ := hcs st (List.mem_cons_self ..)
      simp only [execAll, Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrun
      obtain ⟨mid, ⟨x, hx, hh⟩, hrest⟩ := hrun
      split at hh
      · next hholds =>
        simp only [Option.pure_def, Option.some.injEq] at hh
        subst hh
        obtain ⟨hs', hall⟩ := ih (fun t ht => hcs t (List.mem_cons_of_mem _ ht)) hrest
        refine ⟨hs', fun e' w' hm => ?_⟩
        rcases List.mem_cons.mp hm with heq | hm
        · cases heq
          exact ⟨x, hx, (range_holds_bits_iff x hw).mp hholds⟩
        · exact hall e' w' hm
      · cases hh

/-! ## Executor step congruence -/

section StepCongr
variable {p : Prims} {e₁ e₂ : Env}

private theorem aligned_mapM_congr (v : Impact.Aligned Expr) (hv : Agree (v.vals.flatMap Expr.vars) e₁ e₂) :
    v.mapM (Expr.eval p e₁) = v.mapM (Expr.eval p e₂) := by
  simp only [Impact.Aligned.mapM]
  rw [← varsList_eq_flatMap] at hv
  have hev := evalList_congr p v.vals hv
  have hm : ∀ (env : Env) (l : List Expr), l.mapM (Expr.eval p env) = Expr.evalList p env l := by
    intro env l
    induction l with
    | nil => rfl
    | cons a l ihl => simp [List.mapM_cons, Expr.evalList, ihl]
  rw [hm e₁ v.vals, hm e₂ v.vals, hev]

private theorem alignedList_mapM_congr :
    ∀ (vs : List (Impact.Aligned Expr)),
      Agree ((vs.flatMap fun k => Impact.Aligned.encode Expr.const k).flatMap Expr.vars) e₁ e₂ →
      vs.mapM (Impact.Aligned.mapM (Expr.eval p e₁)) = vs.mapM (Impact.Aligned.mapM (Expr.eval p e₂))
  | [], _ => rfl
  | v :: vs, hvs => by
      simp only [List.flatMap_cons, List.flatMap_append] at hvs
      have hv1 : Agree (v.vals.flatMap Expr.vars) e₁ e₂ :=
        hvs.left.mono fun u hu => by simp [Impact.Aligned.encode, hu]
      have hv2 := alignedList_mapM_congr vs hvs.right
      simp only [List.mapM_cons, aligned_mapM_congr v hv1, hv2]

mutual
private theorem stateLit_mapM_congr :
    ∀ (s : Impact.StateLit Expr),
      Agree ((s.encode Expr.const).flatMap Expr.vars) e₁ e₂ →
      s.mapM (Expr.eval p e₁) = s.mapM (Expr.eval p e₂)
  | .null, _ => rfl
  | .emptyMap, _ => rfl
  | .emptyMerkleTree _, _ => rfl
  | .cell v, hs => by
      simp only [Impact.StateLit.mapM]
      have hv : Agree (v.vals.flatMap Expr.vars) e₁ e₂ :=
        hs.mono fun u hu => by
          simp only [Impact.StateLit.encode, Impact.Aligned.encode, List.flatMap_cons,
            List.flatMap_append, List.mem_append]
          exact Or.inr (Or.inr hu)
      rw [aligned_mapM_congr v hv]
  | .array es, hs => by
      simp only [Impact.StateLit.mapM]
      have hes : Agree ((Impact.StateLit.encodeList Expr.const es).flatMap Expr.vars) e₁ e₂ :=
        hs.mono fun u hu => by
          simp only [Impact.StateLit.encode, List.flatMap_cons, List.mem_append]
          exact Or.inr hu
      rw [stateLitList_mapM_congr es hes]
private theorem stateLitList_mapM_congr :
    ∀ (ls : List (Impact.StateLit Expr)),
      Agree ((Impact.StateLit.encodeList Expr.const ls).flatMap Expr.vars) e₁ e₂ →
      Impact.StateLit.mapMList (Expr.eval p e₁) ls = Impact.StateLit.mapMList (Expr.eval p e₂) ls
  | [], _ => rfl
  | a :: ls, hls => by
      simp only [Impact.StateLit.encodeList, List.flatMap_append] at hls
      simp only [Impact.StateLit.mapMList, stateLit_mapM_congr a hls.left, stateLitList_mapM_congr ls hls.right]
end

theorem op_mapM_congr (op : Impact.Op Expr) (h : Agree ((op.encode Expr.const).flatMap Expr.vars) e₁ e₂) :
    op.mapM (Expr.eval p e₁) = op.mapM (Expr.eval p e₂) := by
  cases op with
  | lt | eq | type | size | and | or | neg | log | root | pop | add | sub | member | ckpt
  | pushNull _ | rem _ | dup _ | swap _ | ins _ _ | branch _ | jmp _ | concat _ | concatCached _ =>
      rfl
  | addi i =>
      have hi : Agree i.vars e₁ e₂ := h.mono fun u hu => by simp [Impact.Op.encode, Expr.vars, hu]
      simp only [Impact.Op.mapM, eval_congr p i hi]
  | subi i =>
      have hi : Agree i.vars e₁ e₂ := h.mono fun u hu => by simp [Impact.Op.encode, Expr.vars, hu]
      simp only [Impact.Op.mapM, eval_congr p i hi]
  | popeq c a r =>
      have hr : Agree (Expr.varsList r) e₁ e₂ := by
        rw [varsList_eq_flatMap]
        refine h.mono fun u hu => ?_
        simp [Impact.Op.encode, Expr.vars, hu]
      have hm : ∀ (env : Env) (l : List Expr), l.mapM (Expr.eval p env) = Expr.evalList p env l := by
        intro env l; induction l with | nil => rfl | cons x xs ih => simp [List.mapM_cons, Expr.evalList, ih]
      simp only [Impact.Op.mapM, hm e₁ r, hm e₂ r, evalList_congr p r hr]
  | push s v =>
      have hv : Agree (v.vals.flatMap Expr.vars) e₁ e₂ := h.mono fun u hu => by
        simp [Impact.Op.encode, Impact.Aligned.encode, Expr.vars, hu]
      simp only [Impact.Op.mapM, aligned_mapM_congr v hv]
  | idx c pp path =>
      have hp : Agree ((path.flatMap fun k => Impact.Aligned.encode Expr.const k).flatMap Expr.vars) e₁ e₂ :=
        h.mono fun u hu => by
          simp [Impact.Op.encode, Expr.vars, hu]
      simp only [Impact.Op.mapM, alignedList_mapM_congr path hp]
  | idxStack pre =>
      have hp : Agree ((pre.flatMap fun k => Impact.Aligned.encode Expr.const k).flatMap Expr.vars) e₁ e₂ :=
        h.mono fun u hu => by
          simp [Impact.Op.encode, Expr.vars, hu]
      simp only [Impact.Op.mapM, alignedList_mapM_congr pre hp]
  | pushState s v =>
      have hv : Agree ((v.encode Expr.const).flatMap Expr.vars) e₁ e₂ :=
        h.mono fun u hu => by
          simp only [Impact.Op.encode, List.flatMap_cons, List.mem_append]
          exact Or.inr hu
      simp only [Impact.Op.mapM, stateLit_mapM_congr v hv]

theorem deadPhash_request_congr (p : Prims) {e₁ e₂ : Env} :
    ∀ ops : List (Impact.Op Expr),
      Agree (ops.flatMap fun op => (op.encode Expr.const).flatMap Expr.vars) e₁ e₂ →
      Exec.request p e₁ ops = Exec.request p e₂ ops
  | [], _ => rfl
  | op :: ops, h => by
      have h' : Agree ((op.encode Expr.const).flatMap Expr.vars ++
          ops.flatMap fun op => (op.encode Expr.const).flatMap Expr.vars) e₁ e₂ := by
        simpa using h
      simp only [Exec.request, op_mapM_congr op h'.left, deadPhash_request_congr p ops h'.right]

end StepCongr

theorem assign_congr {L : List Var} :
    ∀ (outs : List (Var × Option Range)) (e₁ e₂ : Env) (vals : List Fr) (e₁' : Env),
      Agree L e₁ e₂ → Exec.assign e₁ outs vals = some e₁' →
      ∃ e₂', Exec.assign e₂ outs vals = some e₂' ∧ Agree L e₁' e₂'
  | [], e₁, e₂, [], e₁', h, ha => by
      simp only [Exec.assign, Option.some.injEq] at ha
      subst ha; exact ⟨e₂, rfl, h⟩
  | [], _, _, _ :: _, _, _, ha => by simp [Exec.assign] at ha
  | _ :: _, _, _, [], _, _, ha => by simp [Exec.assign] at ha
  | (v, rg) :: outs, e₁, e₂, x :: xs, e₁', h, ha => by
      simp only [Exec.assign] at ha ⊢
      cases rg with
      | none => exact assign_congr outs (e₁.set v x) (e₂.set v x) xs e₁' (h.set v x) ha
      | some r =>
          by_cases hh : r.holds x
          · simp only [hh, ite_true] at ha ⊢
            exact assign_congr outs (e₁.set v x) (e₂.set v x) xs e₁' (h.set v x) ha
          · simp [hh] at ha

theorem agree_of_optRel {L vs : List Var} {e₁ e₂ : Env} {r₁ r₂ : Option Env}
    (h : Agree L e₁ e₂)
    (hp : OptRel (fun a b => (∀ w ∈ vs, a w = b w) ∧ (∀ w, w ∉ vs → a w = e₁ w ∧ b w = e₂ w)) r₁ r₂)
    {e₁' : Env} (hr : r₁ = some e₁') : ∃ e₂', r₂ = some e₂' ∧ Agree L e₁' e₂' := by
  subst hr
  cases r₂ with
  | none => exact hp.elim
  | some e₂' =>
    obtain ⟨hin, hout⟩ := hp
    refine ⟨e₂', rfl, fun w hw => ?_⟩
    by_cases hm : w ∈ vs
    · exact hin w hm
    · exact (hout w hm).1.trans ((h w hw).trans (hout w hm).2.symm)

theorem encodeArgList_congr (p : Prims) {e₁ e₂ : Env} :
    ∀ args : List Expr, Agree (Expr.varsList args) e₁ e₂ →
      Exec.encodeArgList p e₁ args = Exec.encodeArgList p e₂ args
  | [], _ => rfl
  | a :: rest, h => by
      rw [varsList_eq_flatMap, List.flatMap_cons] at h
      have h2 : Agree (Expr.varsList rest) e₁ e₂ := by rw [varsList_eq_flatMap]; exact h.right
      simp only [Exec.encodeArgList, Damp.Emit.evalVal_congr p a h.left, encodeArgList_congr p rest h2]

theorem step_congr {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) {L : List Var}
    (st : Stmt) (e₁ e₂ : Env) (priv pub : List Fr) (groups : List Group) (private_ : ω) (ledger : σ)
    (s₁ : Exec.State ω σ)
    (h : Agree (uses st ++ L) e₁ e₂)
    (hrun : Exec.step p O { env := e₁, priv, pub, groups, private_, ledger } st = some s₁) :
    ∃ e₂', Exec.step p O { env := e₂, priv, pub, groups, private_, ledger } st =
        some { s₁ with env := e₂' } ∧
      Agree (uses st ++ L) s₁.env e₂' := by
  by_cases hl : Exec.Stmt.isLocal st = true
  · rw [Exec.step_local p O hl] at hrun ⊢
    simp only [Exec.State.toRun, Option.map_eq_some_iff] at hrun ⊢
    obtain ⟨r, hr, rfl⟩ := hrun
    obtain ⟨e₂', hr₂, hag⟩ := stmt_congr p st e₁ e₂ [] [] [] r h hr
    exact ⟨e₂', ⟨{ env := e₂', priv := r.priv, pub := r.pub, groups := r.groups }, hr₂, rfl⟩, hag⟩
  · cases st with
    | bind | assert | constrain => simp [Exec.Stmt.isLocal] at hl
    | witness guard name args outs shape =>
        simp only [Exec.step] at hrun ⊢
        have huses := h.left
        simp only [uses] at huses
        have hg : guard.eval p e₁ = guard.eval p e₂ := eval_congr p guard huses.left
        have hargs : Expr.evalList p e₁ args = Expr.evalList p e₂ args :=
          evalList_congr p args huses.right
        rw [← hg]
        cases hx : guard.eval p e₁ with
        | none => simp [hx] at hrun
        | some g =>
            simp only [hx, Option.bind_eq_bind, Option.bind_some] at hrun ⊢
            by_cases hempty : outs.isEmpty
            · simp only [hempty, ite_true] at hrun ⊢
              by_cases hg1 : g = 1
              · simp only [hg1, ite_true, ← hargs] at hrun ⊢
                cases ha : Expr.evalList p e₁ args with
                | none => simp [ha] at hrun
                | some argVals =>
                    simp only [ha, Option.bind_some] at hrun ⊢
                    cases hw : O.witness name argVals private_ ledger with
                    | none => simp [hw] at hrun
                    | some res =>
                        obtain ⟨vals, pw, lw⟩ := res
                        simp only [hw, Option.bind_some] at hrun ⊢
                        by_cases hval : vals.isEmpty
                        · simp only [hval, ite_true, Option.pure_def, Option.some.injEq] at hrun ⊢
                          subst hrun; exact ⟨e₂, rfl, h⟩
                        · simp [hval] at hrun
              · simp only [hg1, Bool.false_eq_true, ite_false, Option.pure_def,
                  Option.some.injEq] at hrun ⊢
                subst hrun; exact ⟨e₂, rfl, h⟩
            · simp only [hempty, Bool.false_eq_true, ite_false] at hrun ⊢
              cases hb : asBool g with
              | none => simp [hb] at hrun
              | some active =>
                  simp only [hb, Option.bind_some] at hrun ⊢
                  cases active
                  · simp only [Bool.false_eq_true, ite_false, Option.bind_eq_some_iff,
                      Option.pure_def, Option.some.injEq] at hrun ⊢
                    obtain ⟨e₁', hasg, rfl⟩ := hrun
                    obtain ⟨e₂', hasg₂, hag⟩ := assign_congr outs e₁ e₂ _ e₁' h hasg
                    exact ⟨e₂', ⟨e₂', hasg₂, rfl⟩, hag⟩
                  · simp only [ite_true, ← hargs] at hrun ⊢
                    cases ha : Expr.evalList p e₁ args with
                    | none => simp [ha] at hrun
                    | some argVals =>
                        simp only [ha, Option.bind_some] at hrun ⊢
                        cases hw : O.witness name argVals private_ ledger with
                        | none => simp [hw] at hrun
                        | some res =>
                            obtain ⟨vals, pw, lw⟩ := res
                            simp only [hw, Option.bind_some, Option.bind_eq_some_iff,
                              Option.pure_def, Option.some.injEq] at hrun ⊢
                            obtain ⟨e₁', hasg, rfl⟩ := hrun
                            obtain ⟨e₂', hasg₂, hag⟩ := assign_congr outs e₁ e₂ vals e₁' h hasg
                            exact ⟨e₂', ⟨e₂', hasg₂, rfl⟩, hag⟩
    | ledger guard reads ops =>
        simp only [Exec.step] at hrun ⊢
        have huses := h.left
        simp only [uses] at huses
        have hg : guard.eval p e₁ = guard.eval p e₂ := eval_congr p guard huses.left
        rw [← hg]
        cases hx : guard.eval p e₁ with
        | none => simp [hx] at hrun
        | some g =>
            simp only [hx, Option.bind_eq_bind, Option.bind_some] at hrun ⊢
            by_cases hempty : (reads.isEmpty && ops.isEmpty) = true
            · simp only [hempty, ite_true, Option.pure_def, Option.some.injEq] at hrun ⊢
              subst hrun; exact ⟨e₂, rfl, h⟩
            · simp only [hempty, Bool.false_eq_true, ite_false] at hrun ⊢
              cases hb : asBool g with
              | none => simp [hb] at hrun
              | some active =>
                  simp only [hb, Option.bind_some] at hrun ⊢
                  cases active
                  · simp only [Bool.false_eq_true, ite_false, Option.bind_eq_some_iff] at hrun ⊢
                    obtain ⟨e₁', hasg, gs, hgr, hst⟩ := hrun
                    simp only [Option.pure_def, Option.some.injEq] at hst
                    subst hst
                    obtain ⟨e₂', hasg₂, hag⟩ :=
                      assign_congr (reads.map fun v => (v, none)) e₁ e₂ _ e₁' h hasg
                    have hgroups : Damp.IR.ledgerGroups p e₁' false ops =
                        Damp.IR.ledgerGroups p e₂' false ops := by
                      apply Damp.Emit.ledgerGroups_congr
                      have := hag.left; simp only [uses] at this; exact this.right
                    exact ⟨e₂', ⟨e₂', hasg₂, gs, by rw [← hgroups, hgr], rfl⟩, hag⟩
                  · simp only [ite_true] at hrun ⊢
                    have hreq : Exec.request p e₁ ops = Exec.request p e₂ ops :=
                      deadPhash_request_congr p ops huses.right
                    rw [← hreq]
                    cases hrq : Exec.request p e₁ ops with
                    | none => simp [hrq] at hrun
                    | some req =>
                        simp only [hrq, Option.bind_some] at hrun ⊢
                        cases hl : O.ledger req ledger with
                        | none => simp [hl] at hrun
                        | some res =>
                            obtain ⟨vals, lg⟩ := res
                            simp only [hl, Option.bind_some, Option.bind_eq_some_iff] at hrun ⊢
                            obtain ⟨e₁', hasg, gs, hgr, hst⟩ := hrun
                            simp only [Option.pure_def, Option.some.injEq] at hst
                            subst hst
                            obtain ⟨e₂', hasg₂, hag⟩ :=
                              assign_congr (reads.map fun v => (v, none)) e₁ e₂ vals e₁' h hasg
                            have hgroups : Damp.IR.ledgerGroups p e₁' true ops =
                                Damp.IR.ledgerGroups p e₂' true ops := by
                              apply Damp.Emit.ledgerGroups_congr
                              have := hag.left; simp only [uses] at this; exact this.right
                            exact ⟨e₂', ⟨e₂', hasg₂, gs, by rw [← hgroups, hgr], rfl⟩, hag⟩
    | bindVal | constrainEq | unpack => simp [Exec.Stmt.isLocal] at hl
    | witnessTyped guard name args outs shape =>
        simp only [Exec.step] at hrun ⊢
        have huses := h.left
        simp only [uses] at huses
        have hargs : Exec.encodeArgList p e₁ args = Exec.encodeArgList p e₂ args :=
          encodeArgList_congr p args huses.right
        rw [← eval_congr p guard huses.left, ← hargs]
        cases hx : guard.eval p e₁ with
        | none => simp [hx] at hrun
        | some g =>
            simp only [hx, Option.bind_eq_bind, Option.bind_some] at hrun ⊢
            by_cases hempty : outs.isEmpty
            · simp only [hempty, ite_true] at hrun ⊢
              by_cases hg1 : g = 1
              · simp only [hg1, ite_true] at hrun ⊢
                cases ha : Exec.encodeArgList p e₁ args with
                | none => simp [ha] at hrun
                | some argVals =>
                    simp only [ha, Option.bind_some] at hrun ⊢
                    cases hw : O.witness name argVals private_ ledger with
                    | none => simp [hw] at hrun
                    | some res =>
                        obtain ⟨vals, pw, lw⟩ := res
                        simp only [hw, Option.bind_some] at hrun ⊢
                        by_cases hval : vals.isEmpty
                        · simp only [hval, ite_true, Option.pure_def, Option.some.injEq] at hrun ⊢
                          subst hrun; exact ⟨e₂, rfl, h⟩
                        · simp [hval] at hrun
              · simp only [hg1, ite_false, Option.pure_def, Option.some.injEq] at hrun ⊢
                subst hrun; exact ⟨e₂, rfl, h⟩
            · simp only [hempty, Bool.false_eq_true, ite_false] at hrun ⊢
              cases hb : asBool g with
              | none => simp [hb] at hrun
              | some active =>
                  simp only [hb, Option.bind_some] at hrun ⊢
                  cases active
                  · simp only [Bool.false_eq_true, ite_false] at hrun ⊢
                    cases hr : readAllTyped p false e₁ outs [] with
                    | none => simp [hr] at hrun
                    | some res =>
                        obtain ⟨e₁', rest⟩ := res
                        simp only [hr, Option.bind_some, Option.pure_def, Option.some.injEq] at hrun
                        subst hrun
                        obtain ⟨e₂', hr₂, hag⟩ := Damp.Emit.readAllTyped_congr p false outs e₁ e₂ [] e₁' rest h hr
                        exact ⟨e₂', by simp [hr₂], hag⟩
                  · simp only [ite_true] at hrun ⊢
                    cases ha : Exec.encodeArgList p e₁ args with
                    | none => simp [ha] at hrun
                    | some argVals =>
                        simp only [ha, Option.bind_some] at hrun ⊢
                        cases hw : O.witness name argVals private_ ledger with
                        | none => simp [hw] at hrun
                        | some res =>
                            obtain ⟨vals, pw, lw⟩ := res
                            simp only [hw, Option.bind_some, Option.bind_eq_some_iff,
                              Option.pure_def, Option.some.injEq] at hrun ⊢
                            obtain ⟨e₁', hasg, rfl⟩ := hrun
                            obtain ⟨e₂', hasg₂, hag⟩ :=
                              agree_of_optRel h (Exec.assignTyped_pair p outs e₁ e₂ vals) hasg
                            exact ⟨e₂', ⟨e₂', hasg₂, rfl⟩, hag⟩
    | ledgerTyped guard reads ops =>
        simp only [Exec.step] at hrun ⊢
        have huses := h.left
        simp only [uses] at huses
        rw [← eval_congr p guard huses.left]
        cases hx : guard.eval p e₁ with
        | none => simp [hx] at hrun
        | some g =>
            simp only [hx, Option.bind_eq_bind, Option.bind_some] at hrun ⊢
            by_cases hempty : (reads.isEmpty && ops.isEmpty) = true
            · simp only [hempty, ite_true, Option.pure_def, Option.some.injEq] at hrun ⊢
              subst hrun; exact ⟨e₂, rfl, h⟩
            · simp only [hempty, Bool.false_eq_true, ite_false] at hrun ⊢
              cases hb : asBool g with
              | none => simp [hb] at hrun
              | some active =>
                  simp only [hb, Option.bind_some] at hrun ⊢
                  cases active
                  · simp only [Bool.false_eq_true, ite_false] at hrun ⊢
                    cases hr : readLedgerTyped p false e₁ reads [] with
                    | none => simp [hr] at hrun
                    | some res =>
                        obtain ⟨e₁', rest⟩ := res
                        simp only [hr, Option.bind_some, Option.bind_eq_some_iff] at hrun
                        obtain ⟨gs, hgr, hst⟩ := hrun
                        simp only [Option.pure_def, Option.some.injEq] at hst
                        subst hst
                        obtain ⟨e₂', hr₂, hag⟩ :=
                          Damp.Emit.readLedgerTyped_congr p false reads e₁ e₂ [] e₁' rest h hr
                        have hgroups : Damp.IR.ledgerGroups p e₁' false ops =
                            Damp.IR.ledgerGroups p e₂' false ops := by
                          apply Damp.Emit.ledgerGroups_congr
                          have := hag.left; simp only [uses] at this; exact this.right
                        exact ⟨e₂', by simp [hr₂, ← hgroups, hgr], hag⟩
                  · simp only [ite_true] at hrun ⊢
                    have hreq : Exec.request p e₁ ops = Exec.request p e₂ ops :=
                      deadPhash_request_congr p ops huses.right
                    rw [← hreq]
                    cases hrq : Exec.request p e₁ ops with
                    | none => simp [hrq] at hrun
                    | some req =>
                        simp only [hrq, Option.bind_some] at hrun ⊢
                        cases hl : O.ledger req ledger with
                        | none => simp [hl] at hrun
                        | some res =>
                            obtain ⟨vals, lg⟩ := res
                            simp only [hl, Option.bind_some, Option.bind_eq_some_iff] at hrun ⊢
                            obtain ⟨e₁', hasg, gs, hgr, hst⟩ := hrun
                            simp only [Option.pure_def, Option.some.injEq] at hst
                            subst hst
                            obtain ⟨e₂', hasg₂, hag⟩ :=
                              agree_of_optRel h (Exec.assignLedgerTyped_pair p reads e₁ e₂ vals) hasg
                            have hgroups : Damp.IR.ledgerGroups p e₁' true ops =
                                Damp.IR.ledgerGroups p e₂' true ops := by
                              apply Damp.Emit.ledgerGroups_congr
                              have := hag.left; simp only [uses] at this; exact this.right
                            exact ⟨e₂', ⟨e₂', hasg₂, gs, by rw [← hgroups, hgr], rfl⟩, hag⟩

/-! ## Forward and backward simulation for `deadPhashList` -/

theorem deadPhashStep_cases (s : Stmt × Bounds.UB) (acc : DeadPhashAcc) :
    deadPhashStep s acc = acc.keep s.1 ∨
      ∃ v hint h al xs, s.1 = .bind v hint (.phash h al xs) ∧
        acc.live.contains v = false ∧ alignShapeOk al xs = true ∧ Bounds.totalBList s.2 xs = true ∧
        deadPhashStep s acc =
          { kept := deadPhashChecks s.2 al xs ++ acc.kept,
            live := (deadPhashChecks s.2 al xs).flatMap uses ++ acc.live } := by
  obtain ⟨st, f⟩ := s
  cases st with
  | bind v hint e =>
      cases e with
      | phash h al xs =>
          simp only [deadPhashStep]
          split
          · next hc =>
            right
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
            exact ⟨v, hint, h, al, xs, rfl, hc.1.1, hc.1.2, hc.2, rfl⟩
          · left; rfl
      | _ => left; rfl
  | _ => left; rfl

theorem eval_phash_some {env : Env} {h : Bool} {al : List AlignAtom} {xs : List Expr} {x : Fr}
    (he : (Expr.phash h al xs).eval Crypto.prims env = some x) :
    ∃ vals, Expr.evalList Crypto.prims env xs = some vals ∧ (Crypto.binaryRepr al vals).isSome = true := by
  simp only [Expr.eval_phash, Option.bind_eq_bind, Option.bind_eq_some_iff] at he
  obtain ⟨vals, hxs, d, hd, _⟩ := he
  simp only [Crypto.prims, Crypto.persistentHash, Option.map_eq_some_iff] at hd
  obtain ⟨bs, hbs, _⟩ := hd
  exact ⟨vals, hxs, by simp [hbs]⟩

theorem eval_phash_of_checks {e₁ e₂ : Env} {f : Bounds.UB} {h : Bool} {al : List AlignAtom} {xs : List Expr}
    (hf : Bounds.Holds e₁ f) (hshape : alignShapeOk al xs = true) (htot : Bounds.totalBList f xs = true)
    (hag : Agree ((deadPhashChecks f al xs).flatMap uses) e₁ e₂)
    (hck : ∀ e w, .constrain e (.bits w) ∈ deadPhashChecks f al xs →
        ∃ x, e.eval Crypto.prims e₂ = some x ∧ x.val < 2 ^ w) :
    ∃ x, (Expr.phash h al xs).eval Crypto.prims e₁ = some x := by
  obtain ⟨vals, hxs⟩ := Bounds.totalBList_eval Crypto.prims hf xs htot
  have hslots : ∀ y ∈ alignSlots al vals, y.1.val < 2 ^ y.2 := by
    intro y hy
    obtain ⟨e, w, hmem, hw, hev⟩ := alignSlots_eval_rev al xs vals hxs y hy
    subst hw
    by_cases hfits : Bounds.fits f y.2 e = true
    · exact Bounds.fits_spec Crypto.prims hf hfits hev
    · have hcin : Stmt.constrain e (.bits y.2) ∈ deadPhashChecks f al xs := by
        simp only [deadPhashChecks, List.mem_map, List.mem_filter, Prod.exists]
        exact ⟨e, y.2, ⟨hmem, by simp [hfits]⟩, rfl⟩
      obtain ⟨x', hx', hlt⟩ := hck e y.2 hcin
      have hvar : Agree e.vars e₁ e₂ := hag.mono fun u hu => by
        simp only [List.mem_flatMap]
        exact ⟨.constrain e (.bits y.2), hcin, by simpa [uses] using hu⟩
      rw [← eval_congr Crypto.prims e hvar, hev] at hx'
      cases hx'
      exact hlt
  have hshape' : alignShapeOk al vals = true := by
    rw [alignShapeOk_length al vals xs (hr_evalList_length hxs)]; exact hshape
  have hbin := binaryRepr_of_alignShapeOk al vals hshape' hslots
  obtain ⟨bs, hbs⟩ := Option.isSome_iff_exists.mp hbin
  have hd : Crypto.prims.persistentHash al vals = some (Crypto.Sha256.hashNat bs) := by
    simp [Crypto.prims, Crypto.persistentHash, hbs]
  obtain ⟨lo, hi, hn⟩ := Crypto.prims_natives hd
  exact ⟨if h then hi else lo, by simp [Expr.eval_phash, hxs, hd, hn]⟩

theorem deadPhashList_run_fwd (out : List Var) :
    ∀ (ss : List (Stmt × Bounds.UB)) (e₁ e₂ : Env) (priv pub : List Fr) (groups : List Group) (s₁ : RunState),
      Agree (deadPhashList ss out).live e₁ e₂ →
      execAll Crypto.prims (ss.map (·.1)) { env := e₁, priv, pub, groups } = some s₁ →
      ∃ e₂', execAll Crypto.prims (deadPhashList ss out).kept { env := e₂, priv, pub, groups }
          = some { env := e₂', priv := s₁.priv, pub := s₁.pub, groups := s₁.groups } ∧
        Agree out s₁.env e₂'
  | [], e₁, e₂, priv, pub, groups, s₁, h, hrun => by
      simp only [List.map_nil, execAll, Option.some.injEq] at hrun
      subst hrun; exact ⟨e₂, rfl, h⟩
  | (st, f) :: rest, e₁, e₂, priv, pub, groups, s₁, h, hrun => by
      simp only [List.map_cons, execAll] at hrun
      cases hst : st.exec Crypto.prims { env := e₁, priv, pub, groups } with
      | none => simp [hst] at hrun
      | some mid =>
          simp only [hst, Option.bind_eq_bind, Option.bind_some] at hrun
          have hfold : deadPhashList ((st, f) :: rest) out = deadPhashStep (st, f) (deadPhashList rest out) := rfl
          rw [hfold] at h ⊢
          rcases deadPhashStep_cases (st, f) (deadPhashList rest out) with
            hkeep | ⟨v, hint, hb, al, xs, hst', hv, _, _, hdrop⟩
          · rw [hkeep] at h ⊢
            obtain ⟨e₂m, hst₂, hag⟩ := stmt_congr Crypto.prims st e₁ e₂ priv pub groups mid h hst
            simp only [DeadPhashAcc.keep, execAll, hst₂, Option.bind_eq_bind, Option.bind_some]
            exact deadPhashList_run_fwd out rest mid.env e₂m mid.priv mid.pub mid.groups s₁ hag.right hrun
          · simp only at hst'
            subst hst'
            rw [hdrop] at h ⊢
            simp only [Stmt.exec, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.pure_def, Option.some.injEq] at hst
            obtain ⟨x, hx, rfl⟩ := hst
            obtain ⟨vals, hxs, hbin⟩ := eval_phash_some hx
            have hcs := execAll_deadPhashChecks_fwd (priv := priv) (pub := pub) (groups := groups)
              h.left hxs hbin
            rw [execAll_app, hcs, Option.bind_some]
            have hnot : v ∉ (deadPhashList rest out).live := by
              intro hmem
              have : (deadPhashList rest out).live.contains v = true := by simpa using hmem
              rw [hv] at this
              exact absurd this (by simp)
            exact deadPhashList_run_fwd out rest (e₁.set v x) e₂ priv pub groups s₁
              (h.right.set_left v x hnot) hrun

theorem deadPhashList_run_rev (out : List Var) :
    ∀ (f : Bounds.UB) (ss : List Stmt) (e₁ e₂ : Env) (priv pub : List Fr) (groups : List Group) (s₂ : RunState),
      Bounds.Holds e₁ f →
      Agree (deadPhashList (annotate f ss) out).live e₁ e₂ →
      execAll Crypto.prims (deadPhashList (annotate f ss) out).kept { env := e₂, priv, pub, groups } = some s₂ →
      ∃ e₁', execAll Crypto.prims ss { env := e₁, priv, pub, groups }
          = some { env := e₁', priv := s₂.priv, pub := s₂.pub, groups := s₂.groups } ∧
        Agree out e₁' s₂.env
  | _, [], e₁, e₂, priv, pub, groups, s₂, _, h, hrun => by
      simp only [annotate, deadPhashList, List.foldr_nil, execAll, Option.some.injEq] at hrun h ⊢
      subst hrun; exact ⟨e₁, rfl, h⟩
  | f, st :: rest, e₁, e₂, priv, pub, groups, s₂, hf, h, hrun => by
      have hfold : deadPhashList (annotate f (st :: rest)) out =
          deadPhashStep (st, f) (deadPhashList (annotate (Bounds.stmt f st).2 rest) out) := rfl
      rw [hfold] at h hrun
      rcases deadPhashStep_cases (st, f) (deadPhashList (annotate (Bounds.stmt f st).2 rest) out) with
        hkeep | ⟨v, hint, hb, al, xs, hst', hv, hshape, htot, hdrop⟩
      · rw [hkeep] at h hrun
        simp only [DeadPhashAcc.keep, execAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrun h
        obtain ⟨mid, hst₂, hrest⟩ := hrun
        obtain ⟨e₁m, hst₁, hag⟩ := stmt_congr Crypto.prims st e₂ e₁ priv pub groups mid (agree_symm h) hst₂
        have hf' := (Bounds.stmt_exec Crypto.prims hf st).2 _ hst₁
        obtain ⟨e₁', hrun₁, hag'⟩ := deadPhashList_run_rev out _ rest e₁m mid.env mid.priv mid.pub mid.groups s₂
          hf' (agree_symm hag.right) hrest
        refine ⟨e₁', ?_, hag'⟩
        simp only [execAll, hst₁, Option.bind_eq_bind, Option.bind_some]
        exact hrun₁
      · simp only at hst'
        subst hst'
        rw [hdrop] at h hrun
        rw [execAll_app] at hrun
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hrun
        obtain ⟨mid, hcs, hrest⟩ := hrun
        obtain ⟨rfl, hck⟩ := execAll_deadPhashChecks_rev (deadPhashChecks_all_lt_255 f al xs) hcs
        obtain ⟨x, hx⟩ := eval_phash_of_checks (h := hb) hf hshape htot h.left hck
        have hst₁ : (Stmt.bind v hint (.phash hb al xs)).exec Crypto.prims { env := e₁, priv, pub, groups } =
            some { env := e₁.set v x, priv, pub, groups } := by
          simp [Stmt.exec, hx]
        have hf' := (Bounds.stmt_exec Crypto.prims hf (.bind v hint (.phash hb al xs))).2 _ hst₁
        have hnot : v ∉ (deadPhashList (annotate (Bounds.stmt f (.bind v hint (.phash hb al xs))).2 rest) out).live := by
          intro hmem
          have : (deadPhashList (annotate (Bounds.stmt f (.bind v hint (.phash hb al xs))).2 rest) out).live.contains v = true := by
            simpa using hmem
          rw [hv] at this
          exact absurd this (by simp)
        obtain ⟨e₁', hrun₁, hag'⟩ := deadPhashList_run_rev out _ rest (e₁.set v x) e₂ priv pub groups s₂
          hf' (h.right.set_left v x hnot) hrest
        refine ⟨e₁', ?_, hag'⟩
        simp only [execAll, hst₁, Option.bind_eq_bind, Option.bind_some]
        exact hrun₁

theorem deadPhashList_steps_fwd {ω σ : Type} (O : Exec.Oracles ω σ) (out : List Var) :
    ∀ (ss : List (Stmt × Bounds.UB)) (e₁ e₂ : Env) (priv pub : List Fr) (groups : List Group)
      (private_ : ω) (ledger : σ) (s₁ : Exec.State ω σ),
      Agree (deadPhashList ss out).live e₁ e₂ →
      Exec.steps Crypto.prims O (ss.map (·.1)) { env := e₁, priv, pub, groups, private_, ledger } = some s₁ →
      ∃ e₂', Exec.steps Crypto.prims O (deadPhashList ss out).kept
          { env := e₂, priv, pub, groups, private_, ledger } = some { s₁ with env := e₂' } ∧
        Agree out s₁.env e₂'
  | [], e₁, e₂, priv, pub, groups, private_, ledger, s₁, h, hrun => by
      simp only [List.map_nil, Exec.steps, Option.some.injEq] at hrun
      subst hrun; exact ⟨e₂, rfl, h⟩
  | (st, f) :: rest, e₁, e₂, priv, pub, groups, private_, ledger, s₁, h, hrun => by
      simp only [List.map_cons, Exec.steps] at hrun
      cases hst : Exec.step Crypto.prims O { env := e₁, priv, pub, groups, private_, ledger } st with
      | none => simp [hst] at hrun
      | some mid =>
          simp only [hst, Option.bind_eq_bind, Option.bind_some] at hrun
          have hfold : deadPhashList ((st, f) :: rest) out = deadPhashStep (st, f) (deadPhashList rest out) := rfl
          rw [hfold] at h ⊢
          rcases deadPhashStep_cases (st, f) (deadPhashList rest out) with
            hkeep | ⟨v, hint, hb, al, xs, hst', hv, _, _, hdrop⟩
          · rw [hkeep] at h ⊢
            obtain ⟨e₂m, hst₂, hag⟩ := step_congr Crypto.prims O st e₁ e₂ priv pub groups private_ ledger mid h hst
            simp only [DeadPhashAcc.keep, Exec.steps, hst₂, Option.bind_eq_bind, Option.bind_some]
            exact deadPhashList_steps_fwd O out rest mid.env e₂m mid.priv mid.pub mid.groups
              mid.private_ mid.ledger s₁ hag.right hrun
          · simp only at hst'
            subst hst'
            rw [hdrop] at h ⊢
            simp only [Exec.step, Option.bind_eq_bind, Option.bind_eq_some_iff,
              Option.pure_def, Option.some.injEq] at hst
            obtain ⟨x, hx, rfl⟩ := hst
            obtain ⟨vals, hxs, hbin⟩ := eval_phash_some hx
            have hcs := execAll_deadPhashChecks_fwd (priv := []) (pub := []) (groups := [])
              h.left hxs hbin
            rw [Exec.steps_append, Exec.steps_local Crypto.prims O _ (deadPhashChecks_local f al xs)]
            simp only [Exec.State.toRun]
            rw [hcs]
            simp only [Option.map_some, Option.bind_eq_bind, Option.bind_some]
            have hnot : v ∉ (deadPhashList rest out).live := by
              intro hmem
              have : (deadPhashList rest out).live.contains v = true := by simpa using hmem
              rw [hv] at this
              exact absurd this (by simp)
            exact deadPhashList_steps_fwd O out rest (e₁.set v x) e₂ priv pub groups private_ ledger s₁
              (h.right.set_left v x hnot) hrun

theorem deadPhashList_steps_rev {ω σ : Type} (O : Exec.Oracles ω σ) (out : List Var) :
    ∀ (f : Bounds.UB) (ss : List Stmt) (e₁ e₂ : Env) (priv pub : List Fr) (groups : List Group)
      (private_ : ω) (ledger : σ) (s₂ : Exec.State ω σ),
      Bounds.Holds e₁ f →
      Agree (deadPhashList (annotate f ss) out).live e₁ e₂ →
      Exec.steps Crypto.prims O (deadPhashList (annotate f ss) out).kept
          { env := e₂, priv, pub, groups, private_, ledger } = some s₂ →
      ∃ e₁', Exec.steps Crypto.prims O ss { env := e₁, priv, pub, groups, private_, ledger }
          = some { s₂ with env := e₁' } ∧
        Agree out e₁' s₂.env
  | _, [], e₁, e₂, priv, pub, groups, private_, ledger, s₂, _, h, hrun => by
      simp only [annotate, deadPhashList, List.foldr_nil, Exec.steps, Option.some.injEq] at hrun h ⊢
      subst hrun; exact ⟨e₁, rfl, h⟩
  | f, st :: rest, e₁, e₂, priv, pub, groups, private_, ledger, s₂, hf, h, hrun => by
      have hfold : deadPhashList (annotate f (st :: rest)) out =
          deadPhashStep (st, f) (deadPhashList (annotate (Bounds.stmt f st).2 rest) out) := rfl
      rw [hfold] at h hrun
      rcases deadPhashStep_cases (st, f) (deadPhashList (annotate (Bounds.stmt f st).2 rest) out) with
        hkeep | ⟨v, hint, hb, al, xs, hst', hv, hshape, htot, hdrop⟩
      · rw [hkeep] at h hrun
        simp only [DeadPhashAcc.keep, Exec.steps, Option.bind_eq_bind, Option.bind_eq_some_iff] at hrun h
        obtain ⟨mid, hst₂, hrest⟩ := hrun
        obtain ⟨e₁m, hst₁, hag⟩ := step_congr Crypto.prims O st e₂ e₁ priv pub groups private_ ledger mid
          (agree_symm h) hst₂
        have hf' := (Bounds.stmt_step Crypto.prims O hf st).2 _ hst₁
        obtain ⟨e₁', hrun₁, hag'⟩ := deadPhashList_steps_rev O out _ rest e₁m mid.env mid.priv mid.pub mid.groups
          mid.private_ mid.ledger s₂ hf' (agree_symm hag.right) hrest
        refine ⟨e₁', ?_, hag'⟩
        simp only [Exec.steps, hst₁, Option.bind_eq_bind, Option.bind_some]
        exact hrun₁
      · simp only at hst'
        subst hst'
        rw [hdrop] at h hrun
        rw [Exec.steps_append, Exec.steps_local Crypto.prims O _ (deadPhashChecks_local f al xs)] at hrun
        simp only [Exec.State.toRun, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at hrun
        obtain ⟨mid, ⟨r, hcs, rfl⟩, hrest⟩ := hrun
        obtain ⟨hr, hck⟩ := execAll_deadPhashChecks_rev (deadPhashChecks_all_lt_255 f al xs) hcs
        rw [hr] at hrest
        obtain ⟨x, hx⟩ := eval_phash_of_checks (h := hb) hf hshape htot h.left (by simpa [hr] using hck)
        have hst₁ : Exec.step Crypto.prims O { env := e₁, priv, pub, groups, private_, ledger }
            (.bind v hint (.phash hb al xs)) =
            some { env := e₁.set v x, priv, pub, groups, private_, ledger } := by
          simp [Exec.step, hx]
        have hf' := (Bounds.stmt_step Crypto.prims O hf (.bind v hint (.phash hb al xs))).2 _ hst₁
        have hnot : v ∉ (deadPhashList (annotate (Bounds.stmt f (.bind v hint (.phash hb al xs))).2 rest) out).live := by
          intro hmem
          have : (deadPhashList (annotate (Bounds.stmt f (.bind v hint (.phash hb al xs))).2 rest) out).live.contains v = true := by
            simpa using hmem
          rw [hv] at this
          exact absurd this (by simp)
        obtain ⟨e₁', hrun₁, hag'⟩ := deadPhashList_steps_rev O out _ rest (e₁.set v x) e₂ priv pub groups
          private_ ledger s₂ hf' (h.right.set_left v x hnot) hrest
        refine ⟨e₁', ?_, hag'⟩
        simp only [Exec.steps, hst₁, Option.bind_eq_bind, Option.bind_some]
        exact hrun₁

/-! ## Soundness and ledger well-formedness -/

theorem Circuit.deadPhash_run_eq (c : Circuit) (inputs priv pub : List Fr) :
    c.deadPhash.run Crypto.prims inputs priv pub = c.run Crypto.prims inputs priv pub := by
  have hin : c.deadPhash.inputs = c.inputs := rfl
  have hout : c.deadPhash.outputs = c.outputs := rfl
  have hbody : c.deadPhash.body.toList =
      (deadPhashList (annotate (Bounds.init c.inputs []) c.body.toList) (c.outputs.flatMap (·.1.vars))).kept := by
    simp [Circuit.deadPhash]
  cases hc : c.run Crypto.prims inputs priv pub with
  | none =>
      cases hd : c.deadPhash.run Crypto.prims inputs priv pub with
      | none => rfl
      | some o =>
          exfalso
          simp only [Circuit.run, hin, hout, hbody, Option.bind_eq_bind] at hc hd
          cases henv : bindInputs Crypto.prims (fun _ => .native 0) c.inputs inputs with
          | none => simp [henv] at hd
          | some env =>
              simp only [henv, Option.bind_some] at hc hd
              cases hrun : execAll Crypto.prims
                  (deadPhashList (annotate (Bounds.init c.inputs []) c.body.toList) (c.outputs.flatMap (·.1.vars))).kept
                  { env, priv, pub } with
              | none => simp [hrun] at hd
              | some s₂ =>
                  simp only [hrun, Option.bind_some] at hd
                  obtain ⟨e₁', hrun₁, hag⟩ := deadPhashList_run_rev (c.outputs.flatMap (·.1.vars)) _ c.body.toList
                    env env priv pub [] s₂
                    (Bounds.init_holds _ c.inputs [] _ inputs (Bounds.holds_nil _) henv)
                    (fun _ _ => rfl) hrun
                  have hgroups : ({ env, priv, pub } : RunState) = { env, priv, pub, groups := [] } := rfl
                  rw [hgroups, hrun₁] at hc
                  simp only [Option.bind_some] at hc
                  have houts := Damp.Emit.evalOutputs_congr Crypto.prims c.outputs hag
                  rw [houts, hd] at hc
                  cases hc
  | some o =>
      simp only [Circuit.run, hin, hout, hbody, Option.bind_eq_bind] at hc ⊢
      cases henv : bindInputs Crypto.prims (fun _ => .native 0) c.inputs inputs with
      | none => simp [henv] at hc
      | some env =>
          simp only [henv, Option.bind_some] at hc ⊢
          cases hrun : execAll Crypto.prims c.body.toList { env, priv, pub } with
          | none => simp [hrun] at hc
          | some s₁ =>
              simp only [hrun, Option.bind_some] at hc
              obtain ⟨e₂', hrun₂, hag⟩ := deadPhashList_run_fwd (c.outputs.flatMap (·.1.vars))
                (annotate (Bounds.init c.inputs []) c.body.toList) env env priv pub [] s₁ (fun _ _ => rfl)
                (by rw [annotate_map]; exact hrun)
              have hgroups : ({ env, priv, pub } : RunState) = { env, priv, pub, groups := [] } := rfl
              rw [hgroups, hrun₂]
              simp only [Option.bind_some]
              have houts := Damp.Emit.evalOutputs_congr Crypto.prims c.outputs hag
              rw [← houts]
              exact hc

theorem Circuit.deadPhash_exec_eq {ω σ : Type} (O : Exec.Oracles ω σ) (c : Circuit)
    (inputs : List Fr) (private_ : ω) (ledger : σ) :
    Exec.run Crypto.prims O c.deadPhash inputs private_ ledger =
      Exec.run Crypto.prims O c inputs private_ ledger := by
  have hin : c.deadPhash.inputs = c.inputs := rfl
  have hout : c.deadPhash.outputs = c.outputs := rfl
  have hbody : c.deadPhash.body.toList =
      (deadPhashList (annotate (Bounds.init c.inputs []) c.body.toList) (c.outputs.flatMap (·.1.vars))).kept := by
    simp [Circuit.deadPhash]
  cases hc : Exec.run Crypto.prims O c inputs private_ ledger with
  | none =>
      cases hd : Exec.run Crypto.prims O c.deadPhash inputs private_ ledger with
      | none => rfl
      | some o =>
          exfalso
          simp only [Exec.run, hin, hout, hbody, Option.bind_eq_bind] at hc hd
          cases henv : bindInputs Crypto.prims (fun _ => .native 0) c.inputs inputs with
          | none => simp [henv] at hd
          | some env =>
              simp only [henv, Option.bind_some] at hc hd
              cases hrun : Exec.steps Crypto.prims O
                  (deadPhashList (annotate (Bounds.init c.inputs []) c.body.toList) (c.outputs.flatMap (·.1.vars))).kept
                  { env, private_, ledger } with
              | none => simp [hrun] at hd
              | some s₂ =>
                  simp only [hrun, Option.bind_some] at hd
                  obtain ⟨e₁', hrun₁, hag⟩ := deadPhashList_steps_rev O (c.outputs.flatMap (·.1.vars))
                    _ c.body.toList env env [] [] [] private_ ledger s₂
                    (Bounds.init_holds _ c.inputs [] _ inputs (Bounds.holds_nil _) henv)
                    (fun _ _ => rfl) hrun
                  have hst0 : ({ env, private_, ledger } : Exec.State ω σ) =
                      { env, priv := [], pub := [], groups := [], private_, ledger } := rfl
                  rw [hst0, hrun₁] at hc
                  simp only [Option.bind_some] at hc
                  have houts := Damp.Emit.evalOutputs_congr Crypto.prims c.outputs hag
                  rw [houts] at hc
                  cases hc' : evalOutputs Crypto.prims s₂.env c.outputs with
                  | none => simp [hc'] at hd
                  | some outs => simp [hc'] at hc hd
  | some o =>
      simp only [Exec.run, hin, hout, hbody, Option.bind_eq_bind] at hc ⊢
      cases henv : bindInputs Crypto.prims (fun _ => .native 0) c.inputs inputs with
      | none => simp [henv] at hc
      | some env =>
          simp only [henv, Option.bind_some] at hc ⊢
          cases hrun : Exec.steps Crypto.prims O c.body.toList { env, private_, ledger } with
          | none => simp [hrun] at hc
          | some s₁ =>
              simp only [hrun, Option.bind_some] at hc
              obtain ⟨e₂', hrun₂, hag⟩ := deadPhashList_steps_fwd O (c.outputs.flatMap (·.1.vars))
                (annotate (Bounds.init c.inputs []) c.body.toList) env env [] [] [] private_ ledger s₁ (fun _ _ => rfl)
                (by rw [annotate_map]; exact hrun)
              have hst0 : ({ env, private_, ledger } : Exec.State ω σ) =
                  { env, priv := [], pub := [], groups := [], private_, ledger } := rfl
              rw [hst0, hrun₂]
              simp only [Option.bind_some]
              have houts := Damp.Emit.evalOutputs_congr Crypto.prims c.outputs hag
              rw [← houts]
              exact hc

/-- `Circuit.deadPhash` is sound for `Damp.Crypto.prims`. -/
theorem Circuit.deadPhash_soundFor : Pass.SoundFor Crypto.prims Circuit.deadPhash :=
  ⟨fun c inputs priv pub => by rw [Circuit.deadPhash_run_eq],
   fun O c inputs private_ ledger => by rw [Circuit.deadPhash_exec_eq]⟩

theorem deadPhashList_ledgerProblem (out : List Var) :
    ∀ (ss : List (Stmt × Bounds.UB)), (∀ s ∈ ss, s.1.ledgerProblem = none) →
      ∀ s ∈ (deadPhashList ss out).kept, s.ledgerProblem = none
  | [], _ => by simp [deadPhashList]
  | (st, f) :: rest, h => by
      have ih := deadPhashList_ledgerProblem out rest (fun s hs => h s (List.mem_cons_of_mem _ hs))
      have hs := h (st, f) (List.mem_cons_self ..)
      have hfold : deadPhashList ((st, f) :: rest) out = deadPhashStep (st, f) (deadPhashList rest out) := rfl
      rw [hfold]
      rcases deadPhashStep_cases (st, f) (deadPhashList rest out) with
        hkeep | ⟨_, _, _, al, xs, _, _, _, _, hdrop⟩
      · rw [hkeep]
        intro s hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hs
        · exact ih s hm
      · rw [hdrop]
        intro s hm
        rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨e, w, rfl, _⟩ := deadPhashChecks_all_lt_255 f al xs s hm
          rfl
        · exact ih s hm

theorem deadPhash_ledgerProblem (c : Circuit) (h : ∀ s ∈ c.body.toList, s.ledgerProblem = none) :
    ∀ s ∈ c.deadPhash.body.toList, s.ledgerProblem = none := by
  simp only [Circuit.deadPhash, List.toList_toArray]
  apply deadPhashList_ledgerProblem
  intro s hs
  have hm : s.1 ∈ (annotate (Bounds.init c.inputs []) c.body.toList).map (·.1) := List.mem_map_of_mem hs
  rw [annotate_map] at hm
  exact h s.1 hm

end Damp.IR
