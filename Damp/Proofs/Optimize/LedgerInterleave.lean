/-
`Circuit.ledgerInterleave` (`Damp/Optimize/LedgerInterleave.lean`) is sound against the
modelled ledger (`Circuit.ledgerInterleave_soundLedger`) and keeps ledger statements well
formed (`Circuit.ledgerInterleave_checkLedger`).

For an interleaved pair `(A, B)` under complementary guards `(g, ng)`:
* Whenever the circuit's branch is determined (`g.eval = some 0` or `some 1`), every
  `.witness` and `.ledger` statement in the inactive branch leaves the environment patched at
  its own bindings, leaves `private_`, `priv`, and `ledger` unchanged, and commutes (up to
  `Exec.State.obs`) past any variable-disjoint statement of the active branch (for arbitrary
  `Prims` and `Exec.Oracles`).
* Whenever evaluating the guard fails or is non-boolean (`(g.eval ...).bind asBool = none`),
  `canInterleave` guarantees a `guardChecked` statement `a ∈ A` whose guard variables are
  never bound inside `A ++ B`, so both `A ++ B` and `interleaveAtPhash A B` fail (`none`).
-/
import Damp.Optimize.LedgerInterleave
import Damp.Proofs.Optimize.LedgerHoist
import Damp.Proofs.Optimize.MergeChecks

namespace Damp.IR
open Damp.Zkir (Prims)
open Damp.Exec Damp.Ledger

namespace LedgerInterleave

/-! ## Interleaving relation -/

/-- `IsInterleaving A B C` means `C` preserves the relative order of `A` and of `B`. -/
inductive IsInterleaving : List Stmt → List Stmt → List Stmt → Prop
  | nil : IsInterleaving [] [] []
  | consL {a : Stmt} {A B C : List Stmt} :
      IsInterleaving A B C → IsInterleaving (a :: A) B (a :: C)
  | consR {b : Stmt} {A B C : List Stmt} :
      IsInterleaving A B C → IsInterleaving A (b :: B) (b :: C)

theorem isInterleaving_nil_right : ∀ (A : List Stmt), IsInterleaving A [] A
  | [] => .nil
  | _ :: A => .consL (isInterleaving_nil_right A)

theorem isInterleaving_nil_left : ∀ (B : List Stmt), IsInterleaving [] B B
  | [] => .nil
  | _ :: B => .consR (isInterleaving_nil_left B)

theorem isInterleaving_append {A₁ B₁ C₁ A₂ B₂ C₂ : List Stmt}
    (h₁ : IsInterleaving A₁ B₁ C₁) (h₂ : IsInterleaving A₂ B₂ C₂) :
    IsInterleaving (A₁ ++ A₂) (B₁ ++ B₂) (C₁ ++ C₂) := by
  induction h₁ with
  | nil => simpa using h₂
  | consL _ ih => exact .consL ih
  | consR _ ih => exact .consR ih

theorem isInterleaving_mem {A B C : List Stmt} (h : IsInterleaving A B C) :
    ∀ {x : Stmt}, x ∈ C → x ∈ A ∨ x ∈ B := by
  induction h with
  | nil => intro x hx; cases hx
  | consL _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl (List.mem_cons_self ..)
      · rcases ih hx with hA | hB
        · exact Or.inl (List.mem_cons_of_mem _ hA)
        · exact Or.inr hB
  | consR _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr (List.mem_cons_self ..)
      · rcases ih hx with hA | hB
        · exact Or.inl hA
        · exact Or.inr (List.mem_cons_of_mem _ hB)

theorem isInterleaving_mem_left {A B C : List Stmt} (h : IsInterleaving A B C) :
    ∀ {x : Stmt}, x ∈ A → x ∈ C := by
  induction h with
  | nil => intro x hx; cases hx
  | consL _ ih =>
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hx)
  | consR _ ih =>
      intro x hx
      exact List.mem_cons_of_mem _ (ih hx)

theorem splitAtPhash_flatten : ∀ (L : List Stmt),
    (let (chunks, tail) := splitAtPhash L
     (chunks.flatMap fun (pre, p) => pre ++ [p]) ++ tail) = L
  | [] => rfl
  | s :: rest => by
      have ih := splitAtPhash_flatten rest
      unfold splitAtPhash
      dsimp only
      by_cases hs : stmtHasPhash s
      · simp only [hs, ite_true, List.flatMap_cons, List.nil_append, List.cons_append]
        exact congrArg (s :: ·) ih
      · simp only [hs, Bool.false_eq_true, ite_false]
        cases hsp : splitAtPhash rest with
        | mk chunks tail =>
          rw [hsp] at ih
          cases chunks with
          | nil =>
              simp only [List.flatMap_nil, List.nil_append] at ih ⊢
              exact congrArg (s :: ·) ih
          | cons hd tl =>
              simp only [List.flatMap_cons, List.cons_append, List.append_assoc] at ih ⊢
              exact congrArg (s :: ·) ih

private theorem zipChunks_nil_right : ∀ (ca : List (List Stmt × Stmt)),
    zipChunks ca [] = ca.flatMap fun (pre, p) => pre ++ [p]
  | [] => by simp [zipChunks]
  | (pa, a) :: as => by
      simp only [zipChunks, zipChunks_nil_right as, List.flatMap_cons, List.append_assoc,
        List.singleton_append]

private theorem zipChunks_nil_left : ∀ (cb : List (List Stmt × Stmt)),
    zipChunks [] cb = cb.flatMap fun (pre, p) => pre ++ [p]
  | [] => by simp [zipChunks]
  | (pb, b) :: bs => by
      simp only [zipChunks, zipChunks_nil_left bs, List.flatMap_cons, List.append_assoc,
        List.singleton_append]

theorem zipChunks_isInterleaving : ∀ (ca cb : List (List Stmt × Stmt)),
    IsInterleaving (ca.flatMap fun (pre, p) => pre ++ [p])
      (cb.flatMap fun (pre, p) => pre ++ [p]) (zipChunks ca cb)
  | [], [] => by simp only [zipChunks, List.flatMap_nil]; exact .nil
  | (pa, a) :: as, [] => by
      rw [zipChunks_nil_right]
      exact isInterleaving_nil_right _
  | [], (pb, b) :: bs => by
      rw [zipChunks_nil_left]
      exact isInterleaving_nil_left _
  | (pa, a) :: as, (pb, b) :: bs => by
      simp only [zipChunks, List.flatMap_cons]
      have hmid : IsInterleaving pa pb (pa ++ pb) := by
        simpa using isInterleaving_append (isInterleaving_nil_right pa) (isInterleaving_nil_left pb)
      have hpair : IsInterleaving [a] [b] [a, b] := .consL (.consR .nil)
      have h1 : IsInterleaving (pa ++ [a]) (pb ++ [b]) (pa ++ pb ++ [a, b]) :=
        isInterleaving_append hmid hpair
      simpa [List.append_assoc] using isInterleaving_append h1 (zipChunks_isInterleaving as bs)

theorem interleaveAtPhash_isInterleaving (A B : List Stmt) :
    IsInterleaving A B (interleaveAtPhash A B) := by
  unfold interleaveAtPhash
  have hA := splitAtPhash_flatten A
  have hB := splitAtPhash_flatten B
  cases hspA : splitAtPhash A with
  | mk ca ta =>
    cases hspB : splitAtPhash B with
    | mk cb tb =>
      rw [hspA] at hA
      rw [hspB] at hB
      dsimp only at hA hB ⊢
      rw [← hA, ← hB]
      have hz := zipChunks_isInterleaving ca cb
      have htail : IsInterleaving ta tb (ta ++ tb) := by
        simpa using isInterleaving_append (isInterleaving_nil_right ta) (isInterleaving_nil_left tb)
      simpa [List.append_assoc] using isInterleaving_append hz htail

/-! ## Environment patches & commutation with inactive statements -/

/-- Environment-only update on a finite list of variables `W`. -/
structure EnvPatch where
  W : List Var
  f : Var → Zkir.Value

def EnvPatch.applyEnv (P : EnvPatch) (e : Env) : Env :=
  fun v => if v ∈ P.W then P.f v else e v

def EnvPatch.apply {ω σ : Type} (P : EnvPatch) (s : Exec.State ω σ) : Exec.State ω σ :=
  { s with env := P.applyEnv s.env }

theorem assign_envPatch (P : EnvPatch) :
    ∀ {e : Env} {outs : List (Var × Option Range)} {xs : List Fr},
      (∀ v ∈ outs.map Prod.fst, v ∉ P.W) →
      Exec.assign (P.applyEnv e) outs xs = (Exec.assign e outs xs).map P.applyEnv
  | e, [], xs, _ => by cases xs <;> simp [Exec.assign]
  | e, (v, r) :: rest, xs, h => by
      cases xs with
      | nil => simp [Exec.assign]
      | cons x xs =>
        have hv : v ∉ P.W := h v (by simp)
        have hrest : ∀ u ∈ rest.map Prod.fst, u ∉ P.W := fun u hu => h u (by simp [hu])
        have hset : (P.applyEnv e).set v x = P.applyEnv (e.set v x) := by
          funext u
          simp only [Env.set, Env.setVal, EnvPatch.applyEnv]
          by_cases huv : u = v
          · subst huv; simp [hv]
          · simp [huv]
        cases r with
        | none =>
          simp only [Exec.assign]
          rw [hset]
          exact assign_envPatch P hrest
        | some r =>
          simp only [Exec.assign]
          by_cases hr : r.holds x
          · simp only [hr, ite_true]
            rw [hset]
            exact assign_envPatch P hrest
          · simp only [hr, Bool.false_eq_true, ite_false, Option.map_none]

theorem step_envPatch {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) (P : EnvPatch)
    (s : Exec.State ω σ) (a : Stmt)
    (ht : isTypedStmt a = false) (hu : ∀ v ∈ lrUses a, v ∉ P.W) (hb : ∀ v ∈ a.binds, v ∉ P.W) :
    Exec.step p O (P.apply s) a = (Exec.step p O s a).map P.apply := by
  have hagree : ∀ v, v ∉ P.W → P.applyEnv s.env v = s.env v := by
    intro v hv; simp [EnvPatch.applyEnv, hv]
  cases a with
  | bind v hint e =>
    have he : e.eval p (P.applyEnv s.env) = e.eval p s.env :=
      eval_congr_of fun w hw => hagree w (hu w (by simpa [lrUses] using hw))
    have hv : v ∉ P.W := hb v (by simp [Stmt.binds])
    simp only [Exec.step, EnvPatch.apply, he, Option.bind_eq_bind]
    cases e.eval p s.env with
    | none => simp
    | some x =>
      simp only [Option.bind_some, Option.map_some, Option.pure_def, Option.some.injEq]
      congr 1
      funext u
      simp only [Env.set, Env.setVal, EnvPatch.applyEnv]
      by_cases huv : u = v
      · subst huv; simp [hv]
      · simp [huv]
  | assert c msg =>
    have hc : c.eval p (P.applyEnv s.env) = c.eval p s.env :=
      eval_congr_of fun w hw => hagree w (hu w (by simpa [lrUses] using hw))
    simp only [Exec.step, EnvPatch.apply, hc, Option.bind_eq_bind]
    cases c.eval p s.env with
    | none => simp
    | some gv =>
      simp only [Option.bind_some]
      cases asBool gv with
      | none => simp
      | some b => cases b <;> simp [EnvPatch.apply]
  | constrain e r =>
    have he : e.eval p (P.applyEnv s.env) = e.eval p s.env :=
      eval_congr_of fun w hw => hagree w (hu w (by simpa [lrUses] using hw))
    simp only [Exec.step, EnvPatch.apply, he, Option.bind_eq_bind]
    cases e.eval p s.env with
    | none => simp
    | some x =>
      simp only [Option.bind_some]
      by_cases hr : r.holds x <;> simp [hr, EnvPatch.apply]
  | witness g name args outs sh =>
    have hg : g.eval p (P.applyEnv s.env) = g.eval p s.env :=
      eval_congr_of fun w hw => hagree w (hu w (by simp [lrUses, hw]))
    have ha : Expr.evalList p (P.applyEnv s.env) args = Expr.evalList p s.env args :=
      evalList_congr_of fun w hw => hagree w (hu w (by simp [lrUses, hw]))
    have houts : ∀ v ∈ outs.map Prod.fst, v ∉ P.W := fun v hv => hb v (by simpa [Stmt.binds] using hv)
    simp only [Exec.step, EnvPatch.apply, hg, ha, Option.bind_eq_bind]
    cases g.eval p s.env with
    | none => simp
    | some gv =>
      simp only [Option.bind_some]
      by_cases he : outs.isEmpty = true
      · simp only [he, ite_true]
        by_cases h1 : gv = 1
        · simp only [h1, ite_true]
          cases Expr.evalList p s.env args with
          | none => simp
          | some argVals =>
            simp only [Option.bind_some]
            cases O.witness name argVals s.private_ s.ledger with
            | none => simp
            | some res => by_cases res.1.isEmpty <;> simp_all [EnvPatch.apply]
        · simp [h1, EnvPatch.apply]
      · simp only [he, Bool.false_eq_true, ite_false]
        cases asBool gv with
        | none => simp
        | some b =>
          simp only [Option.bind_some]
          cases b
          · simp only [Bool.false_eq_true, ite_false, Option.pure_def]
            rw [assign_envPatch P houts]
            cases Exec.assign s.env outs (outs.map fun _ => 0) <;> rfl
          · simp only [ite_true]
            cases Expr.evalList p s.env args with
            | none => simp
            | some argVals =>
              simp only [Option.bind_some]
              cases O.witness name argVals s.private_ s.ledger with
              | none => simp
              | some res =>
                simp only [Option.bind_some, Option.pure_def]
                rw [assign_envPatch P houts]
                cases Exec.assign s.env outs res.1 <;> rfl
  | ledger g rs ops =>
    have hg : g.eval p (P.applyEnv s.env) = g.eval p s.env :=
      eval_congr_of fun w hw => hagree w (hu w (by simp [lrUses, hw]))
    have hq : Exec.request p (P.applyEnv s.env) ops = Exec.request p s.env ops :=
      lm_request_congr p ops fun w hw => hagree w (hu w (by simp [lrUses, hw]))
    have hl : ∀ (act : Bool) (e : Env), ledgerGroups p (P.applyEnv e) act ops = ledgerGroups p e act ops :=
      fun act e => ledgerGroups_congr' p act ops fun w hw => by
        simp [EnvPatch.applyEnv, hu w (by simp [lrUses, hw])]
    have hrs : ∀ v ∈ (rs.map fun v => (v, (none : Option Range))).map Prod.fst, v ∉ P.W := by
      intro v hv
      have : v ∈ rs := by simpa using hv
      exact hb v (by simpa [Stmt.binds] using this)
    simp only [Exec.step, EnvPatch.apply, hg, hq, Option.bind_eq_bind]
    cases g.eval p s.env with
    | none => simp
    | some gv =>
      simp only [Option.bind_some]
      by_cases he : (rs.isEmpty && ops.isEmpty) = true
      · simp [he, EnvPatch.apply]
      · simp only [he, Bool.false_eq_true, ite_false]
        cases asBool gv with
        | none => simp
        | some b =>
          simp only [Option.bind_some]
          cases b
          · simp only [Bool.false_eq_true, ite_false, Option.pure_def]
            rw [assign_envPatch P hrs]
            cases Exec.assign s.env (rs.map fun v => (v, none)) (rs.map fun _ => 0) with
            | none => simp
            | some env' =>
              simp only [Option.map_some, Option.bind_some, hl]
              cases ledgerGroups p env' false ops <;> simp [EnvPatch.apply]
          · simp only [ite_true]
            cases Exec.request p s.env ops with
            | none => simp
            | some req =>
              simp only [Option.bind_some]
              cases O.ledger req s.ledger with
              | none => simp
              | some res =>
                simp only [Option.bind_some, Option.pure_def]
                rw [assign_envPatch P hrs]
                cases Exec.assign s.env (rs.map fun v => (v, none)) res.1 with
                | none => simp
                | some env' =>
                  simp only [Option.map_some, Option.bind_some, hl]
                  cases ledgerGroups p env' true ops <;> simp [EnvPatch.apply]
  | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ =>
    simp [isTypedStmt] at ht

/-- When a statement `b` is inactive (any guard evaluates to `0`), its step acts as a
    pure environment patch (on `b.binds`) that preserves `obs`. -/
theorem step_inactive_patch {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) (b : Stmt)
    (s : Exec.State ω σ) (ht : isTypedStmt b = false)
    (hinact : ∀ g, stmtGuard? b = some g → ∀ x, g.eval p s.env = some x → x = 0) :
    ∃ o : Option EnvPatch, (∀ P ∈ o, ∀ v ∈ P.W, v ∈ b.binds) ∧
      ∀ t : Exec.State ω σ, (∀ v ∈ lrUses b, t.env v = s.env v) →
        (Exec.step p O t b).map Exec.State.obs = o.map (fun P => (P.apply t).obs) := by
  cases b with
  | bind v hint e =>
    refine ⟨(e.eval p s.env).map fun x => ⟨[v], fun _ => .native x⟩, ?_, ?_⟩
    · intro P hP u hu
      cases he : e.eval p s.env <;> simp [he] at hP
      subst hP
      simpa [Stmt.binds] using hu
    · intro t ht
      have he : e.eval p t.env = e.eval p s.env :=
        eval_congr_of fun w hw => ht w (by simpa [lrUses] using hw)
      simp only [Exec.step, he, Option.bind_eq_bind]
      cases e.eval p s.env with
      | none => simp
      | some x =>
        simp only [Option.bind_some, Option.map_some, Option.pure_def, Option.some.injEq,
          EnvPatch.apply, Exec.State.obs, Prod.mk.injEq, and_true]
        funext u
        simp only [Env.set, Env.setVal, EnvPatch.applyEnv, List.mem_singleton]
  | assert c msg =>
    refine ⟨((c.eval p s.env).bind asBool).bind fun b => if b then some ⟨[], fun _ => .native 0⟩ else none,
      ?_, ?_⟩
    · intro P hP u hu
      simp only [Option.mem_def, Option.bind_eq_some_iff] at hP
      obtain ⟨b, _, hP⟩ := hP
      split at hP <;> simp at hP
      subst hP; simp at hu
    · intro t ht
      have he : c.eval p t.env = c.eval p s.env :=
        eval_congr_of fun w hw => ht w (by simpa [lrUses] using hw)
      simp only [Exec.step, he, Option.bind_eq_bind]
      cases c.eval p s.env with
      | none => simp
      | some x =>
        simp only [Option.bind_some]
        cases hb : asBool x with
        | none => simp
        | some b =>
          cases b
          · simp
          · simp only [ite_true, Option.bind_some, Option.pure_def, Option.map_some,
              Option.some.injEq, EnvPatch.apply, Exec.State.obs, Prod.mk.injEq, and_true]
            funext u; simp [EnvPatch.applyEnv]
  | constrain e r =>
    refine ⟨(e.eval p s.env).bind fun x => if r.holds x then some ⟨[], fun _ => .native 0⟩ else none,
      ?_, ?_⟩
    · intro P hP u hu
      simp only [Option.mem_def, Option.bind_eq_some_iff] at hP
      obtain ⟨x, _, hP⟩ := hP
      split at hP <;> simp at hP
      subst hP; simp at hu
    · intro t ht
      have he : e.eval p t.env = e.eval p s.env :=
        eval_congr_of fun w hw => ht w (by simpa [lrUses] using hw)
      simp only [Exec.step, he, Option.bind_eq_bind]
      cases e.eval p s.env with
      | none => simp
      | some x =>
        simp only [Option.bind_some]
        by_cases hr : r.holds x
        · simp only [hr, ite_true, Option.pure_def, Option.map_some, Option.some.injEq,
            EnvPatch.apply, Exec.State.obs, Prod.mk.injEq, and_true]
          funext u; simp [EnvPatch.applyEnv]
        · simp [hr]
  | witness g name args outs sh =>
    by_cases hgn : g.eval p s.env = none
    · refine ⟨none, by simp, fun t ht => ?_⟩
      have hg : g.eval p t.env = none :=
        (eval_congr_of fun w hw => ht w (by simp [lrUses, hw])).trans hgn
      simp [Exec.step, hg]
    have hg0 : g.eval p s.env = some 0 := by
      cases hgs : g.eval p s.env with
      | none => exact absurd hgs hgn
      | some x0 => rw [hinact g rfl x0 hgs]
    by_cases he : outs.isEmpty = true
    · refine ⟨some ⟨[], fun _ => .native 0⟩, by intro P hP u hu; simp at hP; subst hP; simp at hu, ?_⟩
      intro t ht
      have hg : g.eval p t.env = some 0 :=
        (eval_congr_of fun w hw => ht w (by simp [lrUses, hw])).trans hg0
      simp only [Exec.step, hg, he, ite_true, Fr.zero_ne_one, ite_false, Option.bind_eq_bind,
        Option.bind_some, Option.pure_def, Option.map_some, Option.some.injEq, EnvPatch.apply,
        Exec.State.obs, Prod.mk.injEq, and_true]
      funext u; simp [EnvPatch.applyEnv]
    · refine ⟨(Exec.assign s.env outs (outs.map fun _ => 0)).map fun env' => ⟨outs.map Prod.fst, env'⟩,
        ?_, ?_⟩
      · intro P hP u hu
        obtain ⟨env', _, hP⟩ := Option.map_eq_some_iff.mp hP
        subst hP; simpa [Stmt.binds] using hu
      · intro t ht
        have hg : g.eval p t.env = some 0 :=
          (eval_congr_of fun w hw => ht w (by simp [lrUses, hw])).trans hg0
        simp only [Exec.step, hg, he, Bool.false_eq_true, ite_false, asBool_zero,
          Option.bind_eq_bind, Option.bind_some, Option.pure_def]
        cases hz : Exec.assign s.env outs (outs.map fun _ => 0) with
        | none => simp [assign_none_any hz t.env]
        | some env' =>
          rw [assign_patch hz t.env]
          simp only [Option.map_some, EnvPatch.apply, Exec.State.obs]
          rfl
  | ledger g rs ops =>
    by_cases hgn : g.eval p s.env = none
    · refine ⟨none, by simp, fun t ht => ?_⟩
      have hg : g.eval p t.env = none :=
        (eval_congr_of fun w hw => ht w (by simp [lrUses, hw])).trans hgn
      simp [Exec.step, hg]
    have hg0 : g.eval p s.env = some 0 := by
      cases hgs : g.eval p s.env with
      | none => exact absurd hgs hgn
      | some x0 => rw [hinact g rfl x0 hgs]
    by_cases he : (rs.isEmpty && ops.isEmpty) = true
    · refine ⟨some ⟨[], fun _ => .native 0⟩, by intro P hP u hu; simp at hP; subst hP; simp at hu, ?_⟩
      intro t ht
      have hg : g.eval p t.env = some 0 :=
        (eval_congr_of fun w hw => ht w (by simp [lrUses, hw])).trans hg0
      simp only [Exec.step, hg, he, ite_true, Option.bind_eq_bind, Option.bind_some,
        Option.pure_def, Option.map_some, Option.some.injEq, EnvPatch.apply, Exec.State.obs,
        Prod.mk.injEq, and_true]
      funext u; simp [EnvPatch.applyEnv]
    · let o : Option EnvPatch :=
        (Exec.assign s.env (rs.map fun v => (v, none)) (rs.map fun _ => 0)).bind fun env' =>
          (ledgerGroups p env' false ops).map fun _ => ⟨rs, env'⟩
      refine ⟨o, ?_, ?_⟩
      · intro P hP u hu
        simp only [o, Option.mem_def, Option.bind_eq_some_iff] at hP
        obtain ⟨env', _, hP⟩ := hP
        obtain ⟨gs, _, hP⟩ := Option.map_eq_some_iff.mp hP
        subst hP; simpa [Stmt.binds] using hu
      · intro t ht
        have hg : g.eval p t.env = some 0 :=
          (eval_congr_of fun w hw => ht w (by simp [lrUses, hw])).trans hg0
        simp only [Exec.step, hg, he, Bool.false_eq_true, ite_false, asBool_zero,
          Option.bind_eq_bind, Option.bind_some, o]
        cases hz : Exec.assign s.env (rs.map fun v => (v, none)) (rs.map fun _ => 0) with
        | none => simp [assign_none_any hz t.env]
        | some env' =>
          rw [assign_patch hz t.env]
          simp only [Option.bind_some]
          have hagr : ∀ w ∈ opsVars ops,
              (fun v => if v ∈ (rs.map fun v => (v, (none : Option Range))).map Prod.fst then env' v else t.env v) w = env' w := by
            intro w hw
            by_cases hwr : w ∈ rs
            · have hwr' : w ∈ (rs.map fun v => (v, (none : Option Range))).map Prod.fst := by simpa using hwr
              simp only [hwr', ite_true]
            · have hwr' : w ∉ (rs.map fun v => (v, (none : Option Range))).map Prod.fst := by simpa using hwr
              simp only [hwr', ite_false]
              rw [ht w (by simp [lrUses, hw]), assign_frame hz w hwr']
          rw [ledgerGroups_congr' p false ops hagr]
          cases hlg : ledgerGroups p env' false ops with
          | none => simp
          | some gs =>
            simp only [Option.bind_some, Option.pure_def, Option.map_some, Option.some.injEq,
              EnvPatch.apply, Exec.State.obs, Prod.mk.injEq, and_true]
            funext u
            by_cases hu : u ∈ rs <;> simp [EnvPatch.applyEnv, hu]
  | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ =>
    simp [isTypedStmt] at ht

theorem step_commute_inactive_right {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (a b : Stmt) (s : Exec.State ω σ) (hta : isTypedStmt a = false) (htb : isTypedStmt b = false)
    (hinact : ∀ g, stmtGuard? b = some g → ∀ x, g.eval p s.env = some x → x = 0)
    (ha_b : ∀ v ∈ a.binds, v ∉ lrUses b ∧ v ∉ b.binds)
    (hb_a : ∀ v ∈ b.binds, v ∉ lrUses a ∧ v ∉ a.binds) :
    ((Exec.step p O s a).bind fun r => Exec.step p O r b).map Exec.State.obs =
      ((Exec.step p O s b).bind fun r => Exec.step p O r a).map Exec.State.obs := by
  obtain ⟨o, hoW, ho⟩ := step_inactive_patch p O b s htb hinact
  have hs0 : (Exec.step p O s b).map Exec.State.obs = o.map (fun P => (P.apply s).obs) :=
    ho s (fun _ _ => rfl)
  have h1 : ∀ r, Exec.step p O s a = some r →
      (Exec.step p O r b).map Exec.State.obs = o.map (fun P => (P.apply r).obs) := by
    intro r hr
    refine ho r fun v hv => ?_
    exact Stmt.step_keeps a hr v (fun hab => (ha_b v hab).1 hv)
  have lhs_eq : ((Exec.step p O s a).bind fun r => Exec.step p O r b).map Exec.State.obs =
      o.bind fun P => ((Exec.step p O s a).map P.apply).map Exec.State.obs := by
    cases ha : Exec.step p O s a with
    | none => cases o <;> rfl
    | some r =>
      simp only [Option.bind_some, Option.map_some]
      have h1r := h1 r ha
      cases o with
      | none => simpa using h1r
      | some P => simpa using h1r
  have rhs_eq : ((Exec.step p O s b).bind fun r => Exec.step p O r a).map Exec.State.obs =
      o.bind fun P => ((Exec.step p O s a).map P.apply).map Exec.State.obs := by
    cases hb : Exec.step p O s b with
    | none =>
      rw [hb] at hs0
      cases o with
      | none => rfl
      | some P => simp at hs0
    | some r =>
      rw [hb] at hs0
      simp only [Option.map_some, Option.bind_some] at hs0 ⊢
      cases o with
      | none => simp at hs0
      | some P =>
        simp only [Option.map_some, Option.some.injEq] at hs0
        simp only [Option.bind_some]
        rw [step_obs p O hs0 a]
        have hPa : ∀ v ∈ lrUses a, v ∉ P.W := fun v hv hW => (hb_a v (hoW P rfl v hW)).1 hv
        have hPab : ∀ v ∈ a.binds, v ∉ P.W := fun v hv hW => (hb_a v (hoW P rfl v hW)).2 hv
        rw [step_envPatch p O P s a hta hPa hPab]
  exact lhs_eq.trans rhs_eq.symm

theorem bind_steps_obs' {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    {A A' : Option (Exec.State ω σ)} (h : A.map Exec.State.obs = A'.map Exec.State.obs)
    (L : List Stmt) :
    (A.bind fun r => Exec.steps p O L r).map Exec.State.obs =
      (A'.bind fun r => Exec.steps p O L r).map Exec.State.obs := by
  cases A <;> cases A' <;> simp at h ⊢
  exact steps_obs p O L h

theorem steps_append' {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ (A B : List Stmt) (s : Exec.State ω σ),
      Exec.steps p O (A ++ B) s = (Exec.steps p O A s).bind (Exec.steps p O B)
  | [], B, s => rfl
  | a :: A, B, s => by
      simp only [List.cons_append, Exec.steps, Option.bind_eq_bind]
      cases Exec.step p O s a with
      | none => rfl
      | some r => exact steps_append' p O A B r

theorem exec_stepOK {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    StepOK p Exec.State.env (Exec.step p O) where
  keeps _ _ t h u hu := Stmt.step_keeps t h u hu
  check st t ht := step_check p O st t ht
  bind st st' v _ e h := by
    simp only [Exec.step] at h
    cases he : e.eval p st.env with
    | none => simp [he] at h
    | some x => simp [he] at h; subst h; simp [Env.set]

/-- Every binding in `D` neither defines nor references any variable in `vs`. -/
def DefsDisjoint (vs : List Var) (D : Defs) : Prop :=
  ∀ v e, (v, e) ∈ D → v ∉ vs ∧ ∀ u ∈ e.vars, u ∉ vs

theorem defsForget_disjoint (vs : List Var) (D : Defs) :
    DefsDisjoint vs (defsForget vs D) := by
  intro v e hm
  have hm' := List.mem_filter.mp hm
  simp only [Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.contains_eq_mem,
    decide_eq_false_iff_not] at hm'
  exact hm'.2

theorem defsForget_sub (vs : List Var) (D : Defs) :
    ∀ v e, (v, e) ∈ defsForget vs D → (v, e) ∈ D := by
  intro v e hm
  exact (List.mem_filter.mp hm).1

theorem defsForget_valid {p : Prims} {D : Defs} {env : Env} (vs : List Var)
    (hD : D.Valid p env) : (defsForget vs D).Valid p env :=
  fun v e hm => hD v e (defsForget_sub vs D v e hm)

theorem defsDisjoint_after {vs : List Var} {D : Defs} {st : Stmt}
    (hdisj : DefsDisjoint vs D)
    (hbinds : ∀ v ∈ st.binds, v ∉ vs)
    (huses : ∀ v ∈ lrUses st, v ∉ vs) :
    DefsDisjoint vs (D.after st) := by
  have hfilt : ∀ v e, (v, e) ∈ D.filter (fun (v, e) => !st.binds.contains v && e.vars.all fun u => !st.binds.contains u) →
      v ∉ vs ∧ ∀ u ∈ e.vars, u ∉ vs := fun v e hm =>
    hdisj v e (List.mem_filter.mp hm).1
  unfold Defs.after
  cases st with
  | bind w _ e =>
      dsimp only
      split
      · exact hfilt
      · intro v' e' hm
        rcases List.mem_cons.mp hm with heq | hm'
        · simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact ⟨hbinds _ (by simp [Stmt.binds]), fun u hu => huses u (by simp [lrUses, hu])⟩
        · exact hfilt v' e' hm'
  | witness _ _ _ _ _ | ledger _ _ _ | assert _ _ | constrain _ _ | bindVal _ _ _ | constrainEq _ _
  | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ => exact hfilt

theorem defsDisjoint_step_valid {ω σ : Type} {p : Prims} {O : Exec.Oracles ω σ}
    {vs : List Var} {D : Defs} {s r : Exec.State ω σ} {st : Stmt}
    (hdisj : DefsDisjoint vs D) (hD : D.Valid p s.env)
    (hb : ∀ v ∈ st.binds, v ∈ vs) (hstep : Exec.step p O s st = some r) :
    D.Valid p r.env := by
  intro v e hm
  obtain ⟨hv, he⟩ := hdisj v e hm
  have hkeep : ∀ u ∈ e.vars, r.env u = s.env u := fun u hu =>
    Stmt.step_keeps st hstep u fun hu_b => he u hu (hb u hu_b)
  rw [Expr.eval_congr_vars p e hkeep, hD v e hm]
  simp [Stmt.step_keeps st hstep v fun hv_b => hv (hb v hv_b)]

private theorem guardImpliesZero_zero {p : Prims} {D : Defs} {env : Env} (hD : D.Valid p env)
    {g : Expr} (hg0 : g.eval p env = some 0) :
    ∀ (fuel : Nat) (e : Expr) (x : Fr),
      guardImpliesZero D g fuel e = true → e.eval p env = some x → x = 0
  | 0, e, x, hgi, he => by
      simp only [guardImpliesZero, Bool.or_eq_true, beq_iff_eq] at hgi
      rcases hgi with rfl | hres
      · rw [hg0, Option.some.injEq] at he; exact he.symm
      · have h1 := (Defs.resolve_eval hD e).symm.trans (by rw [hres, Defs.resolve_eval hD g, hg0])
        rw [h1, Option.some.injEq] at he; exact he.symm
  | fuel + 1, e, x, hgi, he => by
      unfold guardImpliesZero at hgi
      by_cases hbase : (e == g || D.resolve e == D.resolve g) = true
      · simp only [Bool.or_eq_true, beq_iff_eq] at hbase
        rcases hbase with rfl | hres
        · rw [hg0, Option.some.injEq] at he; exact he.symm
        · have h1 := (Defs.resolve_eval hD e).symm.trans (by rw [hres, Defs.resolve_eval hD g, hg0])
          rw [h1, Option.some.injEq] at he; exact he.symm
      · have hbf : (e == g || D.resolve e == D.resolve g) = false := Bool.eq_false_iff.mpr hbase
        simp only [hbf, Bool.false_eq_true, ite_false] at hgi
        have hre : (D.resolve e).eval p env = some x := (Defs.resolve_eval hD e).trans he
        split at hgi
        · rename_i heqc
          rw [heqc] at hre
          simp only [Expr.eval_const, Fr.ofInt_zero, Option.some.injEq] at hre
          exact hre.symm
        · rename_i a b heqm
          rw [heqm] at hre
          simp only [Expr.eval_mul, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hre
          obtain ⟨va, ha, vb, hb, hmul⟩ := hre
          injection hmul with hmul
          simp only [Bool.or_eq_true] at hgi
          rcases hgi with ha0 | hb0
          · rw [← hmul, guardImpliesZero_zero hD hg0 fuel a va ha0 ha, Fr.zero_mul]
          · rw [← hmul, guardImpliesZero_zero hD hg0 fuel b vb hb0 hb, Fr.mul_zero]
        · rename_i c a b heqs
          rw [heqs] at hre
          simp only [Expr.eval_select, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def] at hre
          obtain ⟨vc, _, va, ha, vb, hb, bc, _, hite⟩ := hre
          injection hite with hite
          simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hgi
          rcases hgi with (⟨rfl, hb0⟩ | ⟨rfl, ha0⟩) | ⟨ha0, hb0⟩
          · simp only [Expr.eval_const, Fr.ofInt_zero, Option.some.injEq] at ha
            cases bc <;> simp [← ha, guardImpliesZero_zero hD hg0 fuel b vb hb0 hb] at hite <;> exact hite.symm
          · simp only [Expr.eval_const, Fr.ofInt_zero, Option.some.injEq] at hb
            cases bc <;> simp [← hb, guardImpliesZero_zero hD hg0 fuel a va ha0 ha] at hite <;> exact hite.symm
          · cases bc <;> simp [guardImpliesZero_zero hD hg0 fuel a va ha0 ha,
              guardImpliesZero_zero hD hg0 fuel b vb hb0 hb] at hite <;> exact hite.symm
        · cases e with
          | var v =>
              dsimp only at hgi
              cases hl : D.lookup v with
              | none => simp [hl] at hgi
              | some d =>
                  simp only [hl] at hgi
                  exact guardImpliesZero_zero hD hg0 fuel d x hgi ((hD v d (defs_lookup_mem D v d hl)).trans he)
          | _ => simp at hgi

theorem guardZeroAt_zero {p : Prims} {D : Defs} {env : Env} (hD : D.Valid p env)
    {g g' : Expr} (hg0 : g.eval p env = some 0) (hgz : guardZeroAt D g g' = true) :
    ∀ x, g'.eval p env = some x → x = 0 := by
  intro x hx
  simp only [guardZeroAt, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hgz
  rcases hgz with hres | ⟨-, hgi⟩
  · rw [← Defs.resolve_eval hD g', hres, Defs.resolve_eval hD g, hg0, Option.some.injEq] at hx
    exact hx.symm
  · exact guardImpliesZero_zero hD hg0 4 g' x hgi hx

theorem stmtGuard_vars_sub_lrUses : ∀ {b : Stmt} {g : Expr},
    stmtGuard? b = some g → ∀ v ∈ g.vars, v ∈ lrUses b
  | .witness g _ _ _ _, g', h, v, hv => by
      simp only [stmtGuard?, Option.some.injEq] at h; subst h; simp [lrUses, hv]
  | .ledger g _ _, g', h, v, hv => by
      simp only [stmtGuard?, Option.some.injEq] at h; subst h; simp [lrUses, hv]

theorem steps_commute_inactive_right_list {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (b : Stmt) (htb : isTypedStmt b = false) : ∀ (A : List Stmt) (s : Exec.State ω σ),
      (∀ a ∈ A, isTypedStmt a = false) →
      (∀ g, stmtGuard? b = some g → ∀ x, g.eval p s.env = some x → x = 0) →
      (∀ a ∈ A, ∀ v ∈ a.binds, v ∉ lrUses b ∧ v ∉ b.binds) →
      (∀ a ∈ A, ∀ v ∈ b.binds, v ∉ lrUses a ∧ v ∉ a.binds) →
      (Exec.steps p O (A ++ [b]) s).map Exec.State.obs =
        (Exec.steps p O (b :: A) s).map Exec.State.obs
  | [], s, _, _, _, _ => by simp [Exec.steps]
  | a :: A, s, htA, hinact, ha_b, hb_a => by
      have ih := steps_commute_inactive_right_list p O b htb A
      have h1 : (Exec.steps p O ((a :: A) ++ [b]) s).map Exec.State.obs =
          ((Exec.step p O s a).bind fun r => Exec.steps p O (b :: A) r).map Exec.State.obs := by
        simp only [List.cons_append, Exec.steps, Option.bind_eq_bind]
        cases hs1 : Exec.step p O s a with
        | none => rfl
        | some r =>
          simp only [Option.bind_some]
          refine ih r (fun x hx => htA x (List.mem_cons_of_mem _ hx)) (fun g hg => ?_)
            (fun x hx => ha_b x (List.mem_cons_of_mem _ hx))
            (fun x hx => hb_a x (List.mem_cons_of_mem _ hx))
          have hagr : ∀ v ∈ g.vars, r.env v = s.env v := fun v hv =>
            Stmt.step_keeps a hs1 v fun hab =>
              (ha_b a (List.mem_cons_self ..) v hab).1 (stmtGuard_vars_sub_lrUses hg v hv)
          rw [Expr.eval_congr_vars p g hagr]; exact hinact g hg
      have h2 : ((Exec.step p O s a).bind fun r => Exec.steps p O (b :: A) r).map Exec.State.obs =
          (((Exec.step p O s a).bind fun r => Exec.step p O r b).bind fun r => Exec.steps p O A r).map Exec.State.obs := by
        cases Exec.step p O s a with
        | none => rfl
        | some r => simp [Exec.steps, Option.bind_eq_bind]
      have hcomm := step_commute_inactive_right p O a b s (htA a (List.mem_cons_self ..)) htb hinact
        (ha_b a (List.mem_cons_self ..)) (hb_a a (List.mem_cons_self ..))
      have h3 : (Exec.steps p O (b :: a :: A) s).map Exec.State.obs =
          (((Exec.step p O s b).bind fun r => Exec.step p O r a).bind fun r => Exec.steps p O A r).map Exec.State.obs := by
        simp only [Exec.steps, Option.bind_eq_bind]
        cases Exec.step p O s b with
        | none => simp
        | some r => simp
      rw [h1, h2, h3]
      exact bind_steps_obs' p O hcomm A

theorem steps_commute_inactive_left_list {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (b : Stmt) (htb : isTypedStmt b = false) : ∀ (DA : Defs) (g : Expr) (A : List Stmt) (s : Exec.State ω σ),
      (∀ a ∈ A, isTypedStmt a = false) →
      DA.Valid p s.env →
      g.eval p s.env = some 0 →
      (∀ v ∈ g.vars, v ∉ listBinds A) →
      blockGuardsOk DA g A = true →
      (∀ a ∈ A, ∀ v ∈ a.binds, v ∉ lrUses b ∧ v ∉ b.binds) →
      (∀ a ∈ A, ∀ v ∈ b.binds, v ∉ lrUses a ∧ v ∉ a.binds) →
      (Exec.steps p O (b :: A) s).map Exec.State.obs =
        (Exec.steps p O (A ++ [b]) s).map Exec.State.obs
  | _, _, [], s, _, _, _, _, _, _, _ => by simp [Exec.steps]
  | DA, g, a :: A, s, htA, hDA, hg0, hgv, hbok, ha_b, hb_a => by
      simp only [blockGuardsOk, Bool.and_eq_true] at hbok
      have hinact_a : ∀ g', stmtGuard? a = some g' → ∀ x, g'.eval p s.env = some x → x = 0 := fun g' hg' => by
        have h1 := hbok.1
        rw [hg'] at h1
        exact guardZeroAt_zero hDA hg0 h1
      have ih := steps_commute_inactive_left_list p O b htb (DA.after a) g A
      have hcomm := step_commute_inactive_right p O b a s htb (htA a (List.mem_cons_self ..))
        hinact_a (hb_a a (List.mem_cons_self ..)) (ha_b a (List.mem_cons_self ..))
      have h1 : (Exec.steps p O (b :: a :: A) s).map Exec.State.obs =
          (((Exec.step p O s b).bind fun r => Exec.step p O r a).bind fun r => Exec.steps p O A r).map Exec.State.obs := by
        simp only [Exec.steps, Option.bind_eq_bind]
        cases Exec.step p O s b with
        | none => simp
        | some r => simp
      have h2 : (((Exec.step p O s a).bind fun r => Exec.step p O r b).bind fun r => Exec.steps p O A r).map Exec.State.obs =
          ((Exec.step p O s a).bind fun r => Exec.steps p O (b :: A) r).map Exec.State.obs := by
        cases Exec.step p O s a with
        | none => rfl
        | some r => simp [Exec.steps, Option.bind_eq_bind]
      rw [h1, bind_steps_obs' p O hcomm A, h2]
      simp only [List.cons_append, Exec.steps, Option.bind_eq_bind]
      cases ha1 : Exec.step p O s a with
      | none => rfl
      | some r =>
        simp only [Option.bind_some]
        have hg_r : g.eval p r.env = some 0 := by
          have hagr : ∀ v ∈ g.vars, r.env v = s.env v := fun v hv =>
            Stmt.step_keeps a ha1 v fun hmem =>
              hgv v hv (List.mem_flatMap.mpr ⟨a, List.mem_cons_self .., hmem⟩)
          rw [Expr.eval_congr_vars p g hagr, hg0]
        refine ih r (fun x hx => htA x (List.mem_cons_of_mem _ hx))
          (Defs.valid_after (exec_stepOK p O) hDA ha1) hg_r
          (fun v hv hm => hgv v hv ?_)
          hbok.2
          (fun x hx => ha_b x (List.mem_cons_of_mem _ hx))
          (fun x hx => hb_a x (List.mem_cons_of_mem _ hx))
        obtain ⟨x, hx, hxb⟩ := List.mem_flatMap.mp hm
        exact List.mem_flatMap.mpr ⟨x, List.mem_cons_of_mem _ hx, hxb⟩

theorem steps_isInterleaving_inactiveB {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ {A B C : List Stmt}, IsInterleaving A B C → ∀ (DB : Defs) (ng : Expr) (s : Exec.State ω σ),
      (∀ a ∈ A, isTypedStmt a = false) → (∀ b ∈ B, isTypedStmt b = false) →
      DB.Valid p s.env →
      DefsDisjoint (listBinds A) DB →
      ng.eval p s.env = some 0 →
      (∀ v ∈ ng.vars, v ∉ listBinds A ∧ v ∉ listBinds B) →
      blockGuardsOk DB ng B = true →
      (∀ a ∈ A, ∀ b ∈ B, ∀ v ∈ a.binds, v ∉ lrUses b ∧ v ∉ b.binds) →
      (∀ a ∈ A, ∀ b ∈ B, ∀ v ∈ b.binds, v ∉ lrUses a ∧ v ∉ a.binds) →
      (Exec.steps p O C s).map Exec.State.obs = (Exec.steps p O (A ++ B) s).map Exec.State.obs
  | _, _, _, .nil, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _, _, _, .consL (a := a) (A := A) (B := B) (C := C) hI, DB, ng, s, htA, htB, hDB, hdisj, hng0, hngv, hbok, ha_b, hb_a => by
      have ih := steps_isInterleaving_inactiveB p O hI
      simp only [List.cons_append, Exec.steps, Option.bind_eq_bind]
      cases ha1 : Exec.step p O s a with
      | none => rfl
      | some r =>
        simp only [Option.bind_some]
        have hDB_r : DB.Valid p r.env :=
          defsDisjoint_step_valid hdisj hDB
            (fun v hv => List.mem_flatMap.mpr ⟨a, List.mem_cons_self .., hv⟩) ha1
        have hdisj' : DefsDisjoint (listBinds A) DB := fun v e hm =>
          ⟨fun hmem => (hdisj v e hm).1 (by
            obtain ⟨x, hx, hxb⟩ := List.mem_flatMap.mp hmem
            exact List.mem_flatMap.mpr ⟨x, List.mem_cons_of_mem _ hx, hxb⟩),
           fun u hu hmem => (hdisj v e hm).2 u hu (by
            obtain ⟨x, hx, hxb⟩ := List.mem_flatMap.mp hmem
            exact List.mem_flatMap.mpr ⟨x, List.mem_cons_of_mem _ hx, hxb⟩)⟩
        have hng_r : ng.eval p r.env = some 0 := by
          have hagr : ∀ v ∈ ng.vars, r.env v = s.env v := fun v hv =>
            Stmt.step_keeps a ha1 v fun hmem =>
              (hngv v hv).1 (List.mem_flatMap.mpr ⟨a, List.mem_cons_self .., hmem⟩)
          rw [Expr.eval_congr_vars p ng hagr, hng0]
        refine ih DB ng r (fun x hx => htA x (List.mem_cons_of_mem _ hx)) htB hDB_r hdisj' hng_r
          (fun v hv => ⟨fun hmem => (hngv v hv).1 (by
              obtain ⟨x, hx, hxb⟩ := List.mem_flatMap.mp hmem
              exact List.mem_flatMap.mpr ⟨x, List.mem_cons_of_mem _ hx, hxb⟩),
            (hngv v hv).2⟩)
          hbok
          (fun x hx => ha_b x (List.mem_cons_of_mem _ hx))
          (fun x hx => hb_a x (List.mem_cons_of_mem _ hx))
  | _, _, _, .consR (b := b) (A := A) (B := B) (C := C) hI, DB, ng, s, htA, htB, hDB, hdisj, hng0, hngv, hbok, ha_b, hb_a => by
      simp only [blockGuardsOk, Bool.and_eq_true] at hbok
      have hinact_b : ∀ g', stmtGuard? b = some g' → ∀ x, g'.eval p s.env = some x → x = 0 := fun g' hg' => by
        have h1 := hbok.1
        rw [hg'] at h1
        exact guardZeroAt_zero hDB hng0 h1
      have ih := steps_isInterleaving_inactiveB p O hI
      have hcomm : (Exec.steps p O (A ++ [b]) s).map Exec.State.obs =
          (Exec.steps p O (b :: A) s).map Exec.State.obs :=
        steps_commute_inactive_right_list p O b (htB b (List.mem_cons_self ..)) A s htA hinact_b
          (fun a ha => ha_b a ha b (List.mem_cons_self ..))
          (fun a ha => hb_a a ha b (List.mem_cons_self ..))
      have hrhs : (Exec.steps p O (A ++ b :: B) s).map Exec.State.obs =
          ((Exec.step p O s b).bind fun r => Exec.steps p O (A ++ B) r).map Exec.State.obs := by
        rw [show A ++ b :: B = (A ++ [b]) ++ B by simp [List.append_assoc], steps_append',
          bind_steps_obs' p O hcomm B, ← steps_append']
        rfl
      rw [hrhs]
      simp only [Exec.steps, Option.bind_eq_bind]
      cases hb1 : Exec.step p O s b with
      | none => rfl
      | some r =>
        simp only [Option.bind_some]
        have hdisj' : DefsDisjoint (listBinds A) (DB.after b) :=
          defsDisjoint_after hdisj
            (fun v hv hm => by
              obtain ⟨a, ha, hva⟩ := List.mem_flatMap.mp hm
              exact (hb_a a ha b (List.mem_cons_self ..) v hv).2 hva)
            (fun v hv hm => by
              obtain ⟨a, ha, hva⟩ := List.mem_flatMap.mp hm
              exact (ha_b a ha b (List.mem_cons_self ..) v hva).1 hv)
        have hng_r : ng.eval p r.env = some 0 := by
          have hagr : ∀ v ∈ ng.vars, r.env v = s.env v := fun v hv =>
            Stmt.step_keeps b hb1 v fun hmem =>
              (hngv v hv).2 (List.mem_flatMap.mpr ⟨b, List.mem_cons_self .., hmem⟩)
          rw [Expr.eval_congr_vars p ng hagr, hng0]
        refine ih (DB.after b) ng r htA (fun x hx => htB x (List.mem_cons_of_mem _ hx)) (Defs.valid_after (exec_stepOK p O) hDB hb1) hdisj' hng_r
          (fun v hv => ⟨(hngv v hv).1, fun hmem => (hngv v hv).2 (by
            obtain ⟨x, hx, hxb⟩ := List.mem_flatMap.mp hmem
            exact List.mem_flatMap.mpr ⟨x, List.mem_cons_of_mem _ hx, hxb⟩)⟩)
          hbok.2
          (fun a ha b' hb' => ha_b a ha b' (List.mem_cons_of_mem _ hb'))
          (fun a ha b' hb' => hb_a a ha b' (List.mem_cons_of_mem _ hb'))

theorem steps_isInterleaving_inactiveA {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ {A B C : List Stmt}, IsInterleaving A B C → ∀ (DA : Defs) (g : Expr) (s : Exec.State ω σ),
      (∀ a ∈ A, isTypedStmt a = false) → (∀ b ∈ B, isTypedStmt b = false) →
      DA.Valid p s.env →
      DefsDisjoint (listBinds B) DA →
      g.eval p s.env = some 0 →
      (∀ v ∈ g.vars, v ∉ listBinds A ∧ v ∉ listBinds B) →
      blockGuardsOk DA g A = true →
      (∀ a ∈ A, ∀ b ∈ B, ∀ v ∈ a.binds, v ∉ lrUses b ∧ v ∉ b.binds) →
      (∀ a ∈ A, ∀ b ∈ B, ∀ v ∈ b.binds, v ∉ lrUses a ∧ v ∉ a.binds) →
      (Exec.steps p O C s).map Exec.State.obs = (Exec.steps p O (A ++ B) s).map Exec.State.obs
  | _, _, _, .nil, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | _, _, _, .consL (a := a) (A := A) (B := B) (C := C) hI, DA, g, s, htA, htB, hDA, hdisj, hg0, hgv, hbok, ha_b, hb_a => by
      simp only [blockGuardsOk, Bool.and_eq_true] at hbok
      have ih := steps_isInterleaving_inactiveA p O hI
      simp only [List.cons_append, Exec.steps, Option.bind_eq_bind]
      cases ha1 : Exec.step p O s a with
      | none => rfl
      | some r =>
        simp only [Option.bind_some]
        have hdisj' : DefsDisjoint (listBinds B) (DA.after a) :=
          defsDisjoint_after hdisj
            (fun v hv hm => by
              obtain ⟨b, hb, hvb⟩ := List.mem_flatMap.mp hm
              exact (ha_b a (List.mem_cons_self ..) b hb v hv).2 hvb)
            (fun v hv hm => by
              obtain ⟨b, hb, hvb⟩ := List.mem_flatMap.mp hm
              exact (hb_a a (List.mem_cons_self ..) b hb v hvb).1 hv)
        have hg_r : g.eval p r.env = some 0 := by
          have hagr : ∀ v ∈ g.vars, r.env v = s.env v := fun v hv =>
            Stmt.step_keeps a ha1 v fun hmem =>
              (hgv v hv).1 (List.mem_flatMap.mpr ⟨a, List.mem_cons_self .., hmem⟩)
          rw [Expr.eval_congr_vars p g hagr, hg0]
        refine ih (DA.after a) g r (fun x hx => htA x (List.mem_cons_of_mem _ hx)) htB (Defs.valid_after (exec_stepOK p O) hDA ha1) hdisj' hg_r
          (fun v hv => ⟨fun hmem => (hgv v hv).1 (by
              obtain ⟨x, hx, hxb⟩ := List.mem_flatMap.mp hmem
              exact List.mem_flatMap.mpr ⟨x, List.mem_cons_of_mem _ hx, hxb⟩),
            (hgv v hv).2⟩)
          hbok.2
          (fun a' ha' => ha_b a' (List.mem_cons_of_mem _ ha'))
          (fun a' ha' => hb_a a' (List.mem_cons_of_mem _ ha'))
  | _, _, _, .consR (b := b) (A := A) (B := B) (C := C) hI, DA, g, s, htA, htB, hDA, hdisj, hg0, hgv, hbok, ha_b, hb_a => by
      have ih := steps_isInterleaving_inactiveA p O hI
      have hcomm : (Exec.steps p O (b :: A) s).map Exec.State.obs =
          (Exec.steps p O (A ++ [b]) s).map Exec.State.obs :=
        steps_commute_inactive_left_list p O b (htB b (List.mem_cons_self ..)) DA g A s htA hDA hg0
          (fun v hv => (hgv v hv).1) hbok
          (fun a ha => ha_b a ha b (List.mem_cons_self ..))
          (fun a ha => hb_a a ha b (List.mem_cons_self ..))
      have hrhs : (Exec.steps p O (A ++ b :: B) s).map Exec.State.obs =
          ((Exec.step p O s b).bind fun r => Exec.steps p O (A ++ B) r).map Exec.State.obs := by
        rw [show A ++ b :: B = (A ++ [b]) ++ B by simp [List.append_assoc], steps_append',
          ← bind_steps_obs' p O hcomm B, ← steps_append']
        rfl
      rw [hrhs]
      simp only [Exec.steps, Option.bind_eq_bind]
      cases hb1 : Exec.step p O s b with
      | none => rfl
      | some r =>
        simp only [Option.bind_some]
        have hDA_r : DA.Valid p r.env :=
          defsDisjoint_step_valid hdisj hDA
            (fun v hv => List.mem_flatMap.mpr ⟨b, List.mem_cons_self .., hv⟩) hb1
        have hdisj' : DefsDisjoint (listBinds B) DA := fun v e hm =>
          ⟨fun hmem => (hdisj v e hm).1 (by
            obtain ⟨x, hx, hxb⟩ := List.mem_flatMap.mp hmem
            exact List.mem_flatMap.mpr ⟨x, List.mem_cons_of_mem _ hx, hxb⟩),
           fun u hu hmem => (hdisj v e hm).2 u hu (by
            obtain ⟨x, hx, hxb⟩ := List.mem_flatMap.mp hmem
            exact List.mem_flatMap.mpr ⟨x, List.mem_cons_of_mem _ hx, hxb⟩)⟩
        have hg_r : g.eval p r.env = some 0 := by
          have hagr : ∀ v ∈ g.vars, r.env v = s.env v := fun v hv =>
            Stmt.step_keeps b hb1 v fun hmem =>
              (hgv v hv).2 (List.mem_flatMap.mpr ⟨b, List.mem_cons_self .., hmem⟩)
          rw [Expr.eval_congr_vars p g hagr, hg0]
        refine ih DA g r htA (fun x hx => htB x (List.mem_cons_of_mem _ hx)) hDA_r hdisj' hg_r
          (fun v hv => ⟨(hgv v hv).1, fun hmem => (hgv v hv).2 (by
            obtain ⟨x, hx, hxb⟩ := List.mem_flatMap.mp hmem
            exact List.mem_flatMap.mpr ⟨x, List.mem_cons_of_mem _ hx, hxb⟩)⟩)
          hbok
          (fun a ha b' hb' => ha_b a ha b' (List.mem_cons_of_mem _ hb'))
          (fun a ha b' hb' => hb_a a ha b' (List.mem_cons_of_mem _ hb'))

/-! ## Failing guards & main interleaving theorem -/

theorem guardChecked_step_none {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    {D : Defs} {g : Expr} {forbidden : List Var} {env₀ : Env} (hD : D.Valid p env₀)
    (hfail : (g.eval p env₀).bind asBool = none) {a : Stmt} (ha : guardChecked D g forbidden a = true)
    (s : Exec.State ω σ)
    (hagr : ∀ g', stmtGuard? a = some g' → ∀ v ∈ g'.vars, s.env v = env₀ v) :
    Exec.step p O s a = none := by
  cases a with
  | bind => simp [guardChecked] at ha
  | assert => simp [guardChecked] at ha
  | constrain => simp [guardChecked] at ha
  | bindVal | constrainEq | unpack | witnessTyped | ledgerTyped => simp [guardChecked] at ha
  | witness g' name args outs sh =>
    cases outs with
    | nil => simp [guardChecked] at ha
    | cons o os =>
      simp only [guardChecked, Bool.and_eq_true, beq_iff_eq] at ha
      have hge : g'.eval p s.env = g.eval p env₀ := by
        rw [Expr.eval_congr_vars p g' (hagr g' rfl), ← Defs.resolve_eval hD g', ha.1, Defs.resolve_eval hD g]
      simp only [Exec.step, List.isEmpty_cons, Bool.false_eq_true, ite_false, Option.bind_eq_bind, hge]
      cases hg0 : g.eval p env₀ with
      | none => simp
      | some gv =>
        simp only [hg0, Option.bind_some] at hfail ⊢
        simp [hfail]
  | ledger g' rs ops =>
    have hres : D.resolve g' = D.resolve g := by
      cases rs <;> cases ops <;> simp [guardChecked] at ha <;> exact ha.1
    have hge : g'.eval p s.env = g.eval p env₀ := by
      rw [Expr.eval_congr_vars p g' (hagr g' rfl), ← Defs.resolve_eval hD g', hres, Defs.resolve_eval hD g]
    have hne : (rs.isEmpty && ops.isEmpty) = false := by
      cases rs <;> cases ops <;> simp [guardChecked] at ha ⊢
    simp only [Exec.step, hne, Bool.false_eq_true, ite_false, Option.bind_eq_bind, hge]
    cases hg0 : g.eval p env₀ with
    | none => simp
    | some gv =>
      simp only [hg0, Option.bind_some] at hfail ⊢
      simp [hfail]

theorem steps_none_of_mem_failing {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (a : Stmt) (V : List Var) : ∀ (L : List Stmt) (s : Exec.State ω σ),
      a ∈ L → (∀ s' : Exec.State ω σ, (∀ v ∈ V, s'.env v = s.env v) → Exec.step p O s' a = none) →
      (∀ x ∈ L, ∀ v ∈ V, v ∉ x.binds) →
      Exec.steps p O L s = none
  | [], _, ha, _, _ => by cases ha
  | x :: L, s, ha, hfail, hnb => by
      simp only [Exec.steps, Option.bind_eq_bind]
      rcases List.mem_cons.mp ha with rfl | haL
      · rw [hfail s (fun _ _ => rfl)]; rfl
      · cases hx : Exec.step p O s x with
        | none => rfl
        | some s' =>
          simp only [Option.bind_some]
          refine steps_none_of_mem_failing p O a V L s' haL ?_
            (fun y hy => hnb y (List.mem_cons_of_mem _ hy))
          intro s'' hs''
          refine hfail s'' fun v hv => (hs'' v hv).trans ?_
          exact Stmt.step_keeps x hx v (hnb x (List.mem_cons_self ..) v hv)

theorem isNot_cases {p : Prims} {D : Defs} {env : Env} (hD : D.Valid p env) {g ng : Expr}
    (hnot : (D.isNot ng g || D.isNot g ng) = true) :
    ((g.eval p env = some 1 ∧ ng.eval p env = some 0) ∨
     (g.eval p env = some 0 ∧ ng.eval p env = some 1) ∨
     ((g.eval p env).bind asBool = none)) := by
  cases hg : g.eval p env with
  | none => exact Or.inr (Or.inr rfl)
  | some gv =>
    rcases asBool_cases gv with hb | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inr (Or.inr (by simp [hb]))
    · refine Or.inl ⟨rfl, ?_⟩
      rcases Bool.or_eq_true _ _ |>.mp hnot with hn | hn
      · rw [isNot_eval hD hn]; simp [Expr.eval_select, Expr.eval_const, Option.bind_eq_bind, hg, asBool_one, Fr.ofInt_zero]
      · have he := isNot_eval hD hn
        rw [hg] at he
        cases hng : ng.eval p env with
        | none => simp [Expr.eval_select, Expr.eval_const, Option.bind_eq_bind, hng] at he
        | some nv =>
          rcases asBool_cases nv with hnb | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · simp [Expr.eval_select, Expr.eval_const, Option.bind_eq_bind, hng, hnb] at he
          · simp [Expr.eval_select, Expr.eval_const, Option.bind_eq_bind, hng, asBool_one, Fr.ofInt_zero] at he
            exact absurd he Fr.zero_ne_one.symm
          · rfl
    · refine Or.inr (Or.inl ⟨rfl, ?_⟩)
      rcases Bool.or_eq_true _ _ |>.mp hnot with hn | hn
      · rw [isNot_eval hD hn]; simp [Expr.eval_select, Expr.eval_const, Option.bind_eq_bind, hg, asBool_zero, Fr.ofInt_one]
      · have he := isNot_eval hD hn
        rw [hg] at he
        cases hng : ng.eval p env with
        | none => simp [Expr.eval_select, Expr.eval_const, Option.bind_eq_bind, hng] at he
        | some nv =>
          rcases asBool_cases nv with hnb | ⟨_, rfl⟩ | ⟨_, rfl⟩
          · simp [Expr.eval_select, Expr.eval_const, Option.bind_eq_bind, hng, hnb] at he
          · rfl
          · simp [Expr.eval_select, Expr.eval_const, Option.bind_eq_bind, hng, asBool_zero, Fr.ofInt_one] at he
            exact absurd he Fr.zero_ne_one

private theorem guardChecked_not_forbidden {D : Defs} {g : Expr} {forbidden : List Var}
    {a : Stmt} (ha : guardChecked D g forbidden a = true) :
    ∀ g', stmtGuard? a = some g' → ∀ v ∈ g'.vars, v ∉ forbidden := by
  intro g' hg' v hv
  cases a with
  | bind => simp [guardChecked] at ha
  | assert => simp [guardChecked] at ha
  | constrain => simp [guardChecked] at ha
  | bindVal | constrainEq | unpack | witnessTyped | ledgerTyped => simp [guardChecked] at ha
  | witness g'' name args outs sh =>
      cases outs with
      | nil => simp [guardChecked] at ha
      | cons o os =>
          simp only [stmtGuard?, Option.some.injEq] at hg'; subst hg'
          simp only [guardChecked, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
            List.contains_eq_mem, decide_eq_false_iff_not] at ha
          exact ha.2 v hv
  | ledger g'' rs ops =>
      simp only [stmtGuard?, Option.some.injEq] at hg'; subst hg'
      cases rs <;> cases ops <;> simp only [guardChecked, Bool.and_eq_true, List.all_eq_true,
        Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at ha
      all_goals first | exact absurd ha Bool.false_ne_true | exact ha.2 v hv

theorem steps_interleave {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    {D : Defs} {g ng : Expr} {A B C : List Stmt} {s : Exec.State ω σ}
    (hD : D.Valid p s.env) (hnot : (D.isNot ng g || D.isNot g ng) = true)
    (hcan : canInterleave D g ng A B = true) (hI : IsInterleaving A B C) :
    (Exec.steps p O C s).map Exec.State.obs = (Exec.steps p O (A ++ B) s).map Exec.State.obs := by
  simp only [canInterleave, Bool.and_eq_true] at hcan
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, hchk⟩, _⟩, _⟩, hbA⟩, hbB⟩, hgv⟩, hngv⟩, hab⟩, hbb⟩, hnA⟩, hnB⟩ := hcan
  have htA : ∀ a ∈ A, isTypedStmt a = false := by simpa using hnA
  have htB : ∀ b ∈ B, isTypedStmt b = false := by simpa using hnB
  have hgv' : ∀ v ∈ g.vars, v ∉ listBinds A ∧ v ∉ listBinds B := by
    intro v hv
    have h1 := List.all_eq_true.mp hgv v hv
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append] at h1
    exact ⟨fun hm => h1 (Or.inl hm), fun hm => h1 (Or.inr hm)⟩
  have hngv' : ∀ v ∈ ng.vars, v ∉ listBinds A ∧ v ∉ listBinds B := by
    intro v hv
    have h1 := List.all_eq_true.mp hngv v hv
    simp only [Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, List.mem_append] at h1
    exact ⟨fun hm => h1 (Or.inl hm), fun hm => h1 (Or.inr hm)⟩
  have hab' : ∀ a ∈ A, ∀ b ∈ B, ∀ v ∈ a.binds, v ∉ lrUses b ∧ v ∉ b.binds := by
    intro a ha b hb v hv
    have hvab : v ∈ listBinds A := List.mem_flatMap.mpr ⟨a, ha, hv⟩
    have h1 := List.all_eq_true.mp hab v hvab
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
    exact ⟨fun hlu => h1.1 (List.mem_flatMap.mpr ⟨b, hb, hlu⟩),
      fun hbb_m => h1.2 (List.mem_flatMap.mpr ⟨b, hb, hbb_m⟩)⟩
  have hbb' : ∀ a ∈ A, ∀ b ∈ B, ∀ v ∈ b.binds, v ∉ lrUses a ∧ v ∉ a.binds := by
    intro a ha b hb v hv
    have hvbb : v ∈ listBinds B := List.mem_flatMap.mpr ⟨b, hb, hv⟩
    have h1 := List.all_eq_true.mp hbb v hvbb
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h1
    exact ⟨fun hlu => h1.1 (List.mem_flatMap.mpr ⟨a, ha, hlu⟩),
      fun hab_m => h1.2 (List.mem_flatMap.mpr ⟨a, ha, hab_m⟩)⟩
  rcases isNot_cases hD hnot with ⟨_, hng0⟩ | ⟨hg0, _⟩ | hfail
  · exact steps_isInterleaving_inactiveB p O hI (defsForget (listBinds A) D) ng s htA htB
      (defsForget_valid _ hD) (defsForget_disjoint _ D) hng0 hngv' hbB hab' hbb'
  · exact steps_isInterleaving_inactiveA p O hI (defsForget (listBinds B) D) g s htA htB
      (defsForget_valid _ hD) (defsForget_disjoint _ D) hg0 hgv' hbA hab' hbb'
  · obtain ⟨aChk, haChk, hchk'⟩ := List.any_eq_true.mp hchk
    obtain ⟨gChk, hgChk⟩ : ∃ g', stmtGuard? aChk = some g' := by
      cases aChk <;> simp [guardChecked] at hchk' <;> exact ⟨_, rfl⟩
    have hnb_all : ∀ x ∈ A ++ B, ∀ v ∈ gChk.vars, v ∉ x.binds := by
      intro x hx v hv hmem
      have hnf := guardChecked_not_forbidden hchk' gChk hgChk v hv
      rcases List.mem_append.mp hx with hxA | hxB
      · exact hnf (List.mem_append_left _ (List.mem_flatMap.mpr ⟨x, hxA, hmem⟩))
      · exact hnf (List.mem_append_right _ (List.mem_flatMap.mpr ⟨x, hxB, hmem⟩))
    have hnone_step : ∀ s' : Exec.State ω σ, (∀ v ∈ gChk.vars, s'.env v = s.env v) →
        Exec.step p O s' aChk = none := by
      intro s' hs'
      refine guardChecked_step_none p O hD hfail hchk' s' fun g' hg' v hv => ?_
      rw [hgChk, Option.some.injEq] at hg'; subst hg'
      exact hs' v hv
    have hAB_none : Exec.steps p O (A ++ B) s = none :=
      steps_none_of_mem_failing p O aChk gChk.vars (A ++ B) s
        (List.mem_append_left _ haChk) hnone_step hnb_all
    have hC_none : Exec.steps p O C s = none :=
      steps_none_of_mem_failing p O aChk gChk.vars C s
        (isInterleaving_mem_left hI haChk) hnone_step fun x hx => by
          rcases isInterleaving_mem hI hx with hA | hB
          · exact hnb_all x (List.mem_append_left _ hA)
          · exact hnb_all x (List.mem_append_right _ hB)
    rw [hAB_none, hC_none]

/-! ## Scan, soundness, and ledger well-formedness -/

theorem splitComplementary_takeFirst (g : Expr) : ∀ (D : Defs) (acc xs : List Stmt),
    let (A, afterA) := splitComplementary.takeFirst g D acc xs
    acc.reverse ++ xs = A ++ afterA := by
  intro D acc xs
  induction xs generalizing D acc with
  | nil => simp [splitComplementary.takeFirst]
  | cons s rest ih =>
    unfold splitComplementary.takeFirst
    cases stmtGuard? s with
    | none => simpa [List.append_assoc] using ih (D.after s) (s :: acc)
    | some g' =>
      by_cases h : guardZeroAt D g g' = true
      · simp only [h, ite_true]
        simpa [List.append_assoc] using ih (D.after s) (s :: acc)
      · simp [h]

theorem splitComplementary_takeSecond (ng : Expr) (ab gv : List Var) :
    ∀ (D : Defs) (acc xs : List Stmt),
    let (B, rest) := splitComplementary.takeSecond ng ab gv D acc xs
    acc.reverse ++ xs = B ++ rest := by
  intro D acc xs
  induction xs generalizing D acc with
  | nil => simp [splitComplementary.takeSecond]
  | cons s rest ih =>
    unfold splitComplementary.takeSecond
    cases stmtGuard? s with
    | none =>
      dsimp only
      split
      · simp
      · simpa [List.append_assoc] using ih (D.after s) (s :: acc)
    | some g' =>
      by_cases h : guardZeroAt D ng g' = true
      · simp only [h, ite_true]
        simpa [List.append_assoc] using ih (D.after s) (s :: acc)
      · simp [h]

theorem splitComplementary_spec {D : Defs} {g : Expr} :
    ∀ {stmts : List Stmt} {A : List Stmt} {ng : Expr} {B rest : List Stmt},
      splitComplementary D g stmts = some (A, ng, B, rest) →
      stmts = A ++ B ++ rest ∧ (D.isNot ng g || D.isNot g ng) = true
  | [], _, _, _, _, h => by simp [splitComplementary] at h
  | s :: tail, A, ng, B, rest, h => by
      have h1 := splitComplementary_takeFirst g D [] (s :: tail)
      unfold splitComplementary at h
      dsimp only at h
      cases htf : splitComplementary.takeFirst g D [] (s :: tail) with
      | mk A' afterA =>
        rw [htf] at h h1
        cases afterA with
        | nil => simp at h
        | cons b0 more =>
          cases hgb : stmtGuard? b0 with
          | none => simp [hgb] at h
          | some ng' =>
            simp only [hgb] at h
            by_cases hn : (D.isNot ng' g || D.isNot g ng') = true
            · simp only [hn, Bool.not_true, Bool.false_eq_true, ite_false] at h
              have h2 := splitComplementary_takeSecond ng' (listBinds A')
                (g.vars ++ ng'.vars) (defsForget (listBinds A') D) [] (b0 :: more)
              cases hts : splitComplementary.takeSecond ng' (listBinds A') (g.vars ++ ng'.vars)
                  (defsForget (listBinds A') D) [] (b0 :: more) with
              | mk B' rest' =>
                rw [hts] at h h2
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl, rfl, rfl⟩ := h
                simp only [List.nil_append, List.reverse_nil] at h1 h2
                refine ⟨?_, hn⟩
                rw [h1, h2, List.append_assoc]
            · simp [hn] at h

theorem defs_valid_steps {ω σ : Type} {p : Prims} {O : Exec.Oracles ω σ} :
    ∀ {L : List Stmt} {D : Defs} {s s' : Exec.State ω σ},
      D.Valid p s.env → Exec.steps p O L s = some s' → (L.foldl Defs.after D).Valid p s'.env
  | [], _, s, s', hD, h => by
      simp only [Exec.steps, Option.some.injEq] at h; subst h; exact hD
  | st :: rest, D, s, s', hD, h => by
      simp only [Exec.steps, Option.bind_eq_bind] at h
      cases h1 : Exec.step p O s st with
      | none => simp [h1] at h
      | some r =>
        simp only [h1, Option.bind_some] at h
        exact defs_valid_steps (L := rest) (D := D.after st)
          (Defs.valid_after (exec_stepOK p O) hD h1) h

theorem interleaveGo_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ (fuel : Nat) (D : Defs) (f : Bounds.UB) (stmts : List Stmt) (s t : Exec.State ω σ),
      s.obs = t.obs → D.Valid p s.env →
      (Exec.steps p O (interleaveGo fuel D f stmts) t).map Exec.State.obs =
        (Exec.steps p O stmts s).map Exec.State.obs
  | 0, _, _, stmts, s, t, h, _ => steps_obs p O stmts h.symm
  | _ + 1, _, _, [], s, t, h, _ => by simp [interleaveGo, Exec.steps, h]
  | fuel + 1, D, f, st :: rest, s, t, h, hD => by
      have hkeep : (Exec.steps p O (st :: interleaveGo fuel (D.after st) (Bounds.stmt f st).2 rest) t).map Exec.State.obs =
          (Exec.steps p O (st :: rest) s).map Exec.State.obs := by
        have e := step_obs p O h.symm st
        simp only [Exec.steps, Option.bind_eq_bind]
        cases h1 : Exec.step p O t st <;> cases h2 : Exec.step p O s st <;>
          rw [h1, h2] at e <;> simp at e ⊢
        rename_i r1 r2
        exact interleaveGo_steps p O fuel (D.after st) _ rest r2 r1 e.symm
          (Defs.valid_after (exec_stepOK p O) hD h2)
      unfold interleaveGo
      dsimp only
      cases hg : stmtGuard? st with
      | none => exact hkeep
      | some g =>
        dsimp only
        cases hsp : splitComplementary D g (st :: rest) with
        | none => exact hkeep
        | some quad =>
          obtain ⟨A, ng, B, afterB⟩ := quad
          dsimp only
          by_cases hcan2 : (canInterleave D g ng A B && interleaveSafe D g f A B) = true
          · simp only [hcan2, ite_true]
            have hcan : canInterleave D g ng A B = true := (Bool.and_eq_true _ _).mp hcan2 |>.1
            obtain ⟨hEq, hnot⟩ := splitComplementary_spec hsp
            have hI := interleaveAtPhash_isInterleaving A B
            have hblock := steps_interleave p O hD hnot hcan hI
            have hblock_t : (Exec.steps p O (interleaveAtPhash A B) t).map Exec.State.obs =
                (Exec.steps p O (A ++ B) s).map Exec.State.obs :=
              (steps_obs p O (interleaveAtPhash A B) h.symm).trans hblock
            rw [show st :: rest = (A ++ B) ++ afterB by rw [hEq, List.append_assoc]]
            rw [steps_append', steps_append']
            cases hL : Exec.steps p O (interleaveAtPhash A B) t with
            | none =>
              rw [hL] at hblock_t
              cases hR : Exec.steps p O (A ++ B) s with
              | none => rfl
              | some s1 => simp [hR] at hblock_t
            | some t1 =>
              rw [hL] at hblock_t
              cases hR : Exec.steps p O (A ++ B) s with
              | none => simp [hR] at hblock_t
              | some s1 =>
                rw [hR] at hblock_t
                simp only [Option.map_some, Option.some.injEq] at hblock_t
                simp only [Option.bind_some]
                exact interleaveGo_steps p O fuel ((A ++ B).foldl Defs.after D) _ afterB s1 t1
                  hblock_t.symm (defs_valid_steps hD hR)
          · simp only [hcan2, Bool.false_eq_true, ite_false]
            exact hkeep

theorem interleaveGo_mem : ∀ (fuel : Nat) (D : Defs) (f : Bounds.UB) (l : List Stmt),
    ∀ x ∈ interleaveGo fuel D f l, x ∈ l
  | 0, _, _, _, x, hx => hx
  | _ + 1, _, _, [], x, hx => by simp [interleaveGo] at hx
  | fuel + 1, D, f, st :: rest, x, hx => by
      have hkeep_mem : x ∈ st :: interleaveGo fuel (D.after st) (Bounds.stmt f st).2 rest → x ∈ st :: rest := by
        intro h
        rcases List.mem_cons.mp h with rfl | h'
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (interleaveGo_mem fuel (D.after st) _ rest x h')
      unfold interleaveGo at hx
      dsimp only at hx
      cases hg : stmtGuard? st with
      | none => simp only [hg] at hx; exact hkeep_mem hx
      | some g =>
        simp only [hg] at hx
        cases hsp : splitComplementary D g (st :: rest) with
        | none => simp only [hsp] at hx; exact hkeep_mem hx
        | some quad =>
          obtain ⟨A, ng, B, afterB⟩ := quad
          simp only [hsp] at hx
          by_cases hcan : (canInterleave D g ng A B && interleaveSafe D g f A B) = true
          · simp only [hcan, ite_true, List.mem_append] at hx
            obtain ⟨hEq, _⟩ := splitComplementary_spec hsp
            rw [hEq, List.mem_append, List.mem_append]
            rcases hx with hxI | hxRest
            · rcases isInterleaving_mem (interleaveAtPhash_isInterleaving A B) hxI with hxA | hxB
              · exact Or.inl (Or.inl hxA)
              · exact Or.inl (Or.inr hxB)
            · exact Or.inr (interleaveGo_mem fuel ((A ++ B).foldl Defs.after D) _ afterB x hxRest)
          · simp only [hcan, Bool.false_eq_true, ite_false] at hx
            exact hkeep_mem hx

end LedgerInterleave

/-- `Circuit.ledgerInterleave` is sound against the modelled ledger. -/
theorem Circuit.ledgerInterleave_soundLedger : Pass.SoundLedger Circuit.ledgerInterleave := by
  refine ⟨fun {ω} H p w _ c inputs pr σ _ => ?_⟩
  simp only [Exec.run, Circuit.ledgerInterleave, List.toList_toArray, Option.bind_eq_bind]
  cases bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env =>
    simp only [Option.bind_some]
    have e := LedgerInterleave.interleaveGo_steps p (oracles H w)
      (c.body.size + 1) [] (Bounds.init c.inputs []) c.body.toList ⟨env, [], [], [], pr, σ⟩ ⟨env, [], [], [], pr, σ⟩ rfl
      (by intro _ _ h; cases h)
    cases h1 : Exec.steps p (oracles H w) (LedgerInterleave.interleaveGo (c.body.size + 1) [] (Bounds.init c.inputs []) c.body.toList)
        ⟨env, [], [], [], pr, σ⟩ <;>
      cases h2 : Exec.steps p (oracles H w) c.body.toList ⟨env, [], [], [], pr, σ⟩ <;>
      rw [h1, h2] at e <;> simp at e ⊢
    rename_i r1 r2
    simp only [Exec.State.obs, Prod.mk.injEq] at e
    obtain ⟨he, hp, hw, hl⟩ := e
    rw [he]
    cases evalOutputs p r2.env c.outputs <;> simp [Exec.Result.ledgerObservable, hp, hw, hl]

/-- `Circuit.ledgerInterleave` keeps a circuit's ledger statements well formed: it only reorders them. -/
theorem Circuit.ledgerInterleave_checkLedger : Pass.KeepsLedger Circuit.ledgerInterleave := by
  intro c h
  rw [LedgerWF.Circuit.checkLedger_ok_iff] at h ⊢
  intro s hs
  simp only [Circuit.ledgerInterleave, List.toList_toArray] at hs
  exact h s (LedgerInterleave.interleaveGo_mem _ _ _ _ s hs)

end Damp.IR
