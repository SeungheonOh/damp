/-
Soundness and ledger well-formedness of `Circuit.shareDivmod`
(`Damp/Optimize/ShareDivmod.lean`, `Pass.Sound`).
-/
import Damp.Optimize.ShareDivmod
import Damp.Proofs.Optimize.ShareHashes
import Damp.Proofs.Optimize.Bounds
import Damp.Proofs.Optimize.Choose
import Damp.Proofs.Optimize.Forward

namespace Damp.IR
namespace ShareDivmod
open Damp.Zkir (Prims)

private theorem select_eval_congr (p : Prims) (env : Env) (c : Expr) {a₁ a₂ b₁ b₂ : Expr}
    (ha : a₁.eval p env = a₂.eval p env) (hb : b₁.eval p env = b₂.eval p env) :
    (Expr.select c a₁ b₁).eval p env = (Expr.select c a₂ b₂).eval p env := by
  simp only [Expr.eval, ha, hb]

theorem shareHashD_eval (p : Prims) {D : Defs} {env : Env} (hD : D.Valid p env)
    (c x1 x2 : Expr) :
    (shareHashD D c x1 x2).eval p env = (Expr.select c x1 x2).eval p env := by
  unfold shareHashD
  cases hx1 : D.resolve x1 with
  | hash as =>
      cases hx2 : D.resolve x2 with
      | hash bs =>
          simp only []
          split
          · next hc =>
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hc
            have h1 : x1.eval p env = (Expr.hash as).eval p env := by
              rw [← Defs.resolve_eval hD x1, hx1]
            have h2 : x2.eval p env = (Expr.hash bs).eval p env := by
              rw [← Defs.resolve_eval hD x2, hx2]
            exact (shareSel_hash_eval p env c as bs hc.1.1 hc.1.2).trans
              (select_eval_congr p env c h1.symm h2.symm)
          · rfl
      | _ => rfl
  | _ => rfl

theorem shareSelectD_eval (p : Prims) {D : Defs} {env : Env} (hD : D.Valid p env)
    (c a b : Expr) :
    (shareSelectD D c a b).eval p env = (Expr.select c a b).eval p env := by
  unfold shareSelectD
  cases ha : D.resolve a with
  | divmod q bits x1 =>
      cases hb : D.resolve b with
      | divmod q' bits' x2 =>
          simp only []
          split
          · next hc =>
            simp only [Bool.and_eq_true, beq_iff_eq] at hc
            obtain ⟨⟨rfl, rfl⟩, _⟩ := hc
            have h1 : a.eval p env = (Expr.divmod q bits x1).eval p env := by
              rw [← Defs.resolve_eval hD a, ha]
            have h2 : b.eval p env = (Expr.divmod q bits x2).eval p env := by
              rw [← Defs.resolve_eval hD b, hb]
            have hs : (Expr.divmod q bits (shareHashD D c x1 x2)).eval p env =
                (Expr.divmod q bits (.select c x1 x2)).eval p env := by
              simp only [Expr.eval, shareHashD_eval p hD]
            exact hs.trans ((shareSel_divmod_eval p env c q bits x1 x2).trans
              (select_eval_congr p env c h1.symm h2.symm))
          · rfl
      | _ => rfl
  | hash as =>
      cases hb : D.resolve b with
      | hash bs =>
          simp only []
          split
          · next hc =>
            simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', decide_eq_true_eq] at hc
            have h1 : a.eval p env = (Expr.hash as).eval p env := by
              rw [← Defs.resolve_eval hD a, ha]
            have h2 : b.eval p env = (Expr.hash bs).eval p env := by
              rw [← Defs.resolve_eval hD b, hb]
            exact (shareSel_hash_eval p env c as bs hc.1.1 hc.1.2).trans
              (select_eval_congr p env c h1.symm h2.symm)
          · rfl
      | _ => rfl
  | _ => rfl

mutual
theorem rw_eval (p : Prims) {D : Defs} {env : Env} (hD : D.Valid p env) :
    ∀ e : Expr, (rw D e).eval p env = e.eval p env
  | .var _ | .const _ | .invalid _ => rfl
  | .add a b => by simp only [rw, Expr.eval, rw_eval p hD a, rw_eval p hD b]
  | .mul a b => by simp only [rw, Expr.eval, rw_eval p hD a, rw_eval p hD b]
  | .neg a => by simp only [rw, Expr.eval, rw_eval p hD a]
  | .lt n a b => by simp only [rw, Expr.eval, rw_eval p hD a, rw_eval p hD b]
  | .eq a b => by simp only [rw, Expr.eval, rw_eval p hD a, rw_eval p hD b]
  | .select c a b => by
      simp only [rw]
      rw [shareSelectD_eval p hD]
      simp only [Expr.eval, rw_eval p hD c, rw_eval p hD a, rw_eval p hD b]
  | .hash xs => by simp only [rw, Expr.eval, rwList_eval p hD xs]
  | .phash h al xs => by simp only [rw, Expr.eval, rwList_eval p hD xs]
  | .divmod q n a => by simp only [rw, Expr.eval, rw_eval p hD a]
  | .disclose a => by simp only [rw, Expr.eval, rw_eval p hD a]
theorem rwList_eval (p : Prims) {D : Defs} {env : Env} (hD : D.Valid p env) :
    ∀ xs : List Expr, Expr.evalList p env (rwList D xs) = Expr.evalList p env xs
  | [] => rfl
  | x :: xs => by simp only [rwList, Expr.evalList, rw_eval p hD x, rwList_eval p hD xs]
end

theorem evalList_rw (p : Prims) {D : Defs} {env : Env} (hD : D.Valid p env)
    (xs : List Expr) : Expr.evalList p env (xs.map (rw D)) = Expr.evalList p env xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, Expr.evalList, rw_eval p hD x, ih]

private theorem exec_stepOK (p : Prims) :
    StepOK p RunState.env (fun s t => t.exec p s) where
  keeps _ _ t h u hu := Stmt.exec_keeps t h u hu
  check st t ht := exec_check p st t ht
  bind st st' v _ e h := by
    simp only [Stmt.exec] at h
    cases he : e.eval p st.env with
    | none => simp [he] at h
    | some x => simp [he] at h; subst h; simp [Env.set]

private theorem step_stepOK {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    StepOK p Exec.State.env (Exec.step p O) where
  keeps _ _ t h u hu := Stmt.step_keeps t h u hu
  check st t ht := step_check p O st t ht
  bind st st' v _ e h := by
    simp only [Exec.step] at h
    cases he : e.eval p st.env with
    | none => simp [he] at h
    | some x => simp [he] at h; subst h; simp [Env.set]

theorem stmt_exec (p : Prims) {D : Defs} {s : RunState} (hd : Defs.Valid p D s.env) (st : Stmt) :
    (stmt D st).1.exec p s = st.exec p s ∧
      ∀ s', st.exec p s = some s' → Defs.Valid p (stmt D st).2 s'.env := by
  have hdv : ∀ s', st.exec p s = some s' → Defs.Valid p (D.after st) s'.env :=
    fun s' h => Defs.valid_after (exec_stepOK p) hd h
  cases st with
  | bind v hint e => exact ⟨by simp [stmt, Stmt.exec, rw_eval p hd], hdv⟩
  | assert c msg => exact ⟨by simp [stmt, Stmt.exec, rw_eval p hd], hdv⟩
  | constrain e r => exact ⟨by simp [stmt, Stmt.exec, rw_eval p hd], hdv⟩
  | witness => exact ⟨rfl, hdv⟩
  | ledger g reads ops =>
      cases reads with
      | cons _ _ => exact ⟨rfl, hdv⟩
      | nil =>
          have hsnd : (stmt D (.ledger g [] ops)).2 = D.after (.ledger g [] ops) := by
            simp only [stmt]; split <;> rfl
          refine ⟨?_, fun s' h => hsnd ▸ hdv s' h⟩
          simp only [stmt]
          split
          · simp only [Stmt.exec, rw_eval p hd, map_ops_isEmpty, List.map_nil,
              readAll, Option.bind_eq_bind, Option.bind_some]
            cases hg : g.eval p s.env with
            | none => rfl
            | some gv =>
                simp only [Option.bind_some]
                split
                · rfl
                · cases hb : asBool gv with
                  | none => rfl
                  | some act =>
                      simp only [Option.bind_some]
                      rw [ledgerGroups_congr (rw D) (fun _ => rfl)
                        (fun _ => rw_eval p hd) (fun _ e => by rw [rw_eval p hd]) ops]
          · rfl

theorem stmts_exec (p : Prims) : ∀ (D : Defs) (l : List Stmt) (s : RunState),
    Defs.Valid p D s.env → execAll p (stmts D l).1 s = execAll p l s
  | _, [], _, _ => rfl
  | D, st :: rest, s, hd => by
      obtain ⟨h1, h2⟩ := stmt_exec p hd st
      simp only [stmts, execAll, h1, Option.bind_eq_bind]
      cases h : st.exec p s with
      | none => rfl
      | some s' => exact stmts_exec p (stmt D st).2 rest s' (h2 s' h)

theorem stmts_final_exec (p : Prims) : ∀ (D : Defs) (l : List Stmt) (s s' : RunState),
    Defs.Valid p D s.env → execAll p l s = some s' → Defs.Valid p (stmts D l).2 s'.env
  | _, [], _, s', hd, h => by cases h; exact hd
  | D, st :: rest, s, s', hd, h => by
      simp only [execAll, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨s1, h1, h⟩ := h
      exact stmts_final_exec p _ rest s1 s' ((stmt_exec p hd st).2 s1 h1) h

theorem stmt_step {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) {D : Defs}
    {s : Exec.State ω σ} (hd : Defs.Valid p D s.env) (st : Stmt) :
    Exec.step p O s (stmt D st).1 = Exec.step p O s st ∧
      ∀ s', Exec.step p O s st = some s' → Defs.Valid p (stmt D st).2 s'.env := by
  have hdv : ∀ s', Exec.step p O s st = some s' → Defs.Valid p (D.after st) s'.env :=
    fun s' h => Defs.valid_after (step_stepOK p O) hd h
  cases st with
  | bind v hint e => exact ⟨by simp [stmt, Exec.step, rw_eval p hd], hdv⟩
  | assert c msg => exact ⟨by simp [stmt, Exec.step, rw_eval p hd], hdv⟩
  | constrain e r => exact ⟨by simp [stmt, Exec.step, rw_eval p hd], hdv⟩
  | witness => exact ⟨rfl, hdv⟩
  | ledger g reads ops =>
      cases reads with
      | cons _ _ => exact ⟨rfl, hdv⟩
      | nil =>
          have hsnd : (stmt D (.ledger g [] ops)).2 = D.after (.ledger g [] ops) := by
            simp only [stmt]; split <;> rfl
          refine ⟨?_, fun s' h => hsnd ▸ hdv s' h⟩
          simp only [stmt]
          split
          · simp only [Exec.step, rw_eval p hd, map_ops_isEmpty, List.map_nil, Option.bind_eq_bind]
            cases hg : g.eval p s.env with
            | none => rfl
            | some gv =>
                simp only [Option.bind_some]
                split
                · rfl
                · cases hb : asBool gv with
                  | none => rfl
                  | some act =>
                      simp only [Option.bind_some]
                      cases act
                      · simp only [Bool.false_eq_true, ite_false, Exec.assign,
                          Option.bind_some]
                        rw [ledgerGroups_congr (rw D) (fun _ => rfl)
                          (fun _ => rw_eval p hd) (fun _ e => by rw [rw_eval p hd]) ops]
                      · simp only [ite_true]
                        rw [request_congr (rw D) (rw_eval p hd) ops]
                        cases hreq : Exec.request p s.env ops with
                        | none => rfl
                        | some req =>
                            simp only [Option.bind_some]
                            cases ho : O.ledger req s.ledger with
                            | none => rfl
                            | some pair =>
                                simp only [Option.bind_some]
                                cases hvs : pair.fst with
                                | cons _ _ => simp [Exec.assign]
                                | nil =>
                                    simp only [Exec.assign, Option.bind_some]
                                    rw [ledgerGroups_congr (rw D) (fun _ => rfl)
                                      (fun _ => rw_eval p hd) (fun _ e => by rw [rw_eval p hd]) ops]
          · rfl

theorem stmts_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ (D : Defs) (l : List Stmt) (s : Exec.State ω σ),
      Defs.Valid p D s.env → Exec.steps p O (stmts D l).1 s = Exec.steps p O l s
  | _, [], _, _ => rfl
  | D, st :: rest, s, hd => by
      obtain ⟨h1, h2⟩ := stmt_step p O hd st
      simp only [stmts, Exec.steps, h1, Option.bind_eq_bind]
      cases h : Exec.step p O s st with
      | none => rfl
      | some s' => exact stmts_steps p O (stmt D st).2 rest s' (h2 s' h)

theorem stmts_final_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ (D : Defs) (l : List Stmt) (s s' : Exec.State ω σ),
      Defs.Valid p D s.env → Exec.steps p O l s = some s' → Defs.Valid p (stmts D l).2 s'.env
  | _, [], _, s', hd, h => by cases h; exact hd
  | D, st :: rest, s, s', hd, h => by
      simp only [Exec.steps, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨s1, h1, h⟩ := h
      exact stmts_final_steps p O _ rest s1 s' ((stmt_step p O hd st).2 s1 h1) h

theorem stmts_ledgerProblem : ∀ (D : Defs) (l : List Stmt),
    (∀ s ∈ l, s.ledgerProblem = none) → ∀ s ∈ (stmts D l).1, s.ledgerProblem = none
  | _, [], _ => by simp [stmts]
  | D, st :: rest, h => by
      intro s hs
      simp only [stmts, List.mem_cons] at hs
      rcases hs with rfl | hs
      · have hst := h st (List.mem_cons_self ..)
        cases st with
        | ledger g reads ops =>
            cases reads with
            | cons _ _ => exact hst
            | nil =>
                simp only [stmt]
                split
                · exact Option.isNone_iff_eq_none.mp ‹_›
                · exact hst
        | _ => simp_all [stmt, Stmt.ledgerProblem]
      · exact stmts_ledgerProblem _ rest (fun t ht => h t (List.mem_cons_of_mem _ ht)) s hs

end ShareDivmod

open Damp.Zkir (Prims)

theorem Circuit.shareDivmod_run (p : Prims) (c : Circuit) (inputs priv pub : List Fr) :
    c.shareDivmod.run p inputs priv pub = c.run p inputs priv pub := by
  simp only [Circuit.run, Circuit.shareDivmod, List.toList_toArray, Option.bind_eq_bind]
  cases bindInputs (fun _ => 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      rw [ShareDivmod.stmts_exec p [] _ _ (Defs.valid_nil p _)]
      cases h : execAll p c.body.toList { env := env0, priv, pub } with
      | none => rfl
      | some s =>
          simp only [Option.bind_some]
          have hd := ShareDivmod.stmts_final_exec p [] c.body.toList _ s (Defs.valid_nil p _) h
          rw [ShareDivmod.evalList_rw p hd]

theorem Circuit.shareDivmod_exec {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (c : Circuit) (inputs : List Fr) (private_ : ω) (ledger : σ) :
    Exec.run p O c.shareDivmod inputs private_ ledger =
      Exec.run p O c inputs private_ ledger := by
  simp only [Exec.run, Circuit.shareDivmod, List.toList_toArray, Option.bind_eq_bind]
  cases bindInputs (fun _ => 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      rw [ShareDivmod.stmts_steps p O [] _ _ (Defs.valid_nil p _)]
      cases h : Exec.steps p O c.body.toList { env := env0, private_, ledger } with
      | none => rfl
      | some s =>
          simp only [Option.bind_some]
          have hd := ShareDivmod.stmts_final_steps p O [] c.body.toList _ s (Defs.valid_nil p _) h
          rw [ShareDivmod.evalList_rw p hd]

/-- `Circuit.shareDivmod` is sound for all hash implementations. -/
theorem Circuit.shareDivmod_sound : Pass.Sound Circuit.shareDivmod :=
  ⟨fun p c i pr pu => by rw [Circuit.shareDivmod_run],
   fun p O c i pr l => by rw [Circuit.shareDivmod_exec]⟩

private theorem shareDivmod_simplify_sound : Pass.Sound (fun c => c.shareDivmod.simplify) :=
  ⟨fun p c i pr pu =>
    (Circuit.simplify_sound.run p c.shareDivmod i pr pu).trans
      (Circuit.shareDivmod_sound.run p c i pr pu),
   fun p O c i pr l =>
    (Circuit.simplify_sound.exec p O c.shareDivmod i pr l).trans
      (Circuit.shareDivmod_sound.exec p O c i pr l)⟩

/-- `Circuit.shareDivmodOpt` is sound for all hash implementations. -/
theorem Circuit.shareDivmodOpt_sound : Pass.Sound Circuit.shareDivmodOpt :=
  Pass.Sound.choose shareDivmod_simplify_sound Pass.Sound.id _

private theorem shareDivmod_forward_simplify_sound :
    Pass.Sound (fun c => c.shareDivmod.forward.simplify) :=
  ⟨fun p c i pr pu =>
    (Circuit.simplify_sound.run p c.shareDivmod.forward i pr pu).trans
      ((Circuit.forward_sound.run p c.shareDivmod i pr pu).trans
        (Circuit.shareDivmod_sound.run p c i pr pu)),
   fun p O c i pr l =>
    (Circuit.simplify_sound.exec p O c.shareDivmod.forward i pr l).trans
      ((Circuit.forward_sound.exec p O c.shareDivmod i pr l).trans
        (Circuit.shareDivmod_sound.exec p O c i pr l))⟩

/-- `Circuit.shareDivmodFwdOpt` is sound for all hash implementations. -/
theorem Circuit.shareDivmodFwdOpt_sound : Pass.Sound Circuit.shareDivmodFwdOpt :=
  Pass.Sound.choose shareDivmod_forward_simplify_sound Pass.Sound.id _

/-- `Circuit.shareDivmod` keeps ledger statements well formed. -/
theorem Circuit.shareDivmod_checkLedger (c : Circuit) (h : c.checkLedger = .ok ()) :
    c.shareDivmod.checkLedger = .ok () := by
  simp only [Circuit.checkLedger, Circuit.shareDivmod, List.toList_toArray] at h ⊢
  rw [Bounds.checkLedgerFrom_ok] at h ⊢
  exact ShareDivmod.stmts_ledgerProblem [] _ h

end Damp.IR
