/-
Soundness and ledger well-formedness of `Circuit.zeroLedgerPhash` (`Pass.SoundFor Crypto.prims`)
and `Circuit.deadZeroLedger` (`Pass.SoundLedger`) (`Damp/Optimize/ZeroLedger.lean`).
-/
import Damp.Optimize.ZeroLedger
import Damp.Proofs.Optimize.DeadPhash
import Damp.Proofs.Optimize.MergeChecks
import Damp.Proofs.Optimize.LedgerSound
import Damp.Proofs.Optimize.LedgerReuse
import Damp.Proofs.Optimize.Bounds

namespace Damp.IR
open Damp.Zkir (Prims AlignAtom fitsBits Group)
open Damp.Exec Damp.Ledger

namespace ZeroLedger

private theorem execAll_app (p : Prims) : ∀ (a b : List Stmt) (s : RunState),
    execAll p (a ++ b) s = (execAll p a s).bind (execAll p b)
  | [], _, _ => rfl
  | st :: a, b, s => by
      simp only [List.cons_append, execAll, Option.bind_eq_bind]
      cases st.exec p s with
      | none => rfl
      | some mid => exact execAll_app p a b mid

private theorem flatMap_checks_all_lt_255 (f : Bounds.UB) (reads : List Var) :
    ∀ (es : List Expr) (st : Stmt),
      st ∈ es.flatMap (zeroExprChecks f reads) →
      ∃ e w, st = .constrain e (.bits w) ∧ w < 255 := by
  intro es st hst
  simp only [List.mem_flatMap] at hst
  obtain ⟨e, _, hst⟩ := hst
  cases e with
  | phash h al xs =>
      simp only [zeroExprChecks] at hst
      split at hst
      · exact deadPhashChecks_all_lt_255 f al xs st hst
      · cases hst
  | _ => simp [zeroExprChecks] at hst

private theorem flatMap_checks_local (f : Bounds.UB) (reads : List Var) (es : List Expr) :
    ∀ st ∈ es.flatMap (zeroExprChecks f reads), Exec.Stmt.isLocal st = true := by
  intro st hst
  obtain ⟨e, w, rfl, _⟩ := flatMap_checks_all_lt_255 f reads es st hst
  rfl

private theorem zeroExpr_const (f : Bounds.UB) (reads : List Var) (k : Int) :
    zeroExpr f reads (.const k) = .const k := rfl

private theorem deadPhashChecks_uses_sub (f : Bounds.UB) (al : List AlignAtom) (xs : List Expr) :
    ∀ u ∈ (deadPhashChecks f al xs).flatMap Emit.uses, u ∈ Expr.varsList xs := by
  intro u hu
  simp only [List.mem_flatMap] at hu
  obtain ⟨st, hst, hu⟩ := hu
  simp only [deadPhashChecks, List.mem_map, List.mem_filter, Prod.exists] at hst
  obtain ⟨e, w, ⟨hslot, _⟩, rfl⟩ := hst
  simp only [Emit.uses] at hu
  exact Damp.Emit.varsList_eq_flatMap (xs := xs) ▸
    List.mem_flatMap.mpr ⟨e, alignSlots_mem al xs (e, w) hslot, hu⟩

private theorem execAll_zeroExprChecks_single {f : Bounds.UB} {reads : List Var} {env env' : Env}
    (hf : Bounds.Holds env f) (hkeep : ∀ u, u ∉ reads → env' u = env u) (e : Expr) (s : RunState)
    (hs : s.env = env) :
    (execAll Crypto.prims (zeroExprChecks f reads e) s = some s ∧
      ((zeroExpr f reads e).eval Crypto.prims env').isSome = (e.eval Crypto.prims env').isSome) ∨
    (execAll Crypto.prims (zeroExprChecks f reads e) s = none ∧ e.eval Crypto.prims env' = none) := by
  cases e with
  | const k =>
      left
      simp [zeroExprChecks, zeroExpr, execAll]
  | phash h al xs =>
      unfold zeroExpr zeroExprChecks
      by_cases hc : (alignShapeOk al xs && Bounds.totalBList f xs && (Expr.varsList xs).all (!reads.contains ·)) = true
      · simp only [hc, ite_true]
        have hc' := hc
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not] at hc'
        obtain ⟨⟨hshape, htot⟩, hdisj⟩ := hc'
        have hag_xs : Damp.Emit.Agree (Expr.varsList xs) env' env := fun u hu => hkeep u (hdisj u hu)
        have hag_cs : Damp.Emit.Agree ((deadPhashChecks f al xs).flatMap Emit.uses) env' env :=
          fun u hu => hag_xs u (deadPhashChecks_uses_sub f al xs u hu)
        cases hrun : execAll Crypto.prims (deadPhashChecks f al xs) s with
        | some s' =>
            have hrun' := hrun
            cases hs_eq : s
            rw [hs_eq] at hs; simp only at hs; subst hs
            rw [hs_eq] at hrun'
            obtain ⟨hs', hck⟩ := execAll_deadPhashChecks_rev (deadPhashChecks_all_lt_255 f al xs) hrun'
            subst hs'
            obtain ⟨x, hx⟩ := eval_phash_of_checks (h := h) hf hshape htot (fun _ _ => rfl) hck
            have hx' : (Expr.phash h al xs).eval Crypto.prims env' = some x := by
              rw [Damp.Emit.eval_congr Crypto.prims (.phash h al xs) hag_xs]; exact hx
            exact Or.inl ⟨rfl, by rw [hx']; simp⟩
        | none =>
            right
            refine ⟨rfl, ?_⟩
            cases hx : (Expr.phash h al xs).eval Crypto.prims env' with
            | none => rfl
            | some x =>
                exfalso
                obtain ⟨vals, hxs, hbin⟩ := eval_phash_some hx
                have hfwd := execAll_deadPhashChecks_fwd hag_cs hxs hbin (f := f)
                  (priv := s.priv) (pub := s.pub) (groups := s.groups)
                rcases s with ⟨senv, spriv, spub, sgroups⟩
                simp only at hs; subst hs
                rw [hfwd] at hrun
                cases hrun
      · have hbf : (alignShapeOk al xs && Bounds.totalBList f xs && (Expr.varsList xs).all (!reads.contains ·)) = false :=
          Bool.eq_false_iff.mpr hc
        simp only [hbf, Bool.false_eq_true, ite_false]
        exact Or.inl ⟨rfl, trivial⟩
  | _ =>
      left
      simp only [zeroExprChecks, execAll, true_and]
      simp only [zeroExpr]
      split
      · next hc =>
        simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', List.contains_eq_mem,
          decide_eq_false_iff_not] at hc
        obtain ⟨x, hx⟩ := Bounds.totalB_eval Crypto.prims hf _ hc.1
        have hx' := hx
        rw [← Damp.Emit.eval_congr Crypto.prims _ (fun u hu => hkeep u (hc.2 u hu))] at hx'
        rw [hx']
        simp
      · rfl

private theorem execAll_zeroExprChecks {f : Bounds.UB} {reads : List Var} {env env' : Env}
    (hf : Bounds.Holds env f) (hkeep : ∀ u, u ∉ reads → env' u = env u) :
    ∀ (es : List Expr) (s : RunState), s.env = env →
      (execAll Crypto.prims (es.flatMap (zeroExprChecks f reads)) s = some s ∧
        ∀ e ∈ es, ((zeroExpr f reads e).eval Crypto.prims env').isSome = (e.eval Crypto.prims env').isSome) ∨
      (execAll Crypto.prims (es.flatMap (zeroExprChecks f reads)) s = none ∧
        ∃ e ∈ es, e.eval Crypto.prims env' = none)
  | [], s, _ => by simp [execAll]
  | e :: es, s, hs => by
      simp only [List.flatMap_cons, execAll_app]
      rcases execAll_zeroExprChecks_single hf hkeep e s hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, Option.bind_some]
        rcases execAll_zeroExprChecks hf hkeep es s hs with ⟨r1, r2⟩ | ⟨r1, r2⟩
        · left; refine ⟨r1, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact h2
          · exact r2 x hx
        · obtain ⟨e', he', he_none⟩ := r2
          exact Or.inr ⟨r1, e', List.mem_cons_of_mem _ he', he_none⟩
      · rw [h1, Option.bind_none]
        exact Or.inr ⟨rfl, e, List.mem_cons_self .., h2⟩

private theorem evalList_zero_congr {p : Prims} {env : Env} {fn : Expr → Expr} :
    ∀ es : List Expr,
      (∀ e ∈ es, ((fn e).eval p env).isSome = (e.eval p env).isSome) →
      (Expr.evalList p env (es.map fn)).map (List.map fun _ => (0 : Fr)) =
        (Expr.evalList p env es).map (List.map fun _ => (0 : Fr))
  | [], _ => rfl
  | e :: es, h => by
      have h1 := h e (List.mem_cons_self ..)
      have ih := evalList_zero_congr es fun x hx => h x (List.mem_cons_of_mem _ hx)
      simp only [List.map_cons, Expr.evalList, Option.bind_eq_bind, Option.pure_def]
      cases hfa : (fn e).eval p env <;> cases ha : e.eval p env <;> simp_all
      cases hfl : Expr.evalList p env (es.map fn) <;> cases hl : Expr.evalList p env es <;> simp_all

private theorem ledgerGroups_zero_congr {p : Prims} {env : Env} {fn : Expr → Expr}
    (hf0 : ∀ k : Int, fn (.const k) = .const k) :
    ∀ ops : List (Impact.Op Expr),
      (∀ op ∈ ops, ∀ e ∈ op.encode Expr.const, ((fn e).eval p env).isSome = (e.eval p env).isSome) →
      ledgerGroups p env false (ops.map (·.map fn)) = ledgerGroups p env false ops
  | [], _ => rfl
  | op :: ops, h => by
      have ih := ledgerGroups_zero_congr hf0 ops fun o ho => h o (List.mem_cons_of_mem _ ho)
      have hz := evalList_zero_congr (op.encode Expr.const) (h op (List.mem_cons_self ..))
      simp only [List.map_cons, ledgerGroups, Op.encode_map fn hf0, ih, Option.bind_eq_bind, Option.pure_def]
      cases h1 : Expr.evalList p env ((op.encode Expr.const).map fn) <;>
        cases h2 : Expr.evalList p env (op.encode Expr.const) <;> simp_all

private theorem evalList_none_of_mem_none {p : Prims} {env : Env} :
    ∀ {es : List Expr} {e : Expr}, e ∈ es → e.eval p env = none → Expr.evalList p env es = none
  | [], _, h, _ => nomatch h
  | x :: xs, e, h, hn => by
      simp only [List.mem_cons] at h
      simp only [Expr.evalList, Option.bind_eq_bind]
      rcases h with rfl | h
      · simp [hn]
      · rw [evalList_none_of_mem_none h hn]
        cases x.eval p env <;> simp

private theorem ledgerGroups_none_of_mem_none {p : Prims} {env : Env} (active : Bool) :
    ∀ {ops : List (Impact.Op Expr)} {op : Impact.Op Expr} {e : Expr},
      op ∈ ops → e ∈ op.encode Expr.const → e.eval p env = none →
      ledgerGroups p env active ops = none
  | [], _, _, h, _, _ => nomatch h
  | x :: xs, op, e, h, he, hn => by
      simp only [List.mem_cons] at h
      simp only [ledgerGroups, Option.bind_eq_bind]
      rcases h with rfl | h
      · simp [evalList_none_of_mem_none he hn]
      · rw [ledgerGroups_none_of_mem_none active h he hn]
        cases Expr.evalList p env (x.encode Expr.const) <;> simp

private theorem asBool_zero_zl : asBool (0 : Fr) = some false := by
  simp [asBool]

private theorem exec_ledger_zero_rewrite {D : Defs} {f : Bounds.UB} {g : Expr} {reads : List Var}
    {ops : List (Impact.Op Expr)} {st : RunState}
    (hD : D.Valid Crypto.prims st.env) (hf : Bounds.Holds st.env f)
    (hg : D.resolve g = .const 0) (hne : (reads.isEmpty && ops.isEmpty) = false) :
    execAll Crypto.prims
      (((ops.flatMap (·.encode Expr.const)).flatMap (zeroExprChecks f reads)) ++
        [.ledger g reads (ops.map (·.map (zeroExpr f reads)))]) st =
      (Stmt.ledger g reads ops).exec Crypto.prims st := by
  have hg0 : g.eval Crypto.prims st.env = some 0 := by
    rw [← Defs.resolve_eval hD g, hg]; simp [Fr.ofInt_zero]
  have hne' : ((reads.isEmpty && (ops.map (·.map (zeroExpr f reads))).isEmpty)) = false := by
    cases reads <;> cases ops <;> simp at hne ⊢
  rw [execAll_app]
  simp only [execAll, Option.bind_eq_bind]
  cases hr : readAll false st.env (reads.map fun v => (v, none)) st.pub with
  | none =>
      rcases execAll_zeroExprChecks (reads := reads) hf (fun _ _ => rfl)
          (ops.flatMap (·.encode Expr.const)) st rfl with
        ⟨hck, _⟩ | ⟨hck, _⟩
      · simp only [hck, Option.bind_some, Stmt.exec, hg0, hne, hne', Bool.false_eq_true, ite_false,
          asBool_zero_zl, hr, Option.bind_eq_bind, Option.bind_none]
      · simp only [hck, Option.bind_none, Stmt.exec, hg0, hne, Bool.false_eq_true, ite_false,
          asBool_zero_zl, hr, Option.bind_eq_bind, Option.bind_some]
  | some ep =>
      have hkeep : ∀ u, u ∉ reads → ep.1 u = st.env u := fun u hu =>
        hr_readAll_keeps _ _ _ _ _ hr u (by simpa [List.map_map, Function.comp_def] using hu)
      rcases execAll_zeroExprChecks (reads := reads) hf hkeep
          (ops.flatMap (·.encode Expr.const)) st rfl with
        ⟨hck, his⟩ | ⟨hck, e, he, hn⟩
      · have his' : ∀ op ∈ ops, ∀ e ∈ op.encode Expr.const,
            ((zeroExpr f reads e).eval Crypto.prims ep.1).isSome = (e.eval Crypto.prims ep.1).isSome :=
          fun op hop e he => his e (List.mem_flatMap.mpr ⟨op, hop, he⟩)
        simp only [hck, Option.bind_some, Stmt.exec, hg0, hne, hne', Bool.false_eq_true, ite_false,
          asBool_zero_zl, hr, Option.bind_eq_bind, ledgerGroups_zero_congr (zeroExpr_const f reads) ops his']
        cases ledgerGroups Crypto.prims ep.1 false ops <;> rfl
      · obtain ⟨op, hop, he'⟩ := List.mem_flatMap.mp he
        simp only [hck, Option.bind_none, Stmt.exec, hg0, hne, Bool.false_eq_true, ite_false,
          asBool_zero_zl, hr, Option.bind_eq_bind, Option.bind_some,
          ledgerGroups_none_of_mem_none false hop he' hn]

private theorem step_ledger_zero_rewrite {ω σ : Type} (O : Exec.Oracles ω σ)
    {D : Defs} {f : Bounds.UB} {g : Expr} {reads : List Var}
    {ops : List (Impact.Op Expr)} {st : Exec.State ω σ}
    (hD : D.Valid Crypto.prims st.env) (hf : Bounds.Holds st.env f)
    (hg : D.resolve g = .const 0) (hne : (reads.isEmpty && ops.isEmpty) = false) :
    Exec.steps Crypto.prims O
      (((ops.flatMap (·.encode Expr.const)).flatMap (zeroExprChecks f reads)) ++
        [.ledger g reads (ops.map (·.map (zeroExpr f reads)))]) st =
      Exec.step Crypto.prims O st (.ledger g reads ops) := by
  have hg0 : g.eval Crypto.prims st.env = some 0 := by
    rw [← Defs.resolve_eval hD g, hg]; simp [Fr.ofInt_zero]
  have hne' : ((reads.isEmpty && (ops.map (·.map (zeroExpr f reads))).isEmpty)) = false := by
    cases reads <;> cases ops <;> simp at hne ⊢
  rw [Exec.steps_append]
  rw [Exec.steps_local Crypto.prims O _ (flatMap_checks_local f reads _)]
  rcases st with ⟨senv, spriv, spub, sgroups, spriv_, sledger⟩
  simp only [Exec.steps, Exec.State.toRun, Option.bind_eq_bind]
  cases ha : Exec.assign senv (reads.map fun v => (v, none)) (reads.map fun _ => 0) with
  | none =>
      rcases execAll_zeroExprChecks (reads := reads) hf (fun _ _ => rfl)
          (ops.flatMap (·.encode Expr.const)) ⟨senv, [], [], []⟩ rfl with
        ⟨hck, _⟩ | ⟨hck, _⟩
      · simp [hck, Exec.step, hg0, hne, asBool_zero_zl, ha]
      · simp [hck, Exec.step, hg0, hne, asBool_zero_zl, ha]
  | some env' =>
      have hkeep : ∀ u, u ∉ reads → env' u = senv u := fun u hu =>
        hr_assign_keeps _ _ _ _ ha u (by simpa [List.map_map, Function.comp_def] using hu)
      rcases execAll_zeroExprChecks (reads := reads) hf hkeep
          (ops.flatMap (·.encode Expr.const)) ⟨senv, [], [], []⟩ rfl with
        ⟨hck, his⟩ | ⟨hck, e, he, hn⟩
      · have his' : ∀ op ∈ ops, ∀ e ∈ op.encode Expr.const,
            ((zeroExpr f reads e).eval Crypto.prims env').isSome = (e.eval Crypto.prims env').isSome :=
          fun op hop e he => his e (List.mem_flatMap.mpr ⟨op, hop, he⟩)
        simp [hck, Exec.step, hg0, hne, asBool_zero_zl, ha,
          ledgerGroups_zero_congr (zeroExpr_const f reads) ops his']
      · obtain ⟨op, hop, he'⟩ := List.mem_flatMap.mp he
        simp [hck, Exec.step, hg0, hne, asBool_zero_zl, ha,
          ledgerGroups_none_of_mem_none false hop he' hn]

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

private theorem zeroLedgerPhashGo_exec : ∀ (D : Defs) (f : Bounds.UB) (ss : List Stmt) (s : RunState),
    D.Valid Crypto.prims s.env → Bounds.Holds s.env f →
    execAll Crypto.prims (zeroLedgerPhashGo D f ss) s = execAll Crypto.prims ss s
  | _, _, [], _, _, _ => rfl
  | D, f, st :: rest, s, hD, hf => by
      have keep : execAll Crypto.prims (st :: zeroLedgerPhashGo (D.after st) (Bounds.stmt f st).2 rest) s =
          execAll Crypto.prims (st :: rest) s := by
        simp only [execAll, Option.bind_eq_bind]
        cases hs : st.exec Crypto.prims s with
        | none => rfl
        | some s' =>
            simp only [Option.bind_some]
            exact zeroLedgerPhashGo_exec (D.after st) (Bounds.stmt f st).2 rest s'
              (Defs.valid_after (exec_stepOK Crypto.prims) hD hs)
              ((Bounds.stmt_exec Crypto.prims hf st).2 s' hs)
      cases st with
      | bind _ _ _ | assert _ _ | constrain _ _ | witness _ _ _ _ _ | bindVal _ _ _ | constrainEq _ _
      | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ =>
          simpa [zeroLedgerPhashGo] using keep
      | ledger g reads ops =>
          simp only [zeroLedgerPhashGo]
          by_cases hc : (D.resolve g == .const 0 && !(reads.isEmpty && ops.isEmpty)) = true
          · simp only [hc, ite_true]
            by_cases hprob : (IR.ledgerProblem reads (ops.map (·.map (zeroExpr f reads)))).isNone = true
            · simp only [hprob, ite_true]
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
              rw [show ((ops.flatMap (·.encode Expr.const)).flatMap (zeroExprChecks f reads)) ++
                  .ledger g reads (ops.map (·.map (zeroExpr f reads))) :: zeroLedgerPhashGo (D.after (.ledger g reads ops))
                    (Bounds.stmt f (.ledger g reads ops)).2 rest =
                  (((ops.flatMap (·.encode Expr.const)).flatMap (zeroExprChecks f reads)) ++
                    [.ledger g reads (ops.map (·.map (zeroExpr f reads)))]) ++
                    zeroLedgerPhashGo (D.after (.ledger g reads ops))
                      (Bounds.stmt f (.ledger g reads ops)).2 rest by simp [List.append_assoc]]
              rw [execAll_app, exec_ledger_zero_rewrite hD hf hc.1 hc.2]
              simp only [execAll, Option.bind_eq_bind]
              cases hs : (Stmt.ledger g reads ops).exec Crypto.prims s with
              | none => rfl
              | some s' =>
                  simp only [Option.bind_some]
                  exact zeroLedgerPhashGo_exec _ _ rest s'
                    (Defs.valid_after (exec_stepOK Crypto.prims) hD hs)
                    ((Bounds.stmt_exec Crypto.prims hf _).2 s' hs)
            · simp only [hprob, Bool.false_eq_true, ite_false]
              exact keep
          · simp only [hc, Bool.false_eq_true, ite_false]
            exact keep

private theorem zeroLedgerPhashGo_steps {ω σ : Type} (O : Exec.Oracles ω σ) :
    ∀ (D : Defs) (f : Bounds.UB) (ss : List Stmt) (s : Exec.State ω σ),
      D.Valid Crypto.prims s.env → Bounds.Holds s.env f →
      Exec.steps Crypto.prims O (zeroLedgerPhashGo D f ss) s = Exec.steps Crypto.prims O ss s
  | _, _, [], _, _, _ => rfl
  | D, f, st :: rest, s, hD, hf => by
      have keep : Exec.steps Crypto.prims O (st :: zeroLedgerPhashGo (D.after st) (Bounds.stmt f st).2 rest) s =
          Exec.steps Crypto.prims O (st :: rest) s := by
        simp only [Exec.steps, Option.bind_eq_bind]
        cases hs : Exec.step Crypto.prims O s st with
        | none => rfl
        | some s' =>
            simp only [Option.bind_some]
            exact zeroLedgerPhashGo_steps O (D.after st) (Bounds.stmt f st).2 rest s'
              (Defs.valid_after (step_stepOK Crypto.prims O) hD hs)
              ((Bounds.stmt_step Crypto.prims O hf st).2 s' hs)
      cases st with
      | bind _ _ _ | assert _ _ | constrain _ _ | witness _ _ _ _ _ | bindVal _ _ _ | constrainEq _ _
      | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ =>
          simpa [zeroLedgerPhashGo] using keep
      | ledger g reads ops =>
          simp only [zeroLedgerPhashGo]
          by_cases hc : (D.resolve g == .const 0 && !(reads.isEmpty && ops.isEmpty)) = true
          · simp only [hc, ite_true]
            by_cases hprob : (IR.ledgerProblem reads (ops.map (·.map (zeroExpr f reads)))).isNone = true
            · simp only [hprob, ite_true]
              simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
              rw [show ((ops.flatMap (·.encode Expr.const)).flatMap (zeroExprChecks f reads)) ++
                  .ledger g reads (ops.map (·.map (zeroExpr f reads))) :: zeroLedgerPhashGo (D.after (.ledger g reads ops))
                    (Bounds.stmt f (.ledger g reads ops)).2 rest =
                  (((ops.flatMap (·.encode Expr.const)).flatMap (zeroExprChecks f reads)) ++
                    [.ledger g reads (ops.map (·.map (zeroExpr f reads)))]) ++
                    zeroLedgerPhashGo (D.after (.ledger g reads ops))
                      (Bounds.stmt f (.ledger g reads ops)).2 rest by simp [List.append_assoc]]
              rw [Exec.steps_append, step_ledger_zero_rewrite O hD hf hc.1 hc.2]
              simp only [Exec.steps, Option.bind_eq_bind]
              cases hs : Exec.step Crypto.prims O s (.ledger g reads ops) with
              | none => rfl
              | some s' =>
                  simp only [Option.bind_some]
                  exact zeroLedgerPhashGo_steps O _ _ rest s'
                    (Defs.valid_after (step_stepOK Crypto.prims O) hD hs)
                    ((Bounds.stmt_step Crypto.prims O hf _).2 s' hs)
            · simp only [hprob, Bool.false_eq_true, ite_false]
              exact keep
          · simp only [hc, Bool.false_eq_true, ite_false]
            exact keep

private theorem zeroLedgerPhashGo_ledgerProblem :
    ∀ (D : Defs) (f : Bounds.UB) (ss : List Stmt),
      (∀ s ∈ ss, s.ledgerProblem = none) →
      ∀ s ∈ zeroLedgerPhashGo D f ss, s.ledgerProblem = none
  | _, _, [], _ => by simp [zeroLedgerPhashGo]
  | D, f, st :: rest, h => by
      have ih := zeroLedgerPhashGo_ledgerProblem (D.after st) (Bounds.stmt f st).2 rest
        (fun s hs => h s (List.mem_cons_of_mem _ hs))
      have hst := h st (List.mem_cons_self ..)
      intro s hs
      cases st with
      | bind _ _ _ | assert _ _ | constrain _ _ | witness _ _ _ _ _ | bindVal _ _ _ | constrainEq _ _
      | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ =>
          simp only [zeroLedgerPhashGo, List.mem_cons] at hs
          rcases hs with rfl | hs
          · exact hst
          · exact ih s hs
      | ledger g reads ops =>
          simp only [zeroLedgerPhashGo] at hs
          split at hs
          · split at hs
            · next hprob =>
              simp only [List.mem_append, List.mem_cons] at hs
              rcases hs with hchk | rfl | htail
              · obtain ⟨e, w, rfl, _⟩ := flatMap_checks_all_lt_255 f reads _ s hchk
                rfl
              · exact Option.isNone_iff_eq_none.mp hprob
              · exact ih s htail
            · rcases List.mem_cons.mp hs with rfl | htail
              · exact hst
              · exact ih s htail
          · rcases List.mem_cons.mp hs with rfl | htail
            · exact hst
            · exact ih s htail

private theorem deadZeroLedger_step {ω σ : Type} {p : Prims} (O : Exec.Oracles ω σ)
    {D : Defs} {f : Bounds.UB} {g : Expr} {ops : List (Impact.Op Expr)} {s : Exec.State ω σ}
    (hD : D.Valid p s.env) (hf : Bounds.Holds s.env f)
    (hg : D.resolve g = .const 0) (hne : !ops.isEmpty = true)
    (htot : ops.all (fun op => (op.encode Expr.const).all (Bounds.totalB f)) = true) :
    ∃ gs, Exec.step p O s (.ledger g [] ops) = some { s with groups := s.groups ++ gs } := by
  have hg0 : g.eval p s.env = some 0 := by
    rw [← Defs.resolve_eval hD g, hg]; simp [Fr.ofInt_zero]
  have hgr : (ledgerGroups p s.env false ops).isSome = true := by
    rw [ledgerGroups_isSome_iff]
    intro op hop
    have hop' := List.all_eq_true.mp htot op hop
    rw [evalList_isSome_iff]
    intro e he
    obtain ⟨v, hv⟩ := Bounds.totalB_eval p hf e (List.all_eq_true.mp hop' e he)
    simp [hv]
  obtain ⟨gs, hgs⟩ := Option.isSome_iff_exists.mp hgr
  have hne' : (([] : List Var).isEmpty && ops.isEmpty) = false := by
    cases ops <;> simp at hne ⊢
  refine ⟨gs, ?_⟩
  simp only [Exec.step, hg0, hne', Bool.false_eq_true, ite_false, asBool_zero_zl,
    Option.bind_eq_bind, Option.bind_some, List.map_nil, Exec.assign, hgs]
  rfl

private theorem deadZeroLedgerGo_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ (D : Defs) (f : Bounds.UB) (ss : List Stmt) (s t : Exec.State ω σ),
      s.obs = t.obs → D.Valid p s.env → Bounds.Holds s.env f →
      (Exec.steps p O (deadZeroLedgerGo D f ss) t).map Exec.State.obs =
        (Exec.steps p O ss s).map Exec.State.obs
  | _, _, [], s, t, hobs, _, _ => by simp [deadZeroLedgerGo, Exec.steps, hobs]
  | D, f, st :: rest, s, t, hobs, hD, hf => by
      have keep : (Exec.steps p O (st :: deadZeroLedgerGo (D.after st) (Bounds.stmt f st).2 rest) t).map Exec.State.obs =
          (Exec.steps p O (st :: rest) s).map Exec.State.obs := by
        have e := step_obs p O hobs.symm st
        simp only [Exec.steps, Option.bind_eq_bind]
        cases h1 : Exec.step p O t st <;> cases h2 : Exec.step p O s st <;>
          rw [h1, h2] at e <;> simp at e ⊢
        rename_i r1 r2
        exact deadZeroLedgerGo_steps p O (D.after st) (Bounds.stmt f st).2 rest r2 r1 e.symm
          (Defs.valid_after (step_stepOK p O) hD h2)
          ((Bounds.stmt_step p O hf st).2 r2 h2)
      cases st with
      | bind _ _ _ | assert _ _ | constrain _ _ | witness _ _ _ _ _ | bindVal _ _ _ | constrainEq _ _
      | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ =>
          simpa [deadZeroLedgerGo] using keep
      | ledger g reads ops =>
          cases reads with
          | cons r rs => simpa [deadZeroLedgerGo] using keep
          | nil =>
              simp only [deadZeroLedgerGo]
              by_cases hc : (D.resolve g == .const 0 && !ops.isEmpty &&
                  ops.all (fun op => (op.encode Expr.const).all (Bounds.totalB f))) = true
              · simp only [hc, ite_true]
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                obtain ⟨gs, hstep⟩ := deadZeroLedger_step O hD hf hc.1.1 hc.1.2 hc.2
                simp only [Exec.steps, hstep, Option.bind_eq_bind, Option.bind_some]
                have hobs' : ({ s with groups := s.groups ++ gs } : Exec.State ω σ).obs = t.obs := hobs
                have hD' := Defs.valid_after (step_stepOK p O) hD hstep
                have hf' := (Bounds.stmt_step p O hf (.ledger g [] ops)).2 _ hstep
                exact deadZeroLedgerGo_steps p O (D.after (.ledger g [] ops))
                  (Bounds.stmt f (.ledger g [] ops)).2 rest { s with groups := s.groups ++ gs } t
                  hobs' hD' hf'
              · simp only [hc, Bool.false_eq_true, ite_false]
                exact keep

private theorem deadZeroLedgerGo_ledgerProblem :
    ∀ (D : Defs) (f : Bounds.UB) (ss : List Stmt),
      (∀ s ∈ ss, s.ledgerProblem = none) →
      ∀ s ∈ deadZeroLedgerGo D f ss, s.ledgerProblem = none
  | _, _, [], _ => by simp [deadZeroLedgerGo]
  | D, f, st :: rest, h => by
      have ih := deadZeroLedgerGo_ledgerProblem (D.after st) (Bounds.stmt f st).2 rest
        (fun s hs => h s (List.mem_cons_of_mem _ hs))
      have hst := h st (List.mem_cons_self ..)
      intro s hs
      cases st with
      | bind _ _ _ | assert _ _ | constrain _ _ | witness _ _ _ _ _ | bindVal _ _ _ | constrainEq _ _
      | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ =>
          simp only [deadZeroLedgerGo, List.mem_cons] at hs
          rcases hs with rfl | hs
          · exact hst
          · exact ih s hs
      | ledger g reads ops =>
          cases reads with
          | cons r rs =>
              simp only [deadZeroLedgerGo, List.mem_cons] at hs
              rcases hs with rfl | hs
              · exact hst
              · exact ih s hs
          | nil =>
              simp only [deadZeroLedgerGo] at hs
              split at hs
              · exact ih s hs
              · rcases List.mem_cons.mp hs with rfl | htail
                · exact hst
                · exact ih s htail

end ZeroLedger

/-- `Circuit.zeroLedgerPhash` is sound for `Damp.Crypto.prims`. -/
theorem Circuit.zeroLedgerPhash_soundFor : Pass.SoundFor Crypto.prims Circuit.zeroLedgerPhash := by
  refine ⟨fun c inputs priv pub => ?_, fun O c inputs private_ ledger => ?_⟩
  · simp only [Circuit.run, Circuit.zeroLedgerPhash, List.toList_toArray, Option.bind_eq_bind]
    cases hb : bindInputs Crypto.prims (fun _ => .native 0) c.inputs inputs with
    | none => rfl
    | some env0 =>
        simp only [Option.bind_some]
        rw [ZeroLedger.zeroLedgerPhashGo_exec [] _ c.body.toList _
          (Defs.valid_nil Crypto.prims _) (Bounds.init_holds _ c.inputs [] _ inputs (Bounds.holds_nil _) hb)]
  · simp only [Exec.run, Circuit.zeroLedgerPhash, List.toList_toArray, Option.bind_eq_bind]
    cases hb : bindInputs Crypto.prims (fun _ => .native 0) c.inputs inputs with
    | none => rfl
    | some env0 =>
        simp only [Option.bind_some]
        rw [ZeroLedger.zeroLedgerPhashGo_steps O [] _ c.body.toList _
          (Defs.valid_nil Crypto.prims _) (Bounds.init_holds _ c.inputs [] _ inputs (Bounds.holds_nil _) hb)]

/-- `Circuit.zeroLedgerPhash` keeps ledger statements well formed. -/
theorem Circuit.zeroLedgerPhash_checkLedger (c : Circuit) (h : c.checkLedger = .ok ()) :
    c.zeroLedgerPhash.checkLedger = .ok () := by
  simp only [Circuit.checkLedger, Circuit.zeroLedgerPhash, List.toList_toArray] at h ⊢
  rw [Bounds.checkLedgerFrom_ok] at h ⊢
  exact ZeroLedger.zeroLedgerPhashGo_ledgerProblem [] _ c.body.toList h

/-- `Circuit.deadZeroLedger` is sound against the modelled ledger. -/
theorem Circuit.deadZeroLedger_soundLedger : Pass.SoundLedger Circuit.deadZeroLedger := by
  refine ⟨fun {ω} H p w _ c inputs pr σ _ => ?_⟩
  simp only [Exec.run, Circuit.deadZeroLedger, List.toList_toArray, Option.bind_eq_bind]
  cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      have e := ZeroLedger.deadZeroLedgerGo_steps p (oracles H w) [] _ c.body.toList
        ⟨env0, [], [], [], pr, σ⟩ ⟨env0, [], [], [], pr, σ⟩ rfl (Defs.valid_nil p _)
        (Bounds.init_holds _ c.inputs [] _ inputs (Bounds.holds_nil _) hb)
      cases h1 : Exec.steps p (oracles H w)
          (ZeroLedger.deadZeroLedgerGo [] (Bounds.init c.inputs []) c.body.toList)
          ⟨env0, [], [], [], pr, σ⟩ <;>
        cases h2 : Exec.steps p (oracles H w) c.body.toList ⟨env0, [], [], [], pr, σ⟩ <;>
        rw [h1, h2] at e <;> simp at e ⊢
      rename_i r1 r2
      simp only [Exec.State.obs, Prod.mk.injEq] at e
      obtain ⟨he, hp, hw, hl⟩ := e
      rw [he]
      cases evalOutputs p r2.env c.outputs <;> simp [Exec.Result.ledgerObservable, hp, hw, hl]

/-- `Circuit.deadZeroLedger` keeps ledger statements well formed. -/
theorem Circuit.deadZeroLedger_checkLedger (c : Circuit) (h : c.checkLedger = .ok ()) :
    c.deadZeroLedger.checkLedger = .ok () := by
  simp only [Circuit.checkLedger, Circuit.deadZeroLedger, List.toList_toArray] at h ⊢
  rw [Bounds.checkLedgerFrom_ok] at h ⊢
  exact ZeroLedger.deadZeroLedgerGo_ledgerProblem [] _ c.body.toList h

end Damp.IR
