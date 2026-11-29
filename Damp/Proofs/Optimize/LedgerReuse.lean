/-
`Circuit.ledgerReuse` (`Damp/Optimize/LedgerReuse.lean`) is sound against the
modelled ledger: `Circuit.ledgerReuse_soundLedger : Pass.SoundLedger
Circuit.ledgerReuse`.

The proof runs the original and the rewritten circuit side by side with the
executor, the ledger being `ledgerOracle H`. The two states agree on
everything but the public transcript and public inputs (`State.obs`), and every
fact the pass holds is true (`LFact.Holds`): the fact's guard evaluates to a
boolean; if it is on, the plain read it describes answers the fact's values
on the current ledger state (`readSpec`, `Damp/Proofs/Ledger/OptVm.lean`);
if off, the values are zeros. The ledger state stays well formed
(`ledgerOracle_wf`). A plain read answered by a fact is then exactly the
bindings the pass puts in its place: the original statement cannot fail, and
leaves the ledger state as it was. A read through two `idx` is the plain read
along both paths (`ledgerOracle_read2`, `ReadOps`). A fact about the contract
state kept across another ledger statement stays true because the statement's
program leaves the part of the state at the fact's constant prefix as it was
(`frame_ledgerOracle`, `readSpec_frame`); the facts a cell write or a map
insert establish hold by `ledgerOracle_cellWrite_read` and
`ledgerOracle_mapInsert_read` (`write_holds`).

At a witness the facts survive what `WitnessesOK` allows it to do
(`inv_witness`): every witness but `createZswapOutput` keeps the ledger, and
`createZswapOutput` changes only call-context slot 1, so the facts the pass
keeps there (`keepsAcrossWitness`) are unaffected (`readSpec_ctx_frame`).

Typed statements: a typed witness statement is a witness statement
(`inv_asks`); nothing is known after a typed ledger statement, whose state is
still well formed (`inv_ledgerTyped`); `bindVal` and `unpack` are bindings and
`constrainEq` a check (`inv_quiet`). A read is replaced only when its read
variables hold native values (`bindable`; the scan carries
`Env.NativesExcept` of the circuit's typed variables): the executor evaluates
them when it builds the request (`ReadOps.read`), so the read's request exists
there, as the bindings in its place need nothing of them.
-/
import Damp.Proofs.Optimize.LedgerReuseBase
import Damp.Proofs.Ledger.Cell
import Damp.Proofs.Ledger.OptRead
import Damp.Proofs.Optimize.MergeChecks
import Damp.Proofs.Field

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace Damp.IR
open Damp.Impact Damp.Exec Damp.Ledger
open Damp.Zkir (Prims Group)

section
variable (p : Prims)

/-- What a fact claims, at environment `env` and ledger state `q`. -/
def LFact.Holds (f : LFact) (env : Env) (q : LedgerState) : Prop :=
  f.n ≤ 2 ∧ ∃ gv b, f.guard.eval p env = some gv ∧ asBool gv = some b ∧
    (∀ k ∈ f.path, ∀ x ∈ k.vals, (x.eval p env).isSome) ∧
    (b = true → ∃ path' xs, f.path.mapM (fun k : Aligned Expr => k.mapM (Expr.eval p env)) = some path' ∧
        readSpec f.n path' f.align q = some xs ∧ Expr.evalList p env f.vals = some xs) ∧
    (b = false → Expr.evalList p env f.vals = some (f.vals.map fun _ => 0))

/-- The invariant of the scan. -/
def LInv (fs : List LFact) (env : Env) (q : LedgerState) : Prop := q.WF ∧ ∀ f ∈ fs, f.Holds p env q

/-! ### Facts and the environment -/

theorem pathMapM_congr {e₁ e₂ : Env} : ∀ (path : List (Aligned Expr)), (∀ w ∈ pathVars path, e₁ w = e₂ w) →
    path.mapM (fun k : Aligned Expr => k.mapM (Expr.eval p e₁)) =
      path.mapM (fun k : Aligned Expr => k.mapM (Expr.eval p e₂))
  | [], _ => rfl
  | k :: ks, h => by
      have hk : k.vals.mapM (Expr.eval p e₁) = k.vals.mapM (Expr.eval p e₂) := by
        rw [← evalList_eq_mapM, ← evalList_eq_mapM]
        exact evalList_congr_of fun w hw => h w (by simp [pathVars, List.mem_flatMap]; exact Or.inl hw)
      have ih := pathMapM_congr ks fun w hw => h w (by
        simp only [pathVars, List.flatMap_cons, List.mem_append] at hw ⊢; exact Or.inr hw)
      rw [List.mapM_cons, List.mapM_cons, ih]
      simp only [Aligned.mapM, hk]

theorem LFact.Holds.env {f : LFact} {env env' : Env} {q : LedgerState} (h : f.Holds p env q)
    (he : ∀ w ∈ f.vars, env' w = env w) : f.Holds p env' q := by
  obtain ⟨hn, gv, b, hg, hb, hpath, hon, hoff⟩ := h
  have hg' : f.guard.vars ⊆ f.vars := fun w hw => by simp [LFact.vars, hw]
  have hp' : pathVars f.path ⊆ f.vars := fun w hw => by simp [LFact.vars, hw]
  have hv' : Expr.varsList f.vals ⊆ f.vars := fun w hw => by simp [LFact.vars, hw]
  refine ⟨hn, gv, b, ?_, hb, ?_, ?_, ?_⟩
  · rw [eval_congr_of (fun w hw => he w (hg' hw))]; exact hg
  · intro k hk x hx
    rw [eval_congr_of (fun w hw => he w (hp' (by
      simp only [pathVars, List.mem_flatMap]; exact ⟨k, hk, mem_varsList hx hw⟩)))]
    exact hpath k hk x hx
  · intro hb1
    obtain ⟨path', xs, h1, h2, h3⟩ := hon hb1
    refine ⟨path', xs, ?_, h2, ?_⟩
    · rw [pathMapM_congr p f.path (fun w hw => he w (hp' hw))]; exact h1
    · rw [evalList_congr_of (fun w hw => he w (hv' hw))]; exact h3
  · intro hb0
    rw [evalList_congr_of (fun w hw => he w (hv' hw))]; exact hoff hb0

theorem LFact.Holds.ledger {f : LFact} {env : Env} {q q' : LedgerState} (h : f.Holds p env q)
    (hq : q'.comp f.n = q.comp f.n) : f.Holds p env q' := by
  obtain ⟨hn, gv, b, hg, hb, hpath, hon, hoff⟩ := h
  refine ⟨hn, gv, b, hg, hb, hpath, fun hb1 => ?_, hoff⟩
  obtain ⟨path', xs, h1, h2, h3⟩ := hon hb1
  exact ⟨path', xs, h1, by rw [readSpec_congr hq]; exact h2, h3⟩

theorem LFact.Holds.frame {f : LFact} {env : Env} {q q' : LedgerState} (h : f.Holds p env q) (hn : f.n = 0)
    (hw : svWalk q'.state (constPrefix maxFramePath f.path) = svWalk q.state (constPrefix maxFramePath f.path)) :
    f.Holds p env q' := by
  obtain ⟨hn2, gv, b, hg, hb, hpath, hon, hoff⟩ := h
  refine ⟨hn2, gv, b, hg, hb, hpath, fun hb1 => ?_, hoff⟩
  obtain ⟨path', xs, h1, h2, h3⟩ := hon hb1
  rw [hn] at h2 ⊢
  exact ⟨path', xs, h1, by rw [readSpec_frame maxFramePath h1 f.align hw]; exact h2, h3⟩

theorem mem_forgetVars {vs : List Var} {fs : List LFact} {f : LFact} (h : f ∈ forgetVars vs fs) :
    f ∈ fs ∧ ∀ w ∈ f.vars, w ∉ vs := by
  simp only [forgetVars, List.mem_filter, Bool.not_eq_true', List.any_eq_false] at h
  exact ⟨h.1, fun w hw hv => h.2 w hw (by simpa using hv)⟩

theorem mem_addFact {f g : LFact} {fs : List LFact} (h : f ∈ addFact g fs) : f = g ∨ f ∈ fs := by
  have := List.mem_of_mem_take h
  simpa using this

/-! ### Recognizing the statements -/

theorem alignedSame_eq {x y : Aligned Expr} (h : alignedSame x y = true) : x = y := by
  cases x; cases y
  simp only [alignedSame, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨h1, h2⟩ := h; subst h1 h2; rfl

theorem pathSame_eq : ∀ {x y : List (Aligned Expr)}, pathSame x y = true → x = y
  | [], [], _ => rfl
  | a :: as, b :: bs, h => by
      simp only [pathSame, Bool.and_eq_true] at h
      rw [alignedSame_eq h.1, pathSame_eq h.2]
  | [], _ :: _, h => by simp [pathSame] at h
  | _ :: _, [], h => by simp [pathSame] at h

/-- The programs `plainRead?` recognizes. -/
def ReadOps (n : Nat) (path : List (Aligned Expr)) (a : List Zkir.AlignAtom) (rs : List Var)
    (ops : List (Op Expr)) : Prop :=
  (∃ ci c, ops = [.dup n, .idx ci false path, .popeq c a (rs.map Expr.var)] ∧ (ci = false ∨ 1 ≤ n)) ∨
  (n = 0 ∧ ∃ p₁ p₂ c, path = p₁ ++ p₂ ∧
    ops = [.dup 0, .idx false false p₁, .idx false false p₂, .popeq c a (rs.map Expr.var)])

theorem plainRead?_spec {rs : List Var} {ops : List (Op Expr)} {n : Nat} {path : List (Aligned Expr)}
    {a : List Zkir.AlignAtom} (h : plainRead? rs ops = some (n, path, a)) :
    ReadOps n path a rs ops ∧ n ≤ 2 ∧ rs ≠ [] ∧ rs.Nodup ∧ ∀ w ∈ pathVars path, w ∉ rs := by
  unfold plainRead? at h
  split at h
  · rename_i n' ci path' c a' res
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        beq_iff_eq, List.any_eq_false, Bool.or_eq_true] at hc
      have h1 := hc.1.1.1.1.1
      have h0 := hc.1.1.1.1.2
      have h2 := hc.1.1.1.2
      have h3 := hc.1.1.2
      have h4 := hc.1.2
      have h5 := hc.2
      exact ⟨Or.inl ⟨ci, c, by rw [h3], by simpa using h0⟩, h1, h2, h4, fun w hw hr => h5 w hw (by simpa using hr)⟩
    · simp at h
  · rename_i p₁ p₂ c a' res
    split at h
    · rename_i hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', List.isEmpty_eq_false_iff,
        beq_iff_eq, List.any_eq_false] at hc
      exact ⟨Or.inr ⟨rfl, p₁, p₂, c, rfl, by rw [hc.1.1.2]⟩, by omega, hc.1.1.1, hc.1.2,
        fun w hw hr => hc.2 w hw (by simpa using hr)⟩
    · simp at h
  · simp at h

theorem isConjOf_true {p : Prims} {D : Defs} {env : Env} (hD : D.Valid p env) {e g₀ : Expr}
    (hc : isConjOf D e g₀ = true) (he : e.eval p env = some 1) : g₀.eval p env = some 1 := by
  unfold isConjOf at hc
  split at hc
  · rename_i a b
    simp only [Expr.eval_select, Expr.eval_const, Fr.ofInt_zero, Option.bind_eq_bind, Option.pure_def,
      Option.bind_eq_some_iff, Option.some.injEq] at he
    obtain ⟨va, ha, vb, hb, _, h0, ba, hba, hsel⟩ := he
    subst h0
    rcases asBool_cases va with hnone | ⟨ht, h1⟩ | ⟨hf, h0'⟩
    · rw [hnone] at hba; cases hba
    · subst h1; rw [ht] at hba
      have hbat : ba = true := by simpa using hba.symm
      subst hbat
      simp only [ite_true] at hsel
      subst hsel
      simp only [Bool.or_eq_true, beq_iff_eq] at hc
      rcases hc with ((h | h) | h) | h
      · rw [← h]; exact ha
      · rw [← h]; exact hb
      · rw [← h, Defs.resolve_eval hD]; exact ha
      · rw [← h, Defs.resolve_eval hD]; exact hb
    · subst h0'; rw [hf] at hba
      have hbaf : ba = false := by simpa using hba.symm
      subst hbaf
      simp only [Bool.false_eq_true, ite_false] at hsel
      exact absurd hsel (by decide)
  · simp at hc

theorem guardImplies_true {p : Prims} {D : Defs} {f : LFact} {g : Expr} {env : Env}
    (hD : D.Valid p env) (hi : guardImplies D f g = true) (hg : g.eval p env = some 1) :
    f.guard.eval p env = some 1 := by
  unfold guardImplies at hi
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hi
  rcases hi with ⟨h1, _⟩ | hconj
  · rw [h1]; rfl
  · exact isConjOf_true hD hconj (by rw [Defs.resolve_eval hD]; exact hg)

theorem findFactD_spec {D : Defs} {g : Expr} {n : Nat} {path : List (Aligned Expr)} {a : List Zkir.AlignAtom}
    {rs : List Var} :
    ∀ {fs : List LFact} {f : LFact}, findFactD D g n path a rs fs = some f →
      f ∈ fs ∧ (f.guard = g ∨ (guardImplies D f g = true ∧ ∀ w ∈ g.vars, w ∉ rs)) ∧
        f.n = n ∧ f.path = path ∧ f.align = a ∧ f.vals.length = rs.length ∧
        ∀ w ∈ Expr.varsList f.vals, w ∉ rs
  | [], f, h => by simp [findFactD] at h
  | f' :: fs, f, h => by
      unfold findFactD at h
      split at h
      · rename_i hc
        simp only [Option.some.injEq] at h; subst h
        simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_false] at hc
        have hfg : f'.guard = g ∨ (guardImplies D f' g = true ∧ ∀ w ∈ g.vars, w ∉ rs) :=
          hc.1.1.1.1.1.elim Or.inl fun h1 => Or.inr ⟨h1.1, fun w hw hr => h1.2 w hw (by simpa using hr)⟩
        have h2 := hc.1.1.1.1.2
        have h3 := hc.1.1.1.2
        have h4 := hc.1.1.2
        have h5 := hc.1.2
        have h7 := hc.2
        exact ⟨List.mem_cons_self .., hfg, h2, pathSame_eq h3, h4, h5, fun w hw hr => h7 w hw (by simpa using hr)⟩
      · have := findFactD_spec h
        exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

theorem cellWrite?_spec {ops : List (Op Expr)} {k v : Aligned Expr} (h : cellWrite? ops = some (k, v)) :
    ops = [.push false k, .push true v, .ins false 1] := by
  unfold cellWrite? at h
  split at h
  · simp at h; obtain ⟨rfl, rfl⟩ := h; rfl
  · simp at h

theorem singleLimb_spec {a : List Zkir.AlignAtom} (h : singleLimb a = true) : SingleLimb a := by
  intro x hx n hn
  subst hn
  have := List.all_eq_true.mp h _ hx
  simpa using this

/-! ### Public inputs of a plain read -/

theorem evalList_append_isSome {env : Env} {xs ys : List Expr} :
    (Expr.evalList p env (xs ++ ys)).isSome ↔ (Expr.evalList p env xs).isSome ∧ (Expr.evalList p env ys).isSome := by
  simp only [evalList_isSome_iff, List.mem_append]
  constructor
  · intro h; exact ⟨fun x hx => h x (Or.inl hx), fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨h1, h2⟩ x (hx | hx)
    · exact h1 x hx
    · exact h2 x hx

theorem const_isSome (env : Env) (c : Int) : ((Expr.const c).eval p env).isSome := rfl

/-- Distinct variables just assigned evaluate: they hold native values. -/
theorem assign_reads_isSome {env env' : Env} {rs : List Var} {xs : List Fr} (hnd : rs.Nodup)
    (ha : Exec.assign env (rs.map fun v => (v, none)) xs = some env') :
    ∀ v ∈ rs, ((Expr.var v).eval p env').isSome := fun v hv =>
  (evalList_isSome_iff p env' _).mp (by simp [evalList_vars p (assign_reads hnd ha)]) _ (List.mem_map_of_mem hv)

theorem ledgerGroups_isSome_iff (env : Env) (act : Bool) :
    ∀ ops : List (Op Expr), (ledgerGroups p env act ops).isSome ↔
      ∀ op ∈ ops, (Expr.evalList p env (op.encode Expr.const)).isSome
  | [] => by simp [ledgerGroups]
  | op :: ops => by
      have ih := ledgerGroups_isSome_iff env act ops
      simp only [ledgerGroups, List.mem_cons, forall_eq_or_imp]
      cases h1 : Expr.evalList p env (op.encode Expr.const) <;>
        cases h2 : ledgerGroups p env act ops <;> simp_all

theorem encode_aligned_isSome (env : Env) (k : Aligned Expr) :
    (Expr.evalList p env (k.encode Expr.const)).isSome ↔ ∀ x ∈ k.vals, (x.eval p env).isSome := by
  simp only [Aligned.encode, evalList_isSome_iff, List.mem_cons, List.mem_append, List.mem_map]
  constructor
  · intro h x hx; exact h x (Or.inr hx)
  · rintro h x ((rfl | ⟨a, _, rfl⟩) | hx)
    · rfl
    · rfl
    · exact h x hx

theorem plain_groups_isSome (env : Env) (act : Bool) (n : Nat) (path : List (Aligned Expr)) (ci c : Bool)
    (a : List Zkir.AlignAtom) (rs : List Var) (hrs : ∀ v ∈ rs, ((Expr.var v).eval p env).isSome) :
    (ledgerGroups p env act [.dup n, .idx ci false path, .popeq c a (rs.map Expr.var)]).isSome ↔
      ∀ k ∈ path, ∀ x ∈ k.vals, (x.eval p env).isSome := by
  rw [ledgerGroups_isSome_iff]
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
  have hdup : (Expr.evalList p env ((Op.dup n : Op Expr).encode Expr.const)).isSome := by
    simp [Op.encode, Expr.evalList]
  have hpop : (Expr.evalList p env ((Op.popeq c a (rs.map Expr.var) : Op Expr).encode Expr.const)).isSome := by
    simp only [Op.encode, evalList_isSome_iff, List.mem_cons, List.mem_append, List.mem_map]
    rintro x ((rfl | rfl | ⟨_, _, rfl⟩) | ⟨v, hv, rfl⟩) <;> first | rfl | exact hrs v hv
  simp only [hdup, hpop, true_and, and_true]
  simp only [Op.encode, evalList_isSome_iff, List.mem_cons, List.mem_flatMap, forall_eq_or_imp]
  constructor
  · rintro ⟨_, h⟩ k hk x hx
    exact h x ⟨k, hk, by simp [Aligned.encode, hx]⟩
  · intro h
    refine ⟨rfl, ?_⟩
    rintro x ⟨k, hk, hx⟩
    exact (encode_aligned_isSome p env k).mpr (h k hk) |> fun hh =>
      (evalList_isSome_iff p env _).mp hh x hx

theorem idx_encode_isSome (env : Env) (ci pp : Bool) (path : List (Aligned Expr)) :
    (Expr.evalList p env ((Op.idx ci pp path : Op Expr).encode Expr.const)).isSome ↔
      ∀ k ∈ path, ∀ x ∈ k.vals, (x.eval p env).isSome := by
  simp only [Op.encode, evalList_isSome_iff, List.mem_cons, List.mem_flatMap, forall_eq_or_imp]
  constructor
  · rintro ⟨_, h⟩ k hk x hx
    exact h x ⟨k, hk, by simp [Aligned.encode, hx]⟩
  · intro h
    refine ⟨rfl, ?_⟩
    rintro x ⟨k, hk, hx⟩
    exact (encode_aligned_isSome p env k).mpr (h k hk) |> fun hh =>
      (evalList_isSome_iff p env _).mp hh x hx

theorem ReadOps.groups {n : Nat} {path : List (Aligned Expr)} {a : List Zkir.AlignAtom} {rs : List Var}
    {ops : List (Op Expr)} (h : ReadOps n path a rs ops) (env : Env) (act : Bool)
    (hrs : ∀ v ∈ rs, ((Expr.var v).eval p env).isSome) :
    (ledgerGroups p env act ops).isSome ↔ ∀ k ∈ path, ∀ x ∈ k.vals, (x.eval p env).isSome := by
  rcases h with ⟨ci, c, rfl, _⟩ | ⟨rfl, p₁, p₂, c, rfl, rfl⟩
  · exact plain_groups_isSome p env act n path ci c a rs hrs
  · rw [ledgerGroups_isSome_iff]
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    have hdup : (Expr.evalList p env ((Op.dup 0 : Op Expr).encode Expr.const)).isSome := by
      simp [Op.encode, Expr.evalList]
    have hpop : (Expr.evalList p env ((Op.popeq c a (rs.map Expr.var) : Op Expr).encode Expr.const)).isSome := by
      simp only [Op.encode, evalList_isSome_iff, List.mem_cons, List.mem_append, List.mem_map]
      rintro x ((rfl | rfl | ⟨_, _, rfl⟩) | ⟨v, hv, rfl⟩) <;> first | rfl | exact hrs v hv
    simp only [hdup, hpop, true_and, and_true, idx_encode_isSome, List.mem_append]
    constructor
    · rintro ⟨h1, h2⟩ k (hk | hk)
      · exact h1 k hk
      · exact h2 k hk
    · intro h; exact ⟨fun k hk => h k (Or.inl hk), fun k hk => h k (Or.inr hk)⟩

theorem write_groups_isSome {env : Env} {act : Bool} {k v : Aligned Expr}
    (h : (ledgerGroups p env act [.push false k, .push true v, .ins false 1]).isSome) :
    (∀ x ∈ k.vals, (x.eval p env).isSome) ∧ (∀ x ∈ v.vals, (x.eval p env).isSome) := by
  rw [ledgerGroups_isSome_iff] at h
  have hk := h _ (List.mem_cons_self ..)
  have hv := h (.push true v) (by simp)
  simp only [Op.encode, evalList_isSome_iff, List.mem_cons] at hk hv
  refine ⟨fun x hx => hk x (Or.inr (Or.inr ?_)), fun x hx => hv x (Or.inr (Or.inr ?_))⟩
  all_goals simp [Aligned.encode, hx]

theorem pathMapM_isSome {env : Env} : ∀ {path : List (Aligned Expr)} {path'},
    path.mapM (fun k : Aligned Expr => k.mapM (Expr.eval p env)) = some path' →
      ∀ k ∈ path, ∀ x ∈ k.vals, (x.eval p env).isSome
  | [], _, _ => by simp
  | k :: ks, path', h => by
      simp only [List.mapM_cons] at h
      cases hk : k.mapM (Expr.eval p env) with
      | none => simp [hk] at h
      | some k' =>
        cases hks : ks.mapM (fun k : Aligned Expr => k.mapM (Expr.eval p env)) with
        | none => simp [hk, hks] at h
        | some ks' =>
          intro k₀ hk₀ x hx
          rcases List.mem_cons.mp hk₀ with rfl | hk₀
          · have := (aligned_mapM_vals _ _ _ hk).2
            rw [← evalList_eq_mapM] at this
            exact (evalList_isSome_iff p env _).mp (by simp [this]) x hx
          · exact pathMapM_isSome hks k₀ hk₀ x hx

theorem pathMapM_some {env : Env} : ∀ {path : List (Aligned Expr)},
    (∀ k ∈ path, ∀ x ∈ k.vals, (x.eval p env).isSome) →
      ∃ path', path.mapM (fun k : Aligned Expr => k.mapM (Expr.eval p env)) = some path'
  | [], _ => ⟨[], rfl⟩
  | k :: ks, h => by
      obtain ⟨ks', hks⟩ := pathMapM_some (path := ks) fun k hk => h k (List.mem_cons_of_mem _ hk)
      have hv : (Expr.evalList p env k.vals).isSome := (evalList_isSome_iff p env _).mpr (h k (List.mem_cons_self ..))
      rw [evalList_eq_mapM] at hv
      obtain ⟨vs, hvs⟩ := Option.isSome_iff_exists.mp hv
      have hk : k.mapM (Expr.eval p env) = some ⟨k.align, vs⟩ := by simp [Aligned.mapM, hvs]
      exact ⟨⟨k.align, vs⟩ :: ks', by rw [List.mapM_cons, hk, hks]; rfl⟩

/-! ### Replacing a read by bindings -/

theorem bindReads_steps {ω : Type} (O : Exec.Oracles ω LedgerState) :
    ∀ (rs : List Var) (vals : List Expr) (xs : List Fr) (t : Exec.State ω LedgerState) (env₀ : Env),
      vals.length = rs.length → Expr.evalList p env₀ vals = some xs →
      (∀ w ∈ Expr.varsList vals, w ∉ rs) → (∀ w ∈ Expr.varsList vals, t.env w = env₀ w) →
      ∀ env', Exec.assign t.env (rs.map fun v => (v, none)) xs = some env' →
        Exec.steps p O (bindReads rs vals) t = some { t with env := env' }
  | [], [], xs, t, env₀, _, hx, _, _, env', ha => by
      simp [Expr.evalList] at hx; subst hx
      simp [Exec.assign] at ha; subst ha
      simp [bindReads, Exec.steps]
  | r :: rs, e :: vals, xs, t, env₀, hl, hx, hv, ht, env', ha => by
      simp only [Expr.evalList] at hx
      cases he : e.eval p env₀ with
      | none => simp [he] at hx
      | some x =>
        cases hes : Expr.evalList p env₀ vals with
        | none => simp [he, hes] at hx
        | some ys =>
          simp [he, hes] at hx; subst hx
          simp only [List.map_cons, Exec.assign] at ha
          have hev : e.eval p t.env = some x := by
            rw [eval_congr_of (e₂ := env₀) (fun w hw => ht w (by simp [Expr.varsList, hw]))]; exact he
          have hstep : Exec.step p O t (.bind r "ledger" e) = some { t with env := t.env.set r x } := by
            simp [Exec.step, hev]
          have ih := bindReads_steps O rs vals ys { t with env := t.env.set r x } env₀ (by simpa using hl) hes
            (fun w hw hw' => hv w (by simp [Expr.varsList, hw]) (by simp [hw']))
            (fun w hw => by
              have hwr : w ≠ r := fun h => hv w (by simp [Expr.varsList, hw]) (by simp [h])
              simp only [Env.set, Env.setVal, hwr, ite_false]
              exact ht w (by simp [Expr.varsList, hw]))
            env' ha
          simp only [bindReads, List.zip_cons_cons, List.map_cons, Exec.steps, hstep, Option.bind_eq_bind,
            Option.bind_some]
          exact ih
  | [], _ :: _, _, _, _, hl, _, _, _, _, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _, _, _, _, _ => by simp at hl

/-! ### Selecting on the guard -/

theorem evalList_select {env : Env} {g : Expr} {gv : Fr} {b : Bool} (hg : g.eval p env = some gv)
    (hb : asBool gv = some b) : ∀ es : List Expr, (∀ e ∈ es, (e.eval p env).isSome) →
      Expr.evalList p env (es.map fun e => .select g e (.const 0)) =
        if b then Expr.evalList p env es else some (es.map fun _ => 0)
  | [], _ => by cases b <;> simp [Expr.evalList]
  | e :: es, h => by
      have ih := evalList_select hg hb es (fun x hx => h x (List.mem_cons_of_mem _ hx))
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (h e (List.mem_cons_self ..))
      simp only [List.map_cons, Expr.evalList, ih]
      cases b
      · simp [hg, hx, hb, Fr.ofInt]
        rfl
      · simp [hg, hx, hb]

theorem ledgerOracle_write_some {H : Hooks} {k' v' : Aligned Fr} {q q' : LedgerState} {xs : List Fr}
    (h : ledgerOracle H (writeOps k' v') q = some (xs, q')) : ∃ vv, AV.ofAligned v' = some vv := by
  cases hv : AV.ofAligned v' with
  | some vv => exact ⟨vv, rfl⟩
  | none =>
    unfold ledgerOracle at h
    cases hk : AV.ofAligned k' <;> simp [writeOps, Op.toR, hk, hv] at h

/-! ### Steps that keep the facts -/

theorem emit_case {ω : Type} (O : Exec.Oracles ω LedgerState) (st : Stmt) (rest out : List Stmt)
    (fs' : List LFact) (s t : Exec.State ω LedgerState) (hobs : s.obs = t.obs)
    (hinv : ∀ r, Exec.step p O s st = some r → LInv p fs' r.env r.ledger)
    (ih : ∀ s t : Exec.State ω LedgerState, s.obs = t.obs → LInv p fs' s.env s.ledger →
      (Exec.steps p O out t).map Exec.State.obs = (Exec.steps p O rest s).map Exec.State.obs) :
    (Exec.steps p O (st :: out) t).map Exec.State.obs = (Exec.steps p O (st :: rest) s).map Exec.State.obs := by
  have e := step_obs p O hobs st
  simp only [Exec.steps, Option.bind_eq_bind]
  cases h1 : Exec.step p O s st <;> cases h2 : Exec.step p O t st <;> rw [h1, h2] at e <;> simp at e ⊢
  rename_i r1 r2
  exact ih r1 r2 e (hinv r1 h1)

theorem inv_quiet {ω : Type} (O : Exec.Oracles ω LedgerState) {st : Stmt} {s r : Exec.State ω LedgerState}
    {fs fs' : List LFact} (hinv : LInv p fs s.env s.ledger) (h : Exec.step p O s st = some r)
    (hst : ∀ g rs ops, st ≠ .ledger g rs ops)
    (hk : ∀ g n a o sh, st = .witness g n a o sh → KeepsLedger O.witness n)
    (hstT : ∀ g rs ops, st ≠ .ledgerTyped g rs ops)
    (hkT : ∀ g n a o sh, st = .witnessTyped g n a o sh → KeepsLedger O.witness n)
    (hfs : ∀ f ∈ fs', f ∈ fs ∧ ∀ w ∈ f.vars, w ∉ st.lrBinds) :
    LInv p fs' r.env r.ledger := by
  have hl := step_ledger_same p O h hst hk hstT hkT
  have he := step_env_frame p O h
  refine ⟨hl ▸ hinv.1, fun f hf => ?_⟩
  obtain ⟨hf1, hf2⟩ := hfs f hf
  rw [hl]
  exact (hinv.2 f hf1).env p fun w hw => he w (hf2 w hw)

end

/-! ## The scan -/

section Scan
variable (p : Prims) (H : Hooks) {ω : Type} (wit : Damp.Exec.WitnessOracle ω LedgerState)


theorem request_plain2 (env : Env) (p₁ p₂ : List (Aligned Expr)) (c : Bool) (a : List Zkir.AlignAtom)
    (rs : List Var) :
    Exec.request p env [.dup 0, .idx false false p₁, .idx false false p₂, .popeq c a (rs.map Expr.var)] =
      (p₁.mapM (fun k : Aligned Expr => k.mapM (Expr.eval p env))).bind fun p₁' =>
        (p₂.mapM (fun k : Aligned Expr => k.mapM (Expr.eval p env))).bind fun p₂' =>
          ((rs.map Expr.var).mapM (Expr.eval p env)).map fun _ =>
            [.dup 0, .idx false false p₁', .idx false false p₂', .popeq c a []] := by
  cases hp1 : p₁.mapM (fun k : Aligned Expr => k.mapM (Expr.eval p env)) <;>
    cases hp2 : p₂.mapM (fun k : Aligned Expr => k.mapM (Expr.eval p env)) <;>
    cases hr : (rs.map Expr.var).mapM (Expr.eval p env) <;>
    simp [Exec.request, Op.mapM, hp1, hp2, hr, Exec.blank]

/-- What the request of a read program does, on a well-formed state. The
    request exists only where the read variables evaluate (hold native values):
    the executor evaluates them before it blanks them. -/
theorem ReadOps.read {n : Nat} {path : List (Aligned Expr)} {a : List Zkir.AlignAtom} {rs : List Var}
    {ops : List (Op Expr)} (h : ReadOps n path a rs ops) (hn : n ≤ 2) (env : Env) (q : LedgerState) (hwf : q.WF) :
    (Exec.request p env ops).map (fun req => ledgerOracle H req q) =
      (path.mapM (fun k : Aligned Expr => k.mapM (Expr.eval p env))).bind fun path' =>
        ((rs.map Expr.var).mapM (Expr.eval p env)).map fun _ =>
          (readSpec n path' a q).map fun ys => (ys, q) := by
  rcases h with ⟨ci, c, rfl, hci⟩ | ⟨rfl, p₁, p₂, c, rfl, rfl⟩
  · rw [request_plain]
    cases hp : path.mapM (fun k : Aligned Expr => k.mapM (Expr.eval p env)) with
    | none => rfl
    | some path' =>
      cases (rs.map Expr.var).mapM (Expr.eval p env) <;> simp [ledgerOracle_read H n hn path' ci c hci a q hwf]
  · rw [request_plain2, List.mapM_append]
    cases hp1 : p₁.mapM (fun k : Aligned Expr => k.mapM (Expr.eval p env)) with
    | none => rfl
    | some p₁' =>
      cases hp2 : p₂.mapM (fun k : Aligned Expr => k.mapM (Expr.eval p env)) with
      | none => rfl
      | some p₂' =>
        cases (rs.map Expr.var).mapM (Expr.eval p env) <;> simp [ledgerOracle_read2 H p₁' p₂' c a q hwf]

theorem ReadOps.read_some {n : Nat} {path : List (Aligned Expr)} {a : List Zkir.AlignAtom} {rs : List Var}
    {ops : List (Op Expr)} (h : ReadOps n path a rs ops) (hn : n ≤ 2) {env : Env} {q : LedgerState} (hwf : q.WF)
    {path' : List (Aligned Fr)} (hp : path.mapM (fun k : Aligned Expr => k.mapM (Expr.eval p env)) = some path')
    (hrs : ∀ v ∈ rs, ∃ x, env v = .native x) :
    ∃ req, Exec.request p env ops = some req ∧ ledgerOracle H req q = (readSpec n path' a q).map fun ys => (ys, q) := by
  obtain ⟨ys, hys⟩ := mapM_eval_vars p env rs hrs
  have e := h.read p H hn env q hwf
  rw [hp, hys] at e
  cases hr : Exec.request p env ops with
  | none => rw [hr] at e; simp at e
  | some req => rw [hr] at e; simp at e; exact ⟨req, rfl, e⟩

theorem ReadOps.read_of_req {n : Nat} {path : List (Aligned Expr)} {a : List Zkir.AlignAtom} {rs : List Var}
    {ops : List (Op Expr)} (h : ReadOps n path a rs ops) (hn : n ≤ 2) {env : Env} {q : LedgerState} (hwf : q.WF)
    {req : List (Op Fr)} (hr : Exec.request p env ops = some req) :
    ∃ path', path.mapM (fun k : Aligned Expr => k.mapM (Expr.eval p env)) = some path' ∧
      ledgerOracle H req q = (readSpec n path' a q).map fun ys => (ys, q) := by
  have e := h.read p H hn env q hwf
  rw [hr] at e
  cases hp : path.mapM (fun k : Aligned Expr => k.mapM (Expr.eval p env)) with
  | none => rw [hp] at e; simp at e
  | some path' =>
    rw [hp] at e
    cases hrs : (rs.map Expr.var).mapM (Expr.eval p env) <;> rw [hrs] at e <;> simp at e
    exact ⟨path', rfl, e⟩

theorem varsList_map_select (g : Expr) (vals : List Expr) {w : Var} :
    w ∈ Expr.varsList (vals.map fun e => .select g e (.const 0)) → w ∈ g.vars ∨ w ∈ Expr.varsList vals := by
  induction vals with
  | nil => simp [Expr.varsList]
  | cons v vs ih =>
    simp only [List.map_cons, Expr.varsList, Expr.vars, List.mem_append, List.mem_nil_iff, or_false]
    rintro ((hw | hw) | hw)
    · exact Or.inl hw
    · exact Or.inr (Or.inl hw)
    · exact (ih hw).elim Or.inl (fun h => Or.inr (Or.inr h))

theorem bindReads_select_fail {ω : Type} (O : Exec.Oracles ω LedgerState) (g : Expr)
    (rs : List Var) (vals : List Expr) (t : Exec.State ω LedgerState)
    (hne : rs ≠ []) (hl : vals.length = rs.length)
    (hx : ∀ e ∈ vals, (e.eval p t.env).isSome)
    (hg : (g.eval p t.env).bind asBool = none) :
    Exec.steps p O (bindReads rs (vals.map fun e => .select g e (.const 0))) t = none := by
  cases rs with
  | nil => exact absurd rfl hne
  | cons r rs' =>
    cases vals with
    | nil => simp at hl
    | cons e es =>
      obtain ⟨v0, hv0⟩ := Option.isSome_iff_exists.mp (hx e (List.mem_cons_self ..))
      have hs : (Expr.select g e (.const 0)).eval p t.env = none := by
        cases hge : g.eval p t.env with
        | none => simp [hge]
        | some gv =>
          simp only [hge, Option.bind_some] at hg
          simp [hge, hv0, hg]
      simp [bindReads, Exec.steps, Exec.step, hs]

/-- A plain read answered by a fact (parameterized over `ext`). -/
theorem go_hit {ext : Bool} {typed : List Var} {D : Defs} {g : Expr} {rs : List Var} {ops : List (Op Expr)}
    {rest : List Stmt} {fs : List LFact}
    (ih : ∀ (D : Defs) (fs : List LFact) (s t : Exec.State ω LedgerState), s.obs = t.obs →
      Env.NativesExcept s.env typed → D.Valid p s.env → LInv p fs s.env s.ledger →
      (Exec.steps p (oracles H wit) (ledgerReuseGoExt ext typed D fs rest) t).map Exec.State.obs =
        (Exec.steps p (oracles H wit) rest s).map Exec.State.obs)
    {n : Nat} {path : List (Aligned Expr)} {a : List Zkir.AlignAtom} (hpr : plainRead? rs ops = some (n, path, a))
    {f : LFact} (hff : findFactD D g n path a rs fs = some f) (hrt : ∀ v ∈ rs, v ∉ typed)
    {s t : Exec.State ω LedgerState}
    (hobs : s.obs = t.obs) (hnat : Env.NativesExcept s.env typed) (hD : D.Valid p s.env)
    (hinv : LInv p fs s.env s.ledger) :
    (Exec.steps p (oracles H wit)
        (bindReads rs (readVals g f) ++ ledgerReuseGoExt ext typed (D.after (.ledger g rs ops)) (forgetVars rs fs) rest) t).map
        Exec.State.obs =
      (Exec.steps p (oracles H wit) (.ledger g rs ops :: rest) s).map Exec.State.obs := by
  obtain ⟨hro, hn2, hne, hnd, hpv⟩ := plainRead?_spec hpr
  obtain ⟨hmem, hfg, rfl, rfl, rfl, hlen, hvr⟩ := findFactD_spec hff
  obtain ⟨_, gv, b, hg, hb, hpath, hon, hoff⟩ := hinv.2 f hmem
  -- the read variables hold native values, so the request of the read exists
  have hrn : ∀ v ∈ rs, ∃ x, s.env v = .native x := fun v hv => hnat v (hrt v hv)
  have hte : t.env = s.env := by
    have := congrArg (fun x => x.1) hobs; exact this.symm
  have hrs : (rs.isEmpty && ops.isEmpty) = false := by
    cases rs with
    | nil => exact absurd rfl hne
    | cons => rfl
  by_cases hfg' : f.guard = g
  · subst hfg'
    have hrv : readVals f.guard f = f.vals := by simp [readVals]
    rw [hrv]
    -- the values read
    obtain ⟨xs, hxs, hread⟩ : ∃ xs, Expr.evalList p s.env f.vals = some xs ∧
        (b = true → ∃ path', f.path.mapM (fun k : Aligned Expr => k.mapM (Expr.eval p s.env)) = some path' ∧
          readSpec f.n path' f.align s.ledger = some xs) ∧ (b = false → xs = f.vals.map fun _ => 0) := by
      cases b
      · exact ⟨_, hoff rfl, fun h => by simp at h, fun _ => rfl⟩
      · obtain ⟨path', xs, h1, h2, h3⟩ := hon rfl
        exact ⟨xs, h3, fun _ => ⟨path', h1, h2⟩, fun h => by simp at h⟩
    have hxl : xs.length = rs.length := by rw [evalList_length hxs, hlen]
    -- the environment after the read
    obtain ⟨env', ha⟩ := assign_plain s.env rs xs hxl
    have hframe := assign_frame ha
    have hpath' : ∀ k ∈ f.path, ∀ x ∈ k.vals, (x.eval p env').isSome := by
      intro k hk x hx
      rw [eval_congr_of (e₂ := s.env) (fun w hw => hframe w (by
        simpa using hpv w (by simp only [pathVars, List.mem_flatMap]; exact ⟨k, hk, mem_varsList hx hw⟩)))]
      exact hpath k hk x hx
    obtain ⟨gs, hgs⟩ := Option.isSome_iff_exists.mp ((hro.groups p env' b (assign_reads_isSome p hnd ha)).mpr hpath')
    -- the original statement
    have hstep : Exec.step p (oracles H wit) s (.ledger f.guard rs ops) =
        some { s with env := env', pub := s.pub ++ (if b then xs else []), groups := s.groups ++ gs } := by
      cases b
      · have hx0 := (hread.2 rfl)
        subst hx0
        have hz : f.vals.map (fun _ => (0 : Fr)) = rs.map (fun _ => 0) := by
          rw [List.map_const', List.map_const', hlen]
        rw [hz] at ha
        simp only [Exec.step, hg, hrs, hb, Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ite_false]
        rw [ha]; simp only [Option.bind_some]; rw [hgs]; simp
      · obtain ⟨path', hp', hrd⟩ := hread.1 rfl
        obtain ⟨req, hreq, hor⟩ := hro.read_some p H hn2 hinv.1 hp' hrn
        rw [hrd] at hor
        simp only [Exec.step, hg, hrs, hb, Option.bind_eq_bind, Option.bind_some, ite_true, hreq,
          oracles, hor, Option.map_some]
        rw [ha]; simp only [Option.bind_some]; rw [hgs]; rfl
    -- the rewritten statements
    have hbind := bindReads_steps p (oracles H wit) rs f.vals xs t s.env hlen hxs (fun w hw hr => hvr w hw hr)
      (fun w _ => by rw [hte]) env' (by rw [hte]; exact ha)
    rw [Exec.steps_append p (oracles H wit), hbind, Option.bind_some]
    simp only [Exec.steps, hstep, Option.bind_eq_bind, Option.bind_some]
    apply ih
    · simp only [Exec.State.obs, Prod.mk.injEq] at hobs ⊢
      simp [hobs]
    · exact Exec.step_nativesExcept hnat (by simp [Stmt.typedDefs]) hstep
    · exact Defs.valid_after (step_stepOK p (oracles H wit)) hD hstep
    · refine ⟨hinv.1, fun f' hf' => ?_⟩
      obtain ⟨hf1, hf2⟩ := mem_forgetVars hf'
      exact (hinv.2 f' hf1).env p fun w hw => hframe w (by simpa using hf2 w hw)
  · rcases hfg with hfg1 | ⟨himp, hgrv⟩
    · exact absurd hfg1 hfg'
    · have hrv : readVals g f = f.vals.map fun e => .select g e (.const 0) := by
        simp [readVals, hfg']
      rw [hrv]
      have hall : ∀ e ∈ f.vals, (e.eval p s.env).isSome := by
        cases b
        · exact (evalList_isSome_iff p s.env f.vals).mp (by simp [hoff rfl])
        · obtain ⟨_, _, _, _, hxs⟩ := hon rfl
          exact (evalList_isSome_iff p s.env f.vals).mp (by simp [hxs])
      have hvsel : ∀ w ∈ Expr.varsList (f.vals.map fun e => .select g e (.const 0)), w ∉ rs := by
        intro w hw hr
        rcases varsList_map_select g f.vals hw with hw | hw
        · exact hgrv w hw hr
        · exact hvr w hw hr
      cases hg' : g.eval p s.env with
      | none =>
        have hbf := bindReads_select_fail p (oracles H wit) g rs f.vals t hne hlen
          (fun e he => by rw [hte]; exact hall e he) (by simp [hte, hg'])
        rw [Exec.steps_append p (oracles H wit), hbf]
        simp [Exec.steps, Exec.step, hg']
      | some gv' =>
        cases hb' : asBool gv' with
        | none =>
          have hbf := bindReads_select_fail p (oracles H wit) g rs f.vals t hne hlen
            (fun e he => by rw [hte]; exact hall e he) (by simp [hte, hg', hb'])
          rw [Exec.steps_append p (oracles H wit), hbf]
          simp [Exec.steps, Exec.step, hg', hrs, hb']
        | some b' =>
          cases b'
          · obtain ⟨env', ha⟩ := assign_plain s.env rs (rs.map fun _ => 0) (by simp)
            have hframe := assign_frame ha
            have hpath' : ∀ k ∈ f.path, ∀ x ∈ k.vals, (x.eval p env').isSome := by
              intro k hk x hx
              rw [eval_congr_of (e₂ := s.env) (fun w hw => hframe w (by
                simpa using hpv w (by simp only [pathVars, List.mem_flatMap]; exact ⟨k, hk, mem_varsList hx hw⟩)))]
              exact hpath k hk x hx
            obtain ⟨gs, hgs⟩ := Option.isSome_iff_exists.mp ((hro.groups p env' false (assign_reads_isSome p hnd ha)).mpr hpath')
            have hstep : Exec.step p (oracles H wit) s (.ledger g rs ops) =
                some { s with env := env', pub := s.pub ++ [], groups := s.groups ++ gs } := by
              simp only [Exec.step, hg', hrs, hb', Option.bind_eq_bind, Option.bind_some, Bool.false_eq_true, ite_false]
              rw [ha]; simp only [Option.bind_some]; rw [hgs]; simp
            have hys_ev : Expr.evalList p s.env (f.vals.map fun e => .select g e (.const 0)) =
                some (rs.map fun _ => 0) := by
              rw [evalList_select p hg' hb' f.vals hall]
              simp only [Bool.false_eq_true, ite_false, Option.some.injEq]
              rw [List.map_const', List.map_const', hlen]
            have hbind := bindReads_steps p (oracles H wit) rs (f.vals.map fun e => .select g e (.const 0))
              (rs.map fun _ => 0) t s.env (by simp [hlen]) hys_ev hvsel (fun w _ => by rw [hte]) env'
              (by rw [hte]; exact ha)
            rw [Exec.steps_append p (oracles H wit), hbind, Option.bind_some]
            simp only [Exec.steps, hstep, Option.bind_eq_bind, Option.bind_some]
            apply ih
            · simp only [Exec.State.obs, Prod.mk.injEq] at hobs ⊢
              simp [hobs]
            · exact Exec.step_nativesExcept hnat (by simp [Stmt.typedDefs]) hstep
            · exact Defs.valid_after (step_stepOK p (oracles H wit)) hD hstep
            · refine ⟨hinv.1, fun f' hf' => ?_⟩
              obtain ⟨hf1, hf2⟩ := mem_forgetVars hf'
              exact (hinv.2 f' hf1).env p fun w hw => hframe w (by simpa using hf2 w hw)
          · have hgv1' : gv' = 1 := by
              rcases asBool_cases gv' with hn | ⟨_, h1⟩ | ⟨hf, h0⟩
              · rw [hn] at hb'; cases hb'
              · exact h1
              · rw [hf] at hb'; cases hb'
            subst hgv1'
            have hfg1 : f.guard.eval p s.env = some 1 := guardImplies_true hD himp hg'
            rw [hfg1] at hg
            simp only [Option.some.injEq] at hg
            subst hg
            have hb1 : b = true := by
              have : asBool (1 : Fr) = some true := rfl
              rw [this] at hb; simpa using hb.symm
            obtain ⟨path', xs, hp', hrd, hxs⟩ := hon hb1
            have hevs := evalList_select p hg' hb' f.vals hall
            have hys_ev : Expr.evalList p s.env (f.vals.map fun e => .select g e (.const 0)) = some xs := by
              simpa [hxs] using hevs
            have hyl : xs.length = rs.length := by rw [evalList_length hxs, hlen]
            obtain ⟨env', ha⟩ := assign_plain s.env rs xs hyl
            have hframe := assign_frame ha
            have hpath' : ∀ k ∈ f.path, ∀ x ∈ k.vals, (x.eval p env').isSome := by
              intro k hk x hx
              rw [eval_congr_of (e₂ := s.env) (fun w hw => hframe w (by
                simpa using hpv w (by simp only [pathVars, List.mem_flatMap]; exact ⟨k, hk, mem_varsList hx hw⟩)))]
              exact hpath k hk x hx
            obtain ⟨gs, hgs⟩ := Option.isSome_iff_exists.mp ((hro.groups p env' true (assign_reads_isSome p hnd ha)).mpr hpath')
            obtain ⟨req, hreq, hor⟩ := hro.read_some p H hn2 hinv.1 hp' hrn
            rw [hrd] at hor
            have hstep : Exec.step p (oracles H wit) s (.ledger g rs ops) =
                some { s with env := env', pub := s.pub ++ xs, groups := s.groups ++ gs } := by
              simp only [Exec.step, hg', hrs, hb', Option.bind_eq_bind, Option.bind_some, ite_true, hreq,
                oracles, hor, Option.map_some]
              rw [ha]; simp only [Option.bind_some]; rw [hgs]; rfl
            have hbind := bindReads_steps p (oracles H wit) rs (f.vals.map fun e => .select g e (.const 0)) xs t s.env
              (by simp [hlen]) hys_ev hvsel (fun w _ => by rw [hte]) env' (by rw [hte]; exact ha)
            rw [Exec.steps_append p (oracles H wit), hbind, Option.bind_some]
            simp only [Exec.steps, hstep, Option.bind_eq_bind, Option.bind_some]
            apply ih
            · simp only [Exec.State.obs, Prod.mk.injEq] at hobs ⊢
              simp [hobs]
            · exact Exec.step_nativesExcept hnat (by simp [Stmt.typedDefs]) hstep
            · exact Defs.valid_after (step_stepOK p (oracles H wit)) hD hstep
            · refine ⟨hinv.1, fun f' hf' => ?_⟩
              obtain ⟨hf1, hf2⟩ := mem_forgetVars hf'
              exact (hinv.2 f' hf1).env p fun w hw => hframe w (by simpa using hf2 w hw)

/-- What the step of a plain read does, on a well-formed state. -/
theorem plain_step {g : Expr} {rs : List Var} {n : Nat} {path : List (Aligned Expr)} {ops : List (Op Expr)}
    {a : List Zkir.AlignAtom} {s r : Exec.State ω LedgerState} (hro : ReadOps n path a rs ops) (hn : n ≤ 2)
    (hne : rs ≠ []) (hwf : s.ledger.WF)
    (h : Exec.step p (oracles H wit) s (.ledger g rs ops) = some r) :
    r.ledger = s.ledger ∧ ∃ gv b, g.eval p s.env = some gv ∧ asBool gv = some b ∧
      (ledgerGroups p r.env b ops).isSome ∧
      ∃ xs, Exec.assign s.env (rs.map fun v => (v, none)) xs = some r.env ∧
        (b = true → ∃ path', path.mapM (fun k : Aligned Expr => k.mapM (Expr.eval p s.env)) = some path' ∧
          readSpec n path' a s.ledger = some xs) ∧ (b = false → xs = rs.map fun _ => 0) := by
  rcases step_ledger_cases p _ h with ⟨hsk, _⟩ | ⟨gv, hg, ⟨hb, hl, ha, hgr⟩ | ⟨hb, req, xs, hreq, hor, ha, hgr⟩⟩
  · cases rs with
    | nil => exact absurd rfl hne
    | cons => simp at hsk
  · exact ⟨hl, gv, false, hg, hb, hgr, _, ha, fun h => by simp at h, fun _ => rfl⟩
  · obtain ⟨path', hp, this⟩ := hro.read_of_req p H hn hwf hreq
    simp only [oracles] at hor
    rw [hor] at this
    cases hrs : readSpec n path' a s.ledger with
    | none => simp [hrs] at this
    | some ys =>
      simp [hrs] at this
      obtain ⟨rfl, hle⟩ := this
      exact ⟨hle, gv, true, hg, hb, hgr, xs, ha, fun _ => ⟨path', hp, hrs⟩, fun h => by simp at h⟩

/-- After a plain read the pass does not answer, its facts hold. -/
theorem go_miss_inv {g : Expr} {rs : List Var} {ops : List (Op Expr)} {fs : List LFact}
    {n : Nat} {path : List (Aligned Expr)} {a : List Zkir.AlignAtom} (hpr : plainRead? rs ops = some (n, path, a))
    {s r : Exec.State ω LedgerState} (hinv : LInv p fs s.env s.ledger)
    (h : Exec.step p (oracles H wit) s (.ledger g rs ops) = some r) :
    LInv p (missFacts g rs n path a fs) r.env r.ledger := by
  obtain ⟨hro, hn2, hne, hnd, hpv⟩ := plainRead?_spec hpr
  obtain ⟨hle, gv, b, hg, hb, hgr, xs, ha, hon, hoff⟩ := plain_step p H wit hro hn2 hne hinv.1 h
  have hframe := assign_frame ha
  have hold : ∀ f ∈ forgetVars rs fs, f.Holds p r.env r.ledger := fun f hf => by
    obtain ⟨hf1, hf2⟩ := mem_forgetVars hf
    rw [hle]; exact (hinv.2 f hf1).env p fun w hw => hframe w (by simpa using hf2 w hw)
  refine ⟨hle ▸ hinv.1, ?_⟩
  unfold missFacts
  split
  · exact hold
  · rename_i hgv
    intro f hf
    rcases mem_addFact hf with rfl | hf
    · have hgv' : ∀ w ∈ g.vars, w ∉ rs := fun w hw hr => hgv (List.any_eq_true.mpr ⟨w, hw, by simpa using hr⟩)
      have hreads := evalList_vars p (assign_reads hnd ha)
      have hpath := (hro.groups p r.env b (assign_reads_isSome p hnd ha)).mp hgr
      refine ⟨hn2, gv, b, ?_, hb, hpath, ?_, ?_⟩
      · rw [eval_congr_of (e₂ := s.env) (fun w hw => hframe w (by simpa using hgv' w hw))]; exact hg
      · intro hb1
        obtain ⟨path', hp', hrs⟩ := hon hb1
        refine ⟨path', xs, ?_, by rw [hle]; exact hrs, ?_⟩
        · rw [pathMapM_congr p path (fun w hw => hframe w (by simpa using hpv w hw))]; exact hp'
        · exact hreads
      · intro hb0
        rw [hreads, hoff hb0, List.map_map]; rfl
    · exact hold f hf

theorem writeFact_spec {g : Expr} {path : List (Aligned Expr)} {v : Aligned Expr} {f : LFact}
    (h : writeFact g path v = some f) :
    singleLimb v.align = true ∧ v.vals.length = v.align.length ∧
      f = { guard := g, n := 0, path, align := v.align,
            vals := if g == .const 1 then v.vals else v.vals.map fun e => .select g e (.const 0) } := by
  unfold writeFact at h
  split at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    exact ⟨hc.1.1, hc.1.2, h.symm⟩
  · simp at h

theorem mapInsertC?_spec {ext : Bool} {ops : List (Op Expr)} {c : Bool} {k₁ k₂ v : Aligned Expr}
    (h : mapInsertC? ext ops = some (c, k₁, k₂, v)) :
    ops = [.idx false true [k₁], .push false k₂, .push true v, .ins false 1, .ins c 1] := by
  unfold mapInsertC? at h
  split at h
  · split at h
    · simp at h; obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
    · simp at h
  · simp at h

theorem mapIns_groups_isSome_c {env : Env} {act c : Bool} {k₁ k₂ v : Aligned Expr}
    (h : (ledgerGroups p env act [.idx false true [k₁], .push false k₂, .push true v, .ins false 1, .ins c 1]).isSome) :
    (∀ k ∈ [k₁, k₂], ∀ x ∈ k.vals, (x.eval p env).isSome) ∧ (∀ x ∈ v.vals, (x.eval p env).isSome) := by
  rw [ledgerGroups_isSome_iff] at h
  have hi := (idx_encode_isSome p env false true [k₁]).mp (h _ (List.mem_cons_self ..))
  have hk := h (.push false k₂) (by simp)
  have hv := h (.push true v) (by simp)
  simp only [Op.encode, evalList_isSome_iff, List.mem_cons] at hk hv
  refine ⟨fun k hk' x hx => ?_, fun x hx => hv x (Or.inr (Or.inr ?_))⟩
  · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hk'
    rcases hk' with rfl | rfl
    · exact hi _ (by simp) x hx
    · exact hk x (Or.inr (Or.inr (by simp [Aligned.encode, hx])))
  · simp [Aligned.encode, hx]

theorem request_mapIns_c (c : Bool) (env : Env) (k₁ k₂ v : Aligned Expr) :
    Exec.request p env [.idx false true [k₁], .push false k₂, .push true v, .ins false 1, .ins c 1] =
      (k₁.mapM (Expr.eval p env)).bind fun k₁' => (k₂.mapM (Expr.eval p env)).bind fun k₂' =>
        (v.mapM (Expr.eval p env)).map fun v' => mapInsOpsC c k₁' k₂' v' := by
  cases h1 : k₁.mapM (Expr.eval p env) <;> cases h2 : k₂.mapM (Expr.eval p env) <;>
    cases h3 : v.mapM (Expr.eval p env) <;> simp [Exec.request, Op.mapM, h1, h2, h3, Exec.blank, mapInsOpsC]

theorem ledgerOracle_mapIns_some_c {c : Bool} {H : Hooks} {k₁ k₂ v : Aligned Fr} {q q' : LedgerState} {xs : List Fr}
    (h : ledgerOracle H (mapInsOpsC c k₁ k₂ v) q = some (xs, q')) : ∃ vv, AV.ofAligned v = some vv := by
  cases hv : AV.ofAligned v with
  | some vv => exact ⟨vv, rfl⟩
  | none =>
    unfold ledgerOracle at h
    cases h1 : AV.ofAligned k₁ <;> cases h2 : AV.ofAligned k₂ <;> simp [mapInsOpsC, Op.toR, h1, h2, hv] at h

theorem mapInsert?_spec {ops : List (Op Expr)} {k₁ k₂ v : Aligned Expr} (h : mapInsert? ops = some (k₁, k₂, v)) :
    ops = [.idx false true [k₁], .push false k₂, .push true v, .ins false 1, .ins true 1] := by
  unfold mapInsert? at h
  split at h
  · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
  · simp at h

theorem mapIns_groups_isSome {env : Env} {act : Bool} {k₁ k₂ v : Aligned Expr}
    (h : (ledgerGroups p env act [.idx false true [k₁], .push false k₂, .push true v, .ins false 1, .ins true 1]).isSome) :
    (∀ k ∈ [k₁, k₂], ∀ x ∈ k.vals, (x.eval p env).isSome) ∧ (∀ x ∈ v.vals, (x.eval p env).isSome) :=
  mapIns_groups_isSome_c p h

theorem request_mapIns (env : Env) (k₁ k₂ v : Aligned Expr) :
    Exec.request p env [.idx false true [k₁], .push false k₂, .push true v, .ins false 1, .ins true 1] =
      (k₁.mapM (Expr.eval p env)).bind fun k₁' => (k₂.mapM (Expr.eval p env)).bind fun k₂' =>
        (v.mapM (Expr.eval p env)).map fun v' => mapInsOps k₁' k₂' v' :=
  request_mapIns_c p true env k₁ k₂ v

theorem ledgerOracle_mapIns_some {H : Hooks} {k₁ k₂ v : Aligned Fr} {q q' : LedgerState} {xs : List Fr}
    (h : ledgerOracle H (mapInsOps k₁ k₂ v) q = some (xs, q')) : ∃ vv, AV.ofAligned v = some vv :=
  ledgerOracle_mapIns_some_c h

theorem mapM_eval_length {env : Env} {xs : List Expr} {ys : List Fr} (h : xs.mapM (Expr.eval p env) = some ys) :
    ys.length = xs.length := by
  rw [← evalList_eq_mapM] at h; exact evalList_length h

/-- A write of `v` at `path` establishes the fact `writeFact g path v`, given
    that its public inputs need the operands evaluated and that each successful
    request of it leaves a state where the read along the evaluated path
    answers `v`'s field elements. -/
theorem write_holds {g : Expr} {ops : List (Op Expr)} {path : List (Aligned Expr)} {v : Aligned Expr} {f : LFact}
    (hwf : writeFact g path v = some f) (hops : ops ≠ [])
    (hgr : ∀ env act, (ledgerGroups p env act ops).isSome →
      (∀ k ∈ path, ∀ x ∈ k.vals, (x.eval p env).isSome) ∧ ∀ x ∈ v.vals, (x.eval p env).isSome)
    (hrd : ∀ env req q q' xs, Exec.request p env ops = some req → ledgerOracle H req q = some (xs, q') →
      ∃ path' v' vv, path.mapM (fun k : Aligned Expr => k.mapM (Expr.eval p env)) = some path' ∧
        v.mapM (Expr.eval p env) = some v' ∧ AV.ofAligned v' = some vv ∧
        readSpec 0 path' v.align q' = fieldsOf v.align vv.atoms)
    {s r : Exec.State ω LedgerState} (h : Exec.step p (oracles H wit) s (.ledger g [] ops) = some r) :
    f.Holds p r.env r.ledger := by
  obtain ⟨hsl, hvl, rfl⟩ := writeFact_spec hwf
  rcases step_ledger_cases p _ h with ⟨hsk, _⟩ | ⟨gv, hg, ⟨hb, hl, ha, hgr'⟩ | ⟨hb, req, xs, hreq, hor, ha, hgr'⟩⟩
  · cases ops with
    | nil => exact absurd rfl hops
    | cons => simp at hsk
  · simp [Exec.assign] at ha; rw [← ha] at hgr' ⊢
    obtain ⟨hkv, hvv⟩ := hgr s.env false hgr'
    have hc1 : (g == Expr.const 1) = false := by
      cases hgc : g == Expr.const 1
      · rfl
      · have := eq_of_beq hgc; subst this
        simp only [Expr.eval_const, Option.some.injEq] at hg; subst hg
        have h1 : asBool (Fr.ofInt 1) = some true := rfl
        rw [h1] at hb; simp at hb
    refine ⟨Nat.zero_le 2, gv, false, hg, hb, hkv, fun h => by simp at h, fun _ => ?_⟩
    simp only [hc1, Bool.false_eq_true, ite_false]
    rw [evalList_select p hg hb v.vals hvv]; simp
  · cases xs with
    | cons => simp [Exec.assign] at ha
    | nil =>
    simp [Exec.assign] at ha; rw [← ha]
    simp only [oracles] at hor
    obtain ⟨path', v', vv, hp', hv, hvv, hrd'⟩ := hrd s.env req _ _ _ hreq hor
    obtain ⟨hva, hvm⟩ := aligned_mapM_vals _ _ _ hv
    have hvl' : v'.vals.length = v.align.length := by rw [mapM_eval_length p hvm, hvl]
    have hfo : fieldsOf v.align vv.atoms = some v'.vals := by
      apply fieldsOf_ofFields v.align v'.vals vv _ (singleLimb_spec hsl) hvl'
      rw [← hva]; exact hvv
    rw [hfo] at hrd'
    have hvev : Expr.evalList p s.env v.vals = some v'.vals := by rw [evalList_eq_mapM]; exact hvm
    have hall : ∀ e ∈ v.vals, (e.eval p s.env).isSome :=
      (evalList_isSome_iff p s.env v.vals).mp (by simp [hvev])
    refine ⟨Nat.zero_le 2, gv, true, hg, hb, pathMapM_isSome p hp', fun _ => ⟨path', v'.vals, hp', hrd', ?_⟩,
      fun h => by simp at h⟩
    split
    · exact hvev
    · rw [evalList_select p hg hb v.vals hall]; simp [hvev]

/-- When `D.isNot g f.guard || D.isNot f.guard g`, `g = 1` implies `f.guard = 0`, so `f` is vacuous
    at `r.ledger` whenever it held at `s.ledger` in `r.env`. -/
theorem LFact.Holds.comp_guard {D : Defs} {g : Expr} {rs : List Var} {ops : List (Op Expr)}
    {s r : Exec.State ω LedgerState} {f : LFact}
    (hD : D.Valid p s.env)
    (hnot : D.isNot g f.guard = true ∨ D.isNot f.guard g = true)
    (hfe : f.Holds p r.env s.ledger)
    (henv_s : ∀ w ∈ f.vars, r.env w = s.env w)
    (hstep : Exec.step p (oracles H wit) s (.ledger g rs ops) = some r) :
    f.Holds p r.env r.ledger := by
  rcases step_ledger_cases p _ hstep with ⟨_, rfl⟩ | ⟨gv, hg, ⟨_, hl, _⟩ | ⟨hb, _, _, _, _, _⟩⟩
  · exact hfe
  · rw [hl]; exact hfe
  · have hgv1 : gv = 1 := by
      rcases asBool_cases gv with hn | ⟨_, h1⟩ | ⟨hf, _⟩
      · rw [hn] at hb; cases hb
      · exact h1
      · rw [hf] at hb; cases hb
    subst hgv1
    have hfg0 : f.guard.eval p s.env = some 0 := by
      rcases hnot with hn | hn
      · have hgn := isNot_eval hD hn
        rw [hg] at hgn
        cases hfv : f.guard.eval p s.env with
        | none => simp [hfv] at hgn
        | some fv =>
          simp only [Expr.eval_select, Expr.eval_const, hfv, Option.bind_eq_bind, Option.bind_some,
            Option.pure_def] at hgn
          rcases asBool_cases fv with hfn | ⟨hft, _⟩ | ⟨_, hf0⟩
          · rw [hfn] at hgn; cases hgn
          · rw [hft] at hgn; simp only [ite_true, Fr.ofInt_zero, Option.some.injEq] at hgn
            exact absurd hgn (by decide)
          · exact congrArg some hf0
      · rw [isNot_eval hD hn]
        simp [hg, asBool_one, Fr.ofInt_zero]
    have hfgr : f.guard.eval p r.env = some 0 := by
      rw [eval_congr_of (e₂ := s.env) fun w hw => henv_s w (by simp [LFact.vars, hw])]
      exact hfg0
    obtain ⟨hn2, _, bf, hgr', hbf, hpath, _, hoff⟩ := hfe
    rw [hfgr] at hgr'
    simp only [Option.some.injEq] at hgr'
    subst hgr'
    have hbf0 : bf = false := by
      have : asBool (0 : Fr) = some false := rfl
      rw [this] at hbf; simpa using hbf.symm
    subst hbf0
    exact ⟨hn2, 0, false, hfgr, rfl, hpath, ⟨(fun hb1 => by cases hb1), hoff⟩⟩

theorem findU64Fact_mem {k : Aligned Expr} :
    ∀ {fs : List LFact} {v : Expr}, findU64Fact k fs = some v →
      ∃ f ∈ fs, f.guard = .const 1 ∧ f.n = 0 ∧ f.path = [k] ∧ f.align = [.bytes 8] ∧ f.vals = [v]
  | [], _, h => by simp [findU64Fact] at h
  | f :: fs, v, h => by
      unfold findU64Fact at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        cases hv : f.vals with
        | nil => simp [hv] at h; obtain ⟨f', hf', hrest⟩ := findU64Fact_mem h; exact ⟨f', List.mem_cons_of_mem _ hf', hrest⟩
        | cons x xs =>
            cases xs with
            | nil =>
                simp only [hv, Option.some.injEq] at h; subst h
                exact ⟨f, List.mem_cons_self .., hc.1.1.1, hc.1.1.2, pathSame_eq hc.1.2, hc.2, hv⟩
            | cons _ _ =>
                simp [hv] at h
                obtain ⟨f', hf', hrest⟩ := findU64Fact_mem h
                exact ⟨f', List.mem_cons_of_mem _ hf', hrest⟩
      · obtain ⟨f', hf', hrest⟩ := findU64Fact_mem h
        exact ⟨f', List.mem_cons_of_mem _ hf', hrest⟩

theorem counterStep?_spec {ops : List (Op Expr)} {k : Aligned Expr} {isAdd : Bool} {d : Expr}
    (h : counterStep? ops = some (k, isAdd, d)) :
    ∃ c₁ c₂, ops = [.idx c₁ true [k], (if isAdd then .addi d else .subi d), .ins c₂ 1] := by
  unfold counterStep? at h
  split at h
  · rename_i c₁ k' d' c₂; simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨c₁, c₂, rfl⟩
  · rename_i c₁ k' d' c₂; simp at h; obtain ⟨rfl, rfl, rfl⟩ := h; exact ⟨c₁, c₂, rfl⟩
  · simp at h

theorem request_counterStep {env : Env} {c₁ c₂ isAdd : Bool} {k : Aligned Expr} {d : Expr}
    {ops : List (Op Expr)} {req : List (Op Fr)}
    (hops : ops = [.idx c₁ true [k], (if isAdd then .addi d else .subi d), .ins c₂ 1])
    (hreq : Exec.request p env ops = some req) :
    ∃ k' d', k.mapM (Expr.eval p env) = some k' ∧ d.eval p env = some d' ∧
      req = [.idx c₁ true [k'], (if isAdd then .addi d' else .subi d'), .ins c₂ 1] := by
  subst hops
  cases isAdd <;>
    (cases hk : k.mapM (Expr.eval p env) <;> cases hd : d.eval p env <;>
      simp [Exec.request, Op.mapM, Exec.blank, hk, hd] at hreq; subst hreq; exact ⟨_, _, rfl, rfl, rfl⟩)

private theorem fr_add_comm (a b : Fr) : a + b = b + a :=
  Fr.ext (by show (a.val + b.val) % Fr.modulus = (b.val + a.val) % Fr.modulus; rw [Nat.add_comm])

private theorem fr_add_assoc (a b c : Fr) : a + b + c = a + (b + c) :=
  Fr.ext (by
    show ((a.val + b.val) % Fr.modulus + c.val) % Fr.modulus =
      (a.val + (b.val + c.val) % Fr.modulus) % Fr.modulus
    simp only [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])

private theorem fr_add_neg_self (a : Fr) : a + -a = 0 := by
  apply Fr.ext
  show (a.val + (Fr.modulus - a.val) % Fr.modulus) % Fr.modulus = (0 : Fr).val
  have ha := a.isLt
  by_cases h0 : a.val = 0
  · simp [h0, Fr.val_zero]
  · have h1 : (Fr.modulus - a.val) % Fr.modulus = Fr.modulus - a.val := Nat.mod_eq_of_lt (by omega)
    rw [h1, show a.val + (Fr.modulus - a.val) = Fr.modulus by omega, Nat.mod_self, Fr.val_zero]

private theorem fr_add_eq_zero_iff {a b : Fr} : a + b = 0 ↔ b = -a := by
  constructor
  · intro h
    calc b = 0 + b := (Fr.zero_add b).symm
      _ = (-a + a) + b := by rw [fr_add_comm (-a) a, fr_add_neg_self a]
      _ = -a + (a + b) := fr_add_assoc (-a) a b
      _ = -a + 0 := by rw [h]
      _ = -a := Fr.add_zero (-a)
  · rintro rfl; exact fr_add_neg_self a

private theorem fr_neg_add (a b : Fr) : -(a + b) = -a + -b := by
  symm; rw [← fr_add_eq_zero_iff]
  rw [fr_add_assoc a b (-a + -b), ← fr_add_assoc b (-a) (-b), fr_add_comm b (-a),
    fr_add_assoc (-a) b (-b), fr_add_neg_self b, Fr.add_zero, fr_add_neg_self a]

private theorem fr_ofNat_neg_add_neg (m k : Nat) : -Fr.ofNat m + -Fr.ofNat k = -Fr.ofNat (m + k) := by
  rw [← fr_neg_add, Fr.ofNat_add]

private theorem fr_ofInt_neg (a : Int) : Fr.ofInt (-a) = -(Fr.ofInt a) := by
  cases a with
  | ofNat n =>
      cases n with
      | zero => rfl
      | succ m =>
          have h : -(Int.ofNat (m + 1)) = Int.negSucc m := rfl
          rw [h]; rfl
  | negSucc n =>
      have h : -(Int.negSucc n) = Int.ofNat (n + 1) := rfl
      rw [h]
      change Fr.ofNat (n + 1) = -(-(Fr.ofNat (n + 1)))
      exact (Fr.neg_neg _).symm

private theorem fr_ofNat_sub_neg_lt {m k : Nat} (h : m < k) :
    Fr.ofNat m + -Fr.ofNat k = -Fr.ofNat (k - m) := by
  apply fr_add_eq_zero_iff.mp
  rw [← fr_add_assoc, Fr.ofNat_add, show k - m + m = k by omega, fr_add_neg_self]

private theorem fr_ofNat_sub_neg_ge {m k : Nat} (h : k ≤ m) :
    Fr.ofNat m + -Fr.ofNat k = Fr.ofNat (m - k) := by
  calc Fr.ofNat m + -Fr.ofNat k
      = (Fr.ofNat (m - k) + Fr.ofNat k) + -Fr.ofNat k := by rw [Fr.ofNat_add, show m - k + k = m by omega]
    _ = Fr.ofNat (m - k) + (Fr.ofNat k + -Fr.ofNat k) := fr_add_assoc ..
    _ = Fr.ofNat (m - k) := by rw [fr_add_neg_self, Fr.add_zero]

private theorem fr_ofInt_add (a b : Int) : Fr.ofInt (a + b) = Fr.ofInt a + Fr.ofInt b := by
  cases a with
  | ofNat m =>
      cases b with
      | ofNat k => exact (Fr.ofNat_add m k).symm
      | negSucc k =>
          by_cases h : k + 1 ≤ m
          · have heq : Int.ofNat m + Int.negSucc k = Int.ofNat (m - (k + 1)) := by
              rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
            rw [heq]; exact (fr_ofNat_sub_neg_ge h).symm
          · have heq : Int.ofNat m + Int.negSucc k = Int.negSucc (k - m) := by
              rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.negSucc_eq]; omega
            rw [heq]; simp only [Fr.ofInt]
            rw [show k - m + 1 = (k + 1) - m by omega]
            exact (fr_ofNat_sub_neg_lt (by omega : m < k + 1)).symm
  | negSucc m =>
      cases b with
      | ofNat k =>
          by_cases h : m + 1 ≤ k
          · have heq : Int.negSucc m + Int.ofNat k = Int.ofNat (k - (m + 1)) := by
              rw [Int.ofNat_eq_natCast, Int.ofNat_eq_natCast, Int.negSucc_eq]; omega
            rw [heq]; simp only [Fr.ofInt]; rw [fr_add_comm]
            exact (fr_ofNat_sub_neg_ge h).symm
          · have heq : Int.negSucc m + Int.ofNat k = Int.negSucc (m - k) := by
              rw [Int.ofNat_eq_natCast, Int.negSucc_eq, Int.negSucc_eq]; omega
            rw [heq]; simp only [Fr.ofInt]; rw [fr_add_comm, show m - k + 1 = (m + 1) - k by omega]
            exact (fr_ofNat_sub_neg_lt (by omega : k < m + 1)).symm
      | negSucc k =>
          have heq : Int.negSucc m + Int.negSucc k = Int.negSucc (m + k + 1) := by
            simp only [Int.negSucc_eq]; omega
          rw [heq]; simp only [Fr.ofInt, show m + k + 1 + 1 = (m + 1) + (k + 1) by omega]
          exact (fr_ofNat_neg_add_neg (m + 1) (k + 1)).symm

private theorem fr_ofInt_sub (a b : Int) : Fr.ofInt (a - b) = Fr.ofInt a + -(Fr.ofInt b) := by
  rw [Int.sub_eq_add_neg, fr_ofInt_add, fr_ofInt_neg]

theorem mkCounterExpr_eval (isAdd : Bool) (v d : Expr) {env : Env} {vf df : Fr}
    (hv : v.eval p env = some vf) (hd : d.eval p env = some df) :
    (mkCounterExpr isAdd v d).eval p env = some (if isAdd then vf + df else vf + -df) := by
  unfold mkCounterExpr
  split
  · simp only [Expr.eval_const, Option.some.injEq] at hv hd ⊢
    subst hv; subst hd; exact fr_ofInt_add _ _
  · simp only [Expr.eval_const, Option.some.injEq] at hv hd ⊢
    subst hv; subst hd; exact fr_ofInt_sub _ _
  · simp [hv, hd]
  · simp [hv, hd]

private theorem av_ofU64_toHash {n : Nat} (hn : n < 2 ^ 64) :
    (AV.ofU64 n).toHash = some n := by
  have hn256 : n < 2 ^ 256 := Nat.lt_trans hn (by decide)
  simp [AV.ofU64, AV.toHash, hn256]

private theorem av_toU64_atoms {v : AV} {n : Nat} (h : v.toU64 = some n) :
    v.atoms = [n] ∧ n < 2 ^ 64 := by
  unfold AV.toU64 at h
  split at h
  · rename_i x hx
    by_cases hx' : x < 2 ^ 64
    · simp only [hx', ite_true, Option.some.injEq] at h; subst h; exact ⟨hx, hx'⟩
    · simp [hx'] at h
  · simp at h

private theorem fieldsOf_bytes8_single {n : Nat} (hn : n < 2 ^ 64) :
    fieldsOf [.bytes 8] [n] = some [Fr.ofNat n] := by
  have hmod : n < Fr.modulus := Nat.lt_trans hn (by decide : 2 ^ 64 < Fr.modulus)
  simp only [fieldsOf, fieldsOfAtom, show ¬ (8 > 31) by omega, ite_false, hmod, dite_true,
    Option.bind_eq_bind, Option.bind_some, Option.pure_def, List.cons_append, List.nil_append,
    Option.some.injEq, List.cons.injEq, and_true]
  apply Fr.ext
  exact (Fr.val_ofNat_of_lt hmod).symm

theorem ledgerOracle_counterStep_read {c₁ c₂ isAdd : Bool} {H : Hooks} {k' : Aligned Fr} {d' : Fr}
    {q q' : LedgerState} {xs : List Fr} {vFr : Fr}
    (h : ledgerOracle H [.idx c₁ true [k'], (if isAdd then .addi d' else .subi d'), .ins c₂ 1] q = some (xs, q'))
    (hq : readSpec 0 [k'] [.bytes 8] q = some [vFr]) :
    readSpec 0 [k'] [.bytes 8] q' = some [if isAdd then vFr + d' else vFr + -d'] := by
  unfold ledgerOracle at h
  simp only [Option.bind_eq_bind] at h
  obtain ⟨rops, hrops, h⟩ := bind_some_elim h
  obtain ⟨⟨reads, q₁⟩, hqu, h⟩ := bind_some_elim h
  obtain ⟨vals, _, h⟩ := bind_some_elim h
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨_, rfl⟩ := h
  cases hk : AV.ofAligned k' with
  | none =>
      cases isAdd <;> simp [List.mapM_cons, Op.toR, hk] at hrops
  | some kv =>
      cases him : immOf d' with
      | none =>
          cases isAdd <;> simp [List.mapM_cons, Op.toR, hk, him] at hrops
      | some imm =>
          have hd_nat : Fr.ofNat imm = d' := by
            have hd_val : imm = d'.val := by
              unfold immOf at him
              split at him
              · simp at him; exact him.symm
              · simp at him
            rw [hd_val, Fr.ofNat_val]
          have hrops' : rops = [.idx c₁ true [.value kv], (if isAdd then .addi imm else .subi imm), .ins c₂ 1] := by
            cases isAdd <;> simp [List.mapM_cons, Op.toR, hk, him, Option.pure_def] at hrops <;> exact hrops.symm
          subst hrops'
          unfold query at hqu
          simp only [Option.bind_eq_bind] at hqu
          obtain ⟨s3, hs3, hqu_end⟩ := bind_some_elim hqu
          rw [runR_cons] at hs3
          obtain ⟨⟨s1, k1⟩, he1, hs3⟩ := bind_some_elim hs3
          obtain ⟨rfl, curr, rest, hst1, hw1⟩ := exec_idx H (kvs := [kv]) he1
          rw [vm_eq] at hst1
          simp only [initStack, List.cons.injEq] at hst1
          obtain ⟨rfl, rfl⟩ := hst1
          simp only [List.map_cons, List.map_nil, idxWalk, ite_true, keyEntry, SV.asCell,
            Option.bind_eq_bind, Option.bind_some] at hw1
          obtain ⟨⟨cache1, e1⟩, hi1, hw1⟩ := bind_some_elim hw1
          simp only [idxWalk, VmState.push, Option.some.injEq] at hw1
          subst hw1
          have hsv_step : svStep q.state kv = some e1.val := idxOne_val hi1
          simp only [show ¬ (0 > 2) by omega, ite_false, List.drop_zero, List.length_cons,
            List.length_nil] at hs3
          split at hs3; · simp at hs3
          rw [runR_cons] at hs3
          obtain ⟨⟨s2, k2⟩, he2, hs3⟩ := bind_some_elim hs3
          have he2_len : s2.stack.length = 5 ∧ k2 = 0 := by
            cases isAdd
            · obtain ⟨rfl, x, hx⟩ := exec_subi H he2
              exact ⟨by simp [hx], rfl⟩
            · obtain ⟨rfl, x, hx⟩ := exec_addi H he2
              exact ⟨by simp [hx], rfl⟩
          rw [he2_len.2] at hs3
          simp only [show ¬ (0 > 1) by omega, ite_false, List.drop_zero, he2_len.1] at hs3
          split at hs3; · simp at hs3
          rw [runR_cons] at hs3
          obtain ⟨⟨s3', k3⟩, he3, hs3⟩ := bind_some_elim hs3
          obtain ⟨rfl, c3, s3a, cc3, s3b, cur3, cc3', hst3, hl3, key3, hq3⟩ := exec_ins H he3
          simp only [show ¬ (0 > 0) by omega, ite_false, List.drop_zero, List.length_nil] at hs3
          split at hs3; · simp at hs3
          simp only [runR, Option.some.injEq] at hs3
          subst hs3
          simp only [readSpec, LedgerState.comp, List.mapM_cons, List.mapM_nil, hk,
            Option.bind_eq_bind, Option.bind_some, Option.pure_def, svWalk, hsv_step] at hq
          cases hcell : e1.val.asCell with
          | none => simp [hcell] at hq
          | some v0 =>
              have hcurr : e1.val = .cell v0 := by cases hcv : e1.val <;> simp_all [SV.asCell]
              simp only [hcell, Option.bind_some] at hq
              cases isAdd with
              | true =>
                  simp only [ite_true] at he2
                  cases hu0 : v0.toU64 with
                  | none => simp [ROp.exec, VmState.popU64, VmState.popCell, VmState.pop, hcurr, SV.asCell, hu0] at he2
                  | some a =>
                      by_cases hov : a + imm < 2 ^ 64
                      · simp only [ROp.exec, ROp.stackReq, List.length_cons, List.length_nil,
                          show ¬ (5 < 1) by omega, ite_false, Option.bind_eq_bind, VmState.popU64,
                          VmState.popCell, VmState.pop, hcurr, SV.asCell, hu0, Option.bind_some,
                          hov, ite_true, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he2
                        obtain ⟨rfl, _⟩ := he2
                        obtain ⟨ha_at, ha64⟩ := av_toU64_atoms hu0
                        rw [ha_at, fieldsOf_bytes8_single ha64, Option.some.injEq, List.cons.injEq] at hq
                        obtain ⟨rfl, _⟩ := hq
                        simp only [VmState.pushNew, VmState.push, List.cons.injEq] at hst3
                        obtain ⟨rfl, hst3'⟩ := hst3
                        obtain ⟨key, cont, hkc, k', hk', hn1⟩ := insLoop_one hl3
                        rw [← hst3'] at hkc
                        simp only [List.cons.injEq] at hkc
                        obtain ⟨rfl, rfl, hrest3⟩ := hkc
                        simp [SV.asCell] at hk'; subst hk'
                        rw [hq3, ← hrest3] at hqu_end
                        simp only at hqu_end
                        have hq1_eq : q₁.state = cur3.val := by
                          split at hqu_end
                          · obtain ⟨_, _, hqu_end⟩ := bind_some_elim hqu_end
                            simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hqu_end
                            exact congrArg LedgerState.state hqu_end.2.symm
                          · simp at hqu_end
                        obtain ⟨y, hy, hy'⟩ := insNext_get hn1
                        simp only [readSpec, LedgerState.comp, List.mapM_cons, List.mapM_nil, hk,
                          Option.bind_eq_bind, Option.bind_some, Option.pure_def, svWalk, hq1_eq, hy]
                        rcases hy' with rfl | ⟨c, hh, hc, hch, rfl⟩
                        · simp only [SV.asCell, Option.bind_some]
                          rw [show (AV.ofU64 (a + imm)).atoms = [a + imm] from rfl,
                            fieldsOf_bytes8_single hov, ← Fr.ofNat_add, hd_nat]
                          rfl
                        · simp only [SV.cell.injEq] at hc; subst hc
                          rw [av_ofU64_toHash hov, Option.some.injEq] at hch; subst hch
                          simp only [SV.asCell, Option.bind_some]
                          rw [show (AV.ofHash (a + imm)).atoms = [a + imm] from rfl,
                            fieldsOf_bytes8_single hov, ← Fr.ofNat_add, hd_nat]
                          rfl
                      · simp [ROp.exec, VmState.popU64, VmState.popCell, VmState.pop, hcurr, SV.asCell, hu0, hov] at he2
              | false =>
                  simp only [Bool.false_eq_true, ite_false] at he2
                  cases hu0 : v0.toU64 with
                  | none => simp [ROp.exec, VmState.popU64, VmState.popCell, VmState.pop, hcurr, SV.asCell, hu0] at he2
                  | some a =>
                      by_cases hle : imm ≤ a
                      · simp only [ROp.exec, ROp.stackReq, List.length_cons, List.length_nil,
                          show ¬ (5 < 1) by omega, ite_false, Option.bind_eq_bind, VmState.popU64,
                          VmState.popCell, VmState.pop, hcurr, SV.asCell, hu0, Option.bind_some,
                          hle, ite_true, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at he2
                        obtain ⟨rfl, _⟩ := he2
                        obtain ⟨ha_at, ha64⟩ := av_toU64_atoms hu0
                        have hres64 : a - imm < 2 ^ 64 := by omega
                        have hamod : a < Fr.modulus := Nat.lt_trans ha64 (by decide : 2 ^ 64 < Fr.modulus)
                        rw [ha_at, fieldsOf_bytes8_single ha64, Option.some.injEq, List.cons.injEq] at hq
                        obtain ⟨rfl, _⟩ := hq
                        simp only [VmState.pushNew, VmState.push, List.cons.injEq] at hst3
                        obtain ⟨rfl, hst3'⟩ := hst3
                        obtain ⟨key, cont, hkc, k', hk', hn1⟩ := insLoop_one hl3
                        rw [← hst3'] at hkc
                        simp only [List.cons.injEq] at hkc
                        obtain ⟨rfl, rfl, hrest3⟩ := hkc
                        simp [SV.asCell] at hk'; subst hk'
                        rw [hq3, ← hrest3] at hqu_end
                        simp only at hqu_end
                        have hq1_eq : q₁.state = cur3.val := by
                          split at hqu_end
                          · obtain ⟨_, _, hqu_end⟩ := bind_some_elim hqu_end
                            simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hqu_end
                            exact congrArg LedgerState.state hqu_end.2.symm
                          · simp at hqu_end
                        obtain ⟨y, hy, hy'⟩ := insNext_get hn1
                        simp only [readSpec, LedgerState.comp, List.mapM_cons, List.mapM_nil, hk,
                          Option.bind_eq_bind, Option.bind_some, Option.pure_def, svWalk, hq1_eq, hy]
                        rcases hy' with rfl | ⟨c, hh, hc, hch, rfl⟩
                        · simp only [SV.asCell, Option.bind_some]
                          rw [show (AV.ofU64 (a - imm)).atoms = [a - imm] from rfl,
                            fieldsOf_bytes8_single hres64, ← hd_nat, ← Fr.ofNat_add_neg hle hamod]
                          rfl
                        · simp only [SV.cell.injEq] at hc; subst hc
                          rw [av_ofU64_toHash hres64, Option.some.injEq] at hch; subst hch
                          simp only [SV.asCell, Option.bind_some]
                          rw [show (AV.ofHash (a - imm)).atoms = [a - imm] from rfl,
                            fieldsOf_bytes8_single hres64, ← hd_nat, ← Fr.ofNat_add_neg hle hamod]
                          rfl
                      · simp [ROp.exec, VmState.popU64, VmState.popCell, VmState.pop, hcurr, SV.asCell, hu0, hle] at he2

private theorem fr_eq_one_of_add_neg_one {x : Fr} (h : x + (-1 : Fr) = 0) : x = 1 := by
  have hv := congrArg Fr.val h
  show x = 1
  apply Fr.ext
  have hx := x.isLt
  have hm : (1 : Fr).val = 1 := Fr.val_one
  have hn1 : (-1 : Fr).val = Fr.modulus - 1 := by
    show (Fr.modulus - (1 : Fr).val) % Fr.modulus = Fr.modulus - 1
    rw [hm]
    exact Nat.mod_eq_of_lt (by decide : Fr.modulus - 1 < Fr.modulus)
  change (x.val + (-1 : Fr).val) % Fr.modulus = (0 : Fr).val at hv
  rw [hn1, Fr.val_zero] at hv
  have hmod1 : 1 < Fr.modulus := by decide
  rw [hm]
  by_cases hx0 : x.val = 0
  · simp [hx0] at hv; exact absurd hv (by decide)
  · have : (x.val + (Fr.modulus - 1)) = (x.val - 1) + Fr.modulus := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv
    omega

private theorem fr_eq_one_of_neg_add_one {x : Fr} (h : -x + 1 = 0) : x = 1 := by
  have hx : - -x = -(-1 : Fr) := by
    have : -x = -(1 : Fr) := fr_add_eq_zero_iff.mp (by rw [fr_add_comm]; exact h)
    rw [this]
  simpa [Fr.neg_neg] using hx

theorem constrainEqOne_sound {e : Expr} {v : Var} (hc : constrainEqOne? e = some v)
    {env : Env} (he : e.eval p env = some 0) : env v = .native 1 := by
  have hc_forms :
      (e = .add (.var v) (.const (-1))) ∨ (e = .add (.const (-1)) (.var v)) ∨
      (e = .add (.var v) (.neg (.const 1))) ∨ (e = .add (.neg (.const 1)) (.var v)) ∨
      (e = .add (.neg (.var v)) (.const 1)) ∨ (e = .add (.const 1) (.neg (.var v))) := by
    cases e with
    | add a b =>
        cases a with
        | var va =>
            cases b with
            | const cb =>
                cases cb with
                | ofNat _ => simp [constrainEqOne?] at hc
                | negSucc m =>
                    cases m with
                    | zero => simp [constrainEqOne?] at hc; subst hc; exact Or.inl rfl
                    | succ _ => simp [constrainEqOne?] at hc
            | neg nb =>
                cases nb with
                | const cb =>
                    cases cb with
                    | ofNat m =>
                        cases m with
                        | zero => simp [constrainEqOne?] at hc
                        | succ k =>
                            cases k with
                            | zero => simp [constrainEqOne?] at hc; subst hc; exact Or.inr (Or.inr (Or.inl rfl))
                            | succ _ => dsimp only [constrainEqOne?] at hc; cases hc
                    | negSucc _ => simp [constrainEqOne?] at hc
                | _ => simp [constrainEqOne?] at hc
            | _ => simp [constrainEqOne?] at hc
        | const ca =>
            cases b with
            | var vb =>
                cases ca with
                | ofNat _ => simp [constrainEqOne?] at hc
                | negSucc m =>
                    cases m with
                    | zero => simp [constrainEqOne?] at hc; subst hc; exact Or.inr (Or.inl rfl)
                    | succ _ => simp [constrainEqOne?] at hc
            | neg nb =>
                cases nb with
                | var vb =>
                    cases ca with
                    | ofNat m =>
                        cases m with
                        | zero => simp [constrainEqOne?] at hc
                        | succ k =>
                            cases k with
                            | zero => simp [constrainEqOne?] at hc; subst hc; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
                            | succ _ => dsimp only [constrainEqOne?] at hc; cases hc
                    | negSucc _ => simp [constrainEqOne?] at hc
                | _ => simp [constrainEqOne?] at hc
            | _ => simp [constrainEqOne?] at hc
        | neg na =>
            cases b with
            | var vb =>
                cases na with
                | const ca =>
                    cases ca with
                    | ofNat m =>
                        cases m with
                        | zero => simp [constrainEqOne?] at hc
                        | succ k =>
                            cases k with
                            | zero => simp [constrainEqOne?] at hc; subst hc; exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
                            | succ _ => dsimp only [constrainEqOne?] at hc; cases hc
                    | negSucc _ => simp [constrainEqOne?] at hc
                | _ => simp [constrainEqOne?] at hc
            | const cb =>
                cases na with
                | var va =>
                    cases cb with
                    | ofNat m =>
                        cases m with
                        | zero => simp [constrainEqOne?] at hc
                        | succ k =>
                            cases k with
                            | zero => simp [constrainEqOne?] at hc; subst hc; exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
                            | succ _ => dsimp only [constrainEqOne?] at hc; cases hc
                    | negSucc _ => simp [constrainEqOne?] at hc
                | _ => simp [constrainEqOne?] at hc
            | _ => simp [constrainEqOne?] at hc
        | _ => simp [constrainEqOne?] at hc
    | _ => simp [constrainEqOne?] at hc
  -- the constraint has a value only where `v` holds a native one
  obtain ⟨x, hx⟩ : ∃ x, env v = .native x := by
    cases hv : env v with
    | native x => exact ⟨x, rfl⟩
    | _ => rcases hc_forms with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hv] at he
  rw [hx]; congr 1
  rcases hc_forms with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [hx] at he; exact fr_eq_one_of_add_neg_one he
  · simp [hx] at he; exact fr_eq_one_of_add_neg_one (by rw [fr_add_comm]; exact he)
  · simp [hx] at he; exact fr_eq_one_of_add_neg_one he
  · simp [hx] at he; exact fr_eq_one_of_add_neg_one (by rw [fr_add_comm]; exact he)
  · simp [hx] at he; exact fr_eq_one_of_neg_add_one he
  · simp [hx] at he; exact fr_eq_one_of_neg_add_one (by rw [fr_add_comm]; exact he)

theorem refineFactsEq_inv {v : Var} {fs : List LFact} {env : Env} {q : LedgerState}
    (hv : env v = .native 1) (hinv : LInv p fs env q) :
    LInv p (refineFactsEq v fs) env q := by
  refine ⟨hinv.1, fun f hf => ?_⟩
  unfold refineFactsEq at hf
  obtain ⟨f0, hf0, rfl⟩ := List.mem_map.mp hf
  have hold := hinv.2 f0 hf0
  by_cases hg : (f0.guard == .var v) = true
  · simp only [hg, ite_true]
    have hgf : f0.guard = .var v := eq_of_beq hg
    obtain ⟨hn, gv, b, hev, hb, hpath, hon, _⟩ := hold
    rw [hgf] at hev
    simp only [Expr.eval_var, hv, Value.asNative_native, Option.some.injEq] at hev
    subst hev
    simp only [show asBool (1 : Fr) = some true from rfl, Option.some.injEq] at hb
    subst hb
    exact ⟨hn, 1, true, rfl, rfl, hpath, hon, fun h => by simp at h⟩
  · simp only [hg, Bool.false_eq_true, ite_false]
    exact hold

/-- After any other ledger statement, the facts the parameterized scan keeps hold. -/
theorem go_other_inv_ext (ext : Bool) {D : Defs} {g : Expr} {rs : List Var} {ops : List (Op Expr)}
    {fs : List LFact} {s r : Exec.State ω LedgerState}
    (hD : D.Valid p s.env) (hinv : LInv p fs s.env s.ledger)
    (h : Exec.step p (oracles H wit) s (.ledger g rs ops) = some r) :
    LInv p (otherFactsExt ext D g rs ops fs) r.env r.ledger := by
  have hframe := step_env_frame p _ h
  -- the ledger state after: well formed, same call context, and every part `frameKeeps` protects
  have hq : r.ledger.WF ∧ r.ledger.context = s.ledger.context ∧
      ∀ π, frameKeeps π ops = true → svWalk r.ledger.state π = svWalk s.ledger.state π := by
    rcases step_ledger_cases p _ h with ⟨_, rfl⟩ | ⟨gv, _, ⟨_, hl, _⟩ | ⟨_, req, xs, hreq, hor, _⟩⟩
    · exact ⟨hinv.1, rfl, fun _ _ => rfl⟩
    · rw [hl]; exact ⟨hinv.1, rfl, fun _ _ => rfl⟩
    · exact ⟨ledgerOracle_wf hor, ledgerOracle_context hor, fun π hk => frame_ledgerOracle H hk hreq hor⟩
  have hold : ∀ f ∈ forgetVars rs (fs.filter (keepsFactExt ext D g ops)), f.Holds p r.env r.ledger := fun f hf => by
    obtain ⟨hf1, hf2⟩ := mem_forgetVars hf
    obtain ⟨hf1, hk⟩ := List.mem_filter.mp hf1
    have henv_s : ∀ w ∈ f.vars, r.env w = s.env w := fun w hw => hframe w (by simpa [Stmt.lrBinds] using hf2 w hw)
    have hfe := (hinv.2 f hf1).env p henv_s
    simp only [keepsFactExt, keepsFact, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true] at hk
    rcases hk with ⟨-, (hn | ⟨hn, hk⟩) | ⟨_, hnot⟩⟩
    · exact hfe.ledger p (by rw [hn]; exact hq.2.1)
    · exact hfe.frame p hn (hq.2.2 _ hk)
    · exact LFact.Holds.comp_guard p H wit hD hnot hfe henv_s h
  refine ⟨hq.1, ?_⟩
  unfold otherFactsExt
  cases hrs : rs with
  | cons r₀ rs₀ => simp only; exact hrs ▸ hold
  | nil =>
  subst hrs
  cases hcw : cellWrite? ops with
  | some kv =>
    obtain ⟨k, v⟩ := kv
    have hops := cellWrite?_spec hcw
    cases hwf : writeFact g [k] v with
    | none => simp only [hwf]; exact hold
    | some f =>
      simp only [hwf]
      intro f' hf'
      rcases mem_addFact hf' with rfl | hf'
      · subst hops
        refine write_holds p H wit hwf (by simp) (fun env act hg => ?_) (fun env req q q' xs hreq hor => ?_) h
        · obtain ⟨h1, h2⟩ := write_groups_isSome p hg
          exact ⟨fun k' hk' x hx => by simp at hk'; subst hk'; exact h1 x hx, h2⟩
        · rw [request_write] at hreq
          cases hk : k.mapM (Expr.eval p env) with
          | none => simp [hk] at hreq
          | some k' =>
            cases hv : v.mapM (Expr.eval p env) with
            | none => simp [hk, hv] at hreq
            | some v' =>
              simp [hk, hv] at hreq; subst hreq
              obtain ⟨vv, hvv⟩ := ledgerOracle_write_some hor
              have hrd := ledgerOracle_cellWrite_read hor v.align
              rw [hvv, Option.bind_some] at hrd
              exact ⟨[k'], v', vv, by rw [List.mapM_cons, hk]; rfl, rfl, hvv, hrd⟩
      · exact hold f' hf'
  | none =>
  cases hmi : mapInsertC? ext ops with
  | none =>
    by_cases hcg : (ext && g == .const 1) = true
    · simp only [hcg, ite_true]
      cases hcs : counterStep? ops with
      | none => simp only [hcs]; exact hold
      | some cstep =>
        obtain ⟨k, isAdd, d⟩ := cstep
        cases huf : findU64Fact k fs with
        | none => simp only [hcs, huf]; exact hold
        | some v =>
          simp only [hcs, huf]
          by_cases hsz : (mkCounterExpr isAdd v d).size ≤ maxExprSize
          · simp only [hsz, ite_true]
            intro f' hf'
            rcases mem_addFact hf' with rfl | hf'
            · have hg1 : g = .const 1 := eq_of_beq ((Bool.and_eq_true ..).mp hcg).2
              subst hg1
              obtain ⟨f0, hf0mem, hf0g, hf0n, hf0p, hf0a, hf0v⟩ := findU64Fact_mem huf
              obtain ⟨_, gv0, b0, hgv0, hb0, hpath0, hon0, _⟩ := hinv.2 f0 hf0mem
              rw [hf0g] at hgv0
              simp only [Expr.eval_const, Fr.ofInt_one, Option.some.injEq] at hgv0
              subst hgv0
              simp only [show asBool (1 : Fr) = some true from rfl, Option.some.injEq] at hb0
              subst hb0
              obtain ⟨path0, xs0, hpm0, hrd0, hevl0⟩ := hon0 rfl
              rw [hf0p] at hpm0
              rw [hf0v] at hevl0
              obtain ⟨c₁, c₂, hops⟩ := counterStep?_spec hcs
              have hopsne : ops ≠ [] := by subst hops; cases isAdd <;> simp
              have hstep_b := step_ledger_cases p _ h
              rcases hstep_b with ⟨hsk, _⟩ | ⟨gv, hg, ⟨hb, _⟩ | ⟨hb, req, xs, hreq, hor, ha, _⟩⟩
              · cases ops with
                | nil => exact absurd rfl hopsne
                | cons => simp at hsk
              · simp only [Expr.eval_const, Option.some.injEq] at hg; subst hg
                have h1 : asBool (Fr.ofInt 1) = some true := rfl
                rw [h1] at hb; simp at hb
              · cases xs with
                | cons => simp [Exec.assign] at ha
                | nil =>
                  simp only [Exec.assign, List.map_nil, Option.some.injEq] at ha
                  have ha_env : r.env = s.env := ha.symm
                  rw [ha_env] at *
                  obtain ⟨k', d', hk', hd', hreqEq⟩ := request_counterStep p hops hreq
                  subst hreqEq
                  have hk'm : k.mapM (Expr.eval p s.env) = some k' := hk'
                  have hpath0_eq : path0 = [k'] := by
                    simp only [List.mapM_cons, List.mapM_nil, hk'm, Option.bind_eq_bind, Option.bind_some,
                      Option.pure_def, Option.some.injEq] at hpm0
                    exact hpm0.symm
                  subst hpath0_eq
                  obtain ⟨vFr, hvFr, rfl⟩ : ∃ vFr, v.eval p s.env = some vFr ∧ xs0 = [vFr] := by
                    simp only [Expr.evalList, Option.bind_eq_bind, Option.pure_def] at hevl0
                    cases hv' : v.eval p s.env with
                    | none => simp [hv'] at hevl0
                    | some vf =>
                      simp only [hv', Option.bind_some, Option.some.injEq] at hevl0
                      exact ⟨vf, rfl, hevl0.symm⟩
                  rw [hf0n, hf0a] at hrd0
                  simp only [oracles] at hor
                  have hrd_after := ledgerOracle_counterStep_read (c₁ := c₁) (c₂ := c₂) (isAdd := isAdd) hor hrd0
                  have hkv_all : ∀ x ∈ k.vals, (x.eval p s.env).isSome := by
                    have hkm := (aligned_mapM_vals (Expr.eval p s.env) k k' hk'm).2
                    intro x hx
                    have : (k.vals.mapM (Expr.eval p s.env)).isSome := by simp [hkm]
                    rw [← evalList_eq_mapM, evalList_isSome_iff] at this
                    exact this x hx
                  have hmk := mkCounterExpr_eval p isAdd v d hvFr hd'
                  refine ⟨Nat.zero_le 2, 1, true, rfl, rfl, fun k0 hk0 => ?_, fun _ => ?_, fun hb' => by simp at hb'⟩
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk0
                    subst hk0; exact hkv_all
                  · refine ⟨[k'], [if isAdd then vFr + d' else vFr + -d'], ?_, hrd_after, ?_⟩
                    · simp [List.mapM_cons, hk'm, Option.pure_def]
                    · simp [Expr.evalList, hmk, Option.pure_def]
            · exact hold f' hf'
          · simp only [hsz, Bool.false_eq_true, ite_false]; exact hold
    · simp only [hcg, Bool.false_eq_true, ite_false]
      exact hold
  | some ckkv =>
    obtain ⟨c, k₁, k₂, v⟩ := ckkv
    have hops := mapInsertC?_spec hmi
    cases hwf : writeFact g [k₁, k₂] v with
    | none => simp only [hwf]; exact hold
    | some f =>
      simp only [hwf]
      intro f' hf'
      rcases mem_addFact hf' with rfl | hf'
      · subst hops
        refine write_holds p H wit hwf (by simp) (fun env act hg => mapIns_groups_isSome_c p hg)
          (fun env req q q' xs hreq hor => ?_) h
        rw [request_mapIns_c] at hreq
        cases h1 : k₁.mapM (Expr.eval p env) with
        | none => simp [h1] at hreq
        | some k₁' =>
          cases h2 : k₂.mapM (Expr.eval p env) with
          | none => simp [h1, h2] at hreq
          | some k₂' =>
            cases hv : v.mapM (Expr.eval p env) with
            | none => simp [h1, h2, hv] at hreq
            | some v' =>
              simp [h1, h2, hv] at hreq; subst hreq
              obtain ⟨vv, hvv⟩ := ledgerOracle_mapIns_some_c hor
              have hrd := ledgerOracle_mapInsert_read_c hor v.align
              rw [hvv, Option.bind_some] at hrd
              exact ⟨[k₁', k₂'], v', vv, by simp [List.mapM_cons, h1, h2], rfl, hvv, hrd⟩
      · exact hold f' hf'

/-- After any other ledger statement, the facts the pass keeps hold. -/
theorem go_other_inv {g : Expr} {rs : List Var} {ops : List (Op Expr)} {fs : List LFact}
    {s r : Exec.State ω LedgerState} (hinv : LInv p fs s.env s.ledger)
    (h : Exec.step p (oracles H wit) s (.ledger g rs ops) = some r) :
    LInv p (otherFacts g rs ops fs) r.env r.ledger := by
  exact go_other_inv_ext p H wit false (Defs.valid_nil p s.env) hinv h

/-- **The facts survive a witness**: every witness but `createZswapOutput`
    keeps the ledger (`WitnessesOK.keepsLedger`); `createZswapOutput` changes
    only call-context slot 1, and the facts kept across it
    (`keepsAcrossWitness`) are about the contract state, the effects, or a
    constant context slot other than 1 (`readSpec_ctx_frame`). Without the
    filter at `ctxWitness`, a fact about slot 1 would have to survive a change
    of slot 1: `readSpec 2 path' a q' = readSpec 2 path' a q` with `q'.context`
    differing from `q.context` at slot 1 is not provable (and false of the
    runtime: `com_indices` gains the commitment). The statement that asks
    the witness is plain or typed (`Stmt.witnessName?`). -/
theorem inv_asks (hW : WitnessesOK wit) {st : Stmt} {name : String} (hname : st.witnessName? = some name)
    {s r : Exec.State ω LedgerState} {fs : List LFact}
    (hinv : LInv p fs s.env s.ledger) (h : Exec.step p (oracles H wit) s st = some r) :
    LInv p (forgetVars st.lrBinds (if ctxWitness name then fs.filter keepsAcrossWitness else fs))
      r.env r.ledger := by
  have he := step_env_frame p _ h
  have henv : ∀ f ∈ forgetVars st.lrBinds (if ctxWitness name then fs.filter keepsAcrossWitness else fs),
      ∀ w ∈ f.vars, r.env w = s.env w := fun f hf w hw => he w ((mem_forgetVars hf).2 w hw)
  have hmem : ∀ f ∈ forgetVars st.lrBinds (if ctxWitness name then fs.filter keepsAcrossWitness else fs),
      f ∈ fs ∧ (ctxWitness name = true → keepsAcrossWitness f = true) := fun f hf => by
    have h1 := (mem_forgetVars hf).1
    by_cases hc : ctxWitness name = true
    · simp only [hc, ite_true] at h1
      exact ⟨(List.mem_filter.mp h1).1, fun _ => (List.mem_filter.mp h1).2⟩
    · simp only [hc, ite_false] at h1
      exact ⟨h1, fun h' => absurd h' hc⟩
  by_cases hz : witnessClass name = .zswapOutput
  · have hc : ctxWitness name = true := by simp [ctxWitness, hz]
    have hstep := step_asks_ctx p (hW.zswapOutput hz) hname h
    refine ⟨hstep.wf hinv.1, fun f hf => ?_⟩
    obtain ⟨hf1, hf2⟩ := hmem f hf
    have hold := (hinv.2 f hf1).env p fun w hw => henv f hf w hw
    have hkeep := hf2 hc
    unfold keepsAcrossWitness at hkeep
    by_cases hn : f.n = 2
    · simp only [hn, bne_self_eq_false, Bool.false_or] at hkeep
      split at hkeep
      · rename_i kv hkv
        have hk1 : kv.atoms ≠ [1] := by simpa using hkeep
        obtain ⟨hn2, gv, b, hg, hb, hpath, hon, hoff⟩ := hold
        refine ⟨hn2, gv, b, hg, hb, hpath, fun hb1 => ?_, hoff⟩
        obtain ⟨path', xs, h1, h2, h3⟩ := hon hb1
        refine ⟨path', xs, h1, ?_, h3⟩
        rw [hn] at h2 ⊢
        rw [readSpec_ctx_frame h1 f.align hkv hk1 hstep.2.2.1]; exact h2
      · simp at hkeep
    · apply hold.ledger
      have hle := hold.1
      have : f.n = 0 ∨ f.n = 1 := by omega
      rcases this with h0 | h0 <;> rw [h0] <;> simp [LedgerState.comp, hstep.1, hstep.2.1]
  · have hk := hW.keepsLedger hz
    have hl := step_asks_keeps p _ hk hname h
    refine ⟨hl ▸ hinv.1, fun f hf => ?_⟩
    rw [hl]
    exact (hinv.2 f (hmem f hf).1).env p fun w hw => henv f hf w hw

/-- `inv_asks` at a plain witness statement. -/
theorem inv_witness (hW : WitnessesOK wit) {g : Expr} {name : String} {args : List Expr}
    {outs : List (Var × Option Range)} {sh : Shape} {s r : Exec.State ω LedgerState} {fs : List LFact}
    (hinv : LInv p fs s.env s.ledger) (h : Exec.step p (oracles H wit) s (.witness g name args outs sh) = some r) :
    LInv p (forgetVars (outs.map Prod.fst) (if ctxWitness name then fs.filter keepsAcrossWitness else fs))
      r.env r.ledger :=
  inv_asks p H wit hW rfl hinv h

/-- Nothing is known after a typed ledger statement, but the ledger state is
    still well formed. -/
theorem inv_ledgerTyped {g : Expr} {reads : List (Var × Zkir.IrType × List Var)} {ops : List (Op Expr)}
    {s r : Exec.State ω LedgerState} (hwf : s.ledger.WF)
    (h : Exec.step p (oracles H wit) s (.ledgerTyped g reads ops) = some r) : LInv p [] r.env r.ledger := by
  refine ⟨?_, by simp⟩
  rcases step_ledgerTyped_cases p _ h with ⟨_, rfl⟩ | ⟨gv, _, ⟨_, hl, _⟩ | ⟨_, req, xs, _, hor, _⟩⟩
  · exact hwf
  · rw [hl]; exact hwf
  · exact ledgerOracle_wf hor

theorem go_sound_ext (ext : Bool) (typed : List Var) (hW : WitnessesOK wit) :
    ∀ (stmts : List Stmt), (∀ st ∈ stmts, ∀ v ∈ st.typedDefs, v ∈ typed) →
    ∀ (D : Defs) (fs : List LFact) (s t : Exec.State ω LedgerState),
    s.obs = t.obs → Env.NativesExcept s.env typed → D.Valid p s.env → LInv p fs s.env s.ledger →
    (Exec.steps p (oracles H wit) (ledgerReuseGoExt ext typed D fs stmts) t).map Exec.State.obs =
      (Exec.steps p (oracles H wit) stmts s).map Exec.State.obs
  | [], _, D, fs, s, t, hobs, _, _, _ => by simp [ledgerReuseGoExt, Exec.steps, hobs]
  | st :: rest, hsub, D, fs, s, t, hobs, hnat, hD, hinv => by
    have ih := fun D fs => go_sound_ext ext typed hW rest (fun st' h => hsub st' (List.mem_cons_of_mem _ h)) D fs
    have emit : ∀ (D' : Defs) (fs' : List LFact),
        (∀ r, Exec.step p (oracles H wit) s st = some r → D'.Valid p r.env ∧ LInv p fs' r.env r.ledger) →
        (Exec.steps p (oracles H wit) (st :: ledgerReuseGoExt ext typed D' fs' rest) t).map Exec.State.obs =
          (Exec.steps p (oracles H wit) (st :: rest) s).map Exec.State.obs := by
      intro D' fs' hstep
      have e := step_obs p (oracles H wit) hobs st
      simp only [Exec.steps, Option.bind_eq_bind]
      cases h1 : Exec.step p (oracles H wit) s st <;> cases h2 : Exec.step p (oracles H wit) t st <;>
        rw [h1, h2] at e <;> simp at e ⊢
      rename_i r1 r2
      obtain ⟨hD', hl'⟩ := hstep r1 h1
      exact ih D' fs' r1 r2 e (Exec.step_nativesExcept hnat (hsub st (List.mem_cons_self ..)) h1) hD' hl'
    -- a statement that binds nothing leaves the environment as it was
    have same : ∀ r, st.binds = [] → Exec.step p (oracles H wit) s st = some r → r.env = s.env :=
      fun r hb h => funext fun w => (step_stepOK p (oracles H wit)).keeps s r _ h w (by simp [hb])
    cases st with
    | bind v hint e =>
      exact emit (D.after (.bind v hint e)) (forgetVars [v] fs) (fun r h =>
        ⟨Defs.valid_after (step_stepOK p (oracles H wit)) hD h,
         inv_quiet p _ hinv h (by intros; simp) (by intros; simp_all) (by intros; simp) (by intros; simp_all)
           (fun f hf => mem_forgetVars hf)⟩)
    | bindVal v hint e =>
      exact emit (D.after (.bindVal v hint e)) (forgetVars [v] fs) (fun r h =>
        ⟨Defs.valid_after (step_stepOK p (oracles H wit)) hD h,
         inv_quiet p _ hinv h (by intros; simp) (by intros; simp_all) (by intros; simp) (by intros; simp_all)
           (fun f hf => mem_forgetVars hf)⟩)
    | unpack op inp outs =>
      exact emit (D.after (.unpack op inp outs)) (forgetVars outs fs) (fun r h =>
        ⟨Defs.valid_after (step_stepOK p (oracles H wit)) hD h,
         inv_quiet p _ hinv h (by intros; simp) (by intros; simp_all) (by intros; simp) (by intros; simp_all)
           (fun f hf => mem_forgetVars hf)⟩)
    | assert c msg =>
      exact emit D fs (fun r h =>
        ⟨same r rfl h ▸ hD,
         inv_quiet p _ hinv h (by intros; simp) (by intros; simp_all) (by intros; simp) (by intros; simp_all)
           (fun f hf => ⟨hf, by simp [Stmt.lrBinds]⟩)⟩)
    | constrainEq a b =>
      exact emit D fs (fun r h =>
        ⟨same r rfl h ▸ hD,
         inv_quiet p _ hinv h (by intros; simp) (by intros; simp_all) (by intros; simp) (by intros; simp_all)
           (fun f hf => ⟨hf, by simp [Stmt.lrBinds]⟩)⟩)
    | constrain e rr =>
      by_cases hcond : (ext && rr == .zero) = true
      · cases hce : constrainEqOne? e with
        | none =>
          have e_go : ledgerReuseGoExt ext typed D fs (.constrain e rr :: rest) =
              .constrain e rr :: ledgerReuseGoExt ext typed D fs rest := by
            simp [ledgerReuseGoExt, hcond, ite_true, hce]
          rw [e_go]
          exact emit D fs (fun r h =>
            ⟨same r rfl h ▸ hD,
             inv_quiet p _ hinv h (by intros; simp) (by intros; simp_all) (by intros; simp) (by intros; simp_all)
               (fun f hf => ⟨hf, by simp [Stmt.lrBinds]⟩)⟩)
        | some v =>
          have e_go : ledgerReuseGoExt ext typed D fs (.constrain e rr :: rest) =
              .constrain e rr :: ledgerReuseGoExt ext typed D (refineFactsEq v fs) rest := by
            simp [ledgerReuseGoExt, hcond, ite_true, hce]
          rw [e_go]
          exact emit D (refineFactsEq v fs) (fun r h => by
            have hrr : rr = .zero := by
              have hb2 : (rr == .zero) = true := ((Bool.and_eq_true ..).mp hcond).2
              cases rr
              · rfl
              · exact False.elim (Bool.false_ne_true (by exact (show (Range.bool == Range.zero) = false from rfl).symm.trans hb2))
              · exact False.elim (Bool.false_ne_true (by exact (show (Range.bits _ == Range.zero) = false from rfl).symm.trans hb2))
              · exact False.elim (Bool.false_ne_true (by exact (show (Range.below _ _ == Range.zero) = false from rfl).symm.trans hb2))
            subst hrr
            have henv : r.env = s.env := same r rfl h
            have hl : r.ledger = s.ledger := by
              simp only [Exec.step, Option.bind_eq_bind] at h
              cases hev : e.eval p s.env with
              | none => simp [hev] at h
              | some x =>
                simp only [hev, Option.bind_some] at h
                split at h <;> simp at h
                subst h; rfl
            have hev0 : e.eval p s.env = some 0 := by
              simp only [Exec.step, Option.bind_eq_bind] at h
              cases hev : e.eval p s.env with
              | none => simp [hev] at h
              | some x =>
                simp only [hev, Option.bind_some, Range.holds, decide_eq_true_eq] at h
                split at h <;> simp at h
                next hx0 => subst hx0; rfl
            refine ⟨henv ▸ hD, ?_⟩
            rw [henv, hl]
            exact refineFactsEq_inv p (constrainEqOne_sound p hce hev0) hinv)
      · have e_go : ledgerReuseGoExt ext typed D fs (.constrain e rr :: rest) =
            .constrain e rr :: ledgerReuseGoExt ext typed D fs rest := by
          simp [ledgerReuseGoExt, hcond, ite_false]
        rw [e_go]
        exact emit D fs (fun r h =>
          ⟨same r rfl h ▸ hD,
           inv_quiet p _ hinv h (by intros; simp) (by intros; simp_all) (by intros; simp) (by intros; simp_all)
             (fun f hf => ⟨hf, by simp [Stmt.lrBinds]⟩)⟩)
    | witness g name args outs sh =>
      exact emit (D.after (.witness g name args outs sh))
        (forgetVars (outs.map Prod.fst) (if ctxWitness name then fs.filter keepsAcrossWitness else fs))
        (fun r h => ⟨Defs.valid_after (step_stepOK p (oracles H wit)) hD h, inv_witness p H wit hW hinv h⟩)
    | witnessTyped g name args outs sh =>
      exact emit (D.after (.witnessTyped g name args outs sh))
        (forgetVars (Stmt.witnessTyped g name args outs sh).lrBinds
          (if ctxWitness name then fs.filter keepsAcrossWitness else fs))
        (fun r h => ⟨Defs.valid_after (step_stepOK p (oracles H wit)) hD h,
          inv_asks p H wit hW (name := name) rfl hinv h⟩)
    | ledgerTyped g reads ops =>
      exact emit (D.after (.ledgerTyped g reads ops)) []
        (fun r h => ⟨Defs.valid_after (step_stepOK p (oracles H wit)) hD h, inv_ledgerTyped p H wit hinv.1 h⟩)
    | ledger g rs ops =>
      cases hpr : plainRead? rs ops with
      | some x =>
        obtain ⟨n, path, a⟩ := x
        cases hff : (findFactD D g n path a rs fs).filter fun f => bindable typed rs (readVals g f) with
        | some f =>
          have e : ledgerReuseGoExt ext typed D fs (.ledger g rs ops :: rest) =
              bindReads rs (readVals g f) ++
                ledgerReuseGoExt ext typed (D.after (.ledger g rs ops)) (forgetVars rs fs) rest := by
            simp only [ledgerReuseGoExt, hpr, hff]
          rw [e]
          obtain ⟨hff, hbd⟩ := Option.filter_eq_some_iff.mp hff
          simp only [bindable, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hbd
          exact go_hit p H wit ih hpr hff (fun v hv ht => hbd.1 v hv (by simpa using ht)) hobs hnat hD hinv
        | none =>
          have e : ledgerReuseGoExt ext typed D fs (.ledger g rs ops :: rest) =
              .ledger g rs ops ::
                ledgerReuseGoExt ext typed (D.after (.ledger g rs ops)) (missFacts g rs n path a fs) rest := by
            simp only [ledgerReuseGoExt, hpr, hff]
          rw [e]
          exact emit (D.after (.ledger g rs ops)) (missFacts g rs n path a fs)
            (fun r h => ⟨Defs.valid_after (step_stepOK p (oracles H wit)) hD h, go_miss_inv p H wit hpr hinv h⟩)
      | none =>
        have e : ledgerReuseGoExt ext typed D fs (.ledger g rs ops :: rest) =
            .ledger g rs ops ::
              ledgerReuseGoExt ext typed (D.after (.ledger g rs ops)) (otherFactsExt ext D g rs ops fs) rest := by
          simp only [ledgerReuseGoExt, hpr]
        rw [e]
        exact emit (D.after (.ledger g rs ops)) (otherFactsExt ext D g rs ops fs)
          (fun r h => ⟨Defs.valid_after (step_stepOK p (oracles H wit)) hD h,
            go_other_inv_ext p H wit ext hD hinv h⟩)
termination_by stmts => stmts.length

theorem go_sound (typed : List Var) (hW : WitnessesOK wit) :
    ∀ (stmts : List Stmt), (∀ st ∈ stmts, ∀ v ∈ st.typedDefs, v ∈ typed) →
    ∀ (D : Defs) (fs : List LFact) (s t : Exec.State ω LedgerState),
    s.obs = t.obs → Env.NativesExcept s.env typed → D.Valid p s.env → LInv p fs s.env s.ledger →
    (Exec.steps p (oracles H wit) (ledgerReuseGo typed D fs stmts) t).map Exec.State.obs =
      (Exec.steps p (oracles H wit) stmts s).map Exec.State.obs :=
  go_sound_ext p H wit false typed hW

end Scan

/-- `Circuit.ledgerReuse` is sound against the modelled ledger. -/
theorem Circuit.ledgerReuse_soundLedger : Pass.SoundLedger Circuit.ledgerReuse := by
  refine ⟨fun {ω} H p w hW c inputs pr σ hσ => ?_⟩
  simp only [Exec.run, Circuit.ledgerReuse, List.toList_toArray, Option.bind_eq_bind]
  cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => simp
  | some env =>
    simp only [Option.bind_some]
    have e := go_sound p H w c.typedVars hW c.body.toList c.typedDefs_typedVars [] []
      ⟨env, [], [], [], pr, σ⟩ ⟨env, [], [], [], pr, σ⟩ rfl (c.bindInputs_typedVars hb)
      (Defs.valid_nil p env) ⟨hσ, by simp⟩
    cases h1 : Exec.steps p (oracles H w) (ledgerReuseGo c.typedVars [] [] c.body.toList) ⟨env, [], [], [], pr, σ⟩ <;>
      cases h2 : Exec.steps p (oracles H w) c.body.toList ⟨env, [], [], [], pr, σ⟩ <;>
      rw [h1, h2] at e <;> simp at e ⊢
    rename_i r1 r2
    simp only [Exec.State.obs, Prod.mk.injEq] at e
    obtain ⟨he, hp, hw, hl⟩ := e
    rw [he]
    cases evalOutputs p r2.env c.outputs <;> simp [Result.ledgerObservable, hp, hw, hl]

/-- `Circuit.ledgerReuseMax` is sound against the modelled ledger. -/
theorem Circuit.ledgerReuseMax_soundLedger : Pass.SoundLedger Circuit.ledgerReuseMax := by
  refine ⟨fun {ω} H p w hW c inputs pr σ hσ => ?_⟩
  simp only [Exec.run, Circuit.ledgerReuseMax, List.toList_toArray, Option.bind_eq_bind]
  cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => simp
  | some env =>
    simp only [Option.bind_some]
    have e := go_sound_ext p H w true c.typedVars hW c.body.toList c.typedDefs_typedVars [] []
      ⟨env, [], [], [], pr, σ⟩ ⟨env, [], [], [], pr, σ⟩ rfl (c.bindInputs_typedVars hb)
      (Defs.valid_nil p env) ⟨hσ, by simp⟩
    cases h1 : Exec.steps p (oracles H w) (ledgerReuseGoExt true c.typedVars [] [] c.body.toList) ⟨env, [], [], [], pr, σ⟩ <;>
      cases h2 : Exec.steps p (oracles H w) c.body.toList ⟨env, [], [], [], pr, σ⟩ <;>
      rw [h1, h2] at e <;> simp at e ⊢
    rename_i r1 r2
    simp only [Exec.State.obs, Prod.mk.injEq] at e
    obtain ⟨he, hp, hw, hl⟩ := e
    rw [he]
    cases evalOutputs p r2.env c.outputs <;> simp [Result.ledgerObservable, hp, hw, hl]

end Damp.IR
