/-
Soundness (`Pass.SoundLedger`) and ledger well-formedness (`Pass.KeepsLedger`)
of `Circuit.ledgerEffectsMerge` (`Damp/Optimize/LedgerEffectsMerge.lean`).
-/
import Damp.Optimize.LedgerEffectsMerge
import Damp.Proofs.Optimize.LedgerSink
import Damp.Proofs.Optimize.LedgerMerge
import Damp.Proofs.Ledger.Effects
import Damp.Proofs.Ledger.OptEffects

set_option linter.unusedSimpArgs false

namespace Damp.IR

namespace LedgerEffectsMerge
open Damp.Impact Damp.Zkir Damp.Exec Damp.Ledger

private theorem list_mapM_append_eq {α β : Type} (f : α → Option β) :
    ∀ (l₁ l₂ : List α),
      (l₁ ++ l₂).mapM f = (l₁.mapM f).bind fun r₁ => (l₂.mapM f).map (r₁ ++ ·)
  | [], l₂ => by
      simp only [List.nil_append, List.mapM_nil, Option.pure_def, Option.bind_some]
      cases l₂.mapM f <;> rfl
  | a :: l₁, l₂ => by
      simp only [List.cons_append, List.mapM_cons, Option.bind_eq_bind]
      cases fa : f a with
      | none => rfl
      | some b =>
          simp only [Option.bind_some, list_mapM_append_eq f l₁ l₂]
          cases h1 : l₁.mapM f with
          | none => rfl
          | some r₁ =>
              cases h2 : l₂.mapM f <;> simp

private theorem popeqAligns_append : ∀ (a b : List (Op Fr)),
    popeqAligns (a ++ b) = popeqAligns a ++ popeqAligns b
  | [], b => rfl
  | op :: a, b => by
      cases op <;> simp [popeqAligns, popeqAligns_append a b]

private theorem mapM_zipIdx_none_iff {α β : Type} (f : α × Nat → Option β) :
    ∀ (l : List α) (n : Nat),
      (l.zipIdx n).mapM f = none ↔ ∃ i x, l[i]? = some x ∧ f (x, n + i) = none
  | [], n => by simp
  | a :: as, n => by
      simp only [List.zipIdx_cons, List.mapM_cons, Option.bind_eq_bind]
      cases fa : f (a, n) with
      | none =>
          simp only [Option.bind_none, true_iff]
          exact ⟨0, a, rfl, by simpa using fa⟩
      | some b =>
          simp only [Option.bind_some]
          cases hrest : (as.zipIdx (n + 1)).mapM f with
          | some r =>
              constructor
              · intro h; simp [Option.pure_def] at h
              · intro ⟨i, x, hget, hfx⟩
                cases i with
                | zero => simp at hget; subst hget; simp [fa] at hfx
                | succ j =>
                    simp only [List.getElem?_cons_succ] at hget
                    obtain ⟨y, hy, _⟩ := mapM_zipIdx_get f as (n + 1) j r x hrest hget
                    rw [Nat.add_assoc, Nat.add_comm 1 j] at hy
                    simp [hy] at hfx
          | none =>
              simp only [Option.bind_none, true_iff]
              obtain ⟨j, x, hx, hfx⟩ := (mapM_zipIdx_none_iff f as (n + 1)).mp hrest
              refine ⟨j + 1, x, by simpa using hx, ?_⟩
              rw [show n + (j + 1) = n + 1 + j by omega]
              exact hfx

private theorem mapM_zipIdx_ext {α β : Type} (f : α × Nat → Option β) :
    ∀ (l₁ l₂ : List α) (n : Nat),
      l₁.length = l₂.length →
      (∀ i x₁ x₂, l₁[i]? = some x₁ → l₂[i]? = some x₂ → f (x₁, n + i) = f (x₂, n + i)) →
      (l₁.zipIdx n).mapM f = (l₂.zipIdx n).mapM f
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, hlen, _ => by simp at hlen
  | _ :: _, [], _, hlen, _ => by simp at hlen
  | a₁ :: l₁, a₂ :: l₂, n, hlen, hext => by
      simp only [List.zipIdx_cons, List.mapM_cons, Option.bind_eq_bind]
      have h0 : f (a₁, n) = f (a₂, n) := hext 0 a₁ a₂ rfl rfl
      have hrest := mapM_zipIdx_ext f l₁ l₂ (n + 1) (by simp at hlen; exact hlen) fun i x₁ x₂ h1 h2 => by
        have hi := hext (i + 1) x₁ x₂ (by simpa using h1) (by simpa using h2)
        rw [show n + (i + 1) = n + 1 + i by omega] at hi
        exact hi
      rw [h0, hrest]

private theorem mapM_zipIdx_length {α β : Type} (f : α × Nat → Option β) :
    ∀ {l : List α} {n : Nat} {l' : List β}, (l.zipIdx n).mapM f = some l' → l'.length = l.length
  | [], _, l', h => by simp at h; subst h; rfl
  | a :: as, n, l', h => by
      simp only [List.zipIdx_cons, List.mapM_cons, Option.bind_eq_bind] at h
      cases fa : f (a, n) with
      | none => simp [fa] at h
      | some b =>
          cases hs : (as.zipIdx (n + 1)).mapM f with
          | none => simp [fa, hs] at h
          | some r =>
              simp only [fa, hs, Option.bind_some, Option.pure_def, Option.some.injEq] at h
              subst h
              simp [mapM_zipIdx_length f hs]

private theorem slotsDisjoint_not_mem {S₁ S₂ : List Nat} (hdisj : slotsDisjoint S₁ S₂ = true)
    {i : Nat} (hi : i ∈ S₁) : i ∉ S₂ := by
  intro hi2
  simp only [slotsDisjoint, List.all_eq_true, Bool.not_eq_true',
    List.contains_eq_mem, decide_eq_false_iff_not] at hdisj
  exact hdisj i hi hi2

private theorem slotsDisjoint_not_mem_left {S₁ S₂ : List Nat} (hdisj : slotsDisjoint S₁ S₂ = true)
    {i : Nat} (hi : i ∈ S₂) : i ∉ S₁ := by
  intro hi1
  exact slotsDisjoint_not_mem hdisj hi1 hi

private theorem stackRel_three_eq {S l₁ l₂ es₁ es₂ s₁ s₂}
    (h : LedgerSink.StackRel S l₁ l₂ es₁ es₂ [.st, .eff, .ctx] s₁ s₂) :
    ∃ a₁ a₂ a₃ b₁ b₂ b₃, s₁ = [a₁, a₂, a₃] ∧ s₂ = [b₁, b₂, b₃] ∧
      LedgerSink.EntryRel S l₁ l₂ es₁ es₂ .st a₁ b₁ ∧
      LedgerSink.EntryRel S l₁ l₂ es₁ es₂ .eff a₂ b₂ ∧
      LedgerSink.EntryRel S l₁ l₂ es₁ es₂ .ctx a₃ b₃ := by
  rcases s₁ with _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | _⟩⟩⟩ <;>
    rcases s₂ with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | _⟩⟩⟩ <;>
    simp only [LedgerSink.StackRel, and_false] at h <;>
    try exact False.elim h
  exact ⟨a₁, a₂, a₃, b₁, b₂, b₃, rfl, rfl, h.1, h.2.1, h.2.2.1⟩

/-- Core semantic theorem: running two effects-only ledger programs in one
    request computes the same ledger output and errors as running them in two
    requests separated by `decodeEffects`, provided their touched slots are
    disjoint and the starting ledger state is well formed. -/
theorem ledgerOracle_effectsMerge (H : Hooks) (p : Prims) (env : Env)
    {ops₁ ops₂ : List (Op Expr)} {fops₁ fops₂ : List (Op Fr)} {S₁ S₂ : List Nat}
    (heff1 : LedgerSink.effectsSlots ops₁ = some S₁)
    (heff2 : LedgerSink.effectsSlots ops₂ = some S₂)
    (hdisj : slotsDisjoint S₁ S₂ = true)
    (hreq1 : ops₁.mapM (Op.mapM (Expr.eval p env)) = some fops₁)
    (hreq2 : ops₂.mapM (Op.mapM (Expr.eval p env)) = some fops₂)
    {l : LedgerState} (hlwf : l.WF) :
    ledgerOracle H (fops₁ ++ fops₂) l =
      (ledgerOracle H fops₁ l).bind fun (_, l₁) => ledgerOracle H fops₂ l₁ := by
  obtain ⟨hno1, hgo1⟩ := LedgerSink.effectsSlots_noPopeq heff1
  obtain ⟨hno2, hgo2⟩ := LedgerSink.effectsSlots_noPopeq heff2
  have htor12 := list_mapM_append_eq Op.toR fops₁ fops₂
  cases htor1 : fops₁.mapM Op.toR with
  | none =>
      simp only [htor1, Option.bind_none] at htor12
      simp [ledgerOracle, htor1, htor12]
  | some rops₁ =>
      cases htor2 : fops₂.mapM Op.toR with
      | none =>
          simp only [htor1, htor2, Option.bind_some, Option.map_none] at htor12
          simp only [ledgerOracle, htor12, htor1, htor2]
          cases query H rops₁ l <;> simp
      | some rops₂ =>
          simp only [htor1, htor2, Option.bind_some, Option.map_some] at htor12
          have hdec_wf : decodeEffects l.effects = some l.effects := hlwf
          cases hefl : l.effects with
          | null | cell _ | map _ | bmt _ _ => rw [hefl] at hdec_wf; simp [decodeEffects] at hdec_wf
          | array es =>
              rw [hefl] at hdec_wf
              have heslen : es.length = 9 := by
                simp only [decodeEffects] at hdec_wf
                split at hdec_wf <;> simp_all
              have hdec_es : (es.zipIdx).mapM slotDecode = some es := by
                simp only [decodeEffects_array, heslen, ↓reduceIte] at hdec_wf
                cases hze : (es.zipIdx).mapM slotDecode with
                | none => simp [hze] at hdec_wf
                | some es' => simp [hze] at hdec_wf; subst hdec_wf; rfl
              have hinit1 := LedgerSink.StateRel_init (S := S₁) hefl hefl heslen heslen (fun _ _ => rfl)
              have hbj := LedgerSink.effectsSlotsGo_boundedJumps H p env ops₁.length ops₁ fops₁ rops₁ rops₂
                [.st, .eff, .ctx] S₁ l.vm l.vm (Nat.le_refl _) hgo1 (fun _ h => h) hreq1 htor1 hinit1
              have hpeq1 : popeqAligns fops₁ = [] := LedgerSink.noPopeq_popeqAligns p env hno1 hreq1
              have hpeq2 : popeqAligns fops₂ = [] := LedgerSink.noPopeq_popeqAligns p env hno2 hreq2
              have hpeq12 : popeqAligns (fops₁ ++ fops₂) = [] := by
                rw [popeqAligns_append, hpeq1, hpeq2]; rfl
              have hnr1 := LedgerSink.noPopeq_toR p env hno1 hreq1 htor1
              have hnr2 := LedgerSink.noPopeq_toR p env hno2 hreq2 htor2
              -- neither program has a `ckpt`: no run of either records a checkpoint
              have hnc1 := noCkpt_toR (LedgerSink.effectsSlots_noCkpt heff1) hreq1 htor1
              have hnc2 := noCkpt_toR (LedgerSink.effectsSlots_noCkpt heff2) hreq2 htor2
              rcases LedgerSink.effectsSlotsGo_runR H p env ops₁.length ops₁ fops₁ rops₁ [.st, .eff, .ctx]
                  S₁ l.vm l.vm (Nat.le_refl _) hgo1 (fun _ h => h) hreq1 htor1 hinit1 with
                ⟨hn1, _⟩ | ⟨s₁, _, hr1, _, hrel1⟩
              · simp [ledgerOracle, htor1, htor12, query, hbj, hn1]
              · rcases hrel1 with ⟨hstk1, hc1, _, _⟩
                obtain ⟨e_st, e_eff, e_ctx, _, _, _, hs1, _,
                  ⟨he_st, _⟩, ⟨he_eff_s, _, he_eff_k, _, a₁, _, ha1, _, ha1len, _, _, hpres1⟩,
                  ⟨he_ctx, _⟩⟩ := stackRel_three_eq hstk1
                have hrds1 : s₁.reads = [] := by
                  have hr := LedgerSink.noPopeq_runR_reads H hnr1 hr1
                  simpa [LedgerState.vm, VmState.init] using hr
                have hck1 : s₁.ckpts = [] := runR_ckpts_eq H _ rops₁ (Nat.le_refl _) hnc1 _ _ hr1
                cases hdec1 : (a₁.zipIdx 0).mapM slotDecode with
                | none =>
                    have hdec_a1 : decodeEffects e_eff.val = none := by
                      simp [ha1, decodeEffects_array, ha1len, hdec1]
                    have hq1_none : ledgerOracle H fops₁ l = none := by
                      simp [ledgerOracle, htor1, query, hr1, hs1, he_st, hdec_a1]
                    have hrel_same : LedgerSink.StateRel S₂ l l a₁ a₁ [.st, .eff, .ctx] s₁ s₁ :=
                      ⟨by rw [hs1]
                          exact ⟨⟨he_st, he_st⟩, ⟨he_eff_s, he_eff_s, he_eff_k, he_eff_k, a₁, a₁,
                            ha1, ha1, ha1len, ha1len, fun _ _ => rfl, fun _ _ => ⟨rfl, rfl⟩⟩,
                            ⟨he_ctx, he_ctx⟩, trivial⟩, hc1, hc1, rfl⟩
                    rcases LedgerSink.effectsSlotsGo_runR H p env ops₂.length ops₂ fops₂ rops₂
                        [.st, .eff, .ctx] S₂ s₁ s₁ (Nat.le_refl _) hgo2 (fun _ h => h) hreq2 htor2 hrel_same with
                      ⟨hn2, _⟩ | ⟨s₂, _, hr2, _, hrel2⟩
                    · rw [hq1_none]
                      simp only [ledgerOracle, htor12, query, Option.bind_eq_bind, Option.bind_none,
                        hbj, hr1, Option.bind_some, hn2]
                    · rcases hrel2 with ⟨hstk2, _, _, _⟩
                      obtain ⟨e2_st, e2_eff, e2_ctx, _, _, _, hs2, _,
                        ⟨he2_st, _⟩, ⟨_, _, _, _, a₂, _, ha2, _, ha2len, _, _, hpres2⟩, _⟩ :=
                        stackRel_three_eq hstk2
                      obtain ⟨i, x, hai, hbad⟩ := (mapM_zipIdx_none_iff slotDecode a₁ 0).mp hdec1
                      have hiS1 : i ∈ S₁ := Classical.byContradiction fun hi_not => by
                        have hesi : es[i]? = some x := (hpres1 i hi_not).1.symm.trans hai
                        obtain ⟨y, hy, _⟩ := mapM_zipIdx_get slotDecode es 0 i es x hdec_es hesi
                        simp only [Nat.zero_add] at hbad hy
                        rw [hbad] at hy
                        cases hy
                      have hiS2 : i ∉ S₂ := slotsDisjoint_not_mem hdisj hiS1
                      have ha2i : a₂[i]? = some x := (hpres2 i hiS2).1.trans hai
                      have hdec2_none : (a₂.zipIdx 0).mapM slotDecode = none :=
                        (mapM_zipIdx_none_iff slotDecode a₂ 0).mpr ⟨i, x, ha2i, hbad⟩
                      have hdec_a2 : decodeEffects e2_eff.val = none := by
                        simp [ha2, decodeEffects_array, ha2len, hdec2_none]
                      rw [hq1_none]
                      simp [ledgerOracle, htor12, query, hbj, hr1, hr2, hs2, he2_st, hdec_a2]
                | some d₁ =>
                    have hd1len : d₁.length = 9 := (mapM_zipIdx_length slotDecode hdec1).trans ha1len
                    have hdec_a1 : decodeEffects e_eff.val = some (.array d₁) := by
                      simp [ha1, decodeEffects_array, ha1len, hdec1]
                    have hdec_idem := decodeEffects_idem hdec_a1
                    have hdec_d1 : (d₁.zipIdx 0).mapM slotDecode = some d₁ := by
                      simp only [decodeEffects_array, hd1len, ↓reduceIte] at hdec_idem
                      cases hzd : (d₁.zipIdx 0).mapM slotDecode with
                      | none => simp [hzd] at hdec_idem
                      | some d₁' => simp [hzd] at hdec_idem; subst hdec_idem; rfl
                    let l₁ : LedgerState := { l with effects := .array d₁ }
                    have hq1_some : ledgerOracle H fops₁ l = some ([], l₁) := by
                      simp only [ledgerOracle, htor1, query, hr1, hs1, Option.bind_eq_bind, Option.bind_some]
                      simp only [he_st, ite_true, hdec_a1, Option.pure_def, hpeq1, hrds1, readBack, hck1,
                        List.append_nil]
                      rfl
                    have hagree2 : ∀ i ∈ S₂, a₁[i]? = d₁[i]? := by
                      intro i hiS2
                      have hiS1 : i ∉ S₁ := slotsDisjoint_not_mem_left hdisj hiS2
                      have h_aes := (hpres1 i hiS1).1
                      cases ha1i : a₁[i]? with
                      | none =>
                          have hle : a₁.length ≤ i := List.getElem?_eq_none_iff.mp ha1i
                          have hle' : d₁.length ≤ i := by omega
                          exact (List.getElem?_eq_none_iff.mpr hle').symm
                      | some x =>
                          have hesi : es[i]? = some x := h_aes.symm.trans ha1i
                          obtain ⟨y, hy, hdy⟩ := mapM_zipIdx_get slotDecode a₁ 0 i d₁ x hdec1 ha1i
                          obtain ⟨y', hy', hesy'⟩ := mapM_zipIdx_get slotDecode es 0 i es x hdec_es hesi
                          simp at hy hy'
                          rw [hy] at hy'; injection hy' with hyy; subst hyy
                          rw [hdy, hesy'.symm, hesi]
                    have he_st_eq : e_st = { val := l₁.state, strong := true, key := some (2, []) } := he_st
                    have he_ctx_eq : e_ctx = { val := l₁.context, strong := false, key := some (0, []) } := he_ctx
                    have hrel2 : LedgerSink.StateRel S₂ l₁ l₁ a₁ d₁ [.st, .eff, .ctx] s₁ l₁.vm := by
                      refine ⟨?_, hc1, rfl, ?_⟩
                      · rw [hs1]
                        simp only [LedgerState.vm, VmState.init, List.zipIdx, List.zipIdx_succ,
                          List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil,
                          List.nil_append, List.cons_append]
                        refine ⟨⟨he_st_eq, rfl⟩,
                          ⟨he_eff_s, rfl, he_eff_k, Or.inr ⟨[], rfl⟩, a₁, d₁,
                            ha1, rfl, ha1len, hd1len, hagree2, fun _ _ => ⟨rfl, rfl⟩⟩,
                          ⟨he_ctx_eq, rfl⟩, trivial⟩
                      · simpa [LedgerState.vm, VmState.init] using hrds1
                    rcases LedgerSink.effectsSlotsGo_runR H p env ops₂.length ops₂ fops₂ rops₂
                        [.st, .eff, .ctx] S₂ s₁ l₁.vm (Nat.le_refl _) hgo2 (fun _ h => h) hreq2 htor2 hrel2 with
                      ⟨hn2a, hn2b⟩ | ⟨s₂, s₂', hr2a, hr2b, hrel2'⟩
                    · rw [hq1_some]
                      simp [ledgerOracle, htor12, htor2, query, hbj, hr1, hn2a, hn2b]
                    · rcases hrel2' with ⟨hstk2, _, _, hreads2⟩
                      obtain ⟨e2_st, e2_eff, _, f2_st, f2_eff, _, hs2a, hs2b,
                        ⟨he2_st, hf2_st⟩, ⟨_, _, _, _, a₂, d₂, ha2, hd2, ha2len, hd2len, hagree_end, hpres_end⟩, _⟩ :=
                        stackRel_three_eq hstk2
                      have hrds2b : s₂'.reads = [] := by
                        have hr := LedgerSink.noPopeq_runR_reads H hnr2 hr2b
                        simpa [LedgerState.vm, VmState.init] using hr
                      have hrds2a : s₂.reads = [] := hreads2.trans hrds2b
                      have hck2a : s₂.ckpts = [] :=
                        (runR_ckpts_eq H _ rops₂ (Nat.le_refl _) hnc2 _ _ hr2a).trans hck1
                      have hck2b : s₂'.ckpts = [] := runR_ckpts_eq H _ rops₂ (Nat.le_refl _) hnc2 _ _ hr2b
                      have hzip_eq : (a₂.zipIdx 0).mapM slotDecode = (d₂.zipIdx 0).mapM slotDecode := by
                        apply mapM_zipIdx_ext slotDecode a₂ d₂ 0 (by omega)
                        intro i x₁ x₂ ha2i hd2i
                        simp only [Nat.zero_add]
                        by_cases hi : i ∈ S₂
                        · have := hagree_end i hi
                          rw [ha2i, hd2i, Option.some.injEq] at this
                          subst this; rfl
                        · obtain ⟨ha2_1, hd2_1⟩ := hpres_end i hi
                          have ha1i : a₁[i]? = some x₁ := ha2_1.symm.trans ha2i
                          have hd1i : d₁[i]? = some x₂ := hd2_1.symm.trans hd2i
                          obtain ⟨y, hy, hdy⟩ := mapM_zipIdx_get slotDecode a₁ 0 i d₁ x₁ hdec1 ha1i
                          obtain ⟨y', hy', hdy'⟩ := mapM_zipIdx_get slotDecode d₁ 0 i d₁ x₂ hdec_d1 hd1i
                          simp only [Nat.zero_add] at hy hy'
                          rw [hdy, Option.some.injEq] at hdy'
                          subst hdy'
                          rw [hy, hy']
                      have hdec_eq : decodeEffects e2_eff.val = decodeEffects f2_eff.val := by
                        simp only [ha2, hd2, decodeEffects_array, ha2len, hd2len, ↓reduceIte, hzip_eq]
                      rw [hq1_some]
                      simp only [Option.bind_some]
                      simp only [ledgerOracle, htor12, htor2, query, hbj, hr1, hr2a, hr2b,
                        Option.bind_eq_bind, Option.bind_some]
                      simp only [hs2a, hs2b, he2_st, hf2_st, ite_true, hdec_eq]
                      cases decodeEffects f2_eff.val with
                      | none => rfl
                      | some eff'' =>
                          simp only [hpeq12, hpeq2, hrds2a, hrds2b, readBack,
                            Option.bind_some, Option.pure_def, hck2a, hck2b, List.append_nil]
                          rfl

/-- Executing a merged effects-only ledger pair equals executing the two sequentially. -/
theorem steps_merge_pair {ω : Type} (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState)
    {g : Expr} {ops₁ ops₂ : List (Op Expr)} {S₁ S₂ : List Nat}
    (hne1 : ops₁ ≠ []) (hne2 : ops₂ ≠ [])
    (heff1 : LedgerSink.effectsSlots ops₁ = some S₁)
    (heff2 : LedgerSink.effectsSlots ops₂ = some S₂)
    (hdisj : slotsDisjoint S₁ S₂ = true)
    (s : Exec.State ω LedgerState) (hwf : s.ledger.WF) :
    Exec.steps p (oracles H w) [.ledger g [] (ops₁ ++ ops₂)] s =
      Exec.steps p (oracles H w) [.ledger g [] ops₁, .ledger g [] ops₂] s := by
  have hno1 := (LedgerSink.effectsSlots_noPopeq heff1).1
  have hno2 := (LedgerSink.effectsSlots_noPopeq heff2).1
  have hno12 : ∀ op ∈ ops₁ ++ ops₂, ∀ c a r, op ≠ .popeq c a r := fun op h => by
    rcases List.mem_append.mp h with h | h; exact hno1 op h; exact hno2 op h
  have hne12 : ops₁ ++ ops₂ ≠ [] := by intro h; cases ops₁ <;> simp at h hne1
  have hem1 : (([] : List Var).isEmpty && ops₁.isEmpty) = false := by cases ops₁ <;> simp at hne1 ⊢
  have hem2 : (([] : List Var).isEmpty && ops₂.isEmpty) = false := by cases ops₂ <;> simp at hne2 ⊢
  have hem12 : (([] : List Var).isEmpty && (ops₁ ++ ops₂).isEmpty) = false := by
    cases h : ops₁ ++ ops₂ <;> simp_all
  simp only [Exec.steps, Exec.step, hem1, hem2, hem12, Bool.false_eq_true, ite_false,
    Option.bind_eq_bind, Option.bind_some]
  cases hg : g.eval p s.env with
  | none => rfl
  | some gv =>
      simp only [Option.bind_some]
      cases hgb : asBool gv with
      | none => rfl
      | some act =>
          simp only [Option.bind_some]
          cases act with
          | false =>
              simp only [Bool.false_eq_true, ite_false, List.map_nil, Exec.assign,
                Option.bind_some, Option.pure_def, lm_ledgerGroups_append]
              cases hlg1 : ledgerGroups p s.env false ops₁ with
              | none => rfl
              | some gs1 =>
                  simp only [Option.bind_some, hg, hgb, Bool.false_eq_true, ite_false]
                  cases hlg2 : ledgerGroups p s.env false ops₂ with
                  | none => rfl
                  | some gs2 =>
                      simp only [Option.map_some, Option.bind_some, List.append_assoc]
          | true =>
              simp only [ite_true]
              rw [LedgerSink.exec_request_eq_mapM p s.env hno12,
                  LedgerSink.exec_request_eq_mapM p s.env hno1,
                  list_mapM_append_eq (Op.mapM (Expr.eval p s.env)) ops₁ ops₂]
              cases hr1 : ops₁.mapM (Op.mapM (Expr.eval p s.env)) with
              | none => rfl
              | some fops₁ =>
                  simp only [Option.bind_some]
                  cases hr2 : ops₂.mapM (Op.mapM (Expr.eval p s.env)) with
                  | none =>
                      simp only [Option.map_none, Option.bind_none]
                      rcases LedgerSink.isEffectsOnly_ledgerOracle H p s.env heff1 hr1 hwf rfl with
                        ⟨hn1, _⟩ | ⟨eff1, _, ho1, _⟩
                      · simp [oracles, hn1]
                      · simp only [oracles, ho1, List.map_nil, Exec.assign, Option.bind_some, Option.pure_def]
                        cases hlg1 : ledgerGroups p s.env true ops₁ with
                        | none => rfl
                        | some gs1 =>
                            simp only [Option.bind_some, hg, hgb, ite_true,
                              LedgerSink.exec_request_eq_mapM p s.env hno2, hr2, Option.bind_none]
                  | some fops₂ =>
                      simp only [Option.map_some, Option.bind_some]
                      have hm_or := ledgerOracle_effectsMerge H p s.env heff1 heff2 hdisj hr1 hr2 hwf
                      rcases LedgerSink.isEffectsOnly_ledgerOracle H p s.env heff1 hr1 hwf rfl with
                        ⟨hn1, _⟩ | ⟨eff1, _, ho1, _⟩
                      · simp only [hn1, Option.bind_none] at hm_or
                        simp [oracles, hn1, hm_or]
                      · have hwf1 : ({ s.ledger with effects := eff1 } : LedgerState).WF := ledgerOracle_wf ho1
                        simp only [ho1, Option.bind_some] at hm_or
                        simp only [oracles, ho1, List.map_nil, Exec.assign, Option.bind_some,
                          Option.pure_def, lm_ledgerGroups_append]
                        rcases LedgerSink.isEffectsOnly_ledgerOracle H p s.env heff2 hr2 hwf1 rfl with
                          ⟨hn2, _⟩ | ⟨eff2, _, ho2, _⟩
                        · rw [hn2] at hm_or
                          simp only [hm_or, Option.bind_none]
                          cases hlg1 : ledgerGroups p s.env true ops₁ with
                          | none => rfl
                          | some gs1 =>
                              simp only [Option.bind_some, hg, hgb, ite_true,
                                LedgerSink.exec_request_eq_mapM p s.env hno2, hr2, hn2, Option.bind_none]
                        · rw [ho2] at hm_or
                          simp only [oracles, hm_or, List.map_nil, Exec.assign, Option.bind_some,
                            Option.pure_def, lm_ledgerGroups_append, List.append_nil]
                          cases hlg1 : ledgerGroups p s.env true ops₁ with
                          | none => simp
                          | some gs1 =>
                              simp only [Option.bind_some, hg, hgb, ite_true,
                                LedgerSink.exec_request_eq_mapM p s.env hno2, hr2, ho2,
                                List.map_nil, Exec.assign, Option.bind_some, Option.pure_def]
                              cases hlg2 : ledgerGroups p s.env true ops₂ with
                              | none => simp
                              | some gs2 =>
                                  simp only [Option.map_some, Option.bind_some, List.append_assoc, List.append_nil]

private theorem step2_mergeGo {ω : Type} (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState)
    (st₁ st₂ : Stmt) (rest' : List Stmt) (s : Exec.State ω LedgerState)
    (h12 : ∀ s₁, Exec.step p (oracles H w) s st₁ = some s₁ →
      ∀ s₂, Exec.step p (oracles H w) s₁ st₂ = some s₂ →
      Exec.steps p (oracles H w) (mergeGo rest') s₂ = Exec.steps p (oracles H w) rest' s₂) :
    Exec.steps p (oracles H w) (st₁ :: st₂ :: mergeGo rest') s =
      Exec.steps p (oracles H w) (st₁ :: st₂ :: rest') s := by
  simp only [Exec.steps, Option.bind_eq_bind]
  cases h1 : Exec.step p (oracles H w) s st₁ with
  | none => rfl
  | some s₁ =>
      simp only [Option.bind_some]
      cases h2 : Exec.step p (oracles H w) s₁ st₂ with
      | none => rfl
      | some s₂ => simp only [Option.bind_some]; exact h12 s₁ h1 s₂ h2

private theorem step1_mergeGo {ω : Type} (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState)
    (st : Stmt) (rest : List Stmt) (s : Exec.State ω LedgerState)
    (h : ∀ s', Exec.step p (oracles H w) s st = some s' →
      Exec.steps p (oracles H w) (mergeGo rest) s' = Exec.steps p (oracles H w) rest s') :
    Exec.steps p (oracles H w) (st :: mergeGo rest) s = Exec.steps p (oracles H w) (st :: rest) s := by
  simp only [Exec.steps, Option.bind_eq_bind]
  cases hs : Exec.step p (oracles H w) s st with
  | none => rfl
  | some s' => exact h s' hs

theorem mergeGo_steps {ω : Type} (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState)
    (hw : WitnessesOK w) :
    ∀ (n : Nat) (ss : List Stmt) (s : Exec.State ω LedgerState),
      ss.length ≤ n → s.ledger.WF →
      Exec.steps p (oracles H w) (mergeGo ss) s = Exec.steps p (oracles H w) ss s
  | _, [], _, _, _ => by simp [mergeGo]
  | 0, _ :: _, _, hlen, _ => by simp at hlen
  | n + 1, st :: rest, s, hlen, hwf => by
      cases st with
      | bind v h e =>
          simp only [mergeGo, Exec.steps, Option.bind_eq_bind]
          cases hs' : Exec.step p (oracles H w) s (.bind v h e) with
          | none => rfl
          | some s' =>
              exact mergeGo_steps H p w hw n rest s' (by simp at hlen; omega)
                (LedgerSink.step_preserves_wf H p w hw hs' hwf)
      | assert c m =>
          simp only [mergeGo, Exec.steps, Option.bind_eq_bind]
          cases hs' : Exec.step p (oracles H w) s (.assert c m) with
          | none => rfl
          | some s' =>
              exact mergeGo_steps H p w hw n rest s' (by simp at hlen; omega)
                (LedgerSink.step_preserves_wf H p w hw hs' hwf)
      | constrain e r =>
          simp only [mergeGo, Exec.steps, Option.bind_eq_bind]
          cases hs' : Exec.step p (oracles H w) s (.constrain e r) with
          | none => rfl
          | some s' =>
              exact mergeGo_steps H p w hw n rest s' (by simp at hlen; omega)
                (LedgerSink.step_preserves_wf H p w hw hs' hwf)
      | witness g nm a o sh =>
          simp only [mergeGo, Exec.steps, Option.bind_eq_bind]
          cases hs' : Exec.step p (oracles H w) s (.witness g nm a o sh) with
          | none => rfl
          | some s' =>
              exact mergeGo_steps H p w hw n rest s' (by simp at hlen; omega)
                (LedgerSink.step_preserves_wf H p w hw hs' hwf)
      | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ =>
          simp only [mergeGo]
          exact step1_mergeGo H p w _ rest s fun s' hs' =>
            mergeGo_steps H p w hw n rest s' (by simp at hlen; omega)
              (LedgerSink.step_preserves_wf H p w hw hs' hwf)
      | ledger g₁ rs₁ ops₁ =>
          cases rest with
          | nil => simp [mergeGo]
          | cons st₂ rest' =>
              cases st₂ with
              | bind _ _ _ | assert _ _ | constrain _ _ | witness _ _ _ _ _
              | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ =>
                  simp only [mergeGo]
                  refine step2_mergeGo H p w _ _ rest' s fun s₁ hs1 s₂ hs2 =>
                    mergeGo_steps H p w hw n rest' s₂ (by simp at hlen; omega)
                      (LedgerSink.step_preserves_wf H p w hw hs2
                        (LedgerSink.step_preserves_wf H p w hw hs1 hwf))
              | ledger g₂ rs₂ ops₂ =>
                  simp only [mergeGo]
                  by_cases hcan : canMergeEffects g₁ g₂ rs₁ rs₂ ops₁ ops₂ = true
                  · simp only [hcan, ite_true]
                    have hcm := hcan
                    simp only [canMergeEffects, Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff,
                      Bool.not_eq_true'] at hcm
                    obtain ⟨⟨⟨⟨⟨⟨hg, hrs1⟩, hrs2⟩, hne1⟩, hne2⟩, _⟩, hslots⟩ := hcm
                    subst hg; subst hrs1; subst hrs2
                    have hne1' : ops₁ ≠ [] := by intro h; subst h; simp at hne1
                    have hne2' : ops₂ ≠ [] := by intro h; subst h; simp at hne2
                    cases he1 : LedgerSink.effectsSlots ops₁ with
                    | none => simp [he1] at hslots
                    | some S₁ =>
                        cases he2 : LedgerSink.effectsSlots ops₂ with
                        | none => simp [he1, he2] at hslots
                        | some S₂ =>
                            rw [he1, he2] at hslots
                            have hih := mergeGo_steps H p w hw n (.ledger g₁ [] (ops₁ ++ ops₂) :: rest') s
                              (by simp at hlen; omega) hwf
                            rw [hih]
                            have hp1 := Exec.steps_append p (oracles H w) [.ledger g₁ [] (ops₁ ++ ops₂)] rest' s
                            have hp2 := Exec.steps_append p (oracles H w) [.ledger g₁ [] ops₁, .ledger g₁ [] ops₂] rest' s
                            have hsp := steps_merge_pair H p w (g := g₁) hne1' hne2' he1 he2 hslots s hwf
                            simp only [List.singleton_append, List.cons_append, List.nil_append] at hp1 hp2
                            rw [hp1, hp2, hsp]
                  · simp only [hcan, Bool.false_eq_true, ite_false, Exec.steps, Option.bind_eq_bind]
                    cases hs' : Exec.step p (oracles H w) s (.ledger g₁ rs₁ ops₁) with
                    | none => rfl
                    | some s' =>
                        exact mergeGo_steps H p w hw n (.ledger g₂ rs₂ ops₂ :: rest') s' (by simp at hlen; omega)
                          (LedgerSink.step_preserves_wf H p w hw hs' hwf)

private theorem mergeGo_ledgerProblem :
    ∀ (n : Nat) (stmts : List Stmt), stmts.length ≤ n →
      (∀ s ∈ stmts, s.ledgerProblem = none) →
      ∀ s ∈ mergeGo stmts, s.ledgerProblem = none
  | _, [], _, _, _, hmem => by simp [mergeGo] at hmem
  | 0, _ :: _, hlen, _, _, _ => by simp at hlen
  | n + 1, st :: rest, hlen, hok, s, hmem => by
      cases st with
      | bind _ _ _ | assert _ _ | constrain _ _ | witness _ _ _ _ _
      | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ =>
          simp only [mergeGo, List.mem_cons] at hmem
          rcases hmem with rfl | hmem
          · exact hok _ (List.mem_cons_self ..)
          · exact mergeGo_ledgerProblem n rest (by simp at hlen; omega)
              (fun t ht => hok t (List.mem_cons_of_mem _ ht)) s hmem
      | ledger g₁ rs₁ ops₁ =>
          cases rest with
          | nil =>
              simp only [mergeGo, List.mem_singleton] at hmem
              subst hmem; exact hok _ (List.mem_cons_self ..)
          | cons st₂ rest' =>
              cases st₂ with
              | bind _ _ _ | assert _ _ | constrain _ _ | witness _ _ _ _ _
              | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ =>
                  simp only [mergeGo, List.mem_cons] at hmem
                  rcases hmem with rfl | rfl | hmem
                  · exact hok _ (List.mem_cons_self ..)
                  · exact hok _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                  · exact mergeGo_ledgerProblem n rest' (by simp at hlen; omega)
                      (fun t ht => hok t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))) s hmem
              | ledger g₂ rs₂ ops₂ =>
                  simp only [mergeGo] at hmem
                  by_cases hcan : canMergeEffects g₁ g₂ rs₁ rs₂ ops₁ ops₂ = true
                  · simp only [hcan, ite_true] at hmem
                    have hcm := hcan
                    simp only [canMergeEffects, Bool.and_eq_true, List.isEmpty_iff] at hcm
                    obtain ⟨⟨⟨⟨⟨⟨_, hrs1⟩, hrs2⟩, _⟩, _⟩, _⟩, _⟩ := hcm
                    subst hrs1; subst hrs2
                    refine mergeGo_ledgerProblem n (.ledger g₁ [] (ops₁ ++ ops₂) :: rest')
                      (by simp at hlen; omega) ?_ s hmem
                    intro t ht
                    simp only [List.mem_cons] at ht
                    rcases ht with rfl | ht
                    · have h1 := hok (.ledger g₁ [] ops₁) (List.mem_cons_self ..)
                      have h2 := hok (.ledger g₂ [] ops₂) (List.mem_cons_of_mem _ (List.mem_cons_self ..))
                      simpa [Stmt.ledgerProblem] using
                        merged_ledgerProblem (rs₁ := []) (rs₂ := []) h1 h2 (fun _ _ => by simp) (fun _ _ => by simp)
                    · exact hok t (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht))
                  · simp only [hcan, Bool.false_eq_true, ite_false, List.mem_cons] at hmem
                    rcases hmem with rfl | hmem
                    · exact hok _ (List.mem_cons_self ..)
                    · exact mergeGo_ledgerProblem n (.ledger g₂ rs₂ ops₂ :: rest') (by simp at hlen; omega)
                        (fun t ht => hok t (List.mem_cons_of_mem _ ht)) s hmem

end LedgerEffectsMerge

/-- `Circuit.ledgerEffectsMerge` is sound against the modelled ledger (`Pass.SoundLedger`). -/
theorem Circuit.ledgerEffectsMerge_soundLedger : Pass.SoundLedger Circuit.ledgerEffectsMerge := by
  refine ⟨fun H p w hw c inputs private_ σ hσ => ?_⟩
  simp only [Exec.run, Circuit.ledgerEffectsMerge, Option.bind_eq_bind]
  cases bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some _ =>
      simp only [Option.bind_some]
      rw [LedgerEffectsMerge.mergeGo_steps H p w hw c.body.toList.length c.body.toList _ (Nat.le_refl _) hσ]

/-- `Circuit.ledgerEffectsMerge` keeps ledger statements well formed (`Pass.KeepsLedger`). -/
theorem Circuit.ledgerEffectsMerge_checkLedger : Pass.KeepsLedger Circuit.ledgerEffectsMerge := fun c h => by
  simp only [Circuit.checkLedger, Circuit.ledgerEffectsMerge] at h ⊢
  rw [LedgerSink.checkLedgerFrom_ok_iff, List.toList_toArray]
  rw [LedgerSink.checkLedgerFrom_ok_iff] at h
  exact LedgerEffectsMerge.mergeGo_ledgerProblem c.body.toList.length c.body.toList (Nat.le_refl _) h

end Damp.IR
