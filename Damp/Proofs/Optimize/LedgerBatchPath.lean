/-
Soundness and ledger well-formedness of `Circuit.ledgerBatchPath`
(`Damp/Optimize/LedgerBatchPath.lean`, `Pass.SoundLedger`).
-/
import Damp.Optimize.LedgerBatchPath
import Damp.Proofs.Optimize.LedgerSound
import Damp.Proofs.Ledger.OptMerge
import Damp.Proofs.Optimize.LedgerMerge

namespace Damp.IR
open Damp.Impact Damp.Exec Damp.Ledger
open Damp.Zkir (Prims Group)

namespace LedgerBatchPath

/-! ## Stack cache-key invariant (`CacheKeysOk`) -/

def CacheKeysOk (s : VmState) : Prop :=
  ∀ e ∈ s.stack, ∀ n p, e.key = some (n, p) → n < s.cache.length

private theorem mem_of_mem_set {α : Type} : ∀ {l : List α} {i : Nat} {a u : α},
    u ∈ l.set i a → u ∈ l ∨ u = a
  | [], _, _, _, h => by simp at h
  | _ :: _, 0, _, _, h => by
      simp only [List.set, List.mem_cons] at h ⊢
      rcases h with rfl | h
      · exact Or.inr rfl
      · exact Or.inl (Or.inr h)
  | _ :: xs, i + 1, a, u, h => by
      simp only [List.set, List.mem_cons] at h ⊢
      rcases h with rfl | h
      · exact Or.inl (Or.inl rfl)
      · rcases mem_of_mem_set h with h1 | rfl
        · exact Or.inl (Or.inr h1)
        · exact Or.inr rfl

private theorem pop_cacheKeys {s s' : VmState} {e : Entry} (hs : CacheKeysOk s)
    (h : s.pop = some (e, s')) :
    CacheKeysOk s' ∧ s'.cache = s.cache ∧ (∀ n p, e.key = some (n, p) → n < s.cache.length) := by
  unfold VmState.pop at h
  cases hst : s.stack with
  | nil => simp [hst] at h
  | cons x xs =>
      simp only [hst, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨fun u hu => hs u (by simp [hst, hu]), rfl, fun n p hp => hs x (by simp [hst]) n p hp⟩

private theorem popCell_cacheKeys {s s' : VmState} {v : AV} (hs : CacheKeysOk s)
    (h : s.popCell = some (v, s')) :
    CacheKeysOk s' ∧ s'.cache = s.cache := by
  simp only [VmState.popCell, Option.bind_eq_bind] at h
  obtain ⟨⟨e, s1⟩, hp, h1⟩ := bind_some_elim h
  obtain ⟨hs1, hcs1, _⟩ := pop_cacheKeys hs hp
  obtain ⟨_, _, hf⟩ := bind_some_elim h1
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨-, rfl⟩ := hf
  exact ⟨hs1, hcs1⟩

private theorem popU64_cacheKeys {s s' : VmState} {x : Nat} (hs : CacheKeysOk s)
    (h : s.popU64 = some (x, s')) :
    CacheKeysOk s' ∧ s'.cache = s.cache := by
  simp only [VmState.popU64, Option.bind_eq_bind] at h
  obtain ⟨⟨v, s1⟩, hp, h1⟩ := bind_some_elim h
  obtain ⟨_, _, hf⟩ := bind_some_elim h1
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨-, rfl⟩ := hf
  exact popCell_cacheKeys hs hp

private theorem popBool_cacheKeys {s s' : VmState} {b : Bool} (hs : CacheKeysOk s)
    (h : s.popBool = some (b, s')) :
    CacheKeysOk s' ∧ s'.cache = s.cache := by
  simp only [VmState.popBool, Option.bind_eq_bind] at h
  obtain ⟨⟨v, s1⟩, hp, h1⟩ := bind_some_elim h
  obtain ⟨_, _, hf⟩ := bind_some_elim h1
  simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hf
  obtain ⟨-, rfl⟩ := hf
  exact popCell_cacheKeys hs hp

private theorem push_cacheKeys {s : VmState} (hs : CacheKeysOk s) {e : Entry}
    (he : ∀ n p, e.key = some (n, p) → n < s.cache.length) :
    CacheKeysOk (s.push e) := by
  intro u hu n p hn
  simp only [VmState.push, List.mem_cons] at hu
  rcases hu with rfl | hu
  · exact he n p hn
  · exact hs u hu n p hn

private theorem pushNew_cacheKeys {s : VmState} (hs : CacheKeysOk s) (v : SV) :
    CacheKeysOk (s.pushNew v) :=
  push_cacheKeys hs fun _ _ hn => by simp at hn

private theorem cache_visit_length (c : Cache) (k : CKey) : (c.visit k).1.length = c.length := by
  cases k with
  | none => rfl
  | some np =>
      rcases np with ⟨n, p⟩
      simp only [Cache.visit]
      cases c[n]? <;> simp

private theorem idxOne_cacheKeys {c : Cache} {curr : Entry} {kv : AV} {cached : Bool}
    {c' : Cache} {curr' : Entry}
    (hc : ∀ n p, curr.key = some (n, p) → n < c.length)
    (h : idxOne c curr kv cached = some (c', curr')) :
    c'.length = c.length ∧ ∀ n p, curr'.key = some (n, p) → n < c'.length := by
  simp only [idxOne, Option.bind_eq_bind] at h
  split at h
  · cases h
  · have hret : c' = (c.visit (curr.key.push kv)).1 ∧ curr'.key = curr.key.push kv := by
      cases hcv : curr.val <;> simp only [hcv] at h
      · cases h
      · cases h
      · simp only [Option.pure_def] at h
        obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩
      · obtain ⟨i, _, h1⟩ := bind_some_elim h
        obtain ⟨res, _, h2⟩ := bind_some_elim h1
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h2
        obtain ⟨rfl, rfl⟩ := h2; exact ⟨rfl, rfl⟩
      · obtain ⟨i, _, h1⟩ := bind_some_elim h
        split at h1
        · cases h1
        · simp only [Option.pure_def] at h1
          obtain ⟨rfl, rfl⟩ := h1; exact ⟨rfl, rfl⟩
    obtain ⟨rfl, hk⟩ := hret
    refine ⟨cache_visit_length c _, fun n p hnp => ?_⟩
    rw [cache_visit_length]
    rw [hk] at hnp
    cases hck : curr.key with
    | none => simp [hck, CKey.push] at hnp
    | some np =>
        rcases np with ⟨n0, p0⟩
        simp only [hck, CKey.push, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hnp
        obtain ⟨rfl, _⟩ := hnp
        exact hc n0 p0 hck

private theorem idxWalk_cacheKeys (cached pushPath : Bool) :
    ∀ (keys : List Entry) (s : VmState) (curr : Entry) (s' : VmState),
      CacheKeysOk s →
      (∀ e ∈ keys, ∀ n p, e.key = some (n, p) → n < s.cache.length) →
      (∀ n p, curr.key = some (n, p) → n < s.cache.length) →
      idxWalk cached pushPath keys s curr = some s' →
      CacheKeysOk s' ∧ s.cache.length = s'.cache.length
  | [], s, curr, s', hs, _, hcurr, h => by
      simp only [idxWalk, Option.some.injEq] at h
      subst h
      exact ⟨push_cacheKeys hs hcurr, rfl⟩
  | k :: ks, s, curr, s', hs, hks, hcurr, h => by
      simp only [idxWalk, Option.bind_eq_bind] at h
      obtain ⟨av, _, h1⟩ := bind_some_elim h
      obtain ⟨⟨c1, curr1⟩, hi1, hrest⟩ := bind_some_elim h1
      have hsc : (if pushPath then (s.push curr).push { k with key := none } else s).cache = s.cache := by
        cases pushPath <;> rfl
      rw [hsc] at hi1
      obtain ⟨hlen1, hcurr1⟩ := idxOne_cacheKeys hcurr hi1
      let s1 : VmState := { (if pushPath then (s.push curr).push { k with key := none } else s) with cache := c1 }
      have hs1 : CacheKeysOk s1 := by
        intro e he n p hek
        change n < c1.length at *
        rw [hlen1]
        cases pushPath
        · exact hs e he n p hek
        · rcases List.mem_cons.mp he with rfl | he
          · simp at hek
          · rcases List.mem_cons.mp he with rfl | he
            · exact hcurr n p hek
            · exact hs e he n p hek
      have hks' : ∀ e ∈ ks, ∀ n p, e.key = some (n, p) → n < s1.cache.length := by
        intro e he; change ∀ n p, e.key = some (n, p) → n < c1.length; rw [hlen1]
        exact hks e (List.mem_cons_of_mem _ he)
      obtain ⟨hok, hlen2⟩ := idxWalk_cacheKeys cached pushPath ks s1 curr1 s' hs1 hks' hcurr1 hrest
      exact ⟨hok, hlen1.symm.trans hlen2⟩

private theorem insLoop_cacheKeys (cached : Bool) :
    ∀ (n : Nat) (s : VmState) (curr : Entry) (cc : CTree) (s' : VmState) (curr' : Entry) (cc' : CTree),
      CacheKeysOk s →
      (∀ m p, curr.key = some (m, p) → m < s.cache.length) →
      insLoop cached n s curr cc = some (s', curr', cc') →
      CacheKeysOk s' ∧ s'.cache = s.cache ∧ (∀ m p, curr'.key = some (m, p) → m < s.cache.length) := by
  intro n s curr cc s' curr' cc' hs hcurr h
  induction n generalizing s curr cc with
  | zero =>
      simp only [insLoop, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hs, rfl, hcurr⟩
  | succ n ih =>
      simp only [insLoop, Option.bind_eq_bind] at h
      obtain ⟨⟨key, s1⟩, hk, h1⟩ := bind_some_elim h
      obtain ⟨⟨cont, s2⟩, hc, h2⟩ := bind_some_elim h1
      obtain ⟨av, _, hbody⟩ := bind_some_elim h2
      obtain ⟨hs1, hcs1, _⟩ := pop_cacheKeys hs hk
      obtain ⟨hs2, hcs2, _⟩ := pop_cacheKeys hs1 hc
      have hcs : s2.cache = s.cache := hcs2.trans hcs1
      have hnext : ∃ next, insLoop cached n s2
          { val := next, strong := curr.strong && cont.strong, key := curr.key }
          (insCache (s2.cache.get cont.key) av cc) = some (s', curr', cc') := by
        cases hcv : cont.val <;> simp only [hcv] at hbody
        · split at hbody
          · obtain ⟨_, hbad, _⟩ := bind_some_elim hbody; cases hbad
          · obtain ⟨_, hbad, _⟩ := bind_some_elim hbody; cases hbad
        · split at hbody
          · obtain ⟨_, hbad, _⟩ := bind_some_elim hbody; cases hbad
          · obtain ⟨_, hbad, _⟩ := bind_some_elim hbody; cases hbad
        · split at hbody
          · obtain ⟨_, hbad, _⟩ := bind_some_elim hbody; cases hbad
          · obtain ⟨next, _, hrec⟩ := bind_some_elim hbody; exact ⟨next, hrec⟩
        · split at hbody
          · obtain ⟨_, hbad, _⟩ := bind_some_elim hbody; cases hbad
          · obtain ⟨i, _, h3⟩ := bind_some_elim hbody
            split at h3
            · obtain ⟨next, _, hrec⟩ := bind_some_elim h3; exact ⟨next, hrec⟩
            · obtain ⟨_, hbad, _⟩ := bind_some_elim h3; cases hbad
        · split at hbody
          · obtain ⟨_, hbad, _⟩ := bind_some_elim hbody; cases hbad
          · obtain ⟨i, _, h3⟩ := bind_some_elim hbody
            split at h3
            · obtain ⟨_, hbad, _⟩ := bind_some_elim h3; cases hbad
            · obtain ⟨cv, _, h4⟩ := bind_some_elim h3
              obtain ⟨hv, _, h5⟩ := bind_some_elim h4
              obtain ⟨next, _, hrec⟩ := bind_some_elim h5
              exact ⟨next, hrec⟩
      obtain ⟨next, hrec⟩ := hnext
      obtain ⟨hs', hcs', hcurr'⟩ := ih s2 _ _ hs2 (by rw [hcs]; exact hcurr) hrec
      exact ⟨hs', hcs'.trans hcs, hcs ▸ hcurr'⟩

private theorem refine_keys_ok (path : List Key) :
    ∀ (acc keys : List Entry) (cLen : Nat),
      (∀ e ∈ acc, ∀ n p, e.key = some (n, p) → n < cLen) →
      (∀ e ∈ keys, ∀ n p, e.key = some (n, p) → n < cLen) →
      ∀ e ∈ (path.foldl (fun (a : List Entry × List Entry) k =>
        match k with
        | .stack => match a.2 with
          | e :: rest => (a.1 ++ [e], rest)
          | [] => (a.1, [])
        | .value v => (a.1 ++ [{ val := .cell v, strong := false, key := none }], a.2)) (acc, keys)).1,
        ∀ n p, e.key = some (n, p) → n < cLen := by
  induction path with
  | nil => intro acc keys _ ha _ e he; exact ha e he
  | cons k ks ih =>
      intro acc keys cLen ha hk e he
      simp only [List.foldl_cons] at he
      cases k with
      | value v =>
          refine ih _ keys cLen (fun u hu => ?_) hk e he
          simp only [List.mem_append, List.mem_singleton] at hu
          rcases hu with hu | rfl
          · exact ha u hu
          · intro _ _ hn; simp at hn
      | stack =>
          cases hks : keys with
          | nil => exact ih acc [] cLen ha (fun _ he => by cases he) e (by simpa [hks] using he)
          | cons sk rest =>
              have he' : e ∈ (ks.foldl (fun (a : List Entry × List Entry) k =>
                  match k with
                  | .stack => match a.2 with | e :: rest => (a.1 ++ [e], rest) | [] => (a.1, [])
                  | .value v => (a.1 ++ [{ val := .cell v, strong := false, key := none }], a.2))
                  (acc ++ [sk], rest)).1 := by simpa [hks] using he
              refine ih (acc ++ [sk]) rest cLen (fun u hu => ?_)
                (fun u hu => hk u (by simp [hks, hu])) e he'
              simp only [List.mem_append, List.mem_singleton] at hu
              rcases hu with hu | rfl
              · exact ha u hu
              · exact hk u (by simp [hks])

theorem rop_exec_cacheKeys (H : Hooks) (op : ROp) (s s' : VmState) (k : Nat)
    (hs : CacheKeysOk s) (h : op.exec H s = some (s', k)) : CacheKeysOk s' := by
  unfold ROp.exec at h
  simp only [Option.bind_eq_bind] at h
  split at h
  · cases h
  · cases op with
    | lt =>
        obtain ⟨⟨_, s1⟩, h1, hrest⟩ := bind_some_elim h
        obtain ⟨⟨_, s2⟩, h2, hfin⟩ := bind_some_elim hrest
        obtain ⟨hs1, _⟩ := popU64_cacheKeys hs h1
        obtain ⟨hs2, _⟩ := popU64_cacheKeys hs1 h2
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, -⟩ := hfin
        exact pushNew_cacheKeys hs2 _
    | add | sub =>
        obtain ⟨⟨_, s1⟩, h1, hrest⟩ := bind_some_elim h
        obtain ⟨⟨_, s2⟩, h2, hfin⟩ := bind_some_elim hrest
        obtain ⟨hs1, _⟩ := popU64_cacheKeys hs h1
        obtain ⟨hs2, _⟩ := popU64_cacheKeys hs1 h2
        split at hfin
        · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
          obtain ⟨rfl, -⟩ := hfin
          exact pushNew_cacheKeys hs2 _
        · cases hfin
    | eq =>
        obtain ⟨⟨a, s1⟩, h1, hrest⟩ := bind_some_elim h
        obtain ⟨⟨b, s2⟩, h2, hrest⟩ := bind_some_elim hrest
        obtain ⟨hs1, _⟩ := popCell_cacheKeys hs h1
        obtain ⟨hs2, _⟩ := popCell_cacheKeys hs1 h2
        cases ha : decide (a.size ≤ 64) <;> cases hb : decide (b.size ≤ 64) <;>
          simp only [ha, hb] at hrest
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
          obtain ⟨rfl, -⟩ := hfin; exact pushNew_cacheKeys hs2 _
        · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
          obtain ⟨rfl, -⟩ := hfin; exact pushNew_cacheKeys hs2 _
        · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
          obtain ⟨rfl, -⟩ := hfin; exact pushNew_cacheKeys hs2 _
    | and | or =>
        obtain ⟨⟨_, s1⟩, h1, hrest⟩ := bind_some_elim h
        obtain ⟨⟨_, s2⟩, h2, hfin⟩ := bind_some_elim hrest
        obtain ⟨hs1, _⟩ := popBool_cacheKeys hs h1
        obtain ⟨hs2, _⟩ := popBool_cacheKeys hs1 h2
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, -⟩ := hfin
        exact pushNew_cacheKeys hs2 _
    | neg =>
        obtain ⟨⟨_, s1⟩, h1, hfin⟩ := bind_some_elim h
        obtain ⟨hs1, _⟩ := popBool_cacheKeys hs h1
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, -⟩ := hfin
        exact pushNew_cacheKeys hs1 _
    | type =>
        obtain ⟨⟨e, s1⟩, h1, hrest⟩ := bind_some_elim h
        obtain ⟨hs1, _, _⟩ := pop_cacheKeys hs h1
        obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, -⟩ := hfin
        exact pushNew_cacheKeys hs1 _
    | size =>
        obtain ⟨⟨e, s1⟩, h1, hrest⟩ := bind_some_elim h
        obtain ⟨hs1, _, _⟩ := pop_cacheKeys hs h1
        cases hev : e.val <;> simp only [hev] at hrest
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
          obtain ⟨rfl, -⟩ := hfin; exact pushNew_cacheKeys hs1 _
        · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
          obtain ⟨rfl, -⟩ := hfin; exact pushNew_cacheKeys hs1 _
        · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
          obtain ⟨rfl, -⟩ := hfin; exact pushNew_cacheKeys hs1 _
    | root =>
        obtain ⟨⟨e, s1⟩, h1, hrest⟩ := bind_some_elim h
        obtain ⟨hs1, _, _⟩ := pop_cacheKeys hs h1
        cases hev : e.val <;> simp only [hev] at hrest
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
          obtain ⟨rfl, -⟩ := hfin; exact pushNew_cacheKeys hs1 _
    | log | pop =>
        obtain ⟨⟨_, s1⟩, h1, hfin⟩ := bind_some_elim h
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, -⟩ := hfin
        exact (pop_cacheKeys hs h1).1
    | popeq _ =>
        obtain ⟨⟨_, s1⟩, h1, hfin⟩ := bind_some_elim h
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, -⟩ := hfin
        exact (popCell_cacheKeys hs h1).1
    | addi _ | subi _ =>
        obtain ⟨⟨_, s1⟩, h1, hfin⟩ := bind_some_elim h
        obtain ⟨hs1, _⟩ := popU64_cacheKeys hs h1
        split at hfin
        · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
          obtain ⟨rfl, -⟩ := hfin
          exact pushNew_cacheKeys hs1 _
        · cases hfin
    | push st v =>
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact push_cacheKeys hs fun _ _ hn => by simp at hn
    | branch _ =>
        obtain ⟨⟨_, s1⟩, h1, hfin⟩ := bind_some_elim h
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, -⟩ := hfin
        exact (popCell_cacheKeys hs h1).1
    | jmp _ | ckpt =>
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        exact hs
    | concat _ n =>
        dsimp only at h
        split at h
        · cases h
        · obtain ⟨⟨_, s1⟩, h1, hrest⟩ := bind_some_elim h
          obtain ⟨⟨_, s2⟩, h2, hfin⟩ := bind_some_elim hrest
          obtain ⟨hs1, _⟩ := popCell_cacheKeys hs h1
          obtain ⟨hs2, _⟩ := popCell_cacheKeys hs1 h2
          split at hfin
          · simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
            obtain ⟨rfl, -⟩ := hfin
            exact pushNew_cacheKeys hs2 _
          · cases hfin
    | member =>
        obtain ⟨⟨_, s1⟩, h1, hrest⟩ := bind_some_elim h
        obtain ⟨⟨e, s2⟩, h2, hrest⟩ := bind_some_elim hrest
        obtain ⟨hs1, _⟩ := popCell_cacheKeys hs h1
        obtain ⟨hs2, _, _⟩ := pop_cacheKeys hs1 h2
        cases hev : e.val <;> simp only [hev] at hrest
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
          simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
          obtain ⟨rfl, -⟩ := hfin; exact pushNew_cacheKeys hs2 _
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
    | rem cached =>
        obtain ⟨⟨_, s1⟩, h1, hrest⟩ := bind_some_elim h
        obtain ⟨⟨c, s2⟩, h2, hrest⟩ := bind_some_elim hrest
        obtain ⟨hs1, hcs1⟩ := popCell_cacheKeys hs h1
        obtain ⟨hs2, hcs2, hkc⟩ := pop_cacheKeys hs1 h2
        split at hrest
        · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
        · cases hcv : c.val <;> simp only [hcv] at hrest
          · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
          · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
          · obtain ⟨_, _, hfin⟩ := bind_some_elim hrest
            simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
            obtain ⟨rfl, -⟩ := hfin
            exact push_cacheKeys hs2 (by rw [hcs2]; exact hkc)
          · obtain ⟨_, hbad, _⟩ := bind_some_elim hrest; cases hbad
          · obtain ⟨_, _, h3⟩ := bind_some_elim hrest
            split at h3
            · obtain ⟨_, hbad, _⟩ := bind_some_elim h3; cases hbad
            · obtain ⟨_, _, hfin⟩ := bind_some_elim h3
              simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
              obtain ⟨rfl, -⟩ := hfin
              exact push_cacheKeys hs2 (by rw [hcs2]; exact hkc)
    | dup n =>
        obtain ⟨e, he, hfin⟩ := bind_some_elim h
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, -⟩ := hfin
        exact push_cacheKeys hs (hs e (List.mem_of_getElem? he))
    | swap n =>
        obtain ⟨top, htop, hrest⟩ := bind_some_elim h
        obtain ⟨other, hother, hfin⟩ := bind_some_elim hrest
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, -⟩ := hfin
        intro u hu m p hm
        change u ∈ (s.stack.set 0 other).set (n + 1) top at hu
        rcases mem_of_mem_set hu with hu1 | rfl
        · rcases mem_of_mem_set hu1 with hu2 | rfl
          · exact hs u hu2 m p hm
          · exact hs _ (List.mem_of_getElem? hother) m p hm
        · exact hs _ (List.mem_of_getElem? htop) m p hm
    | idx cached pushPath path =>
        dsimp only at h
        generalize (path.filter _).length = nStack at h
        let sDrop : VmState := { s with stack := s.stack.drop nStack }
        have hsDrop : CacheKeysOk sDrop := fun e he => hs e (List.mem_of_mem_drop he)
        have htake : ∀ e ∈ s.stack.take nStack, ∀ m p, e.key = some (m, p) → m < sDrop.cache.length :=
          fun e he => hs e (List.mem_of_mem_take he)
        have href := refine_keys_ok path [] (s.stack.take nStack) sDrop.cache.length (fun _ he => by cases he) htake
        obtain ⟨⟨curr, s1⟩, h1, hrest⟩ := bind_some_elim h
        obtain ⟨hs1, hcs1, hcurr⟩ := pop_cacheKeys hsDrop h1
        obtain ⟨sFin, hiw, hfin⟩ := bind_some_elim hrest
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, -⟩ := hfin
        exact (idxWalk_cacheKeys cached pushPath _ s1 curr sFin hs1
          (fun e he => hcs1 ▸ href e he) (hcs1 ▸ hcurr) hiw).1
    | ins cached n =>
        obtain ⟨⟨curr, s1⟩, h1, hrest⟩ := bind_some_elim h
        obtain ⟨hs1, hcs1, hcurr⟩ := pop_cacheKeys hs h1
        obtain ⟨⟨s2, curr', cc'⟩, hl, hfin⟩ := bind_some_elim hrest
        simp only [Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hfin
        obtain ⟨rfl, -⟩ := hfin
        obtain ⟨hs2, _, _⟩ := insLoop_cacheKeys cached n s1 curr _ s2 curr' cc' hs1 (hcs1 ▸ hcurr) hl
        intro e he m p hm
        rcases List.mem_cons.mp he with rfl | he
        · cases hcc : cc' with
          | full => simp [Cache.keyFor, hcc] at hm
          | part t =>
              simp only [Cache.keyFor, hcc, Option.some.injEq, Prod.mk.injEq] at hm
              obtain ⟨rfl, _⟩ := hm
              simp [Cache.keyFor]
        · exact Nat.lt_of_lt_of_le (hs2 e he m p hm) (Cache.keyFor_le s2.cache cc').2.2

theorem runR_cacheKeys (H : Hooks) : ∀ (rops : List ROp) (s s' : VmState),
    CacheKeysOk s → runR H rops s = some s' → CacheKeysOk s'
  | [], s, s', hs, h => by simp [runR] at h; subst h; exact hs
  | op :: rest, s, s', hs, h => by
      rw [runR_cons] at h
      obtain ⟨pk, hx, hrest⟩ := bind_some_elim h
      split at hrest
      · cases hrest
      · split at hrest
        · cases hrest
        · exact runR_cacheKeys H (rest.drop pk.2) pk.1 s' (rop_exec_cacheKeys H op s pk.1 pk.2 hs hx) hrest
termination_by rops => rops.length

theorem runR_zero_skip (H : Hooks) (op : ROp) (rest : List ROp) (s : VmState)
    (hskip : op.skipMax = 0) :
    runR H (op :: rest) s = (op.exec H s).bind fun x =>
      if x.1.stack.length > maxStackHeight then none
      else runR H rest x.1 := by
  rw [runR_cons]
  cases hx : op.exec H s with
  | none => rfl
  | some pk =>
      have hk : pk.2 = 0 := Nat.le_zero.mp (hskip ▸ exec_skip H hx)
      simp [hk]

theorem vm_init_cacheKeys (q : LedgerState) : CacheKeysOk q.vm := by
  rw [vm_eq]
  intro e he n p h
  simp only [initStack, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;> simp at h <;> obtain ⟨rfl, -⟩ := h <;> simp

/-! ## Jump-freedom & cache-safe tails via `OptMerge` -/

theorem jclosed_of_zero_skip : ∀ (rs : List ROp), (∀ r ∈ rs, r.skipMax = 0) → jclosed rs
  | [], _ => trivial
  | r :: rs, h => ⟨by simp [h r (List.mem_cons_self ..)], jclosed_of_zero_skip rs fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

theorem noJumps_jclosed {p : Prims} {env : Env} :
    ∀ {ops : List (Op Expr)} {req : List (Op Fr)} {rops : List ROp},
      noJumps ops = true → Exec.request p env ops = some req → req.mapM Op.toR = some rops → jclosed rops
  | [], _, _, _, hreq, hto => by
      simp [Exec.request] at hreq; subst hreq
      simp at hto; subst hto; trivial
  | op :: ops, req, rops, hnj, hreq, hto => by
      simp only [noJumps, List.all_cons, Bool.and_eq_true] at hnj
      simp only [Exec.request, Option.bind_eq_bind] at hreq
      obtain ⟨op', hm, hreqb⟩ := bind_some_elim hreq
      obtain ⟨reqRest, hreq', hreqEq⟩ := bind_some_elim hreqb
      simp only [Option.pure_def, Option.some.injEq] at hreqEq
      subst hreqEq
      simp only [List.mapM_cons, Option.bind_eq_bind] at hto
      obtain ⟨r, hr, htob⟩ := bind_some_elim hto
      obtain ⟨rRest, hrr, htoEq⟩ := bind_some_elim htob
      simp only [Option.pure_def, Option.some.injEq] at htoEq
      subst htoEq
      have hskip : r.skipMax = 0 := by
        rw [(toR_props hr).1, blank_skipN, mapM_skipN hm]
        cases op <;> simp [Op.skipN] at hnj ⊢
      exact ⟨by simp [hskip], noJumps_jclosed hnj.2 hreq' hrr⟩

theorem blank_toR_decache_eq {op : Op Expr} {op' : Op Fr} {r : ROp}
    (hts : opCacheSafe op = true) (hm : op.mapM (Expr.eval p env) = some op')
    (hr : Op.toR (Exec.blank op') = some r) :
    r.decache = r := by
  cases op with
  | idx c pp path =>
      cases c
      · simp only [Op.mapM, Option.bind_eq_bind] at hm
        obtain ⟨_, _, hm1⟩ := bind_some_elim hm
        simp only [Option.pure_def, Option.some.injEq] at hm1; subst hm1
        simp only [Exec.blank, Op.toR, Option.bind_eq_bind] at hr
        obtain ⟨_, _, hr1⟩ := bind_some_elim hr
        simp only [Option.pure_def, Option.some.injEq] at hr1; subst hr1; rfl
      · simp [opCacheSafe] at hts
  | ins c n =>
      cases c
      · simp [Op.mapM] at hm; subst hm
        simp [Exec.blank, Op.toR] at hr; subst hr; rfl
      · simp [opCacheSafe] at hts
  | rem c =>
      cases c
      · simp [Op.mapM] at hm; subst hm
        simp [Exec.blank, Op.toR] at hr; subst hr; rfl
      · simp [opCacheSafe] at hts
  | idxStack _ | concatCached _ | branch _ | jmp _ => simp [opCacheSafe] at hts
  | popeq _ _ _ =>
      simp only [Op.mapM, Option.bind_eq_bind] at hm
      obtain ⟨_, _, hm1⟩ := bind_some_elim hm
      simp only [Option.pure_def, Option.some.injEq] at hm1; subst hm1
      simp [Exec.blank, Op.toR] at hr; subst hr; rfl
  | addi _ | subi _ =>
      simp only [Op.mapM, Option.bind_eq_bind] at hm
      obtain ⟨_, _, hm1⟩ := bind_some_elim hm
      simp only [Option.pure_def, Option.some.injEq] at hm1; subst hm1
      simp only [Exec.blank, Op.toR, Option.bind_eq_bind] at hr
      obtain ⟨_, _, hr1⟩ := bind_some_elim hr
      simp only [Option.pure_def, Option.some.injEq] at hr1; subst hr1; rfl
  | push _ _ =>
      simp only [Op.mapM, Option.bind_eq_bind] at hm
      obtain ⟨_, _, hm1⟩ := bind_some_elim hm
      simp only [Option.pure_def, Option.some.injEq] at hm1; subst hm1
      simp only [Exec.blank, Op.toR, Option.bind_eq_bind] at hr
      obtain ⟨_, _, hr1⟩ := bind_some_elim hr
      simp only [Option.pure_def, Option.some.injEq] at hr1; subst hr1; rfl
  | pushState _ _ =>
      simp only [Op.mapM, Option.bind_eq_bind] at hm
      obtain ⟨_, _, hm1⟩ := bind_some_elim hm
      simp only [Option.pure_def, Option.some.injEq] at hm1; subst hm1
      simp only [Exec.blank, Op.toR, Option.bind_eq_bind] at hr
      obtain ⟨_, _, hr1⟩ := bind_some_elim hr
      simp only [Option.pure_def, Option.some.injEq] at hr1; subst hr1; rfl
  | concat _ =>
      simp [Op.mapM] at hm; subst hm
      simp [Exec.blank, Op.toR] at hr; subst hr; rfl
  | lt | eq | type | size | and | or | neg | log | root | pop
  | pushNull _ | add | sub | member | dup _ | swap _ | ckpt =>
      simp [Op.mapM] at hm; subst hm
      simp [Exec.blank, Op.toR] at hr; subst hr; rfl

private theorem tailCacheSafe_props {p : Prims} {env : Env} :
    ∀ {ops : List (Op Expr)} {req : List (Op Fr)} {rops : List ROp},
      tailCacheSafe ops = true → Exec.request p env ops = some req → req.mapM Op.toR = some rops →
      ∀ r ∈ rops, r.decache = r ∧ r.shaped
  | [], _, _, _, hreq, hto => by
      simp [Exec.request] at hreq; subst hreq
      simp at hto; subst hto; intro _ h; cases h
  | op :: ops, req, rops, hts, hreq, hto => by
      simp only [tailCacheSafe, List.all_cons, Bool.and_eq_true] at hts
      simp only [Exec.request, Option.bind_eq_bind] at hreq
      obtain ⟨op', hm, hreqb⟩ := bind_some_elim hreq
      obtain ⟨reqRest, hreq', hreqEq⟩ := bind_some_elim hreqb
      simp only [Option.pure_def, Option.some.injEq] at hreqEq
      subst hreqEq
      simp only [List.mapM_cons, Option.bind_eq_bind] at hto
      obtain ⟨r, hr, htob⟩ := bind_some_elim hto
      obtain ⟨rRest, hrr, htoEq⟩ := bind_some_elim htob
      simp only [Option.pure_def, Option.some.injEq] at htoEq
      subst htoEq
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨blank_toR_decache_eq hts.1 hm hr, (toR_props hr).2.1⟩
      · exact tailCacheSafe_props hts.2 hreq' hrr x hx

/-! ## Bodies, chains, and `merge_one_onto_chain` -/

private inductive EBody
  | addi (e : Expr)
  | subi (e : Expr)
  | cellIns (mk mv : Aligned Expr)

private def EBody.ops : EBody → List (Op Expr)
  | .addi e => [.addi e]
  | .subi e => [.subi e]
  | .cellIns mk mv => [.push false mk, .push true mv, .ins false 1]

private inductive RBody
  | addi (imm : Nat)
  | subi (imm : Nat)
  | cellIns (mk mv : AV)

private def RBody.ops : RBody → List ROp
  | .addi imm => [.addi imm]
  | .subi imm => [.subi imm]
  | .cellIns mk mv => [.push false (.cell mk), .push true (.cell mv), .ins false 1]

private def EBody.evalR (p : Prims) (env : Env) : EBody → Option RBody
  | .addi e => do
      let x ← e.eval p env
      let imm ← immOf x
      pure (.addi imm)
  | .subi e => do
      let x ← e.eval p env
      let imm ← immOf x
      pure (.subi imm)
  | .cellIns mk mv => do
      let mk' ← mk.mapM (Expr.eval p env)
      let mv' ← mv.mapM (Expr.eval p env)
      let ak ← AV.ofAligned mk'
      let av ← AV.ofAligned mv'
      pure (.cellIns ak av)

private theorem eBody_evalR_spec (p : Prims) (env : Env) (eb : EBody) :
    (Exec.request p env eb.ops).bind (List.mapM Op.toR) = (eb.evalR p env).map RBody.ops := by
  cases eb with
  | addi e =>
      simp only [EBody.ops, EBody.evalR, Exec.request, Op.mapM, Option.bind_eq_bind, Option.pure_def]
      cases he : e.eval p env with
      | none => simp
      | some x =>
          simp only [Exec.blank, Op.toR, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          cases himm : immOf x with
          | none => simp
          | some imm => simp [RBody.ops]
  | subi e =>
      simp only [EBody.ops, EBody.evalR, Exec.request, Op.mapM, Option.bind_eq_bind, Option.pure_def]
      cases he : e.eval p env with
      | none => simp
      | some x =>
          simp only [Exec.blank, Op.toR, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
          cases himm : immOf x with
          | none => simp
          | some imm => simp [RBody.ops]
  | cellIns mk mv =>
      simp only [EBody.ops, EBody.evalR, Exec.request, Op.mapM, Option.bind_eq_bind, Option.pure_def]
      cases hmk : mk.mapM (Expr.eval p env) with
      | none => simp
      | some mk' =>
          simp only [Option.bind_some]
          cases hmv : mv.mapM (Expr.eval p env) with
          | none => simp
          | some mv' =>
              simp only [Exec.blank, Op.toR, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
              cases AV.ofAligned mk' <;> cases AV.ofAligned mv' <;> simp [RBody.ops]

private theorem rBody_jclosed (b : RBody) : jclosed b.ops := by
  apply jclosed_of_zero_skip
  intro r hr
  cases b <;> simp [RBody.ops] at hr <;> rcases hr with rfl | rfl | rfl <;> rfl

private theorem jclosed_flatten_bodies (bs : List RBody) :
    ∀ r ∈ bs.flatMap RBody.ops, r.skipMax = 0 := by
  intro r hr
  obtain ⟨b, _, hb⟩ := List.mem_flatMap.mp hr
  cases b <;> simp [RBody.ops] at hb <;> rcases hb with rfl | rfl | rfl <;> rfl

private theorem rBodies_jclosed (bs : List RBody) : jclosed (bs.flatMap RBody.ops) :=
  jclosed_of_zero_skip _ (jclosed_flatten_bodies bs)

theorem cache_keyFor_contains {c : Cache} {t : CTree} {ck : CKey}
    (h : c.contains ck = true) : (c.keyFor t).1.contains ck = true :=
  (Cache.keyFor_le c t).2.1 ck h

private theorem strong_and_eq {a b : Bool} (h : a = true ∨ a = b) : (a && b) = b := by
  rcases h with rfl | rfl <;> simp

private theorem rBody_step (H : Hooks) (b : RBody)
    (child keyE cont : Entry) (st : List Entry) (c : Cache) (reads : List AV) (ck₁ ck₂ : CKey)
    (hck : c.contains ck₁ = true) (hst : child.strong = true ∨ child.strong = cont.strong)
    (hlen : st.length + 3 ≤ maxStackHeight)
    (child₂ cont₂ : Entry) (c₂ : Cache)
    (hval : child₂.val = child.val) (hst₂ : child₂.strong = true ∨ child₂.strong = cont₂.strong)
    (hc₂ : c₂.contains ck₂ = true) :
    match runR H b.ops ⟨child :: keyE :: cont :: st, c, reads, log⟩,
          runR H b.ops ⟨child₂ :: keyE :: cont₂ :: st, c₂, reads, log⟩ with
    | none, none => True
    | some ⟨child' :: keyE' :: cont' :: st', c', reads', log'⟩,
      some ⟨child₂' :: keyE₂' :: cont₂' :: st₂', c₂', reads₂', log₂'⟩ =>
        child'.val = child₂'.val ∧ keyE' = keyE ∧ cont' = cont ∧ st' = st ∧ reads' = reads ∧
        keyE₂' = keyE ∧ cont₂' = cont₂ ∧ st₂' = st ∧ reads₂' = reads ∧
        (child'.strong = true ∨ child'.strong = cont.strong) ∧
        (child₂'.strong = true ∨ child₂'.strong = cont₂.strong) ∧
        c'.contains ck₁ = true ∧ c₂'.contains ck₂ = true ∧ log' = log ∧ log₂' = log
    | _, _ => False := by
  cases b with
  | addi imm =>
      simp only [RBody.ops, runR, ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell,
        VmState.pop, VmState.pushNew, VmState.push, List.length_cons, Option.bind_eq_bind]
      have h1 : ¬ (st.length + 1 + 1 + 1 < 1) := by omega
      have h3 : ¬ (st.length + 1 + 1 + 1 > maxStackHeight) := by omega
      simp only [h1, ite_false, Option.bind_some, hval]
      cases hcell : child.val.asCell with
      | none => simp
      | some av =>
          cases hu : av.toU64 with
          | none => simp [hu]
          | some x =>
              by_cases hlt : x + imm < 2 ^ 64
              · simp [hu, hlt, h3, runR, hck, hc₂]
              · simp [hu, hlt]
  | subi imm =>
      simp only [RBody.ops, runR, ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell,
        VmState.pop, VmState.pushNew, VmState.push, List.length_cons, Option.bind_eq_bind]
      have h1 : ¬ (st.length + 1 + 1 + 1 < 1) := by omega
      have h3 : ¬ (st.length + 1 + 1 + 1 > maxStackHeight) := by omega
      simp only [h1, ite_false, Option.bind_some, hval]
      cases hcell : child.val.asCell with
      | none => simp
      | some av =>
          cases hu : av.toU64 with
          | none => simp [hu]
          | some x =>
              by_cases hle : imm ≤ x
              · simp [hu, hle, h3, runR, hck, hc₂]
              · simp [hu, hle]
  | cellIns mk mv =>
      have h0 : ¬ (st.length + 1 + 1 + 1 + 1 + 1 < 3) := by omega
      have h02 : ¬ (0 > 2) := by omega
      have h01 : ¬ (0 > 1) := by omega
      rw [RBody.ops, runR_cons, runR_cons]
      simp only [ROp.exec, ROp.stackReq, VmState.push, List.length_cons, List.length_nil,
        Nat.not_lt_zero, List.drop_zero, Option.bind_eq_bind, Option.pure_def, Option.bind_some, h02, ite_false]
      by_cases hm4 : st.length + 1 + 1 + 1 + 1 > maxStackHeight
      · simp only [hm4, ite_true]
      · simp only [hm4, ite_false]
        rw [runR_cons, runR_cons]
        simp only [ROp.exec, ROp.stackReq, VmState.push, List.length_cons, List.length_nil,
          Nat.not_lt_zero, List.drop_zero, Option.bind_eq_bind, Option.pure_def, Option.bind_some, h01, ite_false]
        by_cases hm5 : st.length + 1 + 1 + 1 + 1 + 1 > maxStackHeight
        · simp only [hm5, ite_true]
        · rw [runR_cons, runR_cons]
          simp only [ROp.exec, ROp.stackReq, List.length_cons, List.length_nil,
            Option.bind_eq_bind, Option.pure_def, Option.bind_some, hm5, h0,
            ite_false, insLoop, VmState.pop, SV.asCell, Bool.false_and, Bool.false_eq_true, hval]
          have h3 : ¬ (st.length + 1 + 1 + 1 > maxStackHeight) := by omega
          cases hcv : child.val with
          | null | cell _ => simp [Option.bind_none]
          | array es =>
              cases hi : mk.toU8 with
              | none => simp [Option.bind_none]
              | some i =>
                  by_cases hil : i < es.length
                  · simp [hil,
                      List.length_cons, h3, runR]
                    exact ⟨by rcases hst with h | h <;> simp [h],
                      by rcases hst₂ with h | h <;> simp [h],
                      cache_keyFor_contains hck, cache_keyFor_contains hc₂⟩
                  · simp [hil, Option.bind_none]
          | map m =>
              simp [List.length_cons,
                h3, runR]
              exact ⟨by rcases hst with h | h <;> simp [h],
                by rcases hst₂ with h | h <;> simp [h],
                cache_keyFor_contains hck, cache_keyFor_contains hc₂⟩
          | bmt ht leaves =>
              cases hi : mk.toU64 with
              | none => simp [Option.bind_none]
              | some i =>
                  by_cases hbd : ht < 64 ∧ 2 ^ ht ≤ i
                  · simp [hbd, Option.bind_none]
                  · cases hh : mv.toHash with
                    | none => simp [Option.bind_none]
                    | some hv =>
                        simp [hbd,
                          List.length_cons, h3, runR]
                        exact ⟨by rcases hst with h | h <;> simp [h],
                          by rcases hst₂ with h | h <;> simp [h],
                          cache_keyFor_contains hck, cache_keyFor_contains hc₂⟩

private theorem rBodies_runR (H : Hooks) :
    ∀ (bs : List RBody) (child keyE cont : Entry) (st : List Entry) (c : Cache) (reads : List AV) (ck₁ ck₂ : CKey),
      c.contains ck₁ = true → (child.strong = true ∨ child.strong = cont.strong) →
      st.length + 3 ≤ maxStackHeight →
      ∀ (child₂ cont₂ : Entry) (c₂ : Cache),
        child₂.val = child.val → (child₂.strong = true ∨ child₂.strong = cont₂.strong) →
        c₂.contains ck₂ = true →
        match runR H (bs.flatMap RBody.ops) ⟨child :: keyE :: cont :: st, c, reads, log⟩,
              runR H (bs.flatMap RBody.ops) ⟨child₂ :: keyE :: cont₂ :: st, c₂, reads, log⟩ with
        | none, none => True
        | some ⟨child' :: keyE' :: cont' :: st', c', reads', log'⟩,
          some ⟨child₂' :: keyE₂' :: cont₂' :: st₂', c₂', reads₂', log₂'⟩ =>
            child'.val = child₂'.val ∧ keyE' = keyE ∧ cont' = cont ∧ st' = st ∧ reads' = reads ∧
            keyE₂' = keyE ∧ cont₂' = cont₂ ∧ st₂' = st ∧ reads₂' = reads ∧
            (child'.strong = true ∨ child'.strong = cont.strong) ∧
            (child₂'.strong = true ∨ child₂'.strong = cont₂.strong) ∧
            c'.contains ck₁ = true ∧ c₂'.contains ck₂ = true ∧ log' = log ∧ log₂' = log
        | _, _ => False
  | [], child, keyE, cont, st, c, reads, _, _, hck, hst, _, child₂, cont₂, c₂, hval, hst₂, hc₂ => by
      simp [runR]
      exact ⟨hval.symm, hst, hst₂, hck, hc₂⟩
  | b :: bs, child, keyE, cont, st, c, reads, ck₁, ck₂, hck, hst, hlen, child₂, cont₂, c₂, hval, hst₂, hc₂ => by
      simp only [List.flatMap_cons]
      rw [runR_append H (bs.flatMap RBody.ops) b.ops.length b.ops (Nat.le_refl _) (rBody_jclosed b),
        runR_append H (bs.flatMap RBody.ops) b.ops.length b.ops (Nat.le_refl _) (rBody_jclosed b)]
      have hs := rBody_step (log := log) H b child keyE cont st c reads ck₁ ck₂ hck hst hlen child₂ cont₂ c₂ hval hst₂ hc₂
      cases h1 : runR H b.ops ⟨child :: keyE :: cont :: st, c, reads, log⟩ with
      | none =>
          cases h2 : runR H b.ops ⟨child₂ :: keyE :: cont₂ :: st, c₂, reads, log⟩ with
          | none => simp
          | some x => simp [h1, h2] at hs
      | some s1 =>
          cases h2 : runR H b.ops ⟨child₂ :: keyE :: cont₂ :: st, c₂, reads, log⟩ with
          | none => simp [h1, h2] at hs
          | some s2 =>
              rw [h1, h2] at hs
              rcases s1 with ⟨_ | ⟨child', _ | ⟨keyE', _ | ⟨cont', st'⟩⟩⟩, c', reads', log'⟩ <;>
                try contradiction
              rcases s2 with ⟨_ | ⟨child₂', _ | ⟨keyE₂', _ | ⟨cont₂', st₂'⟩⟩⟩, c₂', reads₂', log₂'⟩ <;>
                try contradiction
              obtain ⟨hv', e1, e2, e3, e4, e5, e6, e7, e8, hs1', hs2', hc1', hc2', el1, el2⟩ := hs
              subst e1; subst e2; subst e3; subst e4; subst e5; subst e6; subst e7; subst e8; subst el1; subst el2
              simp only [Option.bind_some]
              exact rBodies_runR H bs child' _ _ _ c' _ ck₁ ck₂ hc1' hs1' hlen child₂' _ c₂' hv'.symm hs2' hc2'

private theorem toHash_ofU64 (x : Nat) (hx : x < 2 ^ 64) : (AV.ofU64 x).toHash = some x := by
  have hx' : x < 2 ^ 256 := Nat.lt_trans hx (by decide)
  simp [AV.toHash, AV.ofU64, hx']

private theorem toU64_ofHash (x : Nat) (hx : x < 2 ^ 64) : (AV.ofHash x).toU64 = some x := by
  simp [AV.toU64, AV.ofHash, hx]

private theorem toU64_ofU64 (x : Nat) (hx : x < 2 ^ 64) : (AV.ofU64 x).toU64 = some x := by
  simp [AV.toU64, AV.ofU64, hx]

private theorem rBody_u64_post (H : Hooks) (b : RBody) (hb : (∃ imm, b = .addi imm) ∨ (∃ imm, b = .subi imm))
    (child keyE cont : Entry) (st : List Entry) (c : Cache) (reads : List AV)
    (s' : VmState) (h : runR H b.ops ⟨child :: keyE :: cont :: st, c, reads, log⟩ = some s') :
    ∃ (x : Nat) (c' : Cache), x < 2 ^ 64 ∧
      s' = ⟨{ val := .cell (AV.ofU64 x), strong := true, key := none } :: keyE :: cont :: st, c', reads, log⟩ := by
  have h1 : ¬ (st.length + 1 + 1 + 1 < 1) := by omega
  rcases hb with ⟨imm, rfl⟩ | ⟨imm, rfl⟩
  · rw [RBody.ops, runR_cons] at h
    simp only [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop,
      VmState.pushNew, VmState.push, List.length_cons, List.length_nil,
      Option.bind_eq_bind, Option.pure_def, h1, ite_false] at h
    cases hcell : child.val.asCell with
    | none => simp [hcell] at h
    | some av =>
        simp only [hcell, Option.bind_some] at h
        cases hv : av.toU64 with
        | none => simp [hv] at h
        | some v =>
            simp only [hv, Option.bind_some] at h
            by_cases hlt : v + imm < 2 ^ 64
            · simp only [hlt, ite_true, Option.bind_some, Nat.not_lt_zero, List.drop_zero,
                ite_false, runR] at h
              split at h
              · cases h
              · cases h; exact ⟨v + imm, c, hlt, rfl⟩
            · simp [hlt] at h
  · rw [RBody.ops, runR_cons] at h
    simp only [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop,
      VmState.pushNew, VmState.push, List.length_cons, List.length_nil,
      Option.bind_eq_bind, Option.pure_def, h1, ite_false] at h
    cases hcell : child.val.asCell with
    | none => simp [hcell] at h
    | some av =>
        simp only [hcell, Option.bind_some] at h
        cases hv : av.toU64 with
        | none => simp [hv] at h
        | some v =>
            simp only [hv, Option.bind_some] at h
            by_cases hle : imm ≤ v
            · simp only [hle, ite_true, Option.bind_some, Nat.not_lt_zero, List.drop_zero,
                ite_false, runR] at h
              split at h
              · cases h
              · cases h
                have hv64 : v < 2 ^ 64 := by
                  unfold AV.toU64 at hv; split at hv
                  · split at hv
                    · simp only [Option.some.injEq] at hv; omega
                    · cases hv
                  · cases hv
                exact ⟨v - imm, c, by omega, rfl⟩
            · simp [hle] at h

private theorem rBody_cellIns_not_cell_null (H : Hooks) (mk mv : AV)
    (child keyE cont : Entry) (st : List Entry) (c : Cache) (reads : List AV)
    (hcn : (∃ av, child.val = .cell av) ∨ child.val = .null) :
    runR H (RBody.cellIns mk mv).ops ⟨child :: keyE :: cont :: st, c, reads, log⟩ = none := by
  have h0 : ¬ (st.length + 1 + 1 + 1 + 1 + 1 < 3) := by omega
  have h02 : ¬ (0 > 2) := by omega
  have h01 : ¬ (0 > 1) := by omega
  rw [RBody.ops, runR_cons]
  simp only [ROp.exec, ROp.stackReq, VmState.push, List.length_cons, List.length_nil,
    Nat.not_lt_zero, List.drop_zero, Option.bind_eq_bind, Option.pure_def, Option.bind_some, h02, ite_false]
  by_cases hm4 : st.length + 1 + 1 + 1 + 1 > maxStackHeight
  · simp only [hm4, ite_true]
  · simp only [hm4, ite_false]
    rw [runR_cons]
    simp only [ROp.exec, ROp.stackReq, VmState.push, List.length_cons, List.length_nil,
      Nat.not_lt_zero, List.drop_zero, Option.bind_eq_bind, Option.pure_def, Option.bind_some, h01, ite_false]
    by_cases hm5 : st.length + 1 + 1 + 1 + 1 + 1 > maxStackHeight
    · simp only [hm5, ite_true]
    · rw [runR_cons]
      simp only [ROp.exec, ROp.stackReq, List.length_cons, List.length_nil,
        Option.bind_eq_bind, Option.pure_def, Option.bind_some, hm5, h0, ite_false,
        insLoop, VmState.pop, SV.asCell, Bool.false_and, Bool.false_eq_true]
      rcases hcn with ⟨av, hcv⟩ | hcv <;> simp [hcv, Option.bind_none]

private theorem merge_one_onto_chain (H : Hooks) (kv : AV) (b₁ b₂ : RBody) (bs : List RBody)
    (s : VmState) (hs : CacheKeysOk s) :
    (runR H (([.idx false true [.value kv]] ++ b₁.ops ++ [.ins true 1]) ++
        ([.idx false true [.value kv]] ++ (b₂ :: bs).flatMap RBody.ops ++ [.ins true 1])) s).map (·.er []) =
      (runR H ([.idx false true [.value kv]] ++ b₁.ops ++ (b₂ :: bs).flatMap RBody.ops ++ [.ins true 1]) s).map
        (·.er []) := by
  have jIdx : jclosed [.idx false true [.value kv]] := ⟨by simp [ROp.skipMax], trivial⟩
  have hbs : jclosed ((b₂ :: bs).flatMap RBody.ops) := rBodies_jclosed (b₂ :: bs)
  have jL1 : jclosed ([.idx false true [.value kv]] ++ b₁.ops) := by
    apply jclosed_of_zero_skip
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · simp at hr; subst hr; rfl
    · cases b₁ <;> simp [RBody.ops] at hr <;> rcases hr with rfl | rfl | rfl <;> rfl
  have jLins : jclosed ([.idx false true [.value kv]] ++ b₁.ops ++ [.ins true 1]) := by
    apply jclosed_of_zero_skip
    intro r hr
    rcases List.mem_append.mp hr with hr | hr
    · rcases List.mem_append.mp hr with hr | hr
      · simp at hr; subst hr; rfl
      · cases b₁ <;> simp [RBody.ops] at hr <;> rcases hr with rfl | rfl | rfl <;> rfl
    · simp at hr; subst hr; rfl
  rw [runR_append H _ 10000 _ (by cases b₁ <;> simp [RBody.ops]) jLins]
  rw [runR_append H [.ins true 1] 10000 _ (by cases b₁ <;> simp [RBody.ops]) jL1]
  rw [List.append_assoc ([ROp.idx false true [.value kv]] ++ b₁.ops) ((b₂ :: bs).flatMap RBody.ops) [ROp.ins true 1]]
  rw [runR_append H _ 10000 _ (by cases b₁ <;> simp [RBody.ops]) jL1]
  rw [runR_append H b₁.ops 1 _ (Nat.le_refl _) jIdx]
  rcases hst0 : s.stack with _ | ⟨cont, st⟩
  · have hnil : runR H [.idx false true [.value kv]] s = none := by
      simp [runR, ROp.exec, ROp.stackReq, hst0]
    simp [hnil]
  · have hcontKey : ∀ n p, cont.key = some (n, p) → n < s.cache.length :=
      hs cont (by simp [hst0])
    have hvisitContains : (s.cache.visit (cont.key.push kv)).1.contains (cont.key.push kv) = true :=
      Cache.visit_in s.cache (cont.key.push kv) fun _ p hp => by
        cases hck : cont.key with
        | none => simp [hck, CKey.push] at hp
        | some np =>
            simp only [hck, CKey.push, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
            obtain ⟨rfl, _⟩ := hp
            exact hcontKey _ np.2 hck
    have hidxEq : runR H [.idx false true [.value kv]] s =
        match idxOne s.cache cont kv false with
        | none => none
        | some (c0, child0) =>
            if st.length + 3 > maxStackHeight then none
            else some ⟨child0 :: keyEntry kv :: cont :: st, c0, s.reads, s.ckpts⟩ := by
      rw [runR_cons]
      have hx := exec_idx_gen H false true [kv] s
      simp only [List.map_cons, List.map_nil] at hx
      rw [hx]
      simp only [VmState.pop, hst0, Option.bind_some, idxWalk, VmState.push, SV.asCell, keyEntry,
        Option.bind_eq_bind, ite_true]
      cases hi1 : idxOne s.cache cont kv false with
      | none => simp [Option.bind_none]
      | some cc =>
          rcases cc with ⟨c0, child0⟩
          simp only [Option.bind_some, Option.map_some,
            List.length_cons, List.drop_zero, Nat.not_lt_zero, ite_false]
          by_cases hm : st.length + 3 > maxStackHeight
          · simp only [hm, ite_true]
          · simp only [hm, ite_false, runR]
    rw [hidxEq]
    cases hcv : cont.val with
    | null =>
        have hi0 : idxOne s.cache cont kv false = none := by simp [idxOne, hcv]
        simp [hi0]
    | cell _ =>
        have hi0 : idxOne s.cache cont kv false = none := by simp [idxOne, hcv]
        simp [hi0]
    | array es =>
        cases hi : kv.toU8 with
        | none =>
            have hi0 : idxOne s.cache cont kv false = none := by simp [idxOne, hcv, hi]
            simp [hi0]
        | some i =>
            cases hget : es[i]? with
            | none =>
                have hi0 : idxOne s.cache cont kv false = none := by simp [idxOne, hcv, hi, hget]
                simp [hi0]
            | some childVal0 =>
                have hiLen : i < es.length := (List.getElem?_eq_some_iff.mp hget).1
                have hi1 : idxOne s.cache cont kv false =
                    some ((s.cache.visit (cont.key.push kv)).1,
                      { val := childVal0, strong := cont.strong, key := cont.key.push kv }) := by
                  simp [idxOne, hcv, hi, hget]
                rw [hi1]
                by_cases hmax : st.length + 3 > maxStackHeight
                · simp [hmax]
                · simp only [hmax, ite_false, Option.bind_some]
                  have hmaxle : st.length + 3 ≤ maxStackHeight := by omega
                  cases hrb1 : runR H b₁.ops
                      ⟨{ val := childVal0, strong := cont.strong, key := cont.key.push kv } ::
                        keyEntry kv :: cont :: st, (s.cache.visit (cont.key.push kv)).1, s.reads, s.ckpts⟩ with
                  | none => simp
                  | some s1 =>
                      have hstep1 := rBody_step (log := s.ckpts) H b₁
                        { val := childVal0, strong := cont.strong, key := cont.key.push kv }
                        (keyEntry kv) cont st (s.cache.visit (cont.key.push kv)).1
                        s.reads (cont.key.push kv) (cont.key.push kv) hvisitContains (Or.inr rfl) hmaxle
                        { val := childVal0, strong := cont.strong, key := cont.key.push kv }
                        cont (s.cache.visit (cont.key.push kv)).1 rfl (Or.inr rfl) hvisitContains
                      rw [hrb1] at hstep1
                      rcases s1 with ⟨_ | ⟨child1, _ | ⟨keyE1, _ | ⟨cont1, st1⟩⟩⟩, c1, reads1, lgs1⟩ <;>
                        try contradiction
                      obtain ⟨_, rfl, hco1, hst1, rfl, _, _, _, _, hstr1, _, hck1, _, rfl, _⟩ := hstep1
                      subst cont1
                      subst st1
                      simp only [Option.bind_some]
                      let cL0 := (c1.keyFor (insCache (c1.get cont.key) kv (c1.get child1.key))).1
                      let contL : Entry := ⟨.array (es.set i child1.val), cont.strong,
                        (c1.keyFor (insCache (c1.get cont.key) kv (c1.get child1.key))).2⟩
                      have hinsExec : ROp.exec H ⟨child1 :: keyEntry kv :: cont :: st, c1, s.reads, s.ckpts⟩ (.ins true 1) =
                          some (⟨contL :: st, cL0, s.reads, s.ckpts⟩, 0) := by
                        have hins := exec_ins_gen H true 1 ⟨child1 :: keyEntry kv :: cont :: st, c1, s.reads, s.ckpts⟩
                        simp only [List.length_cons] at hins
                        have h33 : ¬ (st.length + 1 + 1 + 1 < 2 * 1 + 1) := by omega
                        simp only [h33, ite_false, VmState.pop, Option.bind_eq_bind, Option.bind_some,
                          insLoop, keyEntry, SV.asCell, hcv, hi, hiLen, ite_true,
                          Bool.not_true, Bool.and_false, strong_and_eq hstr1] at hins
                        exact hins
                      have hLins : runR H [.ins true 1] ⟨child1 :: keyEntry kv :: cont :: st, c1, s.reads, s.ckpts⟩ =
                          some ⟨contL :: st, cL0, s.reads, s.ckpts⟩ := by
                        rw [runR_cons, hinsExec]
                        have h1m : ¬ (st.length + 1 > maxStackHeight) := by omega
                        simp [h1m, runR]
                      rw [hLins, Option.bind_some]
                      rw [List.append_assoc [.idx false true [.value kv]] ((b₂ :: bs).flatMap RBody.ops) [.ins true 1]]
                      rw [runR_append H _ 1 [.idx false true [.value kv]] (Nat.le_refl _) jIdx]
                      have hLidx : runR H [.idx false true [.value kv]] ⟨contL :: st, cL0, s.reads, s.ckpts⟩ =
                          some ⟨{ val := child1.val, strong := cont.strong, key := contL.key.push kv } ::
                            keyEntry kv :: contL :: st, (cL0.visit (contL.key.push kv)).1, s.reads, s.ckpts⟩ := by
                        rw [runR_cons]
                        have hx := exec_idx_gen H false true [kv] ⟨contL :: st, cL0, s.reads, s.ckpts⟩
                        simp only [List.map_cons, List.map_nil] at hx
                        rw [hx]
                        have hgetSelf : (es.set i child1.val)[i]? = some child1.val := List.getElem?_set_self hiLen
                        simp only [VmState.pop, idxWalk, VmState.push, keyEntry, SV.asCell, idxOne,
                          contL, hi, hgetSelf, Bool.false_and, Bool.false_eq_true, ite_true, ite_false,
                          Option.bind_eq_bind, Option.bind_some, Option.map_some, Option.pure_def,
                          Nat.not_lt_zero, List.drop_zero, List.length_cons]
                        have h3m : ¬ (st.length + 1 + 1 + 1 > maxStackHeight) := by omega
                        simp only [h3m, ite_false, runR]
                      rw [hLidx, Option.bind_some]
                      have hCacheOkL : CacheKeysOk ⟨contL :: st, cL0, s.reads, s.ckpts⟩ := by
                        have hs1Ok : CacheKeysOk ⟨child1 :: keyEntry kv :: cont :: st, c1, s.reads, s.ckpts⟩ := by
                          have hpreOk : CacheKeysOk ⟨{ val := childVal0, strong := cont.strong, key := cont.key.push kv } ::
                              keyEntry kv :: cont :: st, (s.cache.visit (cont.key.push kv)).1, s.reads, s.ckpts⟩ := by
                            intro e he n p hn
                            rcases List.mem_cons.mp he with rfl | he
                            · simp only [cache_visit_length]
                              cases hck : cont.key with
                              | none => simp [hck, CKey.push] at hn
                              | some np =>
                                  simp only [hck, CKey.push, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hn
                                  obtain ⟨rfl, _⟩ := hn; exact hcontKey np.1 np.2 hck
                            · rcases List.mem_cons.mp he with rfl | he
                              · simp [keyEntry] at hn
                              · rcases List.mem_cons.mp he with rfl | he
                                · simp only [cache_visit_length]; exact hcontKey n p hn
                                · simp only [cache_visit_length]; exact hs e (by simp [hst0, he]) n p hn
                          exact runR_cacheKeys H b₁.ops _ _ hpreOk hrb1
                        exact rop_exec_cacheKeys H (.ins true 1) _ _ 0 hs1Ok hinsExec
                      have hContLContains : (cL0.visit (contL.key.push kv)).1.contains (contL.key.push kv) = true :=
                        Cache.visit_in cL0 (contL.key.push kv) fun n p hp => by
                          have hcok := hCacheOkL contL (List.mem_cons_self ..)
                          cases hck : contL.key with
                          | none => simp [hck, CKey.push] at hp
                          | some np =>
                              simp only [hck, CKey.push, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
                              obtain ⟨rfl, _⟩ := hp; exact hcok np.1 np.2 hck
                      rw [runR_append H [.ins true 1] _ _ (Nat.le_refl _) hbs,
                        runR_append H [.ins true 1] _ _ (Nat.le_refl _) hbs]
                      have hmid := rBodies_runR (log := s.ckpts) H (b₂ :: bs)
                        { val := child1.val, strong := cont.strong, key := contL.key.push kv }
                        (keyEntry kv) contL st
                        (cL0.visit (contL.key.push kv)).1 s.reads (contL.key.push kv) (cont.key.push kv)
                        hContLContains (Or.inr rfl) hmaxle child1 cont c1 rfl hstr1 hck1
                      simp only [List.flatMap_cons] at hmid ⊢
                      cases h1 : runR H (b₂.ops ++ bs.flatMap RBody.ops)
                          ⟨{ val := child1.val, strong := cont.strong, key := contL.key.push kv } ::
                            keyEntry kv :: contL :: st, (cL0.visit (contL.key.push kv)).1, s.reads, s.ckpts⟩ with
                      | none =>
                          cases h2 : runR H (b₂.ops ++ bs.flatMap RBody.ops)
                              ⟨child1 :: keyEntry kv :: cont :: st, c1, s.reads, s.ckpts⟩ with
                          | none => simp
                          | some x => simp [h1, h2] at hmid
                      | some sL =>
                          cases h2 : runR H (b₂.ops ++ bs.flatMap RBody.ops)
                              ⟨child1 :: keyEntry kv :: cont :: st, c1, s.reads, s.ckpts⟩ with
                          | none => simp [h1, h2] at hmid
                          | some sR =>
                              rw [h1, h2] at hmid
                              rcases sL with ⟨_ | ⟨cLfin, _ | ⟨kLfin, _ | ⟨coLfin, stLfin⟩⟩⟩, caLfin, rdLfin, lgsL⟩ <;>
                                try contradiction
                              rcases sR with ⟨_ | ⟨cRfin, _ | ⟨kRfin, _ | ⟨coRfin, stRfin⟩⟩⟩, caRfin, rdRfin, lgsR⟩ <;>
                                try contradiction
                              obtain ⟨hvFin, hkLf, hcoLf, hstLf, hrdLf, hkRf, hcoRf, hstRf, hrdRf,
                                hsLfin, hsRfin, _, _, rfl, rfl⟩ := hmid
                              subst kLfin; subst coLfin; subst stLfin; subst rdLfin
                              subst kRfin; subst coRfin; subst stRfin; subst rdRfin
                              simp only [Option.bind_some]
                              have hiLenL : i < (es.set i child1.val).length := by simp [hiLen]
                              have hLfin : runR H [.ins true 1] ⟨cLfin :: keyEntry kv :: contL :: st, caLfin, s.reads, s.ckpts⟩ =
                                  some ⟨⟨.array ((es.set i child1.val).set i cLfin.val), cont.strong,
                                    (caLfin.keyFor (insCache (caLfin.get contL.key) kv (caLfin.get cLfin.key))).2⟩ :: st,
                                    (caLfin.keyFor (insCache (caLfin.get contL.key) kv (caLfin.get cLfin.key))).1, s.reads, s.ckpts⟩ := by
                                rw [runR_cons]
                                have hinsExec : ROp.exec H ⟨cLfin :: keyEntry kv :: contL :: st, caLfin, s.reads, s.ckpts⟩ (.ins true 1) =
                                    some (⟨⟨.array ((es.set i child1.val).set i cLfin.val), cont.strong,
                                      (caLfin.keyFor (insCache (caLfin.get contL.key) kv (caLfin.get cLfin.key))).2⟩ :: st,
                                      (caLfin.keyFor (insCache (caLfin.get contL.key) kv (caLfin.get cLfin.key))).1, s.reads, s.ckpts⟩, 0) := by
                                  have hins := exec_ins_gen H true 1 ⟨cLfin :: keyEntry kv :: contL :: st, caLfin, s.reads, s.ckpts⟩
                                  simp only [List.length_cons] at hins
                                  have h33 : ¬ (st.length + 1 + 1 + 1 < 2 * 1 + 1) := by omega
                                  simp only [h33, ite_false, VmState.pop, Option.bind_eq_bind, Option.bind_some,
                                    insLoop, keyEntry, SV.asCell, contL, hi, hiLenL, ite_true,
                                    Bool.not_true, Bool.and_false, strong_and_eq hsLfin] at hins
                                  exact hins
                                rw [hinsExec]
                                have h1m : ¬ (st.length + 1 > maxStackHeight) := by omega
                                simp [h1m, runR]
                              have hRfin : runR H [.ins true 1] ⟨cRfin :: keyEntry kv :: cont :: st, caRfin, s.reads, s.ckpts⟩ =
                                  some ⟨⟨.array (es.set i cRfin.val), cont.strong,
                                    (caRfin.keyFor (insCache (caRfin.get cont.key) kv (caRfin.get cRfin.key))).2⟩ :: st,
                                    (caRfin.keyFor (insCache (caRfin.get cont.key) kv (caRfin.get cRfin.key))).1, s.reads, s.ckpts⟩ := by
                                rw [runR_cons]
                                have hinsExec : ROp.exec H ⟨cRfin :: keyEntry kv :: cont :: st, caRfin, s.reads, s.ckpts⟩ (.ins true 1) =
                                    some (⟨⟨.array (es.set i cRfin.val), cont.strong,
                                      (caRfin.keyFor (insCache (caRfin.get cont.key) kv (caRfin.get cRfin.key))).2⟩ :: st,
                                      (caRfin.keyFor (insCache (caRfin.get cont.key) kv (caRfin.get cRfin.key))).1, s.reads, s.ckpts⟩, 0) := by
                                  have hins := exec_ins_gen H true 1 ⟨cRfin :: keyEntry kv :: cont :: st, caRfin, s.reads, s.ckpts⟩
                                  simp only [List.length_cons] at hins
                                  have h33 : ¬ (st.length + 1 + 1 + 1 < 2 * 1 + 1) := by omega
                                  simp only [h33, ite_false, VmState.pop, Option.bind_eq_bind, Option.bind_some,
                                    insLoop, keyEntry, SV.asCell, hcv, hi, hiLen, ite_true,
                                    Bool.not_true, Bool.and_false, strong_and_eq hsRfin] at hins
                                  exact hins
                                rw [hinsExec]
                                have h1m : ¬ (st.length + 1 > maxStackHeight) := by omega
                                simp [h1m, runR]
                              rw [hLfin, hRfin]
                              simp [VmState.er, Entry.er, hvFin, List.set_set]
    | map m =>
        have hi1 : idxOne s.cache cont kv false =
            some ((s.cache.visit (cont.key.push kv)).1,
              { val := (assocGet kv m).getD .null, strong := cont.strong, key := cont.key.push kv }) := by
          simp [idxOne, hcv]
        rw [hi1]
        by_cases hmax : st.length + 3 > maxStackHeight
        · simp [hmax]
        · simp only [hmax, ite_false, Option.bind_some]
          have hmaxle : st.length + 3 ≤ maxStackHeight := by omega
          cases hrb1 : runR H b₁.ops
              ⟨{ val := (assocGet kv m).getD .null, strong := cont.strong, key := cont.key.push kv } ::
                keyEntry kv :: cont :: st, (s.cache.visit (cont.key.push kv)).1, s.reads, s.ckpts⟩ with
          | none => simp
          | some s1 =>
              have hstep1 := rBody_step (log := s.ckpts) H b₁
                { val := (assocGet kv m).getD .null, strong := cont.strong, key := cont.key.push kv }
                (keyEntry kv) cont st (s.cache.visit (cont.key.push kv)).1
                s.reads (cont.key.push kv) (cont.key.push kv) hvisitContains (Or.inr rfl) hmaxle
                { val := (assocGet kv m).getD .null, strong := cont.strong, key := cont.key.push kv }
                cont (s.cache.visit (cont.key.push kv)).1 rfl (Or.inr rfl) hvisitContains
              rw [hrb1] at hstep1
              rcases s1 with ⟨_ | ⟨child1, _ | ⟨keyE1, _ | ⟨cont1, st1⟩⟩⟩, c1, reads1, lgs1⟩ <;>
                try contradiction
              obtain ⟨_, rfl, hco1, hst1, rfl, _, _, _, _, hstr1, _, hck1, _, rfl, _⟩ := hstep1
              subst cont1
              subst st1
              simp only [Option.bind_some]
              let cL0 := (c1.keyFor (insCache (c1.get cont.key) kv (c1.get child1.key))).1
              let contL : Entry := ⟨.map (assocSet kv child1.val m), cont.strong,
                (c1.keyFor (insCache (c1.get cont.key) kv (c1.get child1.key))).2⟩
              have hinsExec : ROp.exec H ⟨child1 :: keyEntry kv :: cont :: st, c1, s.reads, s.ckpts⟩ (.ins true 1) =
                  some (⟨contL :: st, cL0, s.reads, s.ckpts⟩, 0) := by
                have hins := exec_ins_gen H true 1 ⟨child1 :: keyEntry kv :: cont :: st, c1, s.reads, s.ckpts⟩
                simp only [List.length_cons] at hins
                have h33 : ¬ (st.length + 1 + 1 + 1 < 2 * 1 + 1) := by omega
                simp only [h33, ite_false, VmState.pop, Option.bind_eq_bind, Option.bind_some,
                  insLoop, keyEntry, SV.asCell, hcv, hck1, Bool.not_true, Bool.not_false,
                  Bool.and_false, Bool.and_true, ite_false,
                  strong_and_eq hstr1] at hins
                exact hins
              have hLins : runR H [.ins true 1] ⟨child1 :: keyEntry kv :: cont :: st, c1, s.reads, s.ckpts⟩ =
                  some ⟨contL :: st, cL0, s.reads, s.ckpts⟩ := by
                rw [runR_cons, hinsExec]
                have h1m : ¬ (st.length + 1 > maxStackHeight) := by omega
                simp [h1m, runR]
              rw [hLins, Option.bind_some]
              rw [List.append_assoc [.idx false true [.value kv]] ((b₂ :: bs).flatMap RBody.ops) [.ins true 1]]
              rw [runR_append H _ 1 [.idx false true [.value kv]] (Nat.le_refl _) jIdx]
              have hLidx : runR H [.idx false true [.value kv]] ⟨contL :: st, cL0, s.reads, s.ckpts⟩ =
                  some ⟨{ val := child1.val, strong := cont.strong, key := contL.key.push kv } ::
                    keyEntry kv :: contL :: st, (cL0.visit (contL.key.push kv)).1, s.reads, s.ckpts⟩ := by
                rw [runR_cons]
                have hx := exec_idx_gen H false true [kv] ⟨contL :: st, cL0, s.reads, s.ckpts⟩
                simp only [List.map_cons, List.map_nil] at hx
                rw [hx]
                simp only [VmState.pop, idxWalk, VmState.push, keyEntry, SV.asCell, idxOne,
                  contL, assocGet_set_self', Option.getD_some, Bool.false_and, Bool.false_eq_true,
                  ite_true, ite_false, Option.bind_eq_bind, Option.bind_some, Option.map_some,
                  Option.pure_def, Nat.not_lt_zero, List.drop_zero, List.length_cons]
                have h3m : ¬ (st.length + 1 + 1 + 1 > maxStackHeight) := by omega
                simp only [h3m, ite_false, runR]
              rw [hLidx, Option.bind_some]
              have hCacheOkL : CacheKeysOk ⟨contL :: st, cL0, s.reads, s.ckpts⟩ := by
                have hs1Ok : CacheKeysOk ⟨child1 :: keyEntry kv :: cont :: st, c1, s.reads, s.ckpts⟩ := by
                  have hpreOk : CacheKeysOk ⟨{ val := (assocGet kv m).getD .null, strong := cont.strong, key := cont.key.push kv } ::
                      keyEntry kv :: cont :: st, (s.cache.visit (cont.key.push kv)).1, s.reads, s.ckpts⟩ := by
                    intro e he n p hn
                    rcases List.mem_cons.mp he with rfl | he
                    · simp only [cache_visit_length]
                      cases hck : cont.key with
                      | none => simp [hck, CKey.push] at hn
                      | some np =>
                          simp only [hck, CKey.push, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hn
                          obtain ⟨rfl, _⟩ := hn; exact hcontKey np.1 np.2 hck
                    · rcases List.mem_cons.mp he with rfl | he
                      · simp [keyEntry] at hn
                      · rcases List.mem_cons.mp he with rfl | he
                        · simp only [cache_visit_length]; exact hcontKey n p hn
                        · simp only [cache_visit_length]; exact hs e (by simp [hst0, he]) n p hn
                  exact runR_cacheKeys H b₁.ops _ _ hpreOk hrb1
                exact rop_exec_cacheKeys H (.ins true 1) _ _ 0 hs1Ok hinsExec
              have hContLContains : (cL0.visit (contL.key.push kv)).1.contains (contL.key.push kv) = true :=
                Cache.visit_in cL0 (contL.key.push kv) fun n p hp => by
                  have hcok := hCacheOkL contL (List.mem_cons_self ..)
                  cases hck : contL.key with
                  | none => simp [hck, CKey.push] at hp
                  | some np =>
                      simp only [hck, CKey.push, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
                      obtain ⟨rfl, _⟩ := hp; exact hcok np.1 np.2 hck
              rw [runR_append H [.ins true 1] _ _ (Nat.le_refl _) hbs,
                runR_append H [.ins true 1] _ _ (Nat.le_refl _) hbs]
              have hmid := rBodies_runR (log := s.ckpts) H (b₂ :: bs)
                { val := child1.val, strong := cont.strong, key := contL.key.push kv }
                (keyEntry kv) contL st
                (cL0.visit (contL.key.push kv)).1 s.reads (contL.key.push kv) (cont.key.push kv)
                hContLContains (Or.inr rfl) hmaxle child1 cont c1 rfl hstr1 hck1
              simp only [List.flatMap_cons] at hmid ⊢
              cases h1 : runR H (b₂.ops ++ bs.flatMap RBody.ops)
                  ⟨{ val := child1.val, strong := cont.strong, key := contL.key.push kv } ::
                    keyEntry kv :: contL :: st, (cL0.visit (contL.key.push kv)).1, s.reads, s.ckpts⟩ with
              | none =>
                  cases h2 : runR H (b₂.ops ++ bs.flatMap RBody.ops)
                      ⟨child1 :: keyEntry kv :: cont :: st, c1, s.reads, s.ckpts⟩ with
                  | none => simp
                  | some x => simp [h1, h2] at hmid
              | some sL =>
                  cases h2 : runR H (b₂.ops ++ bs.flatMap RBody.ops)
                      ⟨child1 :: keyEntry kv :: cont :: st, c1, s.reads, s.ckpts⟩ with
                  | none => simp [h1, h2] at hmid
                  | some sR =>
                      rw [h1, h2] at hmid
                      rcases sL with ⟨_ | ⟨cLfin, _ | ⟨kLfin, _ | ⟨coLfin, stLfin⟩⟩⟩, caLfin, rdLfin, lgsL⟩ <;>
                        try contradiction
                      rcases sR with ⟨_ | ⟨cRfin, _ | ⟨kRfin, _ | ⟨coRfin, stRfin⟩⟩⟩, caRfin, rdRfin, lgsR⟩ <;>
                        try contradiction
                      obtain ⟨hvFin, hkLf, hcoLf, hstLf, hrdLf, hkRf, hcoRf, hstRf, hrdRf,
                        hsLfin, hsRfin, hcaL, hcaR, rfl, rfl⟩ := hmid
                      subst kLfin; subst coLfin; subst stLfin; subst rdLfin
                      subst kRfin; subst coRfin; subst stRfin; subst rdRfin
                      simp only [Option.bind_some]
                      have hLfin : runR H [.ins true 1] ⟨cLfin :: keyEntry kv :: contL :: st, caLfin, s.reads, s.ckpts⟩ =
                          some ⟨⟨.map (assocSet kv cLfin.val (assocSet kv child1.val m)), cont.strong,
                            (caLfin.keyFor (insCache (caLfin.get contL.key) kv (caLfin.get cLfin.key))).2⟩ :: st,
                            (caLfin.keyFor (insCache (caLfin.get contL.key) kv (caLfin.get cLfin.key))).1, s.reads, s.ckpts⟩ := by
                        rw [runR_cons]
                        have hinsExec : ROp.exec H ⟨cLfin :: keyEntry kv :: contL :: st, caLfin, s.reads, s.ckpts⟩ (.ins true 1) =
                            some (⟨⟨.map (assocSet kv cLfin.val (assocSet kv child1.val m)), cont.strong,
                              (caLfin.keyFor (insCache (caLfin.get contL.key) kv (caLfin.get cLfin.key))).2⟩ :: st,
                              (caLfin.keyFor (insCache (caLfin.get contL.key) kv (caLfin.get cLfin.key))).1, s.reads, s.ckpts⟩, 0) := by
                          have hins := exec_ins_gen H true 1 ⟨cLfin :: keyEntry kv :: contL :: st, caLfin, s.reads, s.ckpts⟩
                          simp only [List.length_cons] at hins
                          have h33 : ¬ (st.length + 1 + 1 + 1 < 2 * 1 + 1) := by omega
                          simp only [h33, ite_false, VmState.pop, Option.bind_eq_bind, Option.bind_some,
                            Option.map_some,
                            insLoop, keyEntry, SV.asCell, contL, hcaL, Bool.not_true, Bool.not_false,
                            Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false,
                            strong_and_eq hsLfin] at hins
                          exact hins
                        rw [hinsExec]
                        have h1m : ¬ (st.length + 1 > maxStackHeight) := by omega
                        simp [h1m, runR]
                      have hRfin : runR H [.ins true 1] ⟨cRfin :: keyEntry kv :: cont :: st, caRfin, s.reads, s.ckpts⟩ =
                          some ⟨⟨.map (assocSet kv cRfin.val m), cont.strong,
                            (caRfin.keyFor (insCache (caRfin.get cont.key) kv (caRfin.get cRfin.key))).2⟩ :: st,
                            (caRfin.keyFor (insCache (caRfin.get cont.key) kv (caRfin.get cRfin.key))).1, s.reads, s.ckpts⟩ := by
                        rw [runR_cons]
                        have hinsExec : ROp.exec H ⟨cRfin :: keyEntry kv :: cont :: st, caRfin, s.reads, s.ckpts⟩ (.ins true 1) =
                            some (⟨⟨.map (assocSet kv cRfin.val m), cont.strong,
                              (caRfin.keyFor (insCache (caRfin.get cont.key) kv (caRfin.get cRfin.key))).2⟩ :: st,
                              (caRfin.keyFor (insCache (caRfin.get cont.key) kv (caRfin.get cRfin.key))).1, s.reads, s.ckpts⟩, 0) := by
                          have hins := exec_ins_gen H true 1 ⟨cRfin :: keyEntry kv :: cont :: st, caRfin, s.reads, s.ckpts⟩
                          simp only [List.length_cons] at hins
                          have h33 : ¬ (st.length + 1 + 1 + 1 < 2 * 1 + 1) := by omega
                          simp only [h33, ite_false, VmState.pop, Option.bind_eq_bind, Option.bind_some,
                            Option.map_some,
                            insLoop, keyEntry, SV.asCell, hcv, hcaR, Bool.not_true, Bool.not_false,
                            Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false,
                            strong_and_eq hsRfin] at hins
                          exact hins
                        rw [hinsExec]
                        have h1m : ¬ (st.length + 1 > maxStackHeight) := by omega
                        simp [h1m, runR]
                      rw [hLfin, hRfin]
                      simp [VmState.er, Entry.er, hvFin, assocSet_assocSet]
    | bmt ht leaves =>
        cases hi : kv.toU64 with
        | none =>
            have hi0 : idxOne s.cache cont kv false = none := by simp [idxOne, hcv, hi]
            simp [hi0]
        | some i =>
            by_cases hbd : ht < 64 ∧ 2 ^ ht ≤ i
            · have hi0 : idxOne s.cache cont kv false = none := by simp [idxOne, hcv, hi, hbd]
              simp [hi0]
            · let childVal0 : SV := match assocGet i leaves with | some h => .cell (AV.ofHash h) | none => .null
              have hi1 : idxOne s.cache cont kv false =
                  some ((s.cache.visit (cont.key.push kv)).1,
                    { val := childVal0, strong := cont.strong, key := cont.key.push kv }) := by
                simp only [idxOne, hcv, hi, hbd, childVal0, Bool.false_and, Bool.false_eq_true, ite_false,
                  Option.bind_eq_bind, Option.bind_some, Option.pure_def]
                rfl
              rw [hi1]
              by_cases hmax : st.length + 3 > maxStackHeight
              · simp [hmax]
              · simp only [hmax, ite_false, Option.bind_some]
                have hmaxle : st.length + 3 ≤ maxStackHeight := by omega
                cases b₁ with
                | cellIns mk mv =>
                    have hcn : (∃ av, childVal0 = .cell av) ∨ childVal0 = .null := by
                      dsimp [childVal0]
                      cases assocGet i leaves with
                      | none => exact Or.inr rfl
                      | some _ => exact Or.inl ⟨_, rfl⟩
                    rw [rBody_cellIns_not_cell_null H mk mv
                      { val := childVal0, strong := cont.strong, key := cont.key.push kv }
                      (keyEntry kv) cont st (s.cache.visit (cont.key.push kv)).1 s.reads hcn]
                    simp
                | addi imm1 | subi imm1 =>
                    suffices hgen : ∀ (b₁' : RBody),
                        ((∃ imm, b₁' = .addi imm) ∨ (∃ imm, b₁' = .subi imm)) →
                        Option.map (fun x => x.er [])
                          (((runR H b₁'.ops
                              ⟨{ val := childVal0, strong := cont.strong, key := cont.key.push kv } ::
                                keyEntry kv :: cont :: st, (s.cache.visit (cont.key.push kv)).1, s.reads, s.ckpts⟩).bind
                              (runR H [.ins true 1])).bind
                            (runR H ([.idx false true [.value kv]] ++ (b₂ :: bs).flatMap RBody.ops ++ [.ins true 1]))) =
                        Option.map (fun x => x.er [])
                          ((runR H b₁'.ops
                              ⟨{ val := childVal0, strong := cont.strong, key := cont.key.push kv } ::
                                keyEntry kv :: cont :: st, (s.cache.visit (cont.key.push kv)).1, s.reads, s.ckpts⟩).bind
                            (runR H ((b₂ :: bs).flatMap RBody.ops ++ [.ins true 1]))) by
                      first
                      | exact hgen (.addi imm1) (Or.inl ⟨imm1, rfl⟩)
                      | exact hgen (.subi imm1) (Or.inr ⟨imm1, rfl⟩)
                    intro b₁' hb1_shape
                    cases hrb1 : runR H b₁'.ops
                        ⟨{ val := childVal0, strong := cont.strong, key := cont.key.push kv } ::
                          keyEntry kv :: cont :: st, (s.cache.visit (cont.key.push kv)).1, s.reads, s.ckpts⟩ with
                    | none => simp
                    | some s1 =>
                        have hstep1 := rBody_step (log := s.ckpts) H b₁'
                          { val := childVal0, strong := cont.strong, key := cont.key.push kv }
                          (keyEntry kv) cont st (s.cache.visit (cont.key.push kv)).1
                          s.reads (cont.key.push kv) (cont.key.push kv) hvisitContains (Or.inr rfl) hmaxle
                          { val := childVal0, strong := cont.strong, key := cont.key.push kv }
                          cont (s.cache.visit (cont.key.push kv)).1 rfl (Or.inr rfl) hvisitContains
                        rw [hrb1] at hstep1
                        obtain ⟨v₁, c1, hv1_64, rfl⟩ := rBody_u64_post H b₁' hb1_shape _ _ _ _ _ _ _ hrb1
                        have hck1 : c1.contains (cont.key.push kv) = true := by
                          rcases hstep1 with ⟨_, _, _, _, _, _, _, _, _, _, _, hck1, _⟩; exact hck1
                        simp only [Option.bind_some]
                        let cL0 := (c1.keyFor (insCache (c1.get cont.key) kv (c1.get none))).1
                        let contL : Entry := ⟨.bmt ht (assocSet i v₁ leaves), cont.strong,
                          (c1.keyFor (insCache (c1.get cont.key) kv (c1.get none))).2⟩
                        have hinsExec : ROp.exec H
                            ⟨{ val := .cell (AV.ofU64 v₁), strong := true, key := none } ::
                              keyEntry kv :: cont :: st, c1, s.reads, s.ckpts⟩ (.ins true 1) =
                            some (⟨contL :: st, cL0, s.reads, s.ckpts⟩, 0) := by
                          have hins := exec_ins_gen H true 1
                            ⟨{ val := .cell (AV.ofU64 v₁), strong := true, key := none } ::
                              keyEntry kv :: cont :: st, c1, s.reads, s.ckpts⟩
                          simp only [List.length_cons] at hins
                          have h33 : ¬ (st.length + 1 + 1 + 1 < 2 * 1 + 1) := by omega
                          simp only [h33, ite_false, VmState.pop, Option.bind_eq_bind, Option.bind_some,
                            Option.map_some, insLoop, keyEntry, SV.asCell, hcv, hck1, Bool.not_true,
                            Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false, hi, hbd,
                            toHash_ofU64 v₁ hv1_64, Bool.true_and] at hins
                          exact hins
                        have hLins : runR H [.ins true 1]
                            ⟨{ val := .cell (AV.ofU64 v₁), strong := true, key := none } ::
                              keyEntry kv :: cont :: st, c1, s.reads, s.ckpts⟩ =
                            some ⟨contL :: st, cL0, s.reads, s.ckpts⟩ := by
                          rw [runR_cons, hinsExec]
                          have h1m : ¬ (st.length + 1 > maxStackHeight) := by omega
                          simp [h1m, runR]
                        rw [hLins, Option.bind_some]
                        rw [List.append_assoc [.idx false true [.value kv]] ((b₂ :: bs).flatMap RBody.ops) [.ins true 1]]
                        rw [runR_append H _ 1 [.idx false true [.value kv]] (Nat.le_refl _) jIdx]
                        have hLidx : runR H [.idx false true [.value kv]] ⟨contL :: st, cL0, s.reads, s.ckpts⟩ =
                            some ⟨{ val := .cell (AV.ofHash v₁), strong := cont.strong, key := contL.key.push kv } ::
                              keyEntry kv :: contL :: st, (cL0.visit (contL.key.push kv)).1, s.reads, s.ckpts⟩ := by
                          rw [runR_cons]
                          have hx := exec_idx_gen H false true [kv] ⟨contL :: st, cL0, s.reads, s.ckpts⟩
                          simp only [List.map_cons, List.map_nil] at hx
                          rw [hx]
                          simp only [VmState.pop, idxWalk, VmState.push, keyEntry, SV.asCell, idxOne,
                            contL, hi, hbd, ite_true, ite_false, assocGet_set_self', Bool.false_and,
                            Bool.false_eq_true, Option.bind_eq_bind, Option.bind_some, Option.map_some,
                            Option.pure_def, Nat.not_lt_zero, List.drop_zero, List.length_cons]
                          have h3m : ¬ (st.length + 1 + 1 + 1 > maxStackHeight) := by omega
                          simp only [h3m, ite_false, runR]
                        rw [hLidx, Option.bind_some]
                        have hCacheOkL : CacheKeysOk ⟨contL :: st, cL0, s.reads, s.ckpts⟩ := by
                          have hs1Ok : CacheKeysOk ⟨{ val := .cell (AV.ofU64 v₁), strong := true, key := none } ::
                              keyEntry kv :: cont :: st, c1, s.reads, s.ckpts⟩ := by
                            have hpreOk : CacheKeysOk ⟨{ val := childVal0, strong := cont.strong, key := cont.key.push kv } ::
                                keyEntry kv :: cont :: st, (s.cache.visit (cont.key.push kv)).1, s.reads, s.ckpts⟩ := by
                              intro e he n p hn
                              rcases List.mem_cons.mp he with rfl | he
                              · simp only [cache_visit_length]
                                cases hck : cont.key with
                                | none => simp [hck, CKey.push] at hn
                                | some np =>
                                    simp only [hck, CKey.push, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hn
                                    obtain ⟨rfl, _⟩ := hn; exact hcontKey np.1 np.2 hck
                              · rcases List.mem_cons.mp he with rfl | he
                                · simp [keyEntry] at hn
                                · rcases List.mem_cons.mp he with rfl | he
                                  · simp only [cache_visit_length]; exact hcontKey n p hn
                                  · simp only [cache_visit_length]; exact hs e (by simp [hst0, he]) n p hn
                            exact runR_cacheKeys H _ _ _ hpreOk hrb1
                          exact rop_exec_cacheKeys H (.ins true 1) _ _ 0 hs1Ok hinsExec
                        have hContLContains : (cL0.visit (contL.key.push kv)).1.contains (contL.key.push kv) = true :=
                          Cache.visit_in cL0 (contL.key.push kv) fun n p hp => by
                            have hcok := hCacheOkL contL (List.mem_cons_self ..)
                            cases hck : contL.key with
                            | none => simp [hck, CKey.push] at hp
                            | some np =>
                                simp only [hck, CKey.push, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hp
                                obtain ⟨rfl, _⟩ := hp; exact hcok np.1 np.2 hck
                        simp only [List.flatMap_cons]
                        rw [List.append_assoc b₂.ops (bs.flatMap RBody.ops) [.ins true 1]]
                        rw [runR_append H _ _ b₂.ops (Nat.le_refl _) (rBody_jclosed b₂),
                          runR_append H _ _ b₂.ops (Nat.le_refl _) (rBody_jclosed b₂)]
                        cases b₂ with
                        | cellIns mk mv =>
                            rw [rBody_cellIns_not_cell_null H mk mv _ _ _ _ _ _ (Or.inl ⟨_, rfl⟩),
                              rBody_cellIns_not_cell_null H mk mv _ _ _ _ _ _ (Or.inl ⟨_, rfl⟩)]
                        | addi imm₂ | subi imm₂ =>
                            suffices hgen2 : ∀ (b₂' : RBody),
                                ((∃ imm, b₂' = .addi imm) ∨ (∃ imm, b₂' = .subi imm)) →
                                Option.map (fun x => x.er [])
                                  ((runR H b₂'.ops
                                      ⟨{ val := .cell (AV.ofHash v₁), strong := cont.strong, key := contL.key.push kv } ::
                                        keyEntry kv :: contL :: st, (cL0.visit (contL.key.push kv)).1, s.reads, s.ckpts⟩).bind
                                    (runR H (bs.flatMap RBody.ops ++ [.ins true 1]))) =
                                Option.map (fun x => x.er [])
                                  ((runR H b₂'.ops
                                      ⟨{ val := .cell (AV.ofU64 v₁), strong := true, key := none } ::
                                        keyEntry kv :: cont :: st, c1, s.reads, s.ckpts⟩).bind
                                    (runR H (bs.flatMap RBody.ops ++ [.ins true 1]))) by
                              first
                              | exact hgen2 (.addi imm₂) (Or.inl ⟨imm₂, rfl⟩)
                              | exact hgen2 (.subi imm₂) (Or.inr ⟨imm₂, rfl⟩)
                            intro b₂' hb2_shape
                            have h1n : ¬ (st.length + 1 + 1 + 1 < 1) := by omega
                            have h3n : ¬ (st.length + 1 + 1 + 1 > maxStackHeight) := by omega
                            have h_b2_eq :
                                match runR H b₂'.ops
                                    ⟨{ val := .cell (AV.ofHash v₁), strong := cont.strong, key := contL.key.push kv } ::
                                      keyEntry kv :: contL :: st, (cL0.visit (contL.key.push kv)).1, s.reads, s.ckpts⟩,
                                  runR H b₂'.ops
                                    ⟨{ val := .cell (AV.ofU64 v₁), strong := true, key := none } ::
                                      keyEntry kv :: cont :: st, c1, s.reads, s.ckpts⟩ with
                                | none, none => True
                                | some ⟨cL2 :: kL2 :: coL2 :: stL2, caL2, rdL2, lgL2⟩,
                                  some ⟨cR2 :: kR2 :: coR2 :: stR2, caR2, rdR2, lgR2⟩ =>
                                    cL2.val = cR2.val ∧ kL2 = keyEntry kv ∧ coL2 = contL ∧ stL2 = st ∧ rdL2 = s.reads ∧
                                    kR2 = keyEntry kv ∧ coR2 = cont ∧ stR2 = st ∧ rdR2 = s.reads ∧
                                    cL2.strong = true ∧ cR2.strong = true ∧
                                    caL2.contains (contL.key.push kv) = true ∧ caR2.contains (cont.key.push kv) = true ∧
                                    lgL2 = s.ckpts ∧ lgR2 = s.ckpts
                                | _, _ => False := by
                              rcases hb2_shape with ⟨imm₂, rfl⟩ | ⟨imm₂, rfl⟩
                              · simp only [RBody.ops, runR_cons, ROp.exec, ROp.stackReq, VmState.popU64,
                                  VmState.popCell, VmState.pop, VmState.pushNew, VmState.push,
                                  List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some,
                                  Option.pure_def, SV.asCell, toU64_ofHash v₁ hv1_64,
                                  toU64_ofU64 v₁ hv1_64, h1n, ite_false]
                                by_cases hc : v₁ + imm₂ < 2 ^ 64
                                · simp [hc, h3n, runR, hContLContains, hck1]
                                · simp [hc]
                              · simp only [RBody.ops, runR_cons, ROp.exec, ROp.stackReq, VmState.popU64,
                                  VmState.popCell, VmState.pop, VmState.pushNew, VmState.push,
                                  List.length_cons, List.length_nil, Option.bind_eq_bind, Option.bind_some,
                                  Option.pure_def, SV.asCell, toU64_ofHash v₁ hv1_64,
                                  toU64_ofU64 v₁ hv1_64, h1n, ite_false]
                                by_cases hc : imm₂ ≤ v₁
                                · simp [hc, h3n, runR, hContLContains, hck1]
                                · simp [hc]
                            cases h2L : runR H b₂'.ops
                                ⟨{ val := .cell (AV.ofHash v₁), strong := cont.strong, key := contL.key.push kv } ::
                                  keyEntry kv :: contL :: st, (cL0.visit (contL.key.push kv)).1, s.reads, s.ckpts⟩ with
                            | none =>
                                cases h2R : runR H b₂'.ops
                                    ⟨{ val := .cell (AV.ofU64 v₁), strong := true, key := none } ::
                                      keyEntry kv :: cont :: st, c1, s.reads, s.ckpts⟩ with
                                | none => simp
                                | some x => simp [h2L, h2R] at h_b2_eq
                            | some s2L =>
                                cases h2R : runR H b₂'.ops
                                    ⟨{ val := .cell (AV.ofU64 v₁), strong := true, key := none } ::
                                      keyEntry kv :: cont :: st, c1, s.reads, s.ckpts⟩ with
                                | none => simp [h2L, h2R] at h_b2_eq
                                | some s2R =>
                                    rw [h2L, h2R] at h_b2_eq
                                    rcases s2L with ⟨_ | ⟨cL2, _ | ⟨kL2, _ | ⟨coL2, stL2⟩⟩⟩, caL2, rdL2, lgs2L⟩ <;> try contradiction
                                    rcases s2R with ⟨_ | ⟨cR2, _ | ⟨kR2, _ | ⟨coR2, stR2⟩⟩⟩, caR2, rdR2, lgs2R⟩ <;> try contradiction
                                    obtain ⟨hv2, hkL2, hcoL2, hstL2, hrdL2, hkR2, hcoR2, hstR2, hrdR2,
                                      hsL2, hsR2, hcaL2, hcaR2, rfl, rfl⟩ := h_b2_eq
                                    subst kL2; subst coL2; subst stL2; subst rdL2
                                    subst kR2; subst coR2; subst stR2; subst rdR2
                                    simp only [Option.bind_some]
                                    rw [runR_append H [.ins true 1] _ _ (Nat.le_refl _) (rBodies_jclosed bs),
                                      runR_append H [.ins true 1] _ _ (Nat.le_refl _) (rBodies_jclosed bs)]
                                    have hmid := rBodies_runR (log := s.ckpts) H bs cL2 (keyEntry kv) contL st caL2 s.reads
                                      (contL.key.push kv) (cont.key.push kv) hcaL2 (Or.inl hsL2) hmaxle
                                      cR2 cont caR2 hv2.symm (Or.inl hsR2) hcaR2
                                    cases hLbs : runR H (bs.flatMap RBody.ops) ⟨cL2 :: keyEntry kv :: contL :: st, caL2, s.reads, s.ckpts⟩ with
                                    | none =>
                                        cases hRbs : runR H (bs.flatMap RBody.ops) ⟨cR2 :: keyEntry kv :: cont :: st, caR2, s.reads, s.ckpts⟩ with
                                        | none => simp
                                        | some x => simp [hLbs, hRbs] at hmid
                                    | some sL =>
                                        cases hRbs : runR H (bs.flatMap RBody.ops) ⟨cR2 :: keyEntry kv :: cont :: st, caR2, s.reads, s.ckpts⟩ with
                                        | none => simp [hLbs, hRbs] at hmid
                                        | some sR =>
                                            rw [hLbs, hRbs] at hmid
                                            rcases sL with ⟨_ | ⟨cLfin, _ | ⟨kLfin, _ | ⟨coLfin, stLfin⟩⟩⟩, caLfin, rdLfin, lgsL⟩ <;>
                                              try contradiction
                                            rcases sR with ⟨_ | ⟨cRfin, _ | ⟨kRfin, _ | ⟨coRfin, stRfin⟩⟩⟩, caRfin, rdRfin, lgsR⟩ <;>
                                              try contradiction
                                            obtain ⟨hvFin, hkLf, hcoLf, hstLf, hrdLf, hkRf, hcoRf, hstRf, hrdRf,
                                              hsLfin, hsRfin, hcaL, hcaR, rfl, rfl⟩ := hmid
                                            subst kLfin; subst coLfin; subst stLfin; subst rdLfin
                                            subst kRfin; subst coRfin; subst stRfin; subst rdRfin
                                            simp only [Option.bind_some]
                                            have hinsL : ROp.exec H ⟨cLfin :: keyEntry kv :: contL :: st, caLfin, s.reads, s.ckpts⟩ (.ins true 1) =
                                                ((cLfin.val.asCell.bind fun cv => cv.toHash.map fun hash =>
                                                  (⟨.bmt ht (assocSet i hash (assocSet i v₁ leaves)), cont.strong,
                                                    (caLfin.keyFor (insCache (caLfin.get contL.key) kv (caLfin.get cLfin.key))).2⟩ :: st,
                                                   (caLfin.keyFor (insCache (caLfin.get contL.key) kv (caLfin.get cLfin.key))).1, s.reads)).map
                                                  fun (st', c', rd') => (⟨st', c', rd', s.ckpts⟩, 0)) := by
                                              have hins := exec_ins_gen H true 1 ⟨cLfin :: keyEntry kv :: contL :: st, caLfin, s.reads, s.ckpts⟩
                                              simp only [List.length_cons] at hins
                                              have h33 : ¬ (st.length + 1 + 1 + 1 < 2 * 1 + 1) := by omega
                                              simp only [h33, ite_false, VmState.pop, Option.bind_eq_bind, Option.bind_some,
                                                insLoop, keyEntry, SV.asCell, contL, hcaL, Bool.not_true, Bool.not_false,
                                                Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, hi, hbd] at hins
                                              dsimp only [keyEntry, contL]
                                              rw [hins]
                                              cases hcc : cLfin.val.asCell with
                                              | none =>
                                                  simp only [SV.asCell] at hcc
                                                  simp [hcc]
                                              | some cv =>
                                                  simp only [SV.asCell] at hcc
                                                  simp only [hcc, Option.bind_some]
                                                  cases hhh : cv.toHash with
                                                  | none => simp
                                                  | some hash => rw [strong_and_eq hsLfin]; simp [contL]
                                            have hinsR : ROp.exec H ⟨cRfin :: keyEntry kv :: cont :: st, caRfin, s.reads, s.ckpts⟩ (.ins true 1) =
                                                ((cLfin.val.asCell.bind fun cv => cv.toHash.map fun hash =>
                                                  (⟨.bmt ht (assocSet i hash leaves), cont.strong,
                                                    (caRfin.keyFor (insCache (caRfin.get cont.key) kv (caRfin.get cRfin.key))).2⟩ :: st,
                                                   (caRfin.keyFor (insCache (caRfin.get cont.key) kv (caRfin.get cRfin.key))).1, s.reads)).map
                                                  fun (st', c', rd') => (⟨st', c', rd', s.ckpts⟩, 0)) := by
                                              have hins := exec_ins_gen H true 1 ⟨cRfin :: keyEntry kv :: cont :: st, caRfin, s.reads, s.ckpts⟩
                                              simp only [List.length_cons] at hins
                                              have h33 : ¬ (st.length + 1 + 1 + 1 < 2 * 1 + 1) := by omega
                                              simp only [h33, ite_false, VmState.pop, Option.bind_eq_bind, Option.bind_some,
                                                insLoop, keyEntry, SV.asCell, hcv, hcaR, Bool.not_true, Bool.not_false,
                                                Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, hi, hbd,
                                                ← hvFin] at hins
                                              dsimp only [keyEntry]
                                              rw [hins]
                                              cases hcc : cLfin.val.asCell with
                                              | none =>
                                                  simp only [SV.asCell] at hcc
                                                  simp [hcc]
                                              | some cv =>
                                                  simp only [SV.asCell] at hcc
                                                  simp only [hcc, Option.bind_some]
                                                  cases hhh : cv.toHash with
                                                  | none => simp
                                                  | some hash => rw [strong_and_eq hsRfin]; simp
                                            rw [runR_cons, runR_cons, hinsL, hinsR]
                                            cases hcc : cLfin.val.asCell with
                                            | none => simp
                                            | some cv =>
                                                simp only [Option.bind_some]
                                                cases hhh : cv.toHash with
                                                | none => simp
                                                | some hash =>
                                                    simp only [Option.map_some, Option.bind_some,
                                                      List.length_cons, Nat.not_lt_zero, List.drop_zero, ite_false]
                                                    have h1m : ¬ (st.length + 1 > maxStackHeight) := by omega
                                                    simp [h1m, runR, VmState.er, Entry.er, assocSet_assocSet]

private theorem batchChain_runR (H : Hooks) (kv : AV) (b₁ : RBody) :
    ∀ (b₂ : RBody) (bs : List RBody) (s : VmState), CacheKeysOk s →
      (runR H (((b₁ :: b₂ :: bs).flatMap fun b => [.idx false true [.value kv]] ++ b.ops ++ [.ins true 1])) s).map
          (·.er []) =
        (runR H ([.idx false true [.value kv]] ++ b₁.ops ++ (b₂ :: bs).flatMap RBody.ops ++ [.ins true 1]) s).map
          (·.er [])
  | b₂, [], s, hs => by
      have hm := merge_one_onto_chain H kv b₁ b₂ [] s hs
      simpa [List.flatMap_cons, List.flatMap_nil, List.append_assoc] using hm
  | b₂, b₃ :: bs, s, hs => by
      have j1 : jclosed ([.idx false true [.value kv]] ++ b₁.ops ++ [.ins true 1]) := by
        apply jclosed_of_zero_skip
        intro r hr
        rcases List.mem_append.mp hr with hr | hr
        · rcases List.mem_append.mp hr with hr | hr
          · simp at hr; subst hr; rfl
          · cases b₁ <;> simp [RBody.ops] at hr <;> rcases hr with rfl | rfl | rfl <;> rfl
        · simp at hr; subst hr; rfl
      have hflat : ((b₁ :: b₂ :: b₃ :: bs).flatMap fun b => [.idx false true [.value kv]] ++ b.ops ++ [.ins true 1]) =
          ([.idx false true [.value kv]] ++ b₁.ops ++ [.ins true 1]) ++
            ((b₂ :: b₃ :: bs).flatMap fun b => [.idx false true [.value kv]] ++ b.ops ++ [.ins true 1]) := by
        simp [List.flatMap_cons, List.append_assoc]
      have hm := merge_one_onto_chain H kv b₁ b₂ (b₃ :: bs) s hs
      rw [hflat, runR_append H _ 10000 _ (by cases b₁ <;> simp [RBody.ops]) j1,
        ← hm, runR_append H _ 10000 _ (by cases b₁ <;> simp [RBody.ops]) j1]
      cases h0 : runR H ([.idx false true [.value kv]] ++ b₁.ops ++ [.ins true 1]) s with
      | none => rfl
      | some s1 =>
          simp only [Option.bind_some]
          exact batchChain_runR H kv b₂ b₃ bs s1 (runR_cacheKeys H _ s s1 hs h0)

/-! ## Connecting `batchOps` to `Exec.request`, `ledgerGroups`, `ledgerOracle` -/

private theorem matchHead_spec {ops : List (Op Expr)} {k : Aligned Expr} {b rest : List (Op Expr)}
    (h : matchHead ops = some (k, b, rest)) :
    ∃ eb : EBody, isConstKey k = true ∧ b = eb.ops ∧
      ops = [.idx false true [k]] ++ eb.ops ++ [.ins true 1] ++ rest := by
  unfold matchHead at h
  split at h
  · split at h <;> simp at h
    rename_i k0 e rest0 hc
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨.addi e, hc, rfl, rfl⟩
  · split at h <;> simp at h
    rename_i k0 e rest0 hc
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨.subi e, hc, rfl, rfl⟩
  · split at h <;> simp at h
    rename_i k0 mk mv rest0 hc
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨.cellIns mk mv, hc, rfl, rfl⟩
  · simp at h

private theorem peelSame_spec (k : Aligned Expr) :
    ∀ (fuel : Nat) (ops : List (Op Expr)) {n : Nat} {bs tail : List (Op Expr)},
      peelSame k fuel ops = (n, bs, tail) →
      ∃ ebs : List EBody, ebs.length = n ∧ bs = ebs.flatMap EBody.ops ∧
        ops = (ebs.flatMap fun eb => [.idx false true [k]] ++ eb.ops ++ [.ins true 1]) ++ tail
  | 0, ops, n, bs, tail, h => by
      simp only [peelSame, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨[], rfl, rfl, rfl⟩
  | fuel + 1, ops, n, bs, tail, h => by
      simp only [peelSame] at h
      cases hm : matchHead ops with
      | none =>
          simp only [hm, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          exact ⟨[], rfl, rfl, rfl⟩
      | some p0 =>
          rcases p0 with ⟨k', b, rest⟩
          simp only [hm] at h
          by_cases ha : alignedSame k k' = true
          · simp only [ha, ite_true] at h
            have hkeq : k = k' := alignedSame_eq ha
            subst hkeq
            obtain ⟨eb, _, rfl, hops⟩ := matchHead_spec hm
            rcases hps : peelSame k fuel rest with ⟨m, bs', tail'⟩
            simp only [hps, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            obtain ⟨ebs, hlen, hbs, hrest⟩ := peelSame_spec k fuel rest hps
            refine ⟨eb :: ebs, by simp [hlen], by simp [hbs, List.flatMap_cons], ?_⟩
            rw [hops, hrest]
            simp [List.flatMap_cons, List.append_assoc]
          · simp only [ha, Bool.false_eq_true, ite_false, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            exact ⟨[], rfl, rfl, rfl⟩

private theorem isConst_vals_mapM (p : Prims) (env : Env) :
    ∀ (es : List Expr) (vs : List Fr),
      es.all (fun e => match e with | .const _ => true | _ => false) = true →
      es.mapM (fun | .const c => some (Fr.ofInt c) | _ => none) = some vs →
      es.mapM (Expr.eval p env) = some vs
  | [], vs, _, h => by simp at h; subst h; rfl
  | .const c :: es, vs, ha, h => by
      simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_some] at h ⊢
      obtain ⟨vs', hv, hvs⟩ := bind_some_elim h
      simp only [Option.pure_def, Option.some.injEq] at hvs; cases hvs
      simp only [List.all_cons, Bool.true_and] at ha
      simp only [Expr.eval_const, isConst_vals_mapM p env es vs' ha hv, Option.bind_some, Option.pure_def]
  | .zop _ _ :: _, _, ha, _ | .var _ :: _, _, ha, _ | .add _ _ :: _, _, ha, _ | .mul _ _ :: _, _, ha, _
  | .neg _ :: _, _, ha, _ | .lt _ _ _ :: _, _, ha, _ | .eq _ _ :: _, _, ha, _
  | .select _ _ _ :: _, _, ha, _ | .hash _ :: _, _, ha, _ | .phash _ _ _ :: _, _, ha, _
  | .divmod _ _ _ :: _, _, ha, _ | .disclose _ :: _, _, ha, _ | .invalid _ :: _, _, ha, _ => by
      simp at ha

private theorem isConst_evalList_const (p : Prims) (env : Env) :
    ∀ es : List Expr, es.all (fun e => match e with | .const _ => true | _ => false) = true →
      (Expr.evalList p env es).isSome = true
  | [] => fun _ => by rw [Damp.Ledger.evalList_eq_mapM]; rfl
  | .const _ :: es => fun h => by
      rw [Damp.Ledger.evalList_eq_mapM]
      simp only [List.all_cons, Bool.true_and] at h
      have ih := isConst_evalList_const p env es h
      rw [Damp.Ledger.evalList_eq_mapM] at ih
      obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp ih
      simp [List.mapM_cons, Expr.eval_const, hys]
  | .zop _ _ :: _ => fun h => by simp at h
  | .var _ :: _ => fun h => by simp at h
  | .add _ _ :: _ => fun h => by simp at h
  | .mul _ _ :: _ => fun h => by simp at h
  | .neg _ :: _ => fun h => by simp at h
  | .lt _ _ _ :: _ => fun h => by simp at h
  | .eq _ _ :: _ => fun h => by simp at h
  | .select _ _ _ :: _ => fun h => by simp at h
  | .hash _ :: _ => fun h => by simp at h
  | .phash _ _ _ :: _ => fun h => by simp at h
  | .divmod _ _ _ :: _ => fun h => by simp at h
  | .disclose _ :: _ => fun h => by simp at h
  | .invalid _ :: _ => fun h => by simp at h

private theorem isConst_varsList :
    ∀ es : List Expr, es.all (fun e => match e with | .const _ => true | _ => false) = true →
      Expr.varsList es = []
  | [] => fun _ => rfl
  | .const _ :: es => fun h => by
      simp only [List.all_cons, Bool.true_and] at h
      simp only [Expr.varsList, Expr.vars, List.nil_append]
      exact isConst_varsList es h
  | .zop _ _ :: _ => fun h => by simp at h
  | .var _ :: _ => fun h => by simp at h
  | .add _ _ :: _ => fun h => by simp at h
  | .mul _ _ :: _ => fun h => by simp at h
  | .neg _ :: _ => fun h => by simp at h
  | .lt _ _ _ :: _ => fun h => by simp at h
  | .eq _ _ :: _ => fun h => by simp at h
  | .select _ _ _ :: _ => fun h => by simp at h
  | .hash _ :: _ => fun h => by simp at h
  | .phash _ _ _ :: _ => fun h => by simp at h
  | .divmod _ _ _ :: _ => fun h => by simp at h
  | .disclose _ :: _ => fun h => by simp at h
  | .invalid _ :: _ => fun h => by simp at h

private theorem isConstKey_spec (p : Prims) (env : Env) {k : Aligned Expr} (hk : isConstKey k = true) :
    ∃ (ak : Aligned Fr) (kv : AV),
      k.mapM (Expr.eval p env) = some ak ∧
      AV.ofAligned ak = some kv ∧
      (Exec.request p env [.idx false true [k]]).isSome = true ∧
      ((Exec.request p env [.idx false true [k]]).bind (List.mapM Op.toR) = some [.idx false true [.value kv]]) ∧
      (ledgerGroups p env true [.idx false true [k]]).isSome = true ∧
      (ledgerGroups p env false [.idx false true [k]]).isSome = true ∧
      Expr.varsList ((Op.idx false true [k]).blank.encode Expr.const) = [] := by
  simp only [isConstKey, Bool.and_eq_true, Option.isSome_iff_exists] at hk
  obtain ⟨ha, kv, hca⟩ := hk
  unfold constAV at hca
  obtain ⟨vs, hvs, hav⟩ := bind_some_elim hca
  have hisConst : k.vals.all (fun e => match e with | .const _ => true | _ => false) = true := by
    rw [List.all_eq_true] at ha ⊢
    intro e he
    have := ha e he
    cases e <;> simp [Expr.isConst] at this ⊢
  have hm : k.vals.mapM (Expr.eval p env) = some vs := isConst_vals_mapM p env k.vals vs hisConst hvs
  have hak : k.mapM (Expr.eval p env) = some ⟨k.align, vs⟩ := by simp [Aligned.mapM, hm]
  have hreq : Exec.request p env [.idx false true [k]] = some [.idx false true [⟨k.align, vs⟩]] := by
    simp [Exec.request, Op.mapM, hak, Exec.blank]
  have htor : Op.toR (.idx false true [⟨k.align, vs⟩]) = some (.idx false true [.value kv]) := by
    simp [Op.toR, hav]
  have henc_const : (((Op.idx false true [k]).encode Expr.const).all fun e => match e with | .const _ => true | _ => false) = true := by
    simp only [Op.encode, Aligned.encode, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.all_cons, List.all_append, Bool.true_and, Bool.and_eq_true]
    exact ⟨by simp [List.all_eq_true], hisConst⟩
  have hlg : ∀ act, (ledgerGroups p env act [.idx false true [k]]).isSome = true := by
    intro act
    simp only [ledgerGroups, Option.bind_eq_bind]
    have his := isConst_evalList_const p env _ henc_const
    obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.mp his
    simp [hys]
  refine ⟨⟨k.align, vs⟩, kv, hak, hav, by simp [hreq], by simp [hreq, htor], hlg true, hlg false, ?_⟩
  simpa [Op.blank] using isConst_varsList _ henc_const

private theorem ins_const_spec (p : Prims) (env : Env) :
    Exec.request p env [.ins true 1] = some [.ins true 1] ∧
    (some [.ins true 1] : Option (List (Op Fr))).bind (List.mapM Op.toR) = some [.ins true 1] ∧
    (ledgerGroups p env true [.ins true 1]).isSome = true ∧
    (ledgerGroups p env false [.ins true 1]).isSome = true ∧
    Expr.varsList ((Op.ins true 1).blank.encode Expr.const) = [] := by
  refine ⟨rfl, rfl, ?_, ?_, rfl⟩
  all_goals simp [ledgerGroups, Op.encode, Expr.evalList, Expr.eval_const]

theorem request_append_map_toR (p : Prims) (env : Env) (a b : List (Op Expr)) :
    (Exec.request p env (a ++ b)).bind (List.mapM Op.toR) =
      ((Exec.request p env a).bind (List.mapM Op.toR)).bind fun ra =>
        ((Exec.request p env b).bind (List.mapM Op.toR)).map (ra ++ ·) := by
  rw [lm_request_append p env a b]
  cases Exec.request p env a with
  | none => rfl
  | some reqa =>
      simp only [Option.bind_some]
      cases Exec.request p env b with
      | none => simp
      | some reqb =>
          simp only [Option.map_some, Option.bind_some, List.mapM_append, Option.bind_eq_bind]
          cases reqa.mapM Op.toR <;> cases reqb.mapM Op.toR <;> simp

theorem popeqAligns_append (a b : List (Op Fr)) :
    popeqAligns (a ++ b) = popeqAligns a ++ popeqAligns b := by
  induction a with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [popeqAligns, ih]

private theorem op_blank_popeq_iff (f : Expr → Option Fr) (op : Op Expr) (op' : Op Fr)
    (h : op.mapM f = some op') (c : Bool) (a : List Zkir.AlignAtom) (r : List Fr) :
    Exec.blank op' = .popeq c a r → ∃ r0, op = .popeq c a r0 := by
  intro hb
  cases op with
  | popeq c0 a0 r0 =>
      simp only [Op.mapM, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨_, _, h1⟩ := bind_some_elim h
      simp only [Option.some.injEq] at h1; subst h1
      simp only [Exec.blank, Op.popeq.injEq] at hb
      obtain ⟨rfl, rfl, _⟩ := hb
      exact ⟨r0, rfl⟩
  | addi _ | subi _ | push _ _ | idx _ _ _ | pushState _ _ | idxStack _ =>
      simp only [Op.mapM, Option.bind_eq_bind, Option.pure_def] at h
      obtain ⟨_, _, h1⟩ := bind_some_elim h
      simp only [Option.some.injEq] at h1; subst h1
      cases hb
  | lt | eq | type | size | and | or | neg | log | root | pop | add | sub
  | member | ckpt | pushNull _ | rem _ | dup _ | swap _ | ins _ _
  | branch _ | jmp _ | concat _ | concatCached _ =>
      simp only [Op.mapM, Option.pure_def, Option.some.injEq] at h; subst h; cases hb

private theorem popeqAligns_nil_of_no_popeq (p : Prims) (env : Env) :
    ∀ {ops : List (Op Expr)} {req : List (Op Fr)},
      (∀ op ∈ ops, ∀ c a r, op ≠ .popeq c a r) →
      Exec.request p env ops = some req →
      popeqAligns req = []
  | [], _, _, h => by simp [Exec.request] at h; subst h; rfl
  | op :: ops, req, hnp, h => by
      simp only [Exec.request, Option.bind_eq_bind] at h
      obtain ⟨op', hm, hb⟩ := bind_some_elim h
      obtain ⟨reqRest, hr, heq⟩ := bind_some_elim hb
      simp only [Option.pure_def, Option.some.injEq] at heq; subst heq
      have h1 : ∀ c a r, Exec.blank op' ≠ .popeq c a r := by
        intro c a r hbad
        obtain ⟨r0, rfl⟩ := op_blank_popeq_iff (Expr.eval p env) op op' hm c a r hbad
        exact hnp (.popeq c a r0) (List.mem_cons_self ..) c a r0 rfl
      have ih := popeqAligns_nil_of_no_popeq p env (fun x hx => hnp x (List.mem_cons_of_mem _ hx)) hr
      cases hb : Exec.blank op' <;> simp only [popeqAligns, ih]
      exact absurd hb (h1 _ _ _)

/-! ## General `ruleCTailSafe` equivalence across equal `er []` VM states -/

private theorem option_mapM_length {α β : Type} (f : α → Option β) :
    ∀ {l : List α} {l' : List β}, l.mapM f = some l' → l'.length = l.length
  | [], _, h => by simp at h; subst h; rfl
  | _ :: _, _, h => by
      simp only [List.mapM_cons, Option.bind_eq_bind] at h
      obtain ⟨_, _, h1⟩ := bind_some_elim h
      obtain ⟨_, h2, h3⟩ := bind_some_elim h1
      simp only [Option.pure_def, Option.some.injEq] at h3
      subst h3
      simp [option_mapM_length f h2]

theorem assocSet_get_same {κ ν : Type} [DecidableEq κ] (k : κ) (v : ν) :
    ∀ m : List (κ × ν), assocGet k (assocSet k v m) = some v
  | [] => by simp [assocSet, assocGet]
  | (k', _) :: rest => by
      simp only [assocSet]
      by_cases h : k' = k
      · subst h; simp [assocGet]
      · simp [h, assocGet, assocSet_get_same k v rest]

theorem assocSet_get_ne {κ ν : Type} [DecidableEq κ] {k k' : κ} (hne : k' ≠ k) (v : ν) :
    ∀ m : List (κ × ν), assocGet k (assocSet k' v m) = assocGet k m
  | [] => by simp [assocSet, assocGet, hne]
  | (a, _) :: rest => by
      simp only [assocSet]
      by_cases h : a = k'
      · subst h; simp [assocGet, hne]
      · simp only [h, ite_false, assocGet]
        split <;> simp_all [assocSet_get_ne hne v rest]

theorem assocSet_of_assocGet {κ ν : Type} [DecidableEq κ] {k : κ} {v : ν} :
    ∀ {m : List (κ × ν)}, assocGet k m = some v → assocSet k v m = m
  | [], h => by simp [assocGet] at h
  | (_, _) :: rest, h => by
      simp only [assocGet] at h
      simp only [assocSet]
      split at h
      · next heq => subst heq; cases h; simp
      · next hne => simp [hne, assocSet_of_assocGet h]

theorem cache_visit_contains_of_ok (c : Cache) (k : CKey)
    (hk : ∀ n p, k = some (n, p) → n < c.length) :
    (c.visit k).1.contains k = true := by
  cases k with
  | none => rfl
  | some np =>
      rcases np with ⟨n, p⟩
      have hlen : n < c.length := hk n p rfl
      have hget : ∃ t, c[n]? = some t := Option.isSome_iff_exists.mp (by simp [hlen])
      rcases hget with ⟨t, ht⟩
      simp only [Cache.visit, Cache.contains, ht, list_set_getElem?, hlen, and_self, ite_true]
      have hct : ∀ t0 : CTree, ∀ p0 : List AV, (t0.visit p0).1.contains p0 = true := by
        intro t0 p0
        induction p0 generalizing t0 with
        | nil => cases t0 <;> simp [CTree.visit, CTree.contains]
        | cons a as ih =>
            cases t0 with
            | full => simp [CTree.visit, CTree.contains]
            | part cs =>
                simp only [CTree.visit]
                cases assocGet a cs <;> simp [CTree.contains, assocSet_get_same, ih]
      exact hct t p

theorem cache_keyFor_lt (c : Cache) (t : CTree) {n : Nat} {p : List AV}
    (h : (c.keyFor t).2 = some (n, p)) : n < (c.keyFor t).1.length := by
  cases t <;> simp only [Cache.keyFor] at h ⊢
  · simp at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, _⟩ := h; simp

private theorem idxOne_match (c : Cache) (e : Entry) (kv : AV) :
    idxOne c e kv false =
      (match e.val with
       | .array es => kv.toU8.bind fun i => es[i]?
       | .map m => some ((assocGet kv m).getD .null)
       | .bmt h leaves => kv.toU64.bind fun i =>
           if h < 64 ∧ 2 ^ h ≤ i then none
           else some (match assocGet i leaves with | some hash => .cell (AV.ofHash hash) | none => .null)
       | _ => none).bind fun res =>
         some ((c.visit (e.key.push kv)).1, ({ val := res, strong := e.strong, key := e.key.push kv } : Entry)) := by
  cases h : e.val with
  | null | cell _ => simp [idxOne, h]
  | array es =>
      simp only [idxOne, h, Option.bind_eq_bind]
      cases kv.toU8 <;> simp [Option.pure_def]
  | map m => simp [idxOne, h]
  | bmt h0 leaves =>
      simp only [idxOne, h, Option.bind_eq_bind]
      cases kv.toU64 with
      | none => simp
      | some i =>
          by_cases hbd : h0 < 64 ∧ 2 ^ h0 ≤ i <;> simp [hbd]
          cases assocGet i leaves <;> rfl

theorem isSimpleChildBody_noJumps : ∀ ops : List (Op Expr),
    isSimpleChildBody ops = true → noJumps ops = true := by
  intro ops h
  unfold isSimpleChildBody at h
  split at h <;> simp_all [noJumps]

theorem ruleCTailSafe_noJumps : ∀ ops : List (Op Expr),
    ruleCTailSafe ops = true → noJumps ops = true := by
  intro ops h
  fun_cases ruleCTailSafe ops with
  | case1 => rfl
  | case2 k' op1 rest =>
      simp only [ruleCTailSafe, Bool.and_eq_true] at h
      have hcb := isSimpleChildBody_noJumps [op1] h.1
      have htail := ruleCTailSafe_noJumps rest h.2
      simp only [noJumps, List.all_cons, Bool.and_eq_true] at hcb ⊢
      exact ⟨trivial, hcb.1, trivial, htail⟩
  | case3 k' op1 op2 op3 rest =>
      simp only [ruleCTailSafe, Bool.and_eq_true] at h
      have hcb := isSimpleChildBody_noJumps [op1, op2, op3] h.1
      have htail := ruleCTailSafe_noJumps rest h.2
      simp only [noJumps, List.all_cons, Bool.and_eq_true] at hcb ⊢
      exact ⟨trivial, hcb.1, hcb.2.1, hcb.2.2.1, trivial, htail⟩
  | case4 op rest =>
      simp only [ruleCTailSafe, Bool.and_eq_true] at h
      have h1 := h.1
      have htail := ruleCTailSafe_noJumps rest h.2
      cases op <;> simp only [opCacheSafe] at h1 <;>
        first | contradiction | (simp only [noJumps, List.all_cons, Bool.and_eq_true]; exact ⟨trivial, htail⟩)

private inductive SimpleChildR
  | addi (imm : Nat)
  | subi (imm : Nat)
  | cellIns (mk mv : AV)

private def SimpleChildR.ops : SimpleChildR → List ROp
  | .addi imm => [.addi imm]
  | .subi imm => [.subi imm]
  | .cellIns mk mv => [.push false (.cell mk), .push true (.cell mv), .ins false 1]

private theorem simpleChild_req {p : Prims} {env : Env} (ops : List (Op Expr))
    (hs : isSimpleChildBody ops = true) (req : List (Op Fr)) (rops : List ROp)
    (hreq : Exec.request p env ops = some req) (hto : req.mapM Op.toR = some rops) :
    ∃ b : SimpleChildR, rops = b.ops := by
  cases ops with
  | nil => simp [isSimpleChildBody] at hs
  | cons op1 rest =>
      cases rest with
      | nil =>
          cases op1 with
          | addi e =>
              simp only [Exec.request, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hreq
              obtain ⟨op1', hop1, h1⟩ := bind_some_elim hreq
              simp only [Option.some.injEq] at h1; subst h1
              simp only [Op.mapM, Option.bind_eq_bind, Option.pure_def] at hop1
              obtain ⟨f1, _, hf1⟩ := bind_some_elim hop1
              simp only [Option.some.injEq] at hf1; subst hf1
              simp only [Exec.blank, Op.toR, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
                Option.pure_def, Option.bind_some] at hto
              cases him : immOf f1 with
              | none => simp [him] at hto
              | some imm => simp [him] at hto; subst hto; exact ⟨.addi imm, rfl⟩
          | subi e =>
              simp only [Exec.request, Option.bind_eq_bind, Option.bind_some, Option.pure_def] at hreq
              obtain ⟨op1', hop1, h1⟩ := bind_some_elim hreq
              simp only [Option.some.injEq] at h1; subst h1
              simp only [Op.mapM, Option.bind_eq_bind, Option.pure_def] at hop1
              obtain ⟨f1, _, hf1⟩ := bind_some_elim hop1
              simp only [Option.some.injEq] at hf1; subst hf1
              simp only [Exec.blank, Op.toR, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind,
                Option.pure_def, Option.bind_some] at hto
              cases him : immOf f1 with
              | none => simp [him] at hto
              | some imm => simp [him] at hto; subst hto; exact ⟨.subi imm, rfl⟩
          | _ => simp [isSimpleChildBody] at hs
      | cons op2 rest2 =>
          cases rest2 with
          | nil => simp [isSimpleChildBody] at hs
          | cons op3 rest3 =>
              cases rest3 with
              | cons _ _ => simp [isSimpleChildBody] at hs
              | nil =>
                  cases op1 with
                  | push st1 mk =>
                      cases st1
                      · cases op2 with
                        | push st2 mv =>
                            cases st2
                            · simp [isSimpleChildBody] at hs
                            · cases op3 with
                              | ins c3 n3 =>
                                  cases c3
                                  · cases n3 with
                                    | zero => simp [isSimpleChildBody] at hs
                                    | succ n3' =>
                                        cases n3'
                                        · simp only [Exec.request, Op.mapM] at hreq
                                          simp only [Option.bind_eq_bind, Option.bind_assoc, Option.pure_def, Option.bind_some] at hreq
                                          obtain ⟨k', _, h1⟩ := bind_some_elim hreq
                                          obtain ⟨v', _, h2⟩ := bind_some_elim h1
                                          simp only [Option.some.injEq] at h2; subst h2
                                          simp only [Exec.blank, Op.toR, List.mapM_cons, List.mapM_nil] at hto
                                          simp only [Option.bind_eq_bind, Option.bind_assoc, Option.pure_def, Option.bind_some] at hto
                                          obtain ⟨ak, _, t1⟩ := bind_some_elim hto
                                          obtain ⟨av, _, t2⟩ := bind_some_elim t1
                                          simp only [Option.some.injEq] at t2; subst t2
                                          exact ⟨.cellIns ak av, rfl⟩
                                        · simp [isSimpleChildBody] at hs
                                  · simp [isSimpleChildBody] at hs
                              | _ => simp [isSimpleChildBody] at hs
                        | _ => simp [isSimpleChildBody] at hs
                      · simp [isSimpleChildBody] at hs
                  | _ => simp [isSimpleChildBody] at hs

private theorem exec_simpleChildR (H : Hooks) (b : SimpleChildR) (ck₁ ck₂ : CKey)
    (child₁ child₂ : Entry) (keyE : Entry) (cont₁ cont₂ : Entry) (st₁ st₂ : List Entry)
    (c₁ c₂ : Cache) (rds : List AV)
    (hval : child₁.val = child₂.val)
    (hstr : child₁.strong = child₂.strong)
    (hstlen : st₁.length = st₂.length)
    (hck : c₁.contains ck₁ = true) (hc₂ : c₂.contains ck₂ = true)
    (hm3 : st₂.length + 3 ≤ maxStackHeight) :
    match runR H b.ops ⟨child₁ :: keyE :: cont₁ :: st₁, c₁, rds, log⟩,
          runR H b.ops ⟨child₂ :: keyE :: cont₂ :: st₂, c₂, rds, log⟩ with
    | none, none => True
    | some ⟨child₁' :: keyE₁' :: cont₁' :: st₁', c₁', rds₁', log₁'⟩,
      some ⟨child₂' :: keyE₂' :: cont₂' :: st₂', c₂', rds₂', log₂'⟩ =>
        child₁'.val = child₂'.val ∧ child₁'.strong = child₂'.strong ∧
        keyE₁' = keyE ∧ cont₁' = cont₁ ∧ st₁' = st₁ ∧ rds₁' = rds ∧
        keyE₂' = keyE ∧ cont₂' = cont₂ ∧ st₂' = st₂ ∧ rds₂' = rds ∧
        c₁'.contains ck₁ = true ∧ c₂'.contains ck₂ = true ∧
        (∀ n p, child₁'.key = some (n, p) → n < c₁'.length) ∧
        (∀ n p, child₂'.key = some (n, p) → n < c₂'.length) ∧
        (CacheKeysOk ⟨child₁ :: keyE :: cont₁ :: st₁, c₁, rds, log⟩ →
          CacheKeysOk ⟨child₁' :: keyE₁' :: cont₁' :: st₁', c₁', rds₁', log₁'⟩) ∧
        (CacheKeysOk ⟨child₂ :: keyE :: cont₂ :: st₂, c₂, rds, log⟩ →
          CacheKeysOk ⟨child₂' :: keyE₂' :: cont₂' :: st₂', c₂', rds₂', log₂'⟩) ∧
        log₁' = log ∧ log₂' = log
    | _, _ => False := by
  cases b with
  | addi imm =>
      have h1a : ¬ (st₁.length + 1 + 1 + 1 < 1) := by omega
      have h1b : ¬ (st₂.length + 1 + 1 + 1 < 1) := by omega
      have h3a : ¬ (st₁.length + 1 + 1 + 1 > maxStackHeight) := by omega
      have h3b : ¬ (st₂.length + 1 + 1 + 1 > maxStackHeight) := by omega
      rw [SimpleChildR.ops, runR_zero_skip H _ _ _ rfl, runR_zero_skip H _ _ _ rfl]
      simp only [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop,
        VmState.pushNew, VmState.push, List.length_cons, Option.bind_eq_bind, h1a, h1b, ite_false,
        Option.bind_some, hval]
      cases hcell : child₂.val.asCell with
      | none => simp
      | some av =>
          cases hu : av.toU64 with
          | none => simp [hu]
          | some x =>
              by_cases hlt : x + imm < 2 ^ 64
              · simp only [hu, hlt, ite_true, Option.pure_def, Option.bind_some, List.length_cons,
                  h3a, h3b, ite_false, runR]
                exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
                  hck, hc₂, fun _ _ h => by simp at h, fun _ _ h => by simp at h,
                  fun hok u hu n p hn => by
                    rcases List.mem_cons.mp hu with rfl | hu
                    · simp at hn
                    · exact hok u (List.mem_cons_of_mem _ hu) n p hn,
                  fun hok u hu n p hn => by
                    rcases List.mem_cons.mp hu with rfl | hu
                    · simp at hn
                    · exact hok u (List.mem_cons_of_mem _ hu) n p hn, trivial, trivial⟩
              · simp [hu, hlt]
  | subi imm =>
      have h1a : ¬ (st₁.length + 1 + 1 + 1 < 1) := by omega
      have h1b : ¬ (st₂.length + 1 + 1 + 1 < 1) := by omega
      have h3a : ¬ (st₁.length + 1 + 1 + 1 > maxStackHeight) := by omega
      have h3b : ¬ (st₂.length + 1 + 1 + 1 > maxStackHeight) := by omega
      rw [SimpleChildR.ops, runR_zero_skip H _ _ _ rfl, runR_zero_skip H _ _ _ rfl]
      simp only [ROp.exec, ROp.stackReq, VmState.popU64, VmState.popCell, VmState.pop,
        VmState.pushNew, VmState.push, List.length_cons, Option.bind_eq_bind, h1a, h1b, ite_false,
        Option.bind_some, hval]
      cases hcell : child₂.val.asCell with
      | none => simp
      | some av =>
          cases hu : av.toU64 with
          | none => simp [hu]
          | some x =>
              by_cases hle : imm ≤ x
              · simp only [hu, hle, ite_true, Option.pure_def, Option.bind_some, List.length_cons,
                  h3a, h3b, ite_false, runR]
                exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
                  hck, hc₂, fun _ _ h => by simp at h, fun _ _ h => by simp at h,
                  fun hok u hu n p hn => by
                    rcases List.mem_cons.mp hu with rfl | hu
                    · simp at hn
                    · exact hok u (List.mem_cons_of_mem _ hu) n p hn,
                  fun hok u hu n p hn => by
                    rcases List.mem_cons.mp hu with rfl | hu
                    · simp at hn
                    · exact hok u (List.mem_cons_of_mem _ hu) n p hn, trivial, trivial⟩
              · simp [hu, hle]
  | cellIns mk mv =>
      have h0a : ¬ (st₁.length + 1 + 1 + 1 + 1 + 1 < 3) := by omega
      have h0b : ¬ (st₂.length + 1 + 1 + 1 + 1 + 1 < 3) := by omega
      have h3a : ¬ (st₁.length + 1 + 1 + 1 > maxStackHeight) := by omega
      have h3b : ¬ (st₂.length + 1 + 1 + 1 > maxStackHeight) := by omega
      rw [SimpleChildR.ops, runR_zero_skip H _ _ _ rfl, runR_zero_skip H _ _ _ rfl]
      simp only [ROp.exec, ROp.stackReq, VmState.push, List.length_cons, Nat.not_lt_zero, ite_false,
        Option.pure_def, Option.bind_some, hstlen]
      by_cases hm4 : st₂.length + 1 + 1 + 1 + 1 > maxStackHeight
      · simp [hm4]
      · simp only [hm4, ite_false]
        rw [runR_zero_skip H _ _ _ rfl, runR_zero_skip H _ _ _ rfl]
        simp only [ROp.exec, ROp.stackReq, VmState.push, List.length_cons, Nat.not_lt_zero, ite_false,
          Option.pure_def, Option.bind_some, hstlen]
        by_cases hm5 : st₂.length + 1 + 1 + 1 + 1 + 1 > maxStackHeight
        · simp [hm5]
        · simp only [hm5, ite_false]
          rw [runR_zero_skip H _ _ _ rfl, runR_zero_skip H _ _ _ rfl]
          simp only [ROp.exec, ROp.stackReq, List.length_cons, h0a, h0b, ite_false, VmState.pop, insLoop,
            SV.asCell, Bool.false_and, Bool.false_eq_true, Option.bind_eq_bind, Option.bind_some, hval]
          cases hcv : child₂.val with
          | null | cell _ => simp [Option.bind_none]
          | array es =>
              cases hi : mk.toU8 with
              | none => simp [Option.bind_none]
              | some i =>
                  by_cases hil : i < es.length
                  · simp only [hil, ite_true, Option.pure_def, Option.bind_some, List.length_cons,
                      h3a, h3b, ite_false, runR, Bool.true_and, hstr]
                    exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
                      cache_keyFor_contains hck, cache_keyFor_contains hc₂,
                      fun _ _ hm' => cache_keyFor_lt c₁ _ hm',
                      fun _ _ hm' => cache_keyFor_lt c₂ _ hm',
                      fun hok u hu n p hn => by
                        rcases List.mem_cons.mp hu with rfl | hu
                        · exact cache_keyFor_lt c₁ _ hn
                        · exact Nat.lt_of_lt_of_le (hok u (List.mem_cons_of_mem _ hu) n p hn) (Cache.keyFor_le _ _).2.2,
                      fun hok u hu n p hn => by
                        rcases List.mem_cons.mp hu with rfl | hu
                        · exact cache_keyFor_lt c₂ _ hn
                        · exact Nat.lt_of_lt_of_le (hok u (List.mem_cons_of_mem _ hu) n p hn) (Cache.keyFor_le _ _).2.2, trivial, trivial⟩
                  · simp [hil, Option.bind_none]
          | map m =>
              simp only [Option.pure_def, Option.bind_some, List.length_cons, h3a, h3b, ite_false,
                runR, Bool.true_and, hstr]
              exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
                cache_keyFor_contains hck, cache_keyFor_contains hc₂,
                fun _ _ hm' => cache_keyFor_lt c₁ _ hm',
                fun _ _ hm' => cache_keyFor_lt c₂ _ hm',
                fun hok u hu n p hn => by
                  rcases List.mem_cons.mp hu with rfl | hu
                  · exact cache_keyFor_lt c₁ _ hn
                  · exact Nat.lt_of_lt_of_le (hok u (List.mem_cons_of_mem _ hu) n p hn) (Cache.keyFor_le _ _).2.2,
                fun hok u hu n p hn => by
                  rcases List.mem_cons.mp hu with rfl | hu
                  · exact cache_keyFor_lt c₂ _ hn
                  · exact Nat.lt_of_lt_of_le (hok u (List.mem_cons_of_mem _ hu) n p hn) (Cache.keyFor_le _ _).2.2, trivial, trivial⟩
          | bmt h leaves =>
              cases hi : mk.toU64 with
              | none => simp [Option.bind_none]
              | some i =>
                  by_cases hbd : h < 64 ∧ 2 ^ h ≤ i
                  · simp [hbd, Option.bind_none]
                  · cases hh : mv.toHash with
                    | none => simp [Option.bind_none]
                    | some hash =>
                        simp only [hbd, ite_false, Option.pure_def, Option.bind_some, List.length_cons,
                          h3a, h3b, runR, Bool.true_and, hstr]
                        exact ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
                          cache_keyFor_contains hck, cache_keyFor_contains hc₂,
                          fun _ _ hm' => cache_keyFor_lt c₁ _ hm',
                          fun _ _ hm' => cache_keyFor_lt c₂ _ hm',
                          fun hok u hu n p hn => by
                            rcases List.mem_cons.mp hu with rfl | hu
                            · exact cache_keyFor_lt c₁ _ hn
                            · exact Nat.lt_of_lt_of_le (hok u (List.mem_cons_of_mem _ hu) n p hn) (Cache.keyFor_le _ _).2.2,
                          fun hok u hu n p hn => by
                            rcases List.mem_cons.mp hu with rfl | hu
                            · exact cache_keyFor_lt c₂ _ hn
                            · exact Nat.lt_of_lt_of_le (hok u (List.mem_cons_of_mem _ hu) n p hn) (Cache.keyFor_le _ _).2.2, trivial, trivial⟩

private theorem exec_childBlock_er (H : Hooks) (kv' : AV) (b : SimpleChildR) (s₁ s₂ : VmState)
    (hok₁ : CacheKeysOk s₁) (hok₂ : CacheKeysOk s₂)
    (her : s₁.er [] = s₂.er []) :
    let rops := [.idx false true [.value kv']] ++ b.ops ++ [.ins true 1]
    match runR H rops s₁, runR H rops s₂ with
    | none, none => True
    | some s₁', some s₂' => s₁'.er [] = s₂'.er [] ∧ CacheKeysOk s₁' ∧ CacheKeysOk s₂'
    | _, _ => False := by
  intro rops
  have hj : jclosed ([.idx false true [.value kv']] ++ b.ops) := by
    apply jclosed_of_zero_skip
    intro r hr
    simp only [List.mem_append, List.mem_singleton] at hr
    rcases hr with rfl | hr
    · rfl
    · cases b <;> simp [SimpleChildR.ops] at hr <;> rcases hr with rfl | rfl | rfl <;> rfl
  have h1 := runR_append H [.ins true 1] _ ([.idx false true [.value kv']] ++ b.ops) (Nat.le_refl _) hj s₁
  have h2 := runR_append H [.ins true 1] _ ([.idx false true [.value kv']] ++ b.ops) (Nat.le_refl _) hj s₂
  have hrs : s₁.reads = s₂.reads := by
    have := congrArg VmState.reads her; simpa [VmState.er] using this
  have hlg : s₁.ckpts = s₂.ckpts := by
    have := congrArg VmState.ckpts her; simpa [VmState.er] using this
  have hstk : s₁.stack.map Entry.er = s₂.stack.map Entry.er := by
    have := congrArg VmState.stack her; simpa [VmState.er] using this
  rcases hs1 : s₁.stack with _ | ⟨cont₁, stk₁⟩ <;>
    rcases hs2 : s₂.stack with _ | ⟨cont₂, stk₂⟩ <;>
    simp [hs1, hs2] at hstk
  · dsimp only [rops]
    simp only [List.cons_append, List.nil_append]
    rw [runR_zero_skip H (.idx false true [.value kv']) _ s₁ rfl,
      runR_zero_skip H (.idx false true [.value kv']) _ s₂ rfl]
    simp only [ROp.exec, ROp.stackReq, hs1, hs2, List.length_nil]
    trivial
  · obtain ⟨hc, hstkeq⟩ := hstk
    have hcval : cont₁.val = cont₂.val := congrArg (·.val) hc
    have hcstr : cont₁.strong = cont₂.strong := congrArg (·.strong) hc
    have hstklen : stk₁.length = stk₂.length := by
      have := congrArg List.length hstkeq; simpa using this
    dsimp only [rops] at *
    rw [h1, h2]
    rw [runR_append H b.ops _ [.idx false true [.value kv']] (Nat.le_refl _)
        (jclosed_of_zero_skip _ (by simp [ROp.skipMax])) s₁]
    rw [runR_append H b.ops _ [.idx false true [.value kv']] (Nat.le_refl _)
        (jclosed_of_zero_skip _ (by simp [ROp.skipMax])) s₂]
    rw [runR_zero_skip H (.idx false true [.value kv']) _ s₁ rfl,
      runR_zero_skip H (.idx false true [.value kv']) _ s₂ rfl]
    simp only [ROp.exec, ROp.stackReq, List.filter, hs1, hs2, List.length_cons, List.length_nil,
      List.nil_append, show ¬ (stk₁.length + 1 < 0 + 1) by omega, show ¬ (stk₂.length + 1 < 0 + 1) by omega,
      ite_false, List.drop_zero, VmState.pop, List.foldl_cons, List.foldl_nil,
      idxWalk, SV.asCell, VmState.push, Option.bind_eq_bind, Option.bind_some, Option.pure_def]
    have hcont1_ok : ∀ n p, cont₁.key = some (n, p) → n < s₁.cache.length :=
      fun n p hn => hok₁ cont₁ (by simp [hs1]) n p hn
    have hcont2_ok : ∀ n p, cont₂.key = some (n, p) → n < s₂.cache.length :=
      fun n p hn => hok₂ cont₂ (by simp [hs2]) n p hn
    simp only [idxOne_match, hcval]
    cases hres : (match cont₂.val with
      | .array es => kv'.toU8.bind fun i => es[i]?
      | .map m => some ((assocGet kv' m).getD .null)
      | .bmt h leaves => kv'.toU64.bind fun i =>
          if h < 64 ∧ 2 ^ h ≤ i then none
          else some (match assocGet i leaves with | some hash => .cell (AV.ofHash hash) | none => .null)
      | _ => none) with
    | none => simp
    | some childVal =>
        simp only [Option.bind_some, List.length_cons]
        by_cases hmx : maxStackHeight < stk₂.length + 1 + 1 + 1
        · have hmx1 : maxStackHeight < stk₁.length + 1 + 1 + 1 := by omega
          simp [hmx, hmx1]
        · have hmx1 : ¬ (maxStackHeight < stk₁.length + 1 + 1 + 1) := by omega
          simp [hmx, hmx1]
          have hmx3 : stk₂.length + 3 ≤ maxStackHeight := by omega
          have hck1 : (s₁.cache.visit (cont₁.key.push kv')).1.contains (cont₁.key.push kv') = true :=
            cache_visit_contains_of_ok s₁.cache _ fun n p hp => by
              cases hk : cont₁.key with
              | none => simp [hk, CKey.push] at hp
              | some np =>
                  obtain ⟨n0, p0⟩ := np
                  simp [hk, CKey.push] at hp
                  exact hp.1 ▸ hcont1_ok n0 p0 hk
          have hck2 : (s₂.cache.visit (cont₂.key.push kv')).1.contains (cont₂.key.push kv') = true :=
            cache_visit_contains_of_ok s₂.cache _ fun n p hp => by
              cases hk : cont₂.key with
              | none => simp [hk, CKey.push] at hp
              | some np =>
                  obtain ⟨n0, p0⟩ := np
                  simp [hk, CKey.push] at hp
                  exact hp.1 ▸ hcont2_ok n0 p0 hk
          have hs1_mid : CacheKeysOk ⟨{ val := childVal, strong := cont₁.strong, key := cont₁.key.push kv' } ::
              { val := .cell kv', strong := false, key := none } :: cont₁ :: stk₁,
              (s₁.cache.visit (cont₁.key.push kv')).1, s₁.reads, s₁.ckpts⟩ := by
            intro e he n p hn
            change n < (s₁.cache.visit (cont₁.key.push kv')).1.length
            rw [cache_visit_length]
            rcases List.mem_cons.mp he with rfl | he
            · cases hk : cont₁.key with
              | none => simp [hk, CKey.push] at hn
              | some np =>
                  obtain ⟨n0, p0⟩ := np
                  simp [hk, CKey.push] at hn
                  exact hn.1 ▸ hcont1_ok n0 p0 hk
            · rcases List.mem_cons.mp he with rfl | he
              · simp at hn
              · rcases List.mem_cons.mp he with rfl | he
                · exact hcont1_ok n p hn
                · exact hok₁ e (by simp [hs1, he]) n p hn
          have hs2_mid : CacheKeysOk ⟨{ val := childVal, strong := cont₂.strong, key := cont₂.key.push kv' } ::
              { val := .cell kv', strong := false, key := none } :: cont₂ :: stk₂,
              (s₂.cache.visit (cont₂.key.push kv')).1, s₂.reads, s₂.ckpts⟩ := by
            intro e he n p hn
            change n < (s₂.cache.visit (cont₂.key.push kv')).1.length
            rw [cache_visit_length]
            rcases List.mem_cons.mp he with rfl | he
            · cases hk : cont₂.key with
              | none => simp [hk, CKey.push] at hn
              | some np =>
                  obtain ⟨n0, p0⟩ := np
                  simp [hk, CKey.push] at hn
                  exact hn.1 ▸ hcont2_ok n0 p0 hk
            · rcases List.mem_cons.mp he with rfl | he
              · simp at hn
              · rcases List.mem_cons.mp he with rfl | he
                · exact hcont2_ok n p hn
                · exact hok₂ e (by simp [hs2, he]) n p hn
          have hsc := exec_simpleChildR (log := s₁.ckpts) H b (cont₁.key.push kv') (cont₂.key.push kv')
            { val := childVal, strong := cont₁.strong, key := cont₁.key.push kv' }
            { val := childVal, strong := cont₂.strong, key := cont₂.key.push kv' }
            { val := .cell kv', strong := false, key := none } cont₁ cont₂ stk₁ stk₂
            (s₁.cache.visit (cont₁.key.push kv')).1 (s₂.cache.visit (cont₂.key.push kv')).1 s₁.reads
            rfl hcstr hstklen hck1 hck2 hmx3
          rw [hrs, hlg] at hsc
          cases hrb1 : runR H b.ops ⟨{ val := childVal, strong := cont₁.strong, key := cont₁.key.push kv' } ::
              { val := .cell kv', strong := false, key := none } :: cont₁ :: stk₁,
              (s₁.cache.visit (cont₁.key.push kv')).1, s₂.reads, s₂.ckpts⟩ <;>
            cases hrb2 : runR H b.ops ⟨{ val := childVal, strong := cont₂.strong, key := cont₂.key.push kv' } ::
              { val := .cell kv', strong := false, key := none } :: cont₂ :: stk₂,
              (s₂.cache.visit (cont₂.key.push kv')).1, s₂.reads, s₂.ckpts⟩
          · simp [runR, hrs, hlg, hrb1, hrb2]
          · simp [hrb1, hrb2] at hsc
          · simp [hrb1, hrb2] at hsc
          simp only [hrb1, hrb2] at hsc
          rename_i sm₁ sm₂
          rcases sm₁ with ⟨stkm₁, cm₁, rdsm₁, lgm₁⟩
          rcases sm₂ with ⟨stkm₂, cm₂, rdsm₂, lgm₂⟩
          rcases stkm₁ with _ | ⟨ch₁', _ | ⟨kE₁', _ | ⟨c₁', st₁'⟩⟩⟩ <;>
            rcases stkm₂ with _ | ⟨ch₂', _ | ⟨kE₂', _ | ⟨c₂', st₂'⟩⟩⟩ <;>
            simp at hsc
          obtain ⟨hchval, hchstr, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hmck1, hmck2, hck1', hck2', hokm1, hokm2,
            rfl, rfl⟩ := hsc
          have hok₁' := hokm1 (by simpa [hrs, hlg] using hs1_mid)
          have hok₂' := hokm2 hs2_mid
          clear hokm1 hokm2
          have hst1m : ¬ (st₁'.length + 1 + 1 + 1 < 3) := by omega
          have hst2m : ¬ (st₂'.length + 1 + 1 + 1 < 3) := by omega
          have hm1_out : ¬ (st₁'.length + 1 > maxStackHeight) := by omega
          have hm2_out : ¬ (st₂'.length + 1 > maxStackHeight) := by omega
          have hr0 : ∀ s0, runR H [] s0 = some s0 := fun _ => by unfold runR; rfl
          simp only [hr0, Option.bind_some, hrs, hlg, hrb1, hrb2]
          rw [runR_zero_skip H (.ins true 1) [] _ rfl, runR_zero_skip H (.ins true 1) [] _ rfl]
          simp only [ROp.exec, ROp.stackReq, List.length_cons, hst1m, hst2m, ite_false, VmState.pop,
            insLoop, SV.asCell, hmck1, hmck2, Bool.not_true, Bool.and_false, Bool.false_and,
            Option.bind_eq_bind, Option.bind_some, hchval, hchstr, hcval, hcstr]
          cases hcv : c₂'.val with
          | null | cell _ => simp [Option.bind_none]
          | array es =>
              cases hi : kv'.toU8 with
              | none => simp [Option.bind_none]
              | some i =>
                  by_cases hil : i < es.length
                  · simp only [hil, Bool.false_eq_true, ite_true, ite_false, Option.pure_def,
                      Option.bind_some, List.length_cons, hm1_out, hm2_out, runR]
                    refine ⟨?_, ?_, ?_⟩
                    · simp [VmState.er, Entry.er, hstkeq]
                    · intro u hu n p hn
                      rcases List.mem_cons.mp hu with rfl | hu
                      · cases hcc : insCache _ kv' _ <;> simp [Cache.keyFor, hcc] at hn
                        obtain ⟨rfl, _⟩ := hn; simp [Cache.keyFor]
                      · exact Nat.lt_of_lt_of_le (hok₁' u (by simp [hu]) n p hn) (Cache.keyFor_le _ _).2.2
                    · intro u hu n p hn
                      rcases List.mem_cons.mp hu with rfl | hu
                      · cases hcc : insCache _ kv' _ <;> simp [Cache.keyFor, hcc] at hn
                        obtain ⟨rfl, _⟩ := hn; simp [Cache.keyFor]
                      · exact Nat.lt_of_lt_of_le (hok₂' u (by simp [hu]) n p hn) (Cache.keyFor_le _ _).2.2
                  · simp [hil, Option.bind_none]
          | map m =>
              simp only [Bool.false_eq_true, ite_false, Option.pure_def, Option.bind_some,
                List.length_cons, hm1_out, hm2_out, runR]
              refine ⟨?_, ?_, ?_⟩
              · simp [VmState.er, Entry.er, hstkeq]
              · intro u hu n p hn
                rcases List.mem_cons.mp hu with rfl | hu
                · cases hcc : insCache _ kv' _ <;> simp [Cache.keyFor, hcc] at hn
                  obtain ⟨rfl, _⟩ := hn; simp [Cache.keyFor]
                · exact Nat.lt_of_lt_of_le (hok₁' u (by simp [hu]) n p hn) (Cache.keyFor_le _ _).2.2
              · intro u hu n p hn
                rcases List.mem_cons.mp hu with rfl | hu
                · cases hcc : insCache _ kv' _ <;> simp [Cache.keyFor, hcc] at hn
                  obtain ⟨rfl, _⟩ := hn; simp [Cache.keyFor]
                · exact Nat.lt_of_lt_of_le (hok₂' u (by simp [hu]) n p hn) (Cache.keyFor_le _ _).2.2
          | bmt h leaves =>
              cases hi : kv'.toU64 with
              | none => simp [Option.bind_none]
              | some i =>
                  by_cases hbd : h < 64 ∧ 2 ^ h ≤ i
                  · simp [hbd, Option.bind_none]
                  · cases hchc : ch₂'.val with
                    | null | array _ | map _ | bmt _ _ => simp [Bool.false_eq_true, Option.bind_none]
                    | cell cval =>
                        cases hchh : cval.toHash with
                        | none => simp [hchh, Bool.false_eq_true, Option.bind_none]
                        | some hash =>
                            simp only [hbd, hchh, Bool.false_eq_true, ite_false, Option.pure_def,
                              Option.bind_some, List.length_cons, hm1_out, hm2_out, runR]
                            refine ⟨?_, ?_, ?_⟩
                            · simp [VmState.er, Entry.er, hstkeq]
                            · intro u hu n p hn
                              rcases List.mem_cons.mp hu with rfl | hu
                              · cases hcc : insCache _ kv' _ <;> simp [Cache.keyFor, hcc] at hn
                                obtain ⟨rfl, _⟩ := hn; simp [Cache.keyFor]
                              · exact Nat.lt_of_lt_of_le (hok₁' u (by simp [hu]) n p hn) (Cache.keyFor_le _ _).2.2
                            · intro u hu n p hn
                              rcases List.mem_cons.mp hu with rfl | hu
                              · cases hcc : insCache _ kv' _ <;> simp [Cache.keyFor, hcc] at hn
                                obtain ⟨rfl, _⟩ := hn; simp [Cache.keyFor]
                              · exact Nat.lt_of_lt_of_le (hok₂' u (by simp [hu]) n p hn) (Cache.keyFor_le _ _).2.2

private theorem runR_er_op_step {p : Prims} {env : Env} (H : Hooks)
    {op : Op Expr} {op' : Op Fr} {r : ROp} {s₁ s₂ : VmState}
    (hsafe : opCacheSafe op = true)
    (hm : op.mapM (Expr.eval p env) = some op') (hr : Op.toR (Exec.blank op') = some r)
    (hok₁ : CacheKeysOk s₁) (hok₂ : CacheKeysOk s₂) (her : s₁.er [] = s₂.er []) :
    (∀ s₁' k, r.exec H s₁ = some (s₁', k) → k = 0) ∧
    match r.exec H s₁, r.exec H s₂ with
    | none, none => True
    | some (s₁', k₁), some (s₂', k₂) =>
        k₁ = 0 ∧ k₂ = 0 ∧ s₁'.er [] = s₂'.er [] ∧ CacheKeysOk s₁' ∧ CacheKeysOk s₂'
    | _, _ => False := by
  have hdec : r.decache = r := blank_toR_decache_eq hsafe hm hr
  have hsh : r.shaped := (toR_props hr).2.1
  have hsk : r.skipMax = 0 := by
    rw [(toR_props hr).1, blank_skipN, mapM_skipN hm]
    cases op <;> simp [Op.skipN, opCacheSafe] at hsafe ⊢
  have hkzero : ∀ s s' k, r.exec H s = some (s', k) → k = 0 := fun s s' k hx =>
    Nat.le_zero.mp (hsk ▸ exec_skip H hx)
  refine ⟨fun s₁' k hx => hkzero s₁ s₁' k hx, ?_⟩
  have he1 := exec_er H [] s₁ r hdec hsh
  have he2 := exec_er H [] s₂ r hdec hsh
  rw [her] at he1
  cases hx1 : r.exec H s₁ with
  | none =>
      cases hx2 : r.exec H s₂ with
      | none => trivial
      | some pk2 => simp [hx1] at he1; simp [hx2, ← he1] at he2
  | some pk1 =>
      cases hx2 : r.exec H s₂ with
      | none => simp [hx1] at he1; simp [hx2, ← he1] at he2
      | some pk2 =>
          simp only [hx1, Option.map_some] at he1
          simp only [hx2, Option.map_some] at he2
          rw [← he1] at he2
          simp only [Option.some.injEq, Prod.mk.injEq] at he2
          exact ⟨hkzero s₁ pk1.1 pk1.2 hx1, hkzero s₂ pk2.1 pk2.2 hx2, he2.1.symm,
            rop_exec_cacheKeys H r s₁ pk1.1 pk1.2 hok₁ hx1, rop_exec_cacheKeys H r s₂ pk2.1 pk2.2 hok₂ hx2⟩

private theorem runR_er_child_prefix (p : Prims) (env : Env)
    {k' : Aligned Expr} {mid : List (Op Expr)} {req : List (Op Fr)} {rops : List ROp}
    (hcb : isSimpleChildBody mid = true)
    (hreq : Exec.request p env ([.idx false true [k']] ++ mid ++ [.ins true 1]) = some req)
    (hto : req.mapM Op.toR = some rops) :
    ∃ (kv' : AV) (b : SimpleChildR),
      rops = [.idx false true [.value kv']] ++ b.ops ++ [.ins true 1] := by
  rw [lm_request_append p env ([Op.idx false true [k']] ++ mid) [Op.ins true 1]] at hreq
  obtain ⟨ra12, hra12, hrab⟩ := bind_some_elim hreq
  obtain ⟨ra3, hra3, hraEq⟩ := Option.map_eq_some_iff.mp hrab
  subst hraEq
  rw [List.mapM_append] at hto
  obtain ⟨roa12, hroa12, hroab⟩ := bind_some_elim hto
  obtain ⟨roa3, hroa3, hroaEq⟩ := bind_some_elim hroab
  simp only [Option.pure_def, Option.some.injEq] at hroaEq; subst hroaEq
  rw [lm_request_append p env [.idx false true [k']] mid] at hra12
  obtain ⟨ra1, hra1, hra12b⟩ := bind_some_elim hra12
  obtain ⟨ra2, hra2, hra12Eq⟩ := Option.map_eq_some_iff.mp hra12b
  subst hra12Eq
  rw [List.mapM_append] at hroa12
  obtain ⟨roa1, hroa1, hroa12b⟩ := bind_some_elim hroa12
  obtain ⟨roa2, hroa2, hroa12Eq⟩ := bind_some_elim hroa12b
  simp only [Option.pure_def, Option.some.injEq] at hroa12Eq; subst hroa12Eq
  simp only [Exec.request, Option.bind_eq_bind] at hra1 hra3
  cases hkm : ([k'] : List (Aligned Expr)).mapM (Aligned.mapM (Expr.eval p env)) with
  | none => simp [Op.mapM, hkm] at hra1
  | some kfs0 =>
      have hlen0 : kfs0.length = 1 := by simpa using option_mapM_length (Aligned.mapM (Expr.eval p env)) hkm
      simp [Op.mapM, hkm] at hra1
      subst hra1
      simp only [Exec.blank, List.mapM_cons, List.mapM_nil, Op.toR, Option.bind_eq_bind,
        Option.pure_def, Option.bind_some] at hroa1
      obtain ⟨r1, hr1, hr1eq⟩ := bind_some_elim hroa1
      simp only [Option.some.injEq] at hr1eq; subst hr1eq
      obtain ⟨kfs, hkfs, hidxEq⟩ := bind_some_elim hr1
      cases hidxEq
      have hlen1 : kfs.length = 1 := (option_mapM_length AV.ofAligned hkfs).trans hlen0
      rcases kfs with _ | ⟨kv', _ | _⟩ <;> simp at hlen1
      simp [Op.mapM, Exec.blank] at hra3
      subst hra3
      simp [Op.toR] at hroa3
      subst hroa3
      obtain ⟨b, hb⟩ := simpleChild_req mid hcb ra2 roa2 hra2 hroa2
      subst hb
      exact ⟨kv', b, rfl⟩

private theorem jclosed_child_block (kv' : AV) (b : SimpleChildR) :
    jclosed ([.idx false true [.value kv']] ++ b.ops ++ [.ins true 1]) := by
  apply jclosed_of_zero_skip; intro r hr
  simp only [List.mem_append, List.mem_singleton] at hr
  rcases hr with (rfl | hr) | rfl
  · rfl
  · cases b <;> simp [SimpleChildR.ops] at hr <;> rcases hr with rfl | rfl | rfl <;> rfl
  · rfl

theorem ruleCTailSafe_elim : ∀ (ops : List (Op Expr)),
    ruleCTailSafe ops = true →
    ops = [] ∨
    (∃ k' op1 tail, ops = .idx false true [k'] :: op1 :: .ins true 1 :: tail ∧
      isSimpleChildBody [op1] = true ∧ ruleCTailSafe tail = true) ∨
    (∃ k' op1 op2 op3 tail, ops = .idx false true [k'] :: op1 :: op2 :: op3 :: .ins true 1 :: tail ∧
      isSimpleChildBody [op1, op2, op3] = true ∧ ruleCTailSafe tail = true) ∨
    (∃ op rest, ops = op :: rest ∧ opCacheSafe op = true ∧ ruleCTailSafe rest = true) := by
  intro ops h
  fun_cases ruleCTailSafe ops with
  | case1 => exact Or.inl rfl
  | case2 k' op1 rest =>
      simp only [ruleCTailSafe, Bool.and_eq_true] at h
      exact Or.inr (Or.inl ⟨k', op1, rest, rfl, h.1, h.2⟩)
  | case3 k' op1 op2 op3 rest =>
      simp only [ruleCTailSafe, Bool.and_eq_true] at h
      exact Or.inr (Or.inr (Or.inl ⟨k', op1, op2, op3, rest, rfl, h.1, h.2⟩))
  | case4 op rest =>
      simp only [ruleCTailSafe, Bool.and_eq_true] at h
      exact Or.inr (Or.inr (Or.inr ⟨op, rest, rfl, h.1, h.2⟩))

theorem runR_er_ruleC (p : Prims) (env : Env) (H : Hooks) :
    ∀ (n : Nat) (ops : List (Op Expr)) (req : List (Op Fr)) (rops : List ROp) (s₁ s₂ : VmState),
      ops.length ≤ n →
      ruleCTailSafe ops = true →
      Exec.request p env ops = some req →
      req.mapM Op.toR = some rops →
      CacheKeysOk s₁ → CacheKeysOk s₂ →
      s₁.er [] = s₂.er [] →
      (runR H rops s₁).map (·.er []) = (runR H rops s₂).map (·.er []) := by
  intro n
  induction n with
  | zero =>
      intro ops req rops s₁ s₂ hlen _ hreq hto _ _ her
      cases ops with
      | nil => simp [Exec.request] at hreq; subst hreq; simp at hto; subst hto; simp [runR, her]
      | cons _ _ => simp at hlen
  | succ n ih =>
      intro ops req rops s₁ s₂ hlen hsafe hreq hto hok₁ hok₂ her
      have run_block : ∀ (k' : Aligned Expr) (mid tail : List (Op Expr)),
          mid.length + 2 + tail.length ≤ n + 1 →
          isSimpleChildBody mid = true →
          ruleCTailSafe tail = true →
          Exec.request p env (([.idx false true [k']] ++ mid ++ [.ins true 1]) ++ tail) = some req →
          (runR H rops s₁).map (·.er []) = (runR H rops s₂).map (·.er []) := by
        intro k' mid tail hlen' hcb hst hreq'
        rw [lm_request_append p env _ tail] at hreq'
        obtain ⟨ra, hra, hreqb⟩ := bind_some_elim hreq'
        obtain ⟨rb, hrb, hreqEq⟩ := Option.map_eq_some_iff.mp hreqb
        subst hreqEq
        rw [List.mapM_append] at hto
        obtain ⟨roa, hroa, htob⟩ := bind_some_elim hto
        obtain ⟨rob, hrob, htoEq⟩ := bind_some_elim htob
        simp only [Option.pure_def, Option.some.injEq] at htoEq; subst htoEq
        obtain ⟨kv', b, hroaEq⟩ := runR_er_child_prefix p env hcb hra hroa
        rw [hroaEq]
        have hjblk := jclosed_child_block kv' b
        rw [runR_append H rob _ _ (Nat.le_refl _) hjblk s₁,
            runR_append H rob _ _ (Nat.le_refl _) hjblk s₂]
        have hblk := exec_childBlock_er H kv' b s₁ s₂ hok₁ hok₂ her
        cases hx1 : runR H ([.idx false true [.value kv']] ++ b.ops ++ [.ins true 1]) s₁ with
        | none =>
            cases hx2 : runR H ([.idx false true [.value kv']] ++ b.ops ++ [.ins true 1]) s₂ with
            | none => rfl
            | some _ => simp only [List.cons_append, List.nil_append] at hblk hx1 hx2; rw [hx1, hx2] at hblk; exact hblk.elim
        | some _ =>
            cases hx2 : runR H ([.idx false true [.value kv']] ++ b.ops ++ [.ins true 1]) s₂ with
            | none => simp only [List.cons_append, List.nil_append] at hblk hx1 hx2; rw [hx1, hx2] at hblk; exact hblk.elim
            | some _ =>
                simp only [List.cons_append, List.nil_append] at hblk hx1 hx2
                rw [hx1, hx2] at hblk
                exact ih tail rb rob _ _ (by omega) hst hrb hrob hblk.2.1 hblk.2.2 hblk.1
      rcases ruleCTailSafe_elim ops hsafe with
        rfl | ⟨k', op1, tail, rfl, hcb, hst⟩ | ⟨k', op1, op2, op3, tail, rfl, hcb, hst⟩ | ⟨op, rest, rfl, hsop, hsr⟩
      · simp [Exec.request] at hreq; subst hreq; simp at hto; subst hto; simp [runR, her]
      · exact run_block k' [op1] tail (by simp at hlen ⊢; omega) hcb hst hreq
      · exact run_block k' [op1, op2, op3] tail (by simp at hlen ⊢; omega) hcb hst hreq
      · simp only [Exec.request, Option.bind_eq_bind] at hreq
        obtain ⟨op', hm, hreqb⟩ := bind_some_elim hreq
        obtain ⟨reqRest, hreq', hreqEq⟩ := bind_some_elim hreqb
        simp only [Option.pure_def, Option.some.injEq] at hreqEq; subst hreqEq
        simp only [List.mapM_cons, Option.bind_eq_bind] at hto
        obtain ⟨r, hr, htob⟩ := bind_some_elim hto
        obtain ⟨rRest, hrr, htoEq⟩ := bind_some_elim htob
        simp only [Option.pure_def, Option.some.injEq] at htoEq; subst htoEq
        have ⟨_, hst⟩ := runR_er_op_step H hsop hm hr hok₁ hok₂ her
        rw [runR_cons, runR_cons]
        cases hx1 : r.exec H s₁ with
        | none =>
            cases hx2 : r.exec H s₂ with
            | none => rfl
            | some _ => simp [hx1, hx2] at hst
        | some pk1 =>
            cases hx2 : r.exec H s₂ with
            | none => simp [hx1, hx2] at hst
            | some pk2 =>
                simp only [hx1, hx2] at hst
                obtain ⟨hk1, hk2, her', hok₁', hok₂'⟩ := hst
                simp only [Option.bind_some]
                rw [hk1, hk2]
                have hlenEq : pk1.1.stack.length = pk2.1.stack.length := by
                  have := congrArg (fun x => x.stack.length) her'
                  simpa [VmState.er] using this
                simp only [Nat.not_lt_zero, ite_false, hlenEq]
                by_cases hmx : pk2.1.stack.length > maxStackHeight
                · simp [hmx]
                · simp only [hmx, ite_false]
                  exact ih rest reqRest rRest pk1.1 pk2.1 (by simp at hlen; omega) hsr hreq' hrr hok₁' hok₂' her'

private theorem noJumps_ebodies : ∀ (l : List EBody), noJumps (l.flatMap EBody.ops) = true
  | [] => rfl
  | eb :: rest => by
      have ih := noJumps_ebodies rest
      cases eb <;> simpa [List.flatMap_cons, EBody.ops, noJumps] using ih

private theorem no_popeq_ebodies : ∀ (l : List EBody),
    ∀ op ∈ l.flatMap EBody.ops, ∀ c a r, op ≠ .popeq c a r
  | [], _, hop => by cases hop
  | eb :: rest, op, hop => by
      simp only [List.flatMap_cons, List.mem_append] at hop
      rcases hop with hop | hop
      · cases eb <;> simp [EBody.ops] at hop <;> rcases hop with rfl | rfl | rfl <;> intro _ _ _ h <;> cases h
      · exact no_popeq_ebodies rest op hop

private theorem no_popeq_orig (k : Aligned Expr) : ∀ (l : List EBody),
    ∀ op ∈ l.flatMap (fun eb => [.idx false true [k]] ++ eb.ops ++ [.ins true 1]), ∀ c a r, op ≠ .popeq c a r
  | [], _, hop => by cases hop
  | eb :: rest, op, hop => by
      simp only [List.flatMap_cons, List.mem_append] at hop
      rcases hop with ((hop | hop) | hop) | hop
      · simp at hop; subst hop; intro _ _ _ h; cases h
      · cases eb <;> simp [EBody.ops] at hop <;> rcases hop with rfl | rfl | rfl <;> intro _ _ _ h <;> cases h
      · simp at hop; subst hop; intro _ _ _ h; cases h
      · exact no_popeq_orig k rest op hop

private theorem chain_isSome_and_toR (p : Prims) (env : Env) {k : Aligned Expr} (hk : isConstKey k = true)
    (eb₁ : EBody) (ebs : List EBody) :
    let orig := (eb₁ :: ebs).flatMap fun eb => [.idx false true [k]] ++ eb.ops ++ [.ins true 1]
    let batched := [.idx false true [k]] ++ ((eb₁ :: ebs).flatMap EBody.ops) ++ [.ins true 1]
    (Exec.request p env batched).isSome = (Exec.request p env orig).isSome ∧
    ((Exec.request p env batched).bind (List.mapM Op.toR)).isSome =
      ((Exec.request p env orig).bind (List.mapM Op.toR)).isSome ∧
    (∀ act, (ledgerGroups p env act batched).isSome = (ledgerGroups p env act orig).isSome) ∧
    (∀ reqB reqO, Exec.request p env batched = some reqB → Exec.request p env orig = some reqO →
      popeqAligns reqB = popeqAligns reqO) ∧
    (∀ s H, CacheKeysOk s →
      (((Exec.request p env batched).bind (List.mapM Op.toR)).bind fun rops => (runR H rops s).map (·.er [])) =
      (((Exec.request p env orig).bind (List.mapM Op.toR)).bind fun rops => (runR H rops s).map (·.er []))) := by
  obtain ⟨ak, kv, hak, hav, hreqIdx, htorIdx, hlgT, hlgF, _⟩ := isConstKey_spec p env hk
  obtain ⟨hreqIns, htorIns, hlgInsT, hlgInsF, _⟩ := ins_const_spec p env
  have hebs_spec : ∀ l : List EBody,
      ((Exec.request p env (l.flatMap fun eb => [.idx false true [k]] ++ eb.ops ++ [.ins true 1])).isSome =
        (Exec.request p env (l.flatMap EBody.ops)).isSome) ∧
      (∀ act, (ledgerGroups p env act (l.flatMap fun eb => [.idx false true [k]] ++ eb.ops ++ [.ins true 1])).isSome =
        (ledgerGroups p env act (l.flatMap EBody.ops)).isSome) ∧
      ((Exec.request p env (l.flatMap fun eb => [.idx false true [k]] ++ eb.ops ++ [.ins true 1])).bind (List.mapM Op.toR) =
        (l.mapM (EBody.evalR p env)).map fun rbs => rbs.flatMap fun rb => [.idx false true [.value kv]] ++ rb.ops ++ [.ins true 1]) ∧
      ((Exec.request p env (l.flatMap EBody.ops)).bind (List.mapM Op.toR) =
        (l.mapM (EBody.evalR p env)).map fun rbs => rbs.flatMap RBody.ops) := by
    intro l
    induction l with
    | nil => simp [Exec.request, ledgerGroups, Option.map, Option.bind_some]
    | cons eb rest ih =>
        obtain ⟨ih1, ih2, ih3, ih4⟩ := ih
        simp only [List.flatMap_cons]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [lm_request_append]
          obtain ⟨rx, hrx⟩ := Option.isSome_iff_exists.mp hreqIdx
          simp only [hrx, hreqIns, Option.bind_some, Option.map_some]
          cases hebo : Exec.request p env eb.ops <;>
            cases hrest : Exec.request p env (rest.flatMap fun eb => [.idx false true [k]] ++ eb.ops ++ [.ins true 1]) <;>
            cases hrest2 : Exec.request p env (rest.flatMap EBody.ops) <;> simp_all
        · intro act
          simp only [lm_ledgerGroups_append]
          have hidx_act : (ledgerGroups p env act [.idx false true [k]]).isSome = true := by
            cases act with | false => exact hlgF | true => exact hlgT
          have hins_act : (ledgerGroups p env act [.ins true 1]).isSome = true := by
            cases act with | false => exact hlgInsF | true => exact hlgInsT
          obtain ⟨gx, hgx⟩ := Option.isSome_iff_exists.mp hidx_act
          obtain ⟨gy, hgy⟩ := Option.isSome_iff_exists.mp hins_act
          simp only [hgx, hgy, Option.bind_some, Option.map_some]
          have h2 := ih2 act
          cases hgb : ledgerGroups p env act eb.ops <;>
            cases hg1 : ledgerGroups p env act (rest.flatMap fun eb => [.idx false true [k]] ++ eb.ops ++ [.ins true 1]) <;>
            cases hg2 : ledgerGroups p env act (rest.flatMap EBody.ops) <;> simp_all
        · rw [request_append_map_toR, request_append_map_toR, request_append_map_toR,
            hreqIns, htorIdx, htorIns, eBody_evalR_spec, ih3]
          simp only [List.mapM_cons, Option.bind_eq_bind]
          cases eb.evalR p env <;> cases rest.mapM (EBody.evalR p env) <;>
            simp [List.flatMap_cons, List.append_assoc]
        · rw [request_append_map_toR, eBody_evalR_spec, ih4]
          simp only [List.mapM_cons, Option.bind_eq_bind]
          cases eb.evalR p env <;> cases rest.mapM (EBody.evalR p env) <;>
            simp [List.flatMap_cons]
  obtain ⟨h1, h2, h3, h4⟩ := hebs_spec (eb₁ :: ebs)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [lm_request_append]
    obtain ⟨rx, hrx⟩ := Option.isSome_iff_exists.mp hreqIdx
    simp only [hrx, hreqIns, Option.bind_some, Option.map_some]
    cases hr0 : Exec.request p env ((eb₁ :: ebs).flatMap fun eb => [.idx false true [k]] ++ eb.ops ++ [.ins true 1]) <;>
      cases hr1 : Exec.request p env ((eb₁ :: ebs).flatMap EBody.ops) <;> simp_all
  · rw [request_append_map_toR, request_append_map_toR, hreqIns, htorIdx, htorIns, h4, h3]
    cases (eb₁ :: ebs).mapM (EBody.evalR p env) <;> simp
  · intro act
    have hidx_act : (ledgerGroups p env act [.idx false true [k]]).isSome = true := by
      cases act with | false => exact hlgF | true => exact hlgT
    have hins_act : (ledgerGroups p env act [.ins true 1]).isSome = true := by
      cases act with | false => exact hlgInsF | true => exact hlgInsT
    obtain ⟨gx, hgx⟩ := Option.isSome_iff_exists.mp hidx_act
    obtain ⟨gy, hgy⟩ := Option.isSome_iff_exists.mp hins_act
    simp only [lm_ledgerGroups_append, hgx, hgy, Option.bind_some, Option.map_some]
    have h2a := h2 act
    cases hg1 : ledgerGroups p env act ((eb₁ :: ebs).flatMap fun eb => [.idx false true [k]] ++ eb.ops ++ [.ins true 1]) <;>
      cases hg2 : ledgerGroups p env act ((eb₁ :: ebs).flatMap EBody.ops) <;> simp_all
  · intro reqB reqO hB hO
    have hnpB : ∀ op ∈ [.idx false true [k]] ++ (eb₁ :: ebs).flatMap EBody.ops ++ [.ins true 1],
        ∀ c a r, op ≠ .popeq c a r := by
      intro op hop
      rcases List.mem_append.mp hop with hop1 | hop2
      · rcases List.mem_append.mp hop1 with hidx | hmid
        · simp at hidx; subst hidx; intro _ _ _ hbad; cases hbad
        · exact no_popeq_ebodies _ op hmid
      · simp at hop2; subst hop2; intro _ _ _ hbad; cases hbad
    rw [popeqAligns_nil_of_no_popeq p env hnpB hB,
        popeqAligns_nil_of_no_popeq p env (no_popeq_orig k (eb₁ :: ebs)) hO]
  · intro s H hs
    rw [request_append_map_toR, request_append_map_toR, hreqIns, htorIdx, htorIns, h4, h3]
    cases hm : (eb₁ :: ebs).mapM (EBody.evalR p env) with
    | none => rfl
    | some rbs =>
        cases ebs with
        | nil =>
            simp only [List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.pure_def,
              Option.bind_some] at hm
            obtain ⟨rb₁, _, hm1⟩ := bind_some_elim hm
            simp only [Option.some.injEq] at hm1
            subst hm1
            simp [List.flatMap_cons, List.flatMap_nil]
        | cons eb₂ ebs' =>
            simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def] at hm
            obtain ⟨rb₁, _, hm1⟩ := bind_some_elim hm
            obtain ⟨rbs2, hm2, hm3⟩ := bind_some_elim hm1
            simp only [Option.some.injEq] at hm3
            subst hm3
            obtain ⟨rb₂, _, hm2a⟩ := bind_some_elim hm2
            obtain ⟨rbs', _, hm2b⟩ := bind_some_elim hm2a
            simp only [Option.some.injEq] at hm2b
            subst hm2b
            simp only [Option.map_some, Option.bind_some, List.flatMap_cons]
            exact (batchChain_runR H kv rb₁ rb₂ rbs' s hs).symm

private theorem batchOps_noJumps : ∀ (fuel : Nat) (ops : List (Op Expr)),
    noJumps ops = true → noJumps (batchOps fuel ops) = true
  | 0, ops, h => h
  | _ + 1, [], h => h
  | fuel + 1, op :: rest, h => by
      have hnj_rest : noJumps rest = true := by
        simp only [noJumps, List.all_cons, Bool.and_eq_true] at h; exact h.2
      unfold batchOps
      cases hm : matchHead (op :: rest) with
      | none =>
          simp only [noJumps, List.all_cons, Bool.and_eq_true] at h ⊢
          exact ⟨h.1, batchOps_noJumps fuel rest hnj_rest⟩
      | some p0 =>
          rcases p0 with ⟨k, b1, after1⟩
          rcases hps : peelSame k fuel after1 with ⟨n, bs, tail⟩
          simp only [hps]
          by_cases hc : (1 ≤ n && ruleCTailSafe tail) = true
          · simp only [hc, ite_true]
            simp only [Bool.and_eq_true] at hc
            obtain ⟨_, hts⟩ := hc
            obtain ⟨eb₁, _, rfl, hops⟩ := matchHead_spec hm
            obtain ⟨ebs, _, rfl, _⟩ := peelSame_spec k fuel after1 hps
            have htail : noJumps tail = true := ruleCTailSafe_noJumps tail hts
            have hebs := noJumps_ebodies (eb₁ :: ebs)
            rw [List.flatMap_cons] at hebs
            simp only [noJumps, List.all_cons, List.all_nil, List.all_append, Bool.and_eq_true] at hebs htail ⊢
            simp only [hebs.1, hebs.2, htail, and_self]
          · simp only [hc, Bool.false_eq_true, ite_false]
            simp only [noJumps, List.all_cons, Bool.and_eq_true] at h ⊢
            exact ⟨h.1, batchOps_noJumps fuel rest hnj_rest⟩

private theorem exec_skip_zero (H : Hooks) {op : ROp} (hskip : op.skipMax = 0)
    {s s' : VmState} {k : Nat} (hx : op.exec H s = some (s', k)) : k = 0 :=
  Nat.le_zero.mp (hskip ▸ exec_skip H hx)

private theorem batchOps_spec (p : Prims) (env : Env) :
    ∀ (fuel : Nat) (ops : List (Op Expr)), noJumps ops = true →
      (Exec.request p env (batchOps fuel ops)).isSome = (Exec.request p env ops).isSome ∧
      ((Exec.request p env (batchOps fuel ops)).bind (List.mapM Op.toR)).isSome =
        ((Exec.request p env ops).bind (List.mapM Op.toR)).isSome ∧
      (∀ act, (ledgerGroups p env act (batchOps fuel ops)).isSome = (ledgerGroups p env act ops).isSome) ∧
      (∀ reqB reqO, Exec.request p env (batchOps fuel ops) = some reqB → Exec.request p env ops = some reqO →
        popeqAligns reqB = popeqAligns reqO) ∧
      (∀ s H, CacheKeysOk s →
        (((Exec.request p env (batchOps fuel ops)).bind (List.mapM Op.toR)).bind fun rops =>
          (runR H rops s).map (·.er [])) =
        (((Exec.request p env ops).bind (List.mapM Op.toR)).bind fun rops =>
          (runR H rops s).map (·.er [])))
  | 0, ops, _ => ⟨rfl, rfl, fun _ => rfl, fun _ _ h1 h2 => by dsimp [batchOps] at h1; rw [h1] at h2; cases h2; rfl, fun _ _ _ => rfl⟩
  | _ + 1, [], _ => ⟨rfl, rfl, fun _ => rfl, fun _ _ h1 h2 => by dsimp [batchOps] at h1; rw [h1] at h2; cases h2; rfl, fun _ _ _ => rfl⟩
  | fuel + 1, op :: rest, hnj => by
      have hnj_rest : noJumps rest = true := by
        simp only [noJumps, List.all_cons, Bool.and_eq_true] at hnj; exact hnj.2
      have hnj_op : ∀ n, op ≠ .branch n ∧ op ≠ .jmp n := by
        intro n
        simp only [noJumps, List.all_cons, Bool.and_eq_true] at hnj
        have h1 := hnj.1
        cases op with
        | branch _ => simp at h1
        | jmp _ => simp at h1
        | _ => constructor <;> intro h <;> cases h
      have step_keep :
          (Exec.request p env (op :: batchOps fuel rest)).isSome = (Exec.request p env (op :: rest)).isSome ∧
          ((Exec.request p env (op :: batchOps fuel rest)).bind (List.mapM Op.toR)).isSome =
            ((Exec.request p env (op :: rest)).bind (List.mapM Op.toR)).isSome ∧
          (∀ act, (ledgerGroups p env act (op :: batchOps fuel rest)).isSome = (ledgerGroups p env act (op :: rest)).isSome) ∧
          (∀ reqB reqO, Exec.request p env (op :: batchOps fuel rest) = some reqB →
            Exec.request p env (op :: rest) = some reqO → popeqAligns reqB = popeqAligns reqO) ∧
          (∀ s H, CacheKeysOk s →
            (((Exec.request p env (op :: batchOps fuel rest)).bind (List.mapM Op.toR)).bind fun rops =>
              (runR H rops s).map (·.er [])) =
            (((Exec.request p env (op :: rest)).bind (List.mapM Op.toR)).bind fun rops =>
              (runR H rops s).map (·.er []))) := by
        obtain ⟨ih1, ih_toR, ih2, ih3, ih4⟩ := batchOps_spec p env fuel rest hnj_rest
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · simp only [Exec.request, Option.bind_eq_bind]
          cases op.mapM (Expr.eval p env) with
          | none => rfl
          | some op' =>
              cases hrb : Exec.request p env (batchOps fuel rest) <;>
                cases hro : Exec.request p env rest <;> simp_all
        · simp only [Exec.request, Option.bind_eq_bind]
          cases op.mapM (Expr.eval p env) with
          | none => rfl
          | some op' =>
              cases hrb : Exec.request p env (batchOps fuel rest) <;>
                cases hro : Exec.request p env rest
              · rfl
              · simp [hrb, hro] at ih1
              · simp [hrb, hro] at ih1
              · rename_i rB0 rO0
                simp only [Option.pure_def, Option.bind_some, List.mapM_cons, Option.bind_eq_bind]
                cases Op.toR (Exec.blank op') with
                | none => rfl
                | some r0 =>
                    simp only [hrb, hro, Option.bind_some] at ih_toR
                    cases htB : rB0.mapM Op.toR <;> cases htO : rO0.mapM Op.toR <;> simp_all
        · intro act
          simp only [ledgerGroups, Option.bind_eq_bind]
          cases Expr.evalList p env (op.encode Expr.const) with
          | none => rfl
          | some _ =>
              have ih2a := ih2 act
              cases hlB : ledgerGroups p env act (batchOps fuel rest) <;>
                cases hlO : ledgerGroups p env act rest <;> simp_all
        · intro reqB reqO hB hO
          simp only [Exec.request, Option.bind_eq_bind] at hB hO
          obtain ⟨op', hm, hB1⟩ := bind_some_elim hB
          obtain ⟨reqB', hB2, hBeq⟩ := bind_some_elim hB1
          simp only [hm, Option.bind_some] at hO
          obtain ⟨reqO', hO2, hOeq⟩ := bind_some_elim hO
          simp only [Option.pure_def, Option.some.injEq] at hBeq hOeq
          subst hBeq; subst hOeq
          have ih3' := ih3 reqB' reqO' hB2 hO2
          cases Exec.blank op' <;> simp [popeqAligns, ih3']
        · intro s H hs
          simp only [Exec.request, Option.bind_eq_bind]
          cases hm : op.mapM (Expr.eval p env) with
          | none => rfl
          | some op' =>
              simp only [Option.bind_some]
              cases hB : Exec.request p env (batchOps fuel rest) <;>
                cases hO : Exec.request p env rest
              · rfl
              · simp [hB, hO] at ih1
              · simp [hB, hO] at ih1
              · rename_i reqB' reqO'
                simp only [Option.pure_def, Option.bind_some, List.mapM_cons, Option.bind_eq_bind]
                cases htor : Op.toR (Exec.blank op') with
                | none => rfl
                | some r0 =>
                    simp only [Option.bind_some]
                    have hskip : r0.skipMax = 0 := by
                      rw [(toR_props htor).1, blank_skipN, mapM_skipN hm]
                      cases op <;> simp only [Op.skipN]
                      · exact absurd rfl (hnj_op _).1
                      · exact absurd rfl (hnj_op _).2
                    have hih4 := fun s' hs' => ih4 s' H hs'
                    simp only [hB, hO, Option.bind_some] at hih4 ih_toR
                    cases htB : reqB'.mapM Op.toR <;> cases htO : reqO'.mapM Op.toR
                    · rfl
                    · simp [htB, htO] at ih_toR
                    · simp [htB, htO] at ih_toR
                    · rename_i rrestB rrestO
                      simp only [Option.bind_some]
                      rw [runR_cons, runR_cons]
                      cases hx : r0.exec H s with
                      | none => rfl
                      | some pk =>
                          have hk0 : pk.2 = 0 := exec_skip_zero H hskip hx
                          simp only [hk0, Option.bind_some, List.drop_zero, Nat.not_lt_zero, ite_false]
                          split
                          · rfl
                          · have := hih4 pk.1 (rop_exec_cacheKeys H r0 s pk.1 pk.2 hs hx)
                            simp only [htB, htO, Option.bind_some] at this
                            exact this
      unfold batchOps
      cases hm : matchHead (op :: rest) with
      | none => exact step_keep
      | some p0 =>
          rcases p0 with ⟨k, b1, after1⟩
          rcases hps : peelSame k fuel after1 with ⟨n, bs, tail⟩
          simp only [hps]
          by_cases hc : (1 ≤ n && ruleCTailSafe tail) = true
          · simp only [hc, ite_true]
            simp only [Bool.and_eq_true] at hc
            obtain ⟨hn1, hts⟩ := hc
            obtain ⟨eb₁, hk, rfl, hops⟩ := matchHead_spec hm
            obtain ⟨ebs, hlen, rfl, hafter⟩ := peelSame_spec k fuel after1 hps
            rw [hafter] at hops
            cases ebs with
            | nil => simp at hlen hn1; omega
            | cons eb₂ ebs' =>
                let chainO := (eb₁ :: eb₂ :: ebs').flatMap fun eb => [.idx false true [k]] ++ eb.ops ++ [.ins true 1]
                let chainB := [.idx false true [k]] ++ ((eb₁ :: eb₂ :: ebs').flatMap EBody.ops) ++ [.ins true 1]
                have hops' : op :: rest = chainO ++ tail := by
                  simpa [chainO, List.flatMap_cons, List.append_assoc] using hops
                have hbat' : .idx false true [k] :: (eb₁.ops ++ (eb₂ :: ebs').flatMap EBody.ops ++ [.ins true 1] ++ tail) = chainB ++ tail := by
                  simp [chainB, List.flatMap_cons, List.append_assoc]
                rw [hops', hbat']
                obtain ⟨hc1, hcToR, hc2, hc3, hc4⟩ := chain_isSome_and_toR p env hk eb₁ (eb₂ :: ebs')
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · rw [lm_request_append p env chainB tail, lm_request_append p env chainO tail]
                  cases hcB : Exec.request p env chainB <;> cases hcO : Exec.request p env chainO
                  · rfl
                  · rw [hcB, hcO] at hc1; cases hc1
                  · rw [hcB, hcO] at hc1; cases hc1
                  · simp [Option.bind_some]
                · rw [request_append_map_toR p env chainB tail, request_append_map_toR p env chainO tail]
                  cases hcB : (Exec.request p env chainB).bind (List.mapM Op.toR) <;>
                    cases hcO : (Exec.request p env chainO).bind (List.mapM Op.toR)
                  · rfl
                  · rw [hcB, hcO] at hcToR; cases hcToR
                  · rw [hcB, hcO] at hcToR; cases hcToR
                  · cases (Exec.request p env tail).bind (List.mapM Op.toR) <;> simp
                · intro act
                  rw [lm_ledgerGroups_append p env act chainB tail, lm_ledgerGroups_append p env act chainO tail]
                  have hc2a := hc2 act
                  cases hcB : ledgerGroups p env act chainB <;> cases hcO : ledgerGroups p env act chainO
                  · rfl
                  · rw [hcB, hcO] at hc2a; cases hc2a
                  · rw [hcB, hcO] at hc2a; cases hc2a
                  · simp [Option.bind_some]
                · intro reqB reqO hB hO
                  rw [lm_request_append p env chainB tail] at hB
                  rw [lm_request_append p env chainO tail] at hO
                  obtain ⟨rcB, hrcB, htB⟩ := bind_some_elim hB
                  obtain ⟨rcO, hrcO, htO⟩ := bind_some_elim hO
                  cases hrtB : Exec.request p env tail with
                  | none => simp [hrtB] at htB
                  | some rt =>
                      simp only [hrtB, Option.map_some, Option.some.injEq] at htB htO
                      subst htB; subst htO
                      rw [popeqAligns_append, popeqAligns_append, hc3 rcB rcO hrcB hrcO]
                · intro s H hs
                  rw [request_append_map_toR p env chainB tail, request_append_map_toR p env chainO tail]
                  cases htailR : (Exec.request p env tail).bind (List.mapM Op.toR) with
                  | none =>
                      cases (Exec.request p env chainB).bind (List.mapM Op.toR) <;>
                        cases (Exec.request p env chainO).bind (List.mapM Op.toR) <;> rfl
                  | some rTail =>
                      have htailNJ : noJumps tail = true := ruleCTailSafe_noJumps tail hts
                      have htailReq : ∃ reqT, Exec.request p env tail = some reqT ∧ reqT.mapM Op.toR = some rTail := by
                        cases hqt : Exec.request p env tail with
                        | none => simp [hqt] at htailR
                        | some reqT => exact ⟨reqT, rfl, by simpa [hqt] using htailR⟩
                      obtain ⟨reqT, hreqT, htoT⟩ := htailReq
                      have hNJ_B : noJumps chainB = true := by
                        have hebs := noJumps_ebodies (eb₁ :: eb₂ :: ebs')
                        simp only [chainB, noJumps, List.all_append, List.all_cons, List.all_nil,
                          Bool.and_eq_true] at hebs ⊢
                        simp only [hebs, and_self]
                      have hNJ_O : noJumps chainO = true := by
                        have : noJumps (chainO ++ tail) = true := hops' ▸ hnj
                        simp only [noJumps, List.all_append, Bool.and_eq_true] at this
                        exact this.1
                      have hc4s := hc4 s H hs
                      cases hcbR : (Exec.request p env chainB).bind (List.mapM Op.toR) <;>
                        cases hcoR : (Exec.request p env chainO).bind (List.mapM Op.toR)
                      · rfl
                      · rw [hcbR, hcoR] at hcToR; cases hcToR
                      · rw [hcbR, hcoR] at hcToR; cases hcToR
                      · rename_i rChainB rChainO
                        simp only [Option.bind_some, Option.map_some]
                        have hjB : jclosed rChainB := by
                          cases hqb : Exec.request p env chainB with
                          | none => simp [hqb] at hcbR
                          | some qb => exact noJumps_jclosed hNJ_B hqb (by simpa [hqb] using hcbR)
                        have hjO : jclosed rChainO := by
                          cases hqo : Exec.request p env chainO with
                          | none => simp [hqo] at hcoR
                          | some qo => exact noJumps_jclosed hNJ_O hqo (by simpa [hqo] using hcoR)
                        rw [runR_append H rTail rChainB.length rChainB (Nat.le_refl _) hjB,
                          runR_append H rTail rChainO.length rChainO (Nat.le_refl _) hjO]
                        dsimp only [chainB, chainO] at hcbR hcoR
                        simp only [hcbR, hcoR, Option.bind_some] at hc4s
                        cases hmB : runR H rChainB s <;> cases hmO : runR H rChainO s
                        · rfl
                        · simp [hmB, hmO] at hc4s
                        · simp [hmB, hmO] at hc4s
                        · rename_i sMidB sMidO
                          simp only [hmB, hmO, Option.map_some, Option.some.injEq] at hc4s
                          simp only [Option.bind_some]
                          exact runR_er_ruleC p env H tail.length tail reqT rTail sMidB sMidO
                            (Nat.le_refl _) hts hreqT htoT
                            (runR_cacheKeys H rChainB s sMidB hs hmB)
                            (runR_cacheKeys H rChainO s sMidO hs hmO) hc4s
          · simp only [hc, Bool.false_eq_true, ite_false]; exact step_keep

/-! ## `checkLedger` preservation, `ledgerOracle` equivalence, and `Pass.SoundLedger` -/

private theorem batchOps_isEmpty : ∀ (fuel : Nat) (ops : List (Op Expr)),
    (batchOps fuel ops).isEmpty = ops.isEmpty
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | fuel + 1, op :: rest => by
      unfold batchOps
      cases hm : matchHead (op :: rest) with
      | none => rfl
      | some p0 =>
          rcases p0 with ⟨k, b1, after1⟩
          rcases hps : peelSame k fuel after1 with ⟨n, bs, tail⟩
          simp only [hps]
          by_cases hc : (1 ≤ n && ruleCTailSafe tail) = true <;> simp [hc]

private theorem allResults_append (a b : List (Op Expr)) :
    allResults (a ++ b) = allResults a ++ allResults b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp [allResults, List.append_assoc]

private theorem allResults_ebody (eb : EBody) : allResults eb.ops = [] := by
  cases eb <;> rfl

private theorem allResults_ebodies : ∀ (l : List EBody), allResults (l.flatMap EBody.ops) = []
  | [] => rfl
  | eb :: rest => by
      simp only [List.flatMap_cons, allResults_append, allResults_ebody, allResults_ebodies rest, List.nil_append]

private theorem allResults_orig (k : Aligned Expr) : ∀ (l : List EBody),
    allResults (l.flatMap fun eb => [.idx false true [k]] ++ eb.ops ++ [.ins true 1]) = []
  | [] => rfl
  | eb :: rest => by
      simp only [List.flatMap_cons, allResults_append, allResults_orig k rest, allResults_ebody]
      rfl

private theorem batchOps_allResults : ∀ (fuel : Nat) (ops : List (Op Expr)),
    allResults (batchOps fuel ops) = allResults ops
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | fuel + 1, op :: rest => by
      unfold batchOps
      cases hm : matchHead (op :: rest) with
      | none =>
          change Op.results op ++ allResults (batchOps fuel rest) = Op.results op ++ allResults rest
          rw [batchOps_allResults fuel rest]
      | some p0 =>
          rcases p0 with ⟨k, b1, after1⟩
          rcases hps : peelSame k fuel after1 with ⟨n, bs, tail⟩
          simp only [hps]
          by_cases hc : (1 ≤ n && ruleCTailSafe tail) = true
          · simp only [hc, ite_true]
            obtain ⟨eb₁, _, rfl, hops⟩ := matchHead_spec hm
            obtain ⟨ebs, _, rfl, hafter⟩ := peelSame_spec k fuel after1 hps
            rw [hafter] at hops
            have hBat : .idx false true [k] :: (eb₁.ops ++ ebs.flatMap EBody.ops ++ [.ins true 1] ++ tail) =
                ([.idx false true [k]] ++ (eb₁ :: ebs).flatMap EBody.ops ++ [.ins true 1]) ++ tail := by
              simp [List.flatMap_cons, List.append_assoc]
            have hOri : op :: rest =
                ((eb₁ :: ebs).flatMap fun eb => [.idx false true [k]] ++ eb.ops ++ [.ins true 1]) ++ tail := by
              simpa [List.flatMap_cons, List.append_assoc] using hops
            rw [hBat, hOri]
            rw [allResults_append _ tail, allResults_append _ tail,
              allResults_append _ [.ins true 1], allResults_append [.idx false true [k]],
              allResults_ebodies, allResults_orig k (eb₁ :: ebs)]
            rfl
          · simp only [hc, Bool.false_eq_true, ite_false]
            change Op.results op ++ allResults (batchOps fuel rest) = Op.results op ++ allResults rest
            rw [batchOps_allResults fuel rest]

private theorem isConstKey_vars {k : Aligned Expr} (hk : isConstKey k = true) :
    Expr.varsList ((Op.idx false true [k]).blank.encode Expr.const) = [] := by
  simp only [isConstKey, Bool.and_eq_true] at hk
  have hisConst : k.vals.all (fun e => match e with | .const _ => true | _ => false) = true := by
    rw [List.all_eq_true] at hk ⊢
    intro e he
    have := hk.1 e he
    cases e <;> simp [Expr.isConst] at this ⊢
  have henc : (((Op.idx false true [k]).blank.encode Expr.const).all fun e =>
      match e with | .const _ => true | _ => false) = true := by
    simp only [Op.blank, Op.encode, Aligned.encode, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.all_cons, List.all_append, Bool.true_and, Bool.and_eq_true]
    exact ⟨by simp [List.all_eq_true], hisConst⟩
  exact isConst_varsList _ henc

private theorem vars_ebodies (k : Aligned Expr) (hk : Expr.varsList ((Op.idx false true [k]).blank.encode Expr.const) = []) :
    ∀ (l : List EBody),
      (l.flatMap fun eb => [.idx false true [k]] ++ eb.ops ++ [.ins true 1]).flatMap
          (fun op => Expr.varsList (op.blank.encode Expr.const)) =
        (l.flatMap EBody.ops).flatMap (fun op => Expr.varsList (op.blank.encode Expr.const))
  | [] => rfl
  | eb :: rest => by
      have ih := vars_ebodies k hk rest
      simp only [List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
        hk, List.nil_append]
      have hins : Expr.varsList ((Op.ins true 1).blank.encode Expr.const) = [] := rfl
      rw [hins, List.append_nil, ih]

private theorem batchOps_vars : ∀ (fuel : Nat) (ops : List (Op Expr)),
    (batchOps fuel ops).flatMap (fun op => Expr.varsList (op.blank.encode Expr.const)) =
      ops.flatMap (fun op => Expr.varsList (op.blank.encode Expr.const))
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | fuel + 1, op :: rest => by
      unfold batchOps
      cases hm : matchHead (op :: rest) with
      | none => simp only [List.flatMap_cons, batchOps_vars fuel rest]
      | some p0 =>
          rcases p0 with ⟨k, b1, after1⟩
          rcases hps : peelSame k fuel after1 with ⟨n, bs, tail⟩
          simp only [hps]
          by_cases hc : (1 ≤ n && ruleCTailSafe tail) = true
          · simp only [hc, ite_true]
            obtain ⟨eb₁, hk, rfl, hops⟩ := matchHead_spec hm
            obtain ⟨ebs, _, rfl, hafter⟩ := peelSame_spec k fuel after1 hps
            rw [hafter] at hops
            have hkvars := isConstKey_vars hk
            have hBat : .idx false true [k] :: (eb₁.ops ++ ebs.flatMap EBody.ops ++ [.ins true 1] ++ tail) =
                ([.idx false true [k]] ++ (eb₁ :: ebs).flatMap EBody.ops ++ [.ins true 1]) ++ tail := by
              simp [List.flatMap_cons, List.append_assoc]
            have hOri : op :: rest =
                ((eb₁ :: ebs).flatMap fun eb => [.idx false true [k]] ++ eb.ops ++ [.ins true 1]) ++ tail := by
              simpa [List.flatMap_cons, List.append_assoc] using hops
            rw [hBat, hOri]
            have hins : Expr.varsList ((Op.ins true 1).blank.encode Expr.const) = [] := rfl
            simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, hkvars, hins,
              List.nil_append, List.append_nil, ← vars_ebodies k hkvars ebs]
          · simp only [hc, Bool.false_eq_true, ite_false, List.flatMap_cons, batchOps_vars fuel rest]

private theorem batchStmt_ledgerProblem (s : Stmt) :
    (batchStmt s).ledgerProblem = s.ledgerProblem := by
  cases s with
  | ledger g rs ops =>
      unfold batchStmt
      cases hc : (decide (ops.length ≤ 10000) && noJumps ops) with
      | false => simp only [hc, Bool.false_eq_true, ite_false]
      | true => simp only [hc, ite_true, Stmt.ledgerProblem, ledgerProblem, batchOps_allResults, batchOps_vars]
  | bind _ _ _ | assert _ _ | constrain _ _ | witness _ _ _ _ _ | bindVal _ _ _ | constrainEq _ _
  | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ => rfl

private theorem query_of_er_eq (H : Hooks) {r₁ r₂ : List ROp} {q : LedgerState}
    (h : (runR H r₁ q.vm).map (·.er []) = (runR H r₂ q.vm).map (·.er [])) :
    query H r₁ q = query H r₂ q := by
  unfold query
  cases h1 : runR H r₁ q.vm with
  | none =>
      cases h2 : runR H r₂ q.vm with
      | none => simp only [Option.bind_eq_bind, Option.bind_none]
      | some _ => simp [h1, h2] at h
  | some s1 =>
      cases h2 : runR H r₂ q.vm with
      | none => simp [h1, h2] at h
      | some s2 =>
          rw [h1, h2] at h
          simp only [Option.map_some, Option.some.injEq] at h
          have hrs : (s1.er []).reads = (s2.er []).reads := congrArg VmState.reads h
          have hstk : (s1.er []).stack = (s2.er []).stack := congrArg VmState.stack h
          have hck : (s1.er []).ckpts = (s2.er []).ckpts := congrArg VmState.ckpts h
          dsimp [VmState.er] at hrs hstk hck
          simp only [Option.bind_eq_bind, Option.bind_some]
          rw [hrs, hck]
          rcases hs1 : s1.stack with _ | ⟨a1, _ | ⟨b1, _ | ⟨c1, _ | ⟨d1, _⟩⟩⟩⟩ <;>
            rcases hs2 : s2.stack with _ | ⟨a2, _ | ⟨b2, _ | ⟨c2, _ | ⟨d2, _⟩⟩⟩⟩ <;>
            simp [hs1, hs2] at hstk ⊢
          simp only [Entry.er, Entry.mk.injEq] at hstk
          obtain ⟨⟨haV, haS, _⟩, ⟨hbV, _, _⟩, _⟩ := hstk
          simp only [haV, haS, hbV]

private theorem batchOps_ledgerOracle (p : Prims) (env : Env) (H : Hooks) (q : LedgerState)
    (ops : List (Op Expr)) (hnj : noJumps ops = true) :
    ((Exec.request p env (batchOps ops.length ops)).bind (ledgerOracle H · q)) =
      ((Exec.request p env ops).bind (ledgerOracle H · q)) := by
  obtain ⟨h1, htoR, _, h3, h4⟩ := batchOps_spec p env ops.length ops hnj
  have hvm := h4 q.vm H (vm_init_cacheKeys q)
  cases hreqB : Exec.request p env (batchOps ops.length ops) <;>
    cases hreqO : Exec.request p env ops
  · rfl
  · rw [hreqB, hreqO] at h1; cases h1
  · rw [hreqB, hreqO] at h1; cases h1
  · rename_i reqB reqO
    simp only [Option.bind_some, ledgerOracle, Option.bind_eq_bind]
    simp only [hreqB, hreqO, Option.bind_some] at htoR hvm
    cases htB : reqB.mapM Op.toR <;> cases htO : reqO.mapM Op.toR
    · rfl
    · rw [htB, htO] at htoR; cases htoR
    · rw [htB, htO] at htoR; cases htoR
    · rename_i rB rO
      simp only [htB, htO, Option.bind_some] at hvm
      simp only [Option.bind_some]
      rw [query_of_er_eq H hvm]
      cases query H rO q with
      | none => rfl
      | some rq => simp only [Option.bind_some, h3 reqB reqO hreqB hreqO]

def SameObs {ω σ : Type} (s₁ s₂ : Exec.State ω σ) : Prop :=
  s₁.env = s₂.env ∧ s₁.priv = s₂.priv ∧ s₁.pub = s₂.pub ∧
    s₁.private_ = s₂.private_ ∧ s₁.ledger = s₂.ledger

/-- Two states that agree on everything observable stay so after running the same statement. -/
theorem step_sameObs {ω : Type} (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState)
    {s₁ s₂ : Exec.State ω LedgerState} (hs : SameObs s₁ s₂) (st0 : Stmt) :
    match Exec.step p (oracles H w) s₁ st0, Exec.step p (oracles H w) s₂ st0 with
    | none, none => True
    | some s₁', some s₂' => SameObs s₁' s₂'
    | _, _ => False := by
  obtain ⟨henv, hpriv, hpub, hprv, hled⟩ := hs
  cases st0 with
  | bind v _ e =>
      simp only [Exec.step, Option.bind_eq_bind, henv]
      cases he : e.eval p s₂.env <;> simp [SameObs, hpriv, hpub, hprv, hled]
  | assert c _ =>
      simp only [Exec.step, Option.bind_eq_bind, henv]
      cases hc : c.eval p s₂.env with
      | none => simp
      | some v => cases hb : asBool v with
        | none => simp [hb]
        | some b => cases b <;> simp [hb, SameObs, henv, hpriv, hpub, hprv, hled]
  | constrain e r =>
      simp only [Exec.step, Option.bind_eq_bind, henv]
      cases he : e.eval p s₂.env with
      | none => simp
      | some v => by_cases hr : r.holds v <;> simp [hr, SameObs, henv, hpriv, hpub, hprv, hled]
  | witness g name args outs _ =>
      simp only [Exec.step, Option.bind_eq_bind, henv, hprv, hled, oracles]
      cases hg0 : g.eval p s₂.env with
      | none => simp
      | some gv =>
          cases ho : outs.isEmpty with
          | true =>
              simp only [ite_true]
              by_cases hg : gv = 1
              · simp only [hg]
                cases ha : Expr.evalList p s₂.env args with
                | none => simp
                | some avs =>
                    cases hw : w name avs s₂.private_ s₂.ledger with
                    | none => simp [hw]
                    | some res =>
                        cases hre : res.1.isEmpty <;>
                          simp_all [SameObs]
              · simp [hg, SameObs, henv, hpriv, hpub, hprv, hled]
          | false =>
              simp only [Bool.false_eq_true, ite_false]
              cases hb : asBool gv with
              | none => simp [hb]
              | some b =>
                  cases b with
                  | false =>
                      cases hass : assign s₂.env outs (outs.map fun _ => 0) with
                      | none => simp [hb]
                      | some _ => simp [hb, SameObs, hpriv, hpub]
                  | true =>
                      cases ha : Expr.evalList p s₂.env args with
                      | none => simp [hb]
                      | some avs =>
                          cases hw : w name avs s₂.private_ s₂.ledger with
                          | none => simp [hb, hw]
                          | some res =>
                              cases hass : assign s₂.env outs res.1 with
                              | none => simp [hb, hw, hass]
                              | some _ => simp [hb, hw, hass, SameObs, hpriv, hpub]
  | ledger g rs ops =>
      simp only [Exec.step, Option.bind_eq_bind, henv, hled]
      cases hg0 : g.eval p s₂.env with
      | none => simp
      | some gv =>
          cases hne : rs.isEmpty && ops.isEmpty with
          | true => simp [SameObs, henv, hpriv, hpub, hprv, hled]
          | false =>
              simp only [Bool.false_eq_true, ite_false]
              cases hb : asBool gv with
              | none => simp [hb]
              | some b =>
                  cases b with
                  | false =>
                      cases hass : assign s₂.env (rs.map fun v => (v, none)) (rs.map fun _ => 0) with
                      | none => simp [hb]
                      | some env' =>
                          cases hlg : ledgerGroups p env' false ops with
                          | none => simp [hb, hlg]
                          | some _ => simp [hb, hlg, SameObs, hpriv, hpub, hprv]
                  | true =>
                      cases hreq : Exec.request p s₂.env ops with
                      | none => simp [hb]
                      | some req =>
                          cases hle : (oracles H w).ledger req s₂.ledger with
                          | none => simp [hb, hle]
                          | some res =>
                              cases hass : assign s₂.env (rs.map fun v => (v, none)) res.1 with
                              | none => simp [hb, hle, hass]
                              | some env' =>
                                  cases hlg : ledgerGroups p env' true ops with
                                  | none => simp [hb, hle, hass, hlg]
                                  | some _ => simp [hb, hle, hass, hlg, SameObs, hpriv, hpub, hprv]
  | bindVal v _ e =>
      simp only [Exec.step, Option.bind_eq_bind, henv]
      cases he : e.evalVal p s₂.env <;> simp [SameObs, hpriv, hpub, hprv, hled]
  | constrainEq a b =>
      simp only [Exec.step, Option.bind_eq_bind, henv]
      cases ha : a.evalVal p s₂.env with
      | none => simp
      | some va => cases hb : b.evalVal p s₂.env with
        | none => simp
        | some vb => by_cases h : va = vb <;> simp [h, SameObs, henv, hpriv, hpub, hprv, hled]
  | unpack op inp outs =>
      simp only [Exec.step, Option.bind_eq_bind, henv]
      cases hi : inp.evalVal p s₂.env with
      | none => simp
      | some v => cases ho : UnpackOp.eval p op v with
        | none => simp [ho]
        | some vs => by_cases h : outs.length = vs.length <;> simp [ho, h, SameObs, hpriv, hpub, hprv, hled]
  | witnessTyped g name args outs _ =>
      simp only [Exec.step, Option.bind_eq_bind, henv, hprv, hled, oracles]
      cases hg0 : g.eval p s₂.env with
      | none => simp
      | some gv =>
          cases ho : outs.isEmpty with
          | true =>
              simp only [ite_true]
              by_cases hg : gv = 1
              · simp only [hg]
                cases ha : encodeArgList p s₂.env args with
                | none => simp
                | some avs =>
                    cases hw : w name avs s₂.private_ s₂.ledger with
                    | none => simp [hw]
                    | some res =>
                        cases hre : res.1.isEmpty <;>
                          simp_all [SameObs]
              · simp [hg, SameObs, henv, hpriv, hpub, hprv, hled]
          | false =>
              simp only [Bool.false_eq_true, ite_false]
              cases hb : asBool gv with
              | none => simp [hb]
              | some b =>
                  cases b with
                  | false =>
                      cases hass : readAllTyped p false s₂.env outs [] with
                      | none => simp [hb]
                      | some _ => simp [hb, SameObs, hpriv, hpub]
                  | true =>
                      cases ha : encodeArgList p s₂.env args with
                      | none => simp [hb]
                      | some avs =>
                          cases hw : w name avs s₂.private_ s₂.ledger with
                          | none => simp [hb, hw]
                          | some res =>
                              cases hass : assignTyped p s₂.env outs res.1 with
                              | none => simp [hb, hw, hass]
                              | some _ => simp [hb, hw, hass, SameObs, hpriv, hpub]
  | ledgerTyped g rs ops =>
      simp only [Exec.step, Option.bind_eq_bind, henv, hled]
      cases hg0 : g.eval p s₂.env with
      | none => simp
      | some gv =>
          cases hne : rs.isEmpty && ops.isEmpty with
          | true => simp [SameObs, henv, hpriv, hpub, hprv, hled]
          | false =>
              simp only [Bool.false_eq_true, ite_false]
              cases hb : asBool gv with
              | none => simp [hb]
              | some b =>
                  cases b with
                  | false =>
                      cases hass : readLedgerTyped p false s₂.env rs [] with
                      | none => simp [hb]
                      | some r =>
                          cases hlg : ledgerGroups p r.1 false ops with
                          | none => simp [hb, hlg]
                          | some _ => simp [hb, hlg, SameObs, hpriv, hpub, hprv]
                  | true =>
                      cases hreq : Exec.request p s₂.env ops with
                      | none => simp [hb]
                      | some req =>
                          cases hle : (oracles H w).ledger req s₂.ledger with
                          | none => simp [hb, hle]
                          | some res =>
                              cases hass : assignLedgerTyped p s₂.env rs res.1 with
                              | none => simp [hb, hle, hass]
                              | some env' =>
                                  cases hlg : ledgerGroups p env' true ops with
                                  | none => simp [hb, hle, hass, hlg]
                                  | some _ => simp [hb, hle, hass, hlg, SameObs, hpriv, hpub, hprv]

private theorem batchStmt_step {ω : Type} (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState)
    (st : Stmt) {s₁ s₂ : Exec.State ω LedgerState} (hs : SameObs s₁ s₂) :
    match Exec.step p (oracles H w) s₁ (batchStmt st), Exec.step p (oracles H w) s₂ st with
    | none, none => True
    | some s₁', some s₂' => SameObs s₁' s₂'
    | _, _ => False := by
  obtain ⟨henv, hpriv, hpub, hprv, hled⟩ := hs
  have hkeep := step_sameObs H p w ⟨henv, hpriv, hpub, hprv, hled⟩
  cases st with
  | bind _ _ _ | assert _ _ | constrain _ _ | witness _ _ _ _ _ | bindVal _ _ _ | constrainEq _ _
  | unpack _ _ _ | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ => exact hkeep _
  | ledger g rs ops =>
      unfold batchStmt
      by_cases hcond : (ops.length ≤ 10000 && noJumps ops) = true
      · simp only [hcond, ite_true]
        have hnj : noJumps ops = true := (Bool.and_eq_true .. |>.mp hcond).2
        have his := (batchOps_spec p s₂.env ops.length ops hnj).1
        have hor := batchOps_ledgerOracle p s₂.env H s₂.ledger ops hnj
        simp only [Exec.step, Option.bind_eq_bind, henv, hled, batchOps_isEmpty]
        cases hg0 : g.eval p s₂.env with
        | none => simp
        | some gv =>
            cases hne : rs.isEmpty && ops.isEmpty with
            | true => simp [SameObs, henv, hpriv, hpub, hprv, hled]
            | false =>
                simp only [Bool.false_eq_true, ite_false]
                cases hb : asBool gv with
                | none => simp [hb]
                | some b =>
                    cases b with
                    | false =>
                        cases hass : assign s₂.env (rs.map fun v => (v, none)) (rs.map fun _ => 0) with
                        | none => simp [hb]
                        | some env' =>
                            have hlgF := (batchOps_spec p env' ops.length ops hnj).2.2.1 false
                            simp only [hb, Option.bind_some]
                            cases hlgB : ledgerGroups p env' false (batchOps ops.length ops) <;>
                              cases hlgO : ledgerGroups p env' false ops <;>
                              simp_all [SameObs]
                    | true =>
                        simp only [oracles] at hor ⊢
                        cases hB : (Exec.request p s₂.env (batchOps ops.length ops)).bind (ledgerOracle H · s₂.ledger) <;>
                          cases hO : (Exec.request p s₂.env ops).bind (ledgerOracle H · s₂.ledger)
                        · cases hreqB : Exec.request p s₂.env (batchOps ops.length ops) <;>
                            cases hreqO : Exec.request p s₂.env ops
                          · simp [hb]
                          · rw [hreqB, hreqO] at his; cases his
                          · rw [hreqB, hreqO] at his; cases his
                          · simp_all [SameObs]
                        · rw [hB, hO] at hor; cases hor
                        · rw [hB, hO] at hor; cases hor
                        · rename_i rB rO
                          obtain ⟨reqB, hreqB, hleB⟩ := bind_some_elim hB
                          obtain ⟨reqO, hreqO, hleO⟩ := bind_some_elim hO
                          rw [hB, hO] at hor
                          simp only [Option.some.injEq] at hor; cases hor
                          simp only [hb, hreqB, hreqO, hleB, hleO, Option.bind_some]
                          cases hass : assign s₂.env (rs.map fun v => (v, none)) rB.1 with
                          | none => simp
                          | some env' =>
                              have hlgT := (batchOps_spec p env' ops.length ops hnj).2.2.1 true
                              cases hlgB : ledgerGroups p env' true (batchOps ops.length ops) <;>
                                cases hlgO : ledgerGroups p env' true ops <;>
                                simp_all [SameObs]
      · simp only [hcond, Bool.false_eq_true, ite_false]
        exact hkeep _

private theorem batchStmts_steps {ω : Type} (H : Hooks) (p : Prims) (w : WitnessOracle ω LedgerState) :
    ∀ (ss : List Stmt) {s₁ s₂ : Exec.State ω LedgerState}, SameObs s₁ s₂ →
      match Exec.steps p (oracles H w) (ss.map batchStmt) s₁, Exec.steps p (oracles H w) ss s₂ with
      | none, none => True
      | some s₁', some s₂' => SameObs s₁' s₂'
      | _, _ => False
  | [], _, _, hs => hs
  | st :: ss, s₁, s₂, hs => by
      simp only [List.map_cons, Exec.steps, Option.bind_eq_bind]
      have h1 := batchStmt_step H p w st hs
      cases hB : Exec.step p (oracles H w) s₁ (batchStmt st) <;>
        cases hO : Exec.step p (oracles H w) s₂ st <;> rw [hB, hO] at h1
      · simp [Option.bind_none]
      · cases h1
      · cases h1
      · exact batchStmts_steps H p w ss h1

end LedgerBatchPath

/-- `Circuit.ledgerBatchPath` is sound against the modelled ledger. -/
theorem Circuit.ledgerBatchPath_soundLedger : Pass.SoundLedger Circuit.ledgerBatchPath := by
  refine ⟨fun {ω} H p w _ c inputs pr σ _ => ?_⟩
  simp only [Exec.run, Circuit.ledgerBatchPath, List.toList_toArray, Option.bind_eq_bind]
  cases bindInputs p (fun _ => .native 0) c.inputs inputs with
  | none => rfl
  | some env0 =>
      simp only [Option.bind_some]
      have hs := LedgerBatchPath.batchStmts_steps H p w c.body.toList
        (s₁ := ⟨env0, [], [], [], pr, σ⟩) (s₂ := ⟨env0, [], [], [], pr, σ⟩)
        ⟨rfl, rfl, rfl, rfl, rfl⟩
      cases h1 : Exec.steps p (oracles H w) (c.body.toList.map LedgerBatchPath.batchStmt)
          ⟨env0, [], [], [], pr, σ⟩ with
      | none =>
          cases h2 : Exec.steps p (oracles H w) c.body.toList ⟨env0, [], [], [], pr, σ⟩ with
          | none => rfl
          | some r2 => rw [h1, h2] at hs; cases hs
      | some r1 =>
          cases h2 : Exec.steps p (oracles H w) c.body.toList ⟨env0, [], [], [], pr, σ⟩ with
          | none => rw [h1, h2] at hs; cases hs
          | some r2 =>
              rw [h1, h2] at hs
              obtain ⟨henv, hpriv, hpub, hprv, hled⟩ := hs
              simp only [Option.bind_some, henv]
              cases ho : evalOutputs p r2.env c.outputs with
              | none => simp
              | some outs =>
                  simp [Option.bind_some, Option.pure_def, Option.map_some,
                    Exec.Result.ledgerObservable, hpriv, hpub, hprv, hled]

/-- `Circuit.ledgerBatchPath` keeps ledger statements well formed. -/
theorem Circuit.ledgerBatchPath_checkLedger (c : Circuit) (h : c.checkLedger = .ok ()) :
    c.ledgerBatchPath.checkLedger = .ok () := by
  simp only [Circuit.checkLedger, Circuit.ledgerBatchPath, List.toList_toArray] at h ⊢
  rw [Bounds.checkLedgerFrom_ok] at h ⊢
  intro s hs
  obtain ⟨s0, hs0, rfl⟩ := List.mem_map.mp hs
  rw [LedgerBatchPath.batchStmt_ledgerProblem]
  exact h s0 hs0

end Damp.IR