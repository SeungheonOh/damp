/-
Soundness and ledger well-formedness of `Circuit.rangeOr`
(`Damp/Optimize/RangeOr.lean`, `Pass.Sound`).
-/
import Damp.Optimize.RangeOr
import Damp.Proofs.Optimize.Bounds
import Damp.Proofs.Optimize.MergeChecks

namespace Damp.IR
namespace RangeOr
open Damp.Zkir (Prims fitsBits)

private theorem asBool_ofBool (b : Bool) : asBool (Fr.ofBool b) = some b := by
  cases b <;> rfl

private theorem ofInt_neg_nat (n : Nat) : Fr.ofInt (-(n : Int)) = -(Fr.ofNat n) := by
  cases n with
  | zero => decide
  | succ m => rfl

private theorem fr_eq_of_add_neg {x b y : Fr} (h : x + -b = y) :
    x = y + b := by
  apply Fr.ext
  have hx := x.isLt
  have hy := y.isLt
  have hb := b.isLt
  have hv : (x.val + (Fr.modulus - b.val) % Fr.modulus) % Fr.modulus = y.val :=
    congrArg Fr.val h
  show x.val = (y.val + b.val) % Fr.modulus
  by_cases hb0 : b.val = 0
  · rw [hb0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.mod_eq_of_lt hx] at hv
    rw [hb0, Nat.add_zero, Nat.mod_eq_of_lt hy, hv]
  · have hbm : (Fr.modulus - b.val) % Fr.modulus = Fr.modulus - b.val :=
      Nat.mod_eq_of_lt (by omega)
    rw [hbm] at hv
    by_cases hsum : x.val + (Fr.modulus - b.val) < Fr.modulus
    · rw [Nat.mod_eq_of_lt hsum] at hv
      have h1 : y.val + b.val = x.val + Fr.modulus := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · have hlt : x.val + (Fr.modulus - b.val) - Fr.modulus < Fr.modulus := by omega
      have h2 : (x.val + (Fr.modulus - b.val)) % Fr.modulus =
          x.val + (Fr.modulus - b.val) - Fr.modulus := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt hlt]
      rw [h2] at hv
      have h1 : y.val + b.val = x.val := by omega
      rw [h1, Nat.mod_eq_of_lt hx]

private theorem fr_add_neg_zero_iff {a b : Fr} : a + -b = 0 ↔ a = b := by
  constructor
  · intro h
    have h1 := fr_eq_of_add_neg h
    rw [h1]
    apply Fr.ext
    show (0 + b.val) % Fr.modulus = b.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt b.isLt]
  · rintro rfl
    apply Fr.ext
    show (a.val + (Fr.modulus - a.val) % Fr.modulus) % Fr.modulus = (0 : Fr).val
    have ha := a.isLt
    rw [Fr.val_zero]
    by_cases h0 : a.val = 0
    · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_zero, Nat.zero_mod]
    · have hbm : (Fr.modulus - a.val) % Fr.modulus = Fr.modulus - a.val :=
        Nat.mod_eq_of_lt (by omega)
      have hs : a.val + (Fr.modulus - a.val) = Fr.modulus := by omega
      rw [hbm, hs, Nat.mod_self]

private theorem fr_neg_zero_iff {a : Fr} : -a = 0 ↔ a = 0 := by
  have h0 : (0 : Fr) + -a = -a := by
    apply Fr.ext
    show (0 + (-a).val) % Fr.modulus = (-a).val
    rw [Nat.zero_add, Nat.mod_eq_of_lt (-a).isLt]
  rw [← h0, fr_add_neg_zero_iff, eq_comm]

private theorem fr_neg_add_zero_iff {a b : Fr} : -a + b = 0 ↔ a = b := by
  have hcm : -a + b = b + -a := Algebra.fr_add_comm (-a) b
  rw [hcm, fr_add_neg_zero_iff, eq_comm]

private theorem matchConstNegNat_spec {k : Int} {n : Nat}
    (h : matchConstNegNat k = some n) : Fr.ofInt k = -(Fr.ofNat n) := by
  have hmod : 0 < Fr.modulus := by decide
  unfold matchConstNegNat at h
  split at h
  · rename_i hk0
    split at h <;> simp at h
    obtain ⟨rfl⟩ := h
    cases k with
    | ofNat m =>
        have hk0' : (m : Int) ≤ 0 := hk0
        have hm : m = 0 := by omega
        subst hm; decide
    | negSucc m => rfl
  · rename_i hk0
    split at h <;> simp at h
    rename_i hm
    obtain ⟨rfl⟩ := h
    cases k with
    | ofNat m =>
        have hk0' : ¬((m : Int) ≤ 0) := hk0
        have hm' : m < Fr.modulus := by simpa using hm
        have hm0 : 0 < m := by omega
        have hm1 : Fr.modulus - m < Fr.modulus := by omega
        apply Fr.ext
        show m % Fr.modulus = (Fr.modulus - ((Fr.modulus - m) % Fr.modulus)) % Fr.modulus
        rw [Nat.mod_eq_of_lt hm', Nat.mod_eq_of_lt hm1]
        have hsub : Fr.modulus - (Fr.modulus - m) = m := by omega
        rw [hsub, Nat.mod_eq_of_lt hm']
    | negSucc _ => omega

private theorem matchSubConst_arm (p : Prims) {D : Defs} {env : Env} (hD : D.Valid p env)
    {u x : Expr} {c : Int} {k : Nat} {xv : Fr}
    (h : (if (u == x) = true then matchConstNegNat c
          else match D.resolve u with
            | .neg u' => if (u' == x) = true && 0 ≤ c && c.toNat < Fr.modulus then some c.toNat else none
            | _ => none) = some k)
    (hx : x.eval p env = some xv) :
    ∃ uv, u.eval p env = some uv ∧ (uv + Fr.ofInt c = 0 ↔ xv = Fr.ofNat k) := by
  by_cases hux : (u == x) = true
  · simp only [hux, ite_true] at h
    rw [eq_of_beq hux]
    refine ⟨xv, hx, ?_⟩
    rw [matchConstNegNat_spec h]
    exact fr_add_neg_zero_iff
  · simp only [hux, Bool.false_eq_true, ite_false] at h
    cases hdu : D.resolve u with
    | neg u' =>
        rw [hdu] at h
        simp only [] at h
        split at h <;> simp at h
        rename_i hcnd
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcnd
        obtain ⟨⟨hu', h0c⟩, _⟩ := hcnd
        obtain ⟨rfl⟩ := h
        have hue : u.eval p env = some (-xv) := by
          rw [← Defs.resolve_eval hD u, hdu, eq_of_beq hu']
          simp [hx]
        have hkc : Fr.ofInt c = Fr.ofNat c.toNat := by
          cases c with
          | ofNat _ => rfl
          | negSucc _ => omega
        refine ⟨-xv, hue, ?_⟩
        rw [hkc]
        exact fr_neg_add_zero_iff
    | var _ | const _ | add _ _ | mul _ _ | lt _ _ _ | eq _ _ | select _ _ _
    | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
        rw [hdu] at h; cases h

private theorem eval_add_def (p : Prims) (env : Env) (a b : Expr) :
    (Expr.add a b).eval p env =
      (a.eval p env).bind fun x => (b.eval p env).bind fun y => some (x + y) := by
  rw [Expr.eval_add]; rfl

private theorem eval_const_def (p : Prims) (env : Env) (k : Int) :
    (Expr.const k).eval p env = some (Fr.ofInt k) :=
  Expr.eval_const ..

private theorem matchSubConst_eval (p : Prims) {D : Defs} {env : Env} (hD : D.Valid p env) :
    ∀ {fuel : Nat} {e x : Expr} {k : Nat} {xv : Fr},
      matchSubConst D fuel e x = some k →
      x.eval p env = some xv →
      ∃ ev, e.eval p env = some ev ∧ (ev = 0 ↔ xv = Fr.ofNat k)
  | 0, _, _, _, _, h, _ => by simp [matchSubConst] at h
  | fuel + 1, e, x, k, xv, h, hx => by
      have hres := Defs.resolve_eval hD e
      unfold matchSubConst at h
      cases hdr : D.resolve e with
      | neg a =>
          rw [hdr] at h hres
          obtain ⟨av, ha, hiff⟩ := matchSubConst_eval p hD h hx
          refine ⟨-av, ?_, fr_neg_zero_iff.trans hiff⟩
          rw [← hres]; simp [ha]
      | add a b =>
          rw [hdr] at h hres
          cases b with
          | const c =>
              obtain ⟨av, hae, hiff⟩ := matchSubConst_arm p hD h hx
              refine ⟨av + Fr.ofInt c, ?_, hiff⟩
              rw [← hres, eval_add_def, hae, eval_const_def]; rfl
          | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
          | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
              cases a with
              | const c =>
                  obtain ⟨bv, hbe, hiff⟩ := matchSubConst_arm p hD h hx
                  refine ⟨Fr.ofInt c + bv, ?_, ?_⟩
                  · rw [← hres, eval_add_def, eval_const_def, hbe]; rfl
                  · rw [Algebra.fr_add_comm]; exact hiff
              | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
              | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
                  cases h
      | var _ | const _ | mul _ _ | lt _ _ _ | eq _ _ | select _ _ _
      | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
          rw [hdr] at h; cases h

private theorem eval_eq_def (p : Prims) (env : Env) (a b : Expr) :
    (Expr.eq a b).eval p env =
      (a.eval p env).bind fun x => (b.eval p env).bind fun y => some (Fr.ofBool (decide (x = y))) := by
  rw [Expr.eval_eq]; rfl

private theorem extractEqOrs_eval (p : Prims) {D : Defs} {env : Env} (hD : D.Valid p env) :
    ∀ {fuel : Nat} {e x : Expr} {ks : List Nat} {xv : Fr},
      extractEqOrs D fuel e = some (x, ks) →
      x.eval p env = some xv →
      e.eval p env = some (Fr.ofBool (ks.any fun k => decide (xv = Fr.ofNat k)))
  | 0, _, _, _, _, h, _ => by simp [extractEqOrs] at h
  | fuel + 1, e, x, ks, xv, h, hx => by
      have hres := Defs.resolve_eval hD e
      unfold extractEqOrs at h
      cases hdr : D.resolve e with
      | eq a b =>
          rw [hdr] at h hres
          cases b with
          | const k =>
              simp only [] at h
              split at h <;> simp at h
              · rename_i hk0
                obtain ⟨rfl, rfl⟩ := h
                rw [← hres, eval_eq_def, hx]
                have hk : Fr.ofInt k = Fr.ofNat k.toNat := by
                  cases k with
                  | ofNat _ => rfl
                  | negSucc _ => omega
                simp only [Expr.eval_const, Option.bind_some,
                  List.any_cons, List.any_nil, Bool.or_false, hk]
          | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
          | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
              cases a with
              | const k =>
                  simp only [] at h
                  split at h <;> simp at h
                  · rename_i hk0
                    obtain ⟨rfl, rfl⟩ := h
                    rw [← hres, eval_eq_def]
                    have hevc : (Expr.const k).eval p env = some (Fr.ofInt k) := rfl
                    rw [hevc, hx]
                    have hk : Fr.ofInt k = Fr.ofNat k.toNat := by
                      cases k with
                      | ofNat _ => rfl
                      | negSucc _ => omega
                    simp only [Option.bind_some,
                      List.any_cons, List.any_nil, Bool.or_false, hk, eq_comm]
              | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
              | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
                  cases h
      | select a m b =>
          cases m with
          | const c =>
              cases c with
              | ofNat n =>
                  cases n with
                  | zero => rw [hdr] at h; cases h
                  | succ n' =>
                      cases n' with
                      | zero =>
                          have hhdr : D.resolve e = a.select (Expr.const 1) b := by rw [hdr]; rfl
                          rw [hhdr] at h hres
                          cases ha : extractEqOrs D fuel a with
                          | none => simp [ha] at h
                          | some p1 =>
                              cases hb : extractEqOrs D fuel b with
                              | none => simp [ha, hb] at h
                              | some p2 =>
                                  rcases p1 with ⟨x1, ks1⟩
                                  rcases p2 with ⟨x2, ks2⟩
                                  simp only [ha, hb] at h
                                  split at h <;> simp at h
                                  rename_i heqx
                                  obtain ⟨rfl, rfl⟩ := h
                                  have hx2 : x2 = x1 := (eq_of_beq heqx).symm
                                  subst hx2
                                  have iha := extractEqOrs_eval p hD ha hx
                                  have ihb := extractEqOrs_eval p hD hb hx
                                  rw [← hres]
                                  simp only [Expr.eval_select, Expr.eval_const, iha, ihb, Option.bind_eq_bind, Option.bind_some,
                                    asBool_ofBool, Fr.ofInt_one, List.any_append]
                                  cases (ks1.any fun k => decide (xv = Fr.ofNat k)) <;>
                                    cases (ks2.any fun k => decide (xv = Fr.ofNat k)) <;> rfl
                      | succ _ => rw [hdr] at h; cases h
              | negSucc _ => rw [hdr] at h; cases h
          | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
          | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
              rw [hdr] at h; cases h
      | var _ | const _ | add _ _ | mul _ _ | neg _ | lt _ _ _
      | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
          rw [hdr] at h; cases h

private theorem contiguousRange_spec {ks : List Nat} {lo len w : Nat}
    (h : contiguousRange? ks = some (lo, len, w)) :
    4 ≤ len ∧ lo + len ≤ Fr.modulus ∧ w < Zkir.frBits ∧ len < 2 ^ w ∧ 2 ^ w < Fr.modulus ∧
      ∀ k : Nat, k ∈ ks ↔ lo ≤ k ∧ k < lo + len := by
  unfold contiguousRange? at h
  cases ks with
  | nil => simp at h
  | cons k0 ks' =>
      simp only [] at h
      split at h <;> simp at h
      rename_i hcond
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcond
      obtain ⟨⟨⟨⟨⟨⟨⟨h4, _⟩, hmod⟩, hw⟩, hlenw⟩, hwmod⟩, hcov⟩, hmem⟩ := hcond
      refine ⟨h4, hmod, hw, hlenw, hwmod, fun k => ⟨fun hk => hmem k hk, fun ⟨hlo, hhi⟩ => ?_⟩⟩
      have hmemr := hcov (k - ks'.foldl min k0) (by omega)
      have hadd : ks'.foldl min k0 + (k - ks'.foldl min k0) = k := by omega
      rw [hadd] at hmemr
      exact List.contains_iff_mem.mp hmemr

private theorem holds_below_zero {len w : Nat} (h4 : 4 ≤ len) (hmod : len < Fr.modulus)
    (hw : w < Zkir.frBits) (hlenw : len < 2 ^ w) :
    Range.holds (0 : Fr) (.below len w) = true := by
  have h0w : 0 < 2 ^ w := Nat.two_pow_pos w
  have hlen_val : (Fr.ofInt (len : Int)).val = len := Fr.val_ofNat_of_lt hmod
  simp only [Range.holds, fitsBits, Bool.and_eq_true, decide_eq_true_eq, Fr.val_zero, hlen_val]
  exact ⟨⟨⟨hw, h0w⟩, ⟨hw, hlenw⟩⟩, by omega⟩

private theorem holds_below_shift_iff {ks : List Nat} {lo len w : Nat} {xv : Fr}
    (hc : contiguousRange? ks = some (lo, len, w)) :
    Range.holds (xv + Fr.ofInt (-(lo : Int))) (.below len w) = true ↔
      (ks.any fun k => decide (xv = Fr.ofNat k)) = true := by
  obtain ⟨h4, hmod, hw, hlenw, _, hk_iff⟩ := contiguousRange_spec hc
  have hlen_mod : len < Fr.modulus := by omega
  have hlen_val : (Fr.ofInt (len : Int)).val = len := Fr.val_ofNat_of_lt hlen_mod
  rw [ofInt_neg_nat]
  simp only [Range.holds, fitsBits, Bool.and_eq_true, decide_eq_true_eq, hlen_val,
    List.any_eq_true]
  constructor
  · intro ⟨⟨⟨_, _⟩, _⟩, hlt⟩
    let k := (xv + -(Fr.ofNat lo)).val + lo
    have hkx : xv = Fr.ofNat k := by
      have hrec := fr_eq_of_add_neg (y := xv + -(Fr.ofNat lo)) rfl
      rw [hrec, ← Fr.ofNat_val (xv + -(Fr.ofNat lo)), Fr.ofNat_add]
    exact ⟨k, (hk_iff k).mpr ⟨by omega, by omega⟩, hkx⟩
  · rintro ⟨k, hkm, rfl⟩
    obtain ⟨hlo, hhi⟩ := (hk_iff k).mp hkm
    have hk_mod : k < Fr.modulus := by omega
    rw [Fr.ofNat_add_neg hlo hk_mod, Fr.val_ofNat_of_lt (by omega)]
    exact ⟨⟨⟨hw, by omega⟩, ⟨hw, hlenw⟩⟩, by omega⟩

private theorem isNot_guard_bool_val (p : Prims) {D : Defs} {env : Env} (hD : D.Valid p env)
    {c g : Expr} {gv : Fr} (hnot : D.isNot c g = true ∨ D.isNot g c = true)
    (hg : g.eval p env = some gv) (hg01 : gv = 0 ∨ gv = 1) :
    c.eval p env = some (if gv = 1 then 0 else 1) := by
  have hb0 : asBool (0 : Fr) = some false := rfl
  have hb1 : asBool (1 : Fr) = some true := by decide
  have h10 : (1 : Fr) ≠ 0 := by decide
  have h10 : (1 : Fr) ≠ 0 := by decide
  rcases hnot with h1 | h2
  · rw [isNot_eval hD h1]
    rcases hg01 with rfl | rfl
    · simp [hg, hb0, Fr.ofInt_zero, Fr.ofInt_one, h10.symm]
    · simp [hg, hb1, Fr.ofInt_zero, Fr.ofInt_one]
  · have hgn := isNot_eval hD h2
    rw [hg] at hgn
    cases hce : c.eval p env with
    | none => simp [hce] at hgn
    | some cv =>
        simp only [Expr.eval_select, Expr.eval_const, hce, Fr.ofInt_zero, Fr.ofInt_one, Option.bind_eq_bind, Option.bind_some,
          Option.pure_def] at hgn
        rcases asBool_cases cv with hn | ⟨ht, hc1⟩ | ⟨hf, hc0⟩
        · simp [hn] at hgn
        · subst hc1
          rcases hg01 with rfl | rfl
          · simp [h10.symm]
          · simp [ht] at hgn; exact absurd hgn (by decide)
        · subst hc0
          rcases hg01 with rfl | rfl
          · simp [hf] at hgn; exact absurd hgn (by decide)
          · simp

private theorem unwrapUnderGuard_eval_active (p : Prims) {D : Defs} {f : Bounds.UB} {env : Env}
    (hD : D.Valid p env) (hf : Bounds.Holds env f) {g e : Expr} {pos : Bool} {xv : Fr}
    (hg : g.eval p env = some (if pos then 1 else 0))
    (hu : (unwrapUnderGuard D f g pos e).eval p env = some xv) :
    e.eval p env = some xv := by
  have hb0 : asBool (0 : Fr) = some false := rfl
  have hb1 : asBool (1 : Fr) = some true := by decide
  have h10 : (1 : Fr) ≠ 0 := by decide
  unfold unwrapUnderGuard at hu
  cases hdr : D.resolve e with
  | select c a b =>
      rw [hdr] at hu
      by_cases htot : (Bounds.totalB f a && Bounds.totalB f b) = true
      · simp only [htot, ite_true] at hu
        simp only [Bool.and_eq_true] at htot
        obtain ⟨av, hav⟩ := Bounds.totalB_eval p hf a htot.1
        obtain ⟨bv, hbv⟩ := Bounds.totalB_eval p hf b htot.2
        by_cases hcg : (D.resolve c == D.resolve g) = true
        · simp only [hcg, ite_true] at hu
          have hc : c.eval p env = some (if pos then 1 else 0) := by
            rw [← Defs.resolve_eval hD c, eq_of_beq hcg, Defs.resolve_eval hD g, hg]
          rw [← Defs.resolve_eval hD e, hdr]
          cases pos <;> simp [hc, hav, hbv, hb0, hb1] at hu ⊢ <;> exact hu
        · simp only [hcg, Bool.false_eq_true, ite_false] at hu
          by_cases hnot : (D.isNot c g || D.isNot g c) = true
          · simp only [hnot, ite_true] at hu
            have hnot' : D.isNot c g = true ∨ D.isNot g c = true := Bool.or_eq_true _ _ |>.mp hnot
            have hc := isNot_guard_bool_val p hD hnot' hg (by cases pos <;> simp)
            rw [← Defs.resolve_eval hD e, hdr]
            cases pos <;> simp [hc, hav, hbv, hb0, hb1, h10.symm] at hu ⊢ <;> exact hu
          · simp only [hnot, Bool.false_eq_true, ite_false] at hu
            exact hu
      · simp only [htot, Bool.false_eq_true, ite_false] at hu
        exact hu
  | var _ | const _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _
  | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
      rw [hdr] at hu; exact hu

private theorem unwrapUnderGuard_isSome_inactive (p : Prims) {D : Defs} {f : Bounds.UB} {env : Env}
    (hD : D.Valid p env) (hf : Bounds.Holds env f) {g e : Expr} {pos : Bool}
    (hg : g.eval p env = some (if pos then 0 else 1))
    (htot : Bounds.totalB f (unwrapUnderGuard D f g pos e) = true) :
    (e.eval p env).isSome = true := by
  have hb0 : asBool (0 : Fr) = some false := rfl
  have hb1 : asBool (1 : Fr) = some true := by decide
  have h10 : (1 : Fr) ≠ 0 := by decide
  unfold unwrapUnderGuard at htot
  cases hdr : D.resolve e with
  | select c a b =>
      rw [hdr] at htot
      by_cases htb : (Bounds.totalB f a && Bounds.totalB f b) = true
      · simp only [htb, ite_true] at htot
        simp only [Bool.and_eq_true] at htb
        obtain ⟨av, hav⟩ := Bounds.totalB_eval p hf a htb.1
        obtain ⟨bv, hbv⟩ := Bounds.totalB_eval p hf b htb.2
        by_cases hcg : (D.resolve c == D.resolve g) = true
        · have hc : c.eval p env = some (if pos then 0 else 1) := by
            rw [← Defs.resolve_eval hD c, eq_of_beq hcg, Defs.resolve_eval hD g, hg]
          rw [← Defs.resolve_eval hD e, hdr]
          cases pos <;> simp [hc, hav, hbv, hb0, hb1]
        · simp only [hcg, Bool.false_eq_true, ite_false] at htot
          by_cases hnot : (D.isNot c g || D.isNot g c) = true
          · have hnot' : D.isNot c g = true ∨ D.isNot g c = true := Bool.or_eq_true _ _ |>.mp hnot
            have hc := isNot_guard_bool_val p hD hnot' hg (by cases pos <;> simp)
            rw [← Defs.resolve_eval hD e, hdr]
            cases pos <;> simp [hc, hav, hbv, hb0, hb1, h10.symm]
          · simp only [hnot, Bool.false_eq_true, ite_false] at htot
            obtain ⟨ev, hev⟩ := Bounds.totalB_eval p hf e htot
            simp [hev]
      · simp only [htb, Bool.false_eq_true, ite_false] at htot
        obtain ⟨ev, hev⟩ := Bounds.totalB_eval p hf e htot
        simp [hev]
  | var _ | const _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _
  | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
      rw [hdr] at htot
      obtain ⟨ev, hev⟩ := Bounds.totalB_eval p hf e htot
      simp [hev]

private theorem extractEqOrsGuarded_eval_active (p : Prims) {D : Defs} {f : Bounds.UB} {env : Env}
    (hD : D.Valid p env) (hf : Bounds.Holds env f) {g : Expr} {pos : Bool}
    (hg : g.eval p env = some (if pos then 1 else 0)) :
    ∀ {fuel : Nat} {e x : Expr} {ks : List Nat} {xv : Fr},
      extractEqOrsGuarded D f g pos fuel e = some (x, ks) →
      x.eval p env = some xv →
      e.eval p env = some (Fr.ofBool (ks.any fun k => decide (xv = Fr.ofNat k)))
  | 0, _, _, _, _, h, _ => by simp [extractEqOrsGuarded] at h
  | fuel + 1, e, x, ks, xv, h, hx => by
      have hres := Defs.resolve_eval hD e
      unfold extractEqOrsGuarded at h
      cases hdr : D.resolve e with
      | eq a b =>
          rw [hdr] at h hres
          cases b with
          | const k =>
              simp only [] at h
              split at h <;> simp at h
              · rename_i hk0
                obtain ⟨rfl, rfl⟩ := h
                have ha := unwrapUnderGuard_eval_active p hD hf hg hx
                rw [← hres, eval_eq_def, ha]
                have hk : Fr.ofInt k = Fr.ofNat k.toNat := by
                  cases k with
                  | ofNat _ => rfl
                  | negSucc _ => omega
                simp only [Expr.eval_const, Option.bind_some,
                  List.any_cons, List.any_nil, Bool.or_false, hk]
          | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
          | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
              cases a with
              | const k =>
                  simp only [] at h
                  split at h <;> simp at h
                  · rename_i hk0
                    obtain ⟨rfl, rfl⟩ := h
                    have hb := unwrapUnderGuard_eval_active p hD hf hg hx
                    rw [← hres, eval_eq_def]
                    have hevc : (Expr.const k).eval p env = some (Fr.ofInt k) := rfl
                    rw [hevc, hb]
                    have hk : Fr.ofInt k = Fr.ofNat k.toNat := by
                      cases k with
                      | ofNat _ => rfl
                      | negSucc _ => omega
                    simp only [Option.bind_some,
                      List.any_cons, List.any_nil, Bool.or_false, hk, eq_comm]
              | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
              | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
                  cases h
      | select a m b =>
          cases m with
          | const c =>
              cases c with
              | ofNat n =>
                  cases n with
                  | zero => rw [hdr] at h; cases h
                  | succ n' =>
                      cases n' with
                      | zero =>
                          have hhdr : D.resolve e = a.select (Expr.const 1) b := by rw [hdr]; rfl
                          rw [hhdr] at h hres
                          cases ha : extractEqOrsGuarded D f g pos fuel a with
                          | none => simp [ha] at h
                          | some p1 =>
                              cases hb : extractEqOrsGuarded D f g pos fuel b with
                              | none => simp [ha, hb] at h
                              | some p2 =>
                                  rcases p1 with ⟨x1, ks1⟩
                                  rcases p2 with ⟨x2, ks2⟩
                                  simp only [ha, hb] at h
                                  split at h <;> simp at h
                                  rename_i heqx
                                  obtain ⟨rfl, rfl⟩ := h
                                  have hx2 : x2 = x1 := (eq_of_beq heqx).symm
                                  subst hx2
                                  have iha := extractEqOrsGuarded_eval_active p hD hf hg ha hx
                                  have ihb := extractEqOrsGuarded_eval_active p hD hf hg hb hx
                                  rw [← hres]
                                  simp only [Expr.eval_select, Expr.eval_const, iha, ihb, Option.bind_eq_bind, Option.bind_some,
                                    asBool_ofBool, Fr.ofInt_one, List.any_append]
                                  cases (ks1.any fun k => decide (xv = Fr.ofNat k)) <;>
                                    cases (ks2.any fun k => decide (xv = Fr.ofNat k)) <;> rfl
                      | succ _ => rw [hdr] at h; cases h
              | negSucc _ => rw [hdr] at h; cases h
          | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
          | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
              rw [hdr] at h; cases h
      | var _ | const _ | add _ _ | mul _ _ | neg _ | lt _ _ _
      | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
          rw [hdr] at h; cases h

private theorem extractEqOrsGuarded_eval_inactive (p : Prims) {D : Defs} {f : Bounds.UB} {env : Env}
    (hD : D.Valid p env) (hf : Bounds.Holds env f) {g : Expr} {pos : Bool}
    (hg : g.eval p env = some (if pos then 0 else 1)) :
    ∀ {fuel : Nat} {e x : Expr} {ks : List Nat},
      extractEqOrsGuarded D f g pos fuel e = some (x, ks) →
      Bounds.totalB f x = true →
      ∃ bv : Bool, e.eval p env = some (Fr.ofBool bv)
  | 0, _, _, _, h, _ => by simp [extractEqOrsGuarded] at h
  | fuel + 1, e, x, ks, h, htot => by
      have hres := Defs.resolve_eval hD e
      unfold extractEqOrsGuarded at h
      cases hdr : D.resolve e with
      | eq a b =>
          rw [hdr] at h hres
          cases b with
          | const k =>
              simp only [] at h
              split at h <;> simp at h
              obtain ⟨rfl, rfl⟩ := h
              obtain ⟨av, ha⟩ := Option.isSome_iff_exists.mp
                (unwrapUnderGuard_isSome_inactive p hD hf hg htot)
              refine ⟨decide (av = Fr.ofInt k), ?_⟩
              rw [← hres, eval_eq_def, ha]
              rfl
          | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
          | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
              cases a with
              | const k =>
                  simp only [] at h
                  split at h <;> simp at h
                  obtain ⟨rfl, rfl⟩ := h
                  obtain ⟨bv, hb⟩ := Option.isSome_iff_exists.mp
                    (unwrapUnderGuard_isSome_inactive p hD hf hg htot)
                  refine ⟨decide (Fr.ofInt k = bv), ?_⟩
                  rw [← hres, eval_eq_def, eval_const_def, hb]
                  rfl
              | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
              | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
                  cases h
      | select a m b =>
          cases m with
          | const c =>
              cases c with
              | ofNat n =>
                  cases n with
                  | zero => rw [hdr] at h; cases h
                  | succ n' =>
                      cases n' with
                      | zero =>
                          have hhdr : D.resolve e = a.select (Expr.const 1) b := by rw [hdr]; rfl
                          rw [hhdr] at h hres
                          cases ha : extractEqOrsGuarded D f g pos fuel a with
                          | none => simp [ha] at h
                          | some p1 =>
                              cases hb : extractEqOrsGuarded D f g pos fuel b with
                              | none => simp [ha, hb] at h
                              | some p2 =>
                                  rcases p1 with ⟨x1, ks1⟩
                                  rcases p2 with ⟨x2, ks2⟩
                                  simp only [ha, hb] at h
                                  split at h <;> simp at h
                                  rename_i heqx
                                  obtain ⟨rfl, rfl⟩ := h
                                  have hx2 : x2 = x1 := (eq_of_beq heqx).symm
                                  subst hx2
                                  obtain ⟨b1, hba⟩ := extractEqOrsGuarded_eval_inactive p hD hf hg ha htot
                                  obtain ⟨b2, hbb⟩ := extractEqOrsGuarded_eval_inactive p hD hf hg hb htot
                                  refine ⟨b1 || b2, ?_⟩
                                  rw [← hres]
                                  simp only [Expr.eval_select, Expr.eval_const, hba, hbb, Option.bind_eq_bind, Option.bind_some,
                                    asBool_ofBool, Fr.ofInt_one]
                                  cases b1 <;> cases b2 <;> rfl
                      | succ _ => rw [hdr] at h; cases h
              | negSucc _ => rw [hdr] at h; cases h
          | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
          | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
              rw [hdr] at h; cases h
      | var _ | const _ | add _ _ | mul _ _ | neg _ | lt _ _ _
      | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
          rw [hdr] at h; cases h

private theorem rewriteGuarded_exec (p : Prims) {D : Defs} {f : Bounds.UB} {s : RunState}
    (hD : D.Valid p s.env) (hf : Bounds.Holds s.env f)
    {cond : Expr} {msg : String} (pos : Bool) {g body : Expr}
    (hcond : cond.eval p s.env =
      (if pos then Expr.select g body (.const 1) else Expr.select g (.const 1) body).eval p s.env) :
    (rewriteGuarded D f (.assert cond msg) pos g body).exec p s =
      (Stmt.assert cond msg).exec p s := by
  unfold rewriteGuarded
  split
  · next hgb =>
    simp only [Bool.and_eq_true] at hgb
    obtain ⟨xg, hxg⟩ := Bounds.totalB_eval p hf g hgb.2
    have hg01 := Bounds.isBit_spec p hf hgb.1 hxg
    cases hex : extractEqOrsGuarded D f g pos 32 body with
    | none => rfl
    | some pk =>
        rcases pk with ⟨x, ks⟩
        simp only []
        split
        · next htot =>
          split
          · next hc =>
            obtain ⟨xv, hxv⟩ := Bounds.totalB_eval p hf x htot
            have hiff := holds_below_shift_iff (xv := xv) hc
            obtain ⟨h4, hmod, hw, hlenw, _⟩ := contiguousRange_spec hc
            have h0 := holds_below_zero h4 (by omega) hw hlenw
            have hb0 : asBool (0 : Fr) = some false := rfl
            have hb1 : asBool (1 : Fr) = some true := by decide
            cases pos
            · rcases hg01 with rfl | rfl
              · have hev := extractEqOrsGuarded_eval_active p hD hf hxg hex hxv
                simp only [Stmt.exec, hcond, Bool.false_eq_true, ite_false, Expr.eval_add, Expr.eval_select, Expr.eval_const, hxg,
                  Fr.ofInt_zero, Fr.ofInt_one, hxv, hev, Option.bind_eq_bind, Option.bind_some,
                  Option.pure_def]
                rw [hb0]; simp only [Option.bind_some, Bool.false_eq_true, ite_false, asBool_ofBool]
                cases hb : (ks.any fun k => decide (xv = Fr.ofNat k)) <;> simp [hb] at hiff <;> simp [hiff]
              · obtain ⟨bv, hev⟩ := extractEqOrsGuarded_eval_inactive p hD hf hxg hex htot
                simp only [Stmt.exec, hcond, Bool.false_eq_true, ite_false, Expr.eval_add, Expr.eval_select, Expr.eval_const, hxg,
                  Fr.ofInt_zero, Fr.ofInt_one, hxv, hev, Option.bind_eq_bind, Option.bind_some,
                  Option.pure_def]
                rw [hb1]; simp only [Option.bind_some, ite_true, h0, ite_true]
                rw [hb1]; rfl
            · rcases hg01 with rfl | rfl
              · obtain ⟨bv, hev⟩ := extractEqOrsGuarded_eval_inactive p hD hf hxg hex htot
                simp only [Stmt.exec, hcond, ite_true, Expr.eval_add, Expr.eval_select, Expr.eval_const, hxg,
                  Fr.ofInt_zero, Fr.ofInt_one, hxv, hev, Option.bind_eq_bind, Option.bind_some,
                  Option.pure_def]
                rw [hb0]; simp only [Option.bind_some, Bool.false_eq_true, ite_false, h0, ite_true]
                rw [hb1]; rfl
              · have hev := extractEqOrsGuarded_eval_active p hD hf hxg hex hxv
                simp only [Stmt.exec, hcond, ite_true, Expr.eval_add, Expr.eval_select, Expr.eval_const, hxg,
                  Fr.ofInt_zero, Fr.ofInt_one, hxv, hev, Option.bind_eq_bind, Option.bind_some,
                  Option.pure_def]
                rw [hb1]; simp only [Option.bind_some, ite_true, asBool_ofBool]
                cases hb : (ks.any fun k => decide (xv = Fr.ofNat k)) <;> simp [hb] at hiff <;> simp [hiff]
          · rfl
        · rfl
  · rfl

private theorem guardedPat?_eq {e g body : Expr} {pos : Bool} (h : guardedPat? e = some (pos, g, body)) :
    e = if pos then .select g body (.const 1) else .select g (.const 1) body := by
  cases e with
  | select a b c =>
      simp only [guardedPat?] at h
      by_cases hc : (c == .const 1) = true
      · simp only [hc, ite_true, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h; rw [eq_of_beq hc]; rfl
      · simp only [hc] at h
        by_cases hb : (b == .const 1) = true
        · simp only [hb, ite_true] at h
          obtain ⟨rfl, rfl, rfl⟩ := h; rw [eq_of_beq hb]; rfl
        · simp [hb] at h
  | var _ | const _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
      simp [guardedPat?] at h

private theorem extractZeroOr_spec (p : Prims) {D : Defs} {f : Bounds.UB} {env : Env}
    (hD : D.Valid p env) (hf : Bounds.Holds env f) {e x : Expr} {ks : List Nat}
    (h : extractZeroOr? D f e = some (x, ks)) :
    ∃ xv ev, x.eval p env = some xv ∧ e.eval p env = some ev ∧
      (ev = 0 ↔ (ks.any fun k => decide (xv = Fr.ofNat k)) = true) := by
  have hres := Defs.resolve_eval hD e
  unfold extractZeroOr? at h
  cases hdr : D.resolve e with
  | select cond m diff =>
      rw [hdr] at h hres
      by_cases hm0 : m = .const 0
      · subst hm0
        change (match extractEqOrs D 32 cond with
          | some (x, ks) =>
            if Bounds.totalB f x = true then
              Option.map (fun k => (x, k :: ks)) (matchSubConst D 8 diff x)
            else none
          | none => none) = some (x, ks) at h
        cases hex : extractEqOrs D 32 cond with
        | none => simp [hex] at h
        | some pk =>
            rcases pk with ⟨x', ks'⟩
            simp only [hex] at h
            by_cases htot : Bounds.totalB f x' = true
            · simp only [htot, ite_true] at h
              cases hmsc : matchSubConst D 8 diff x' with
              | none => simp [hmsc] at h
              | some k =>
                  simp only [hmsc, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  obtain ⟨xv, hxv⟩ := Bounds.totalB_eval p hf _ htot
                  have hcond := extractEqOrs_eval p hD hex hxv
                  obtain ⟨dv, hdv, hdiff⟩ := matchSubConst_eval p hD hmsc hxv
                  refine ⟨xv, (if ks'.any (fun k => decide (xv = Fr.ofNat k)) = true then 0 else dv), hxv, ?_, ?_⟩
                  · rw [← hres]; simp [hcond, asBool_ofBool, Fr.ofInt_zero]
                    cases (ks'.any fun k => decide (xv = Fr.ofNat k)) <;> simp [hdv]
                  · simp only [List.any_cons]
                    cases hb : (ks'.any fun k => decide (xv = Fr.ofNat k))
                    · simpa only [Bool.or_false, Bool.false_eq_true, ite_false, decide_eq_true_eq] using hdiff
                    · simp only [Bool.or_true, ite_true]
            · simp [htot] at h
      · cases m with
        | const c =>
            cases c with
            | ofNat n =>
                cases n with
                | zero => exact False.elim (hm0 rfl)
                | succ _ => cases h
            | negSucc _ => cases h
        | var _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _ | select _ _ _
        | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
            cases h
  | var _ | const _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _
  | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ =>
      rw [hdr] at h; cases h

private theorem rewriteStmt_exec (p : Prims) {D : Defs} {f : Bounds.UB} {s : RunState}
    (hD : D.Valid p s.env) (hf : Bounds.Holds s.env f) (st : Stmt) :
    (rewriteStmt D f st).exec p s = st.exec p s := by
  cases st with
  | bind _ _ _ | witness _ _ _ _ _ | ledger _ _ _ | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _
  | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ => rfl
  | constrain e r =>
      cases r with
      | bool | bits _ | below _ _ => rfl
      | zero =>
          unfold rewriteStmt
          cases hez : extractZeroOr? D f e with
          | some pk =>
              rcases pk with ⟨x, ks⟩
              simp only [hez]
              cases hc : contiguousRange? ks with
              | none => rfl
              | some res =>
                  rcases res with ⟨lo, len, w⟩
                  obtain ⟨xv, ev, hxv, hev, hiff0⟩ := extractZeroOr_spec p hD hf hez
                  have hiff := holds_below_shift_iff (xv := xv) hc
                  have hholds0 : Range.holds ev .zero = true ↔ ev = 0 := by simp [Range.holds]
                  simp only [Stmt.exec, Expr.eval_add, Expr.eval_const, hxv, hev, Option.bind_eq_bind, Option.bind_some]
                  by_cases he0 : ev = 0
                  · have h1 : Range.holds ev .zero = true := hholds0.mpr he0
                    have h2 : Range.holds (xv + Fr.ofInt (-(lo : Int))) (.below len w) = true :=
                      hiff.mpr (hiff0.mp he0)
                    simp [h1, h2]
                  · have h1 : Range.holds ev .zero = false := by
                      cases hrz : Range.holds ev .zero with
                      | true => exact False.elim (he0 (hholds0.mp hrz))
                      | false => rfl
                    have h2 : Range.holds (xv + Fr.ofInt (-(lo : Int))) (.below len w) = false := by
                      cases hrb : Range.holds (xv + Fr.ofInt (-(lo : Int))) (.below len w) with
                      | true => exact False.elim (he0 (hiff0.mpr (hiff.mp hrb)))
                      | false => rfl
                    simp [h1, h2]
          | none =>
              simp only [hez]
              have hres := Defs.resolve_eval hD e
              cases hdr : D.resolve e with
              | select g b c =>
                  have hrun : ∀ (pos : Bool) (inner : Expr),
                      e.eval p s.env = (if pos then g.select inner (.const 0) else g.select (.const 0) inner).eval p s.env →
                      (if (true && Bounds.isBit f g && Bounds.totalB f g) = true then
                        match extractZeroOr? D f inner with
                        | some (x, ks) =>
                          match contiguousRange? ks with
                          | some (lo, len, w) =>
                            Stmt.constrain (if pos then g.select (x.add (Expr.const (-↑lo))) (Expr.const 0)
                              else g.select (Expr.const 0) (x.add (Expr.const (-↑lo)))) (.below len w)
                          | none => Stmt.constrain e .zero
                        | none => Stmt.constrain e .zero
                      else Stmt.constrain e .zero).exec p s =
                      (Stmt.constrain e .zero).exec p s := by
                    intro pos inner he_eval
                    by_cases hcond : (true && Bounds.isBit f g && Bounds.totalB f g) = true
                    · simp only [hcond, ite_true]
                      simp only [Bool.true_and, Bool.and_eq_true] at hcond
                      obtain ⟨hbit, hgtot⟩ := hcond
                      cases hez2 : extractZeroOr? D f inner with
                      | none => rfl
                      | some pk =>
                          rcases pk with ⟨x, ks⟩
                          dsimp only
                          cases hc : contiguousRange? ks with
                          | none => rfl
                          | some res =>
                              rcases res with ⟨lo, len, w⟩
                              obtain ⟨xg, hxg⟩ := Bounds.totalB_eval p hf g hgtot
                              have hg01 := Bounds.isBit_spec p hf hbit hxg
                              obtain ⟨xv, iv, hxv, hiv, hiff0⟩ := extractZeroOr_spec p hD hf hez2
                              have hiff := holds_below_shift_iff (xv := xv) hc
                              obtain ⟨h4, _, hw, hlenw, _⟩ := contiguousRange_spec hc
                              have h0b := holds_below_zero h4 (by omega) hw hlenw
                              have h0z : Range.holds (0 : Fr) .zero = true := by decide
                              have hb0 : asBool (0 : Fr) = some false := rfl
                              have hb1 : asBool (1 : Fr) = some true := by decide
                              have hfalse : Range.holds (xv + Fr.ofInt (-(lo : Int))) (.below len w) = false ↔ iv ≠ 0 := by
                                constructor
                                · intro hr heq
                                  have ht := hiff.mpr (hiff0.mp heq)
                                  simp [ht] at hr
                                · intro hne
                                  cases hr : Range.holds (xv + Fr.ofInt (-(lo : Int))) (.below len w) with
                                  | true => exact False.elim (hne (hiff0.mpr (hiff.mp hr)))
                                  | false => rfl
                              cases pos <;> rcases hg01 with rfl | rfl
                              · simp only [Stmt.exec, he_eval, Bool.false_eq_true, ite_false, Expr.eval_add, Expr.eval_select, Expr.eval_const,
                                  hxg, hxv, Fr.ofInt_zero, hiv, Option.bind_eq_bind, Option.bind_some,
                                  Option.pure_def, hb0]
                                by_cases hiv0 : iv = 0
                                · have hz : Range.holds iv .zero = true := by simp [hiv0, Range.holds]
                                  have hb := hiff.mpr (hiff0.mp hiv0)
                                  simp [hz, hb]
                                · have hz : Range.holds iv .zero = false := by simp [hiv0, Range.holds]
                                  have hf2 := hfalse.mpr hiv0
                                  simp [hz, hf2]
                              · simp only [Stmt.exec, he_eval, Bool.false_eq_true, ite_false, Expr.eval_add, Expr.eval_select, Expr.eval_const,
                                  hxg, hxv, hiv, Fr.ofInt_zero, Option.bind_eq_bind, Option.bind_some,
                                  Option.pure_def, hb1, ite_true, h0b, h0z]
                              · simp only [Stmt.exec, he_eval, ite_true, Expr.eval_add, Expr.eval_select, Expr.eval_const,
                                  hxg, hxv, hiv, Fr.ofInt_zero, Option.bind_eq_bind, Option.bind_some,
                                  Option.pure_def, hb0, Bool.false_eq_true, ite_false, h0b, h0z]
                              · simp only [Stmt.exec, he_eval, ite_true, Expr.eval_add, Expr.eval_select, Expr.eval_const,
                                  hxg, hxv, Fr.ofInt_zero, hiv, Option.bind_eq_bind, Option.bind_some,
                                  Option.pure_def, hb1]
                                by_cases hiv0 : iv = 0
                                · have hz : Range.holds iv .zero = true := by simp [hiv0, Range.holds]
                                  have hb := hiff.mpr (hiff0.mp hiv0)
                                  simp [hz, hb]
                                · have hz : Range.holds iv .zero = false := by simp [hiv0, Range.holds]
                                  have hf2 := hfalse.mpr hiv0
                                  simp [hz, hf2]
                    · simp only [hcond, Bool.false_eq_true, ite_false]
                  dsimp only
                  by_cases hc0 : (c == .const 0) = true
                  · simp only [hc0, ite_true]
                    exact hrun true b (by rw [← hres, hdr, eq_of_beq hc0]; rfl)
                  · simp only [hc0, Bool.false_eq_true, ite_false]
                    by_cases hb0c : (b == .const 0) = true
                    · simp only [hb0c, ite_true]
                      exact hrun false c (by rw [← hres, hdr, eq_of_beq hb0c]; rfl)
                    · simp only [hb0c, Bool.false_eq_true, ite_false]; rfl
              | var _ | const _ | add _ _ | mul _ _ | neg _ | lt _ _ _ | eq _ _
              | hash _ | phash _ _ _ | divmod _ _ _ | disclose _ | invalid _ | zop _ _ => rfl
  | assert cond msg =>
      unfold rewriteStmt
      cases hex : extractEqOrs D 32 cond with
      | some pk =>
          rcases pk with ⟨x, ks⟩
          simp only [hex]
          by_cases htot : Bounds.totalB f x = true
          · simp only [htot, ite_true]
            cases hc : contiguousRange? ks with
            | none => rfl
            | some r =>
                rcases r with ⟨lo, len, w⟩
                obtain ⟨xv, hxv⟩ := Bounds.totalB_eval p hf x htot
                have hev := extractEqOrs_eval p hD hex hxv
                have hiff := holds_below_shift_iff (xv := xv) hc
                simp only [Stmt.exec, Expr.eval_add, Expr.eval_const, hxv, hev, Option.bind_eq_bind, Option.bind_some,
                  asBool_ofBool]
                cases hb : (ks.any fun k => decide (xv = Fr.ofNat k)) <;> simp [hb] at hiff <;> simp [hiff]
          · simp [htot]
      | none =>
          simp only [hex]
          cases hg : guardedPat? (D.resolve cond) with
          | none => simp
          | some gp =>
              rcases gp with ⟨pos, g, body⟩
              have hcond : cond.eval p s.env =
                  (if pos then Expr.select g body (.const 1)
                   else Expr.select g (.const 1) body).eval p s.env := by
                rw [← Defs.resolve_eval hD cond, guardedPat?_eq hg]
              simpa [hg] using rewriteGuarded_exec p hD hf (msg := msg) pos hcond

private theorem step_constrain_eq_assert {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (st : Exec.State ω σ) (e cond : Expr) (r : Range) (msg : String)
    (h : (Stmt.constrain e r).exec p { env := st.env, priv := [], pub := [] } =
         (Stmt.assert cond msg).exec p { env := st.env, priv := [], pub := [] }) :
    Exec.step p O st (.constrain e r) = Exec.step p O st (.assert cond msg) := by
  simp only [Stmt.exec, Exec.step, Option.bind_eq_bind] at h ⊢
  cases hev : e.eval p st.env with
  | none =>
      simp only [hev, Option.bind_none] at h ⊢
      cases hcv : cond.eval p st.env with
      | none => simp
      | some vc =>
          simp only [hcv, Option.bind_some] at h ⊢
          cases hb : asBool vc with
          | none => simp
          | some b => cases b <;> simp [hb] at h ⊢
  | some ve =>
      simp only [hev, Option.bind_some] at h ⊢
      cases hcv : cond.eval p st.env with
      | none => by_cases hr : r.holds ve <;> simp [hr, hcv] at h ⊢
      | some vc =>
          simp only [hcv, Option.bind_some] at h ⊢
          cases hb : asBool vc with
          | none => by_cases hr : r.holds ve <;> simp [hr, hb] at h ⊢
          | some b => by_cases hr : r.holds ve <;> cases b <;> simp [hr, hb] at h ⊢

private theorem step_constrain_eq_constrain {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    (st : Exec.State ω σ) (e₁ e₂ : Expr) (r₁ r₂ : Range)
    (h : (Stmt.constrain e₁ r₁).exec p { env := st.env, priv := [], pub := [] } =
         (Stmt.constrain e₂ r₂).exec p { env := st.env, priv := [], pub := [] }) :
    Exec.step p O st (.constrain e₁ r₁) = Exec.step p O st (.constrain e₂ r₂) := by
  simp only [Stmt.exec, Exec.step, Option.bind_eq_bind] at h ⊢
  cases he1 : e₁.eval p st.env with
  | none =>
      simp only [he1, Option.bind_none] at h ⊢
      cases he2 : e₂.eval p st.env with
      | none => rfl
      | some v2 =>
          simp only [he2, Option.bind_some] at h ⊢
          by_cases h2 : r₂.holds v2 <;> simp [h2] at h ⊢
  | some v1 =>
      simp only [he1, Option.bind_some] at h ⊢
      cases he2 : e₂.eval p st.env with
      | none => by_cases h1 : r₁.holds v1 <;> simp [h1, he2] at h ⊢
      | some v2 =>
          by_cases h1 : r₁.holds v1 <;> by_cases h2 : r₂.holds v2 <;> simp [h1, h2, he2] at h ⊢

private theorem rewriteStmt_assert_cases (D : Defs) (f : Bounds.UB) (cond : Expr) (msg : String) :
    rewriteStmt D f (.assert cond msg) = .assert cond msg ∨
      ∃ e r, rewriteStmt D f (.assert cond msg) = .constrain e r := by
  unfold rewriteStmt rewriteGuarded
  repeat (first | split | exact Or.inl rfl | exact Or.inr ⟨_, _, rfl⟩)

private theorem rewriteStmt_constrain_cases (D : Defs) (f : Bounds.UB) (e : Expr) (r : Range) :
    ∃ e' r', rewriteStmt D f (.constrain e r) = .constrain e' r' := by
  cases r with
  | zero =>
      dsimp only [rewriteStmt]
      repeat (first | split | exact ⟨_, _, rfl⟩)
  | _ => exact ⟨e, _, rfl⟩

private theorem rewriteStmt_step {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ)
    {D : Defs} {f : Bounds.UB} {s : Exec.State ω σ}
    (hD : D.Valid p s.env) (hf : Bounds.Holds s.env f) (st : Stmt) :
    Exec.step p O s (rewriteStmt D f st) = Exec.step p O s st := by
  have he := rewriteStmt_exec p (s := { env := s.env, priv := [], pub := [] }) hD hf st
  cases st with
  | bind _ _ _ | witness _ _ _ _ _ | ledger _ _ _ | bindVal _ _ _ | constrainEq _ _ | unpack _ _ _
  | witnessTyped _ _ _ _ _ | ledgerTyped _ _ _ => rfl
  | constrain e r =>
      obtain ⟨e', r', hcon⟩ := rewriteStmt_constrain_cases D f e r
      rw [hcon] at he ⊢
      exact step_constrain_eq_constrain p O s e' e r' r he
  | assert cond msg =>
      rcases rewriteStmt_assert_cases D f cond msg with hsame | ⟨e, r, hcon⟩
      · rw [hsame]
      · rw [hcon] at he ⊢
        exact step_constrain_eq_assert p O s e cond r msg he

private theorem step_stepOK {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    StepOK p Exec.State.env (Exec.step p O) where
  keeps _ _ t h u hu := Stmt.step_keeps t h u hu
  check st t ht := step_check p O st t ht
  bind st st' v _ e h := by
    simp only [Exec.step] at h
    cases he : e.eval p st.env with
    | none => simp [he] at h
    | some x => simp [he] at h; subst h; simp [Env.set]

private theorem exec_stepOK (p : Prims) :
    StepOK p RunState.env (fun s t => t.exec p s) where
  keeps _ _ t h u hu := Stmt.exec_keeps t h u hu
  check st t ht := exec_check p st t ht
  bind st st' v _ e h := by
    simp only [Stmt.exec] at h
    cases he : e.eval p st.env with
    | none => simp [he] at h
    | some x => simp [he] at h; subst h; simp [Env.set]

private theorem stmts_exec (p : Prims) : ∀ (D : Defs) (f : Bounds.UB) (l : List Stmt) (s : RunState),
    Defs.Valid p D s.env → Bounds.Holds s.env f → execAll p (stmts D f l) s = execAll p l s
  | _, _, [], _, _, _ => rfl
  | D, f, st :: rest, s, hD, hf => by
      simp only [stmts, execAll, rewriteStmt_exec p hD hf st, Option.bind_eq_bind]
      cases h : st.exec p s with
      | none => rfl
      | some s' =>
          exact stmts_exec p (D.after st) (Bounds.stmt f st).2 rest s'
            (Defs.valid_after (exec_stepOK p) hD h) ((Bounds.stmt_exec p hf st).2 s' h)

private theorem stmts_steps {ω σ : Type} (p : Prims) (O : Exec.Oracles ω σ) :
    ∀ (D : Defs) (f : Bounds.UB) (l : List Stmt) (s : Exec.State ω σ),
      Defs.Valid p D s.env → Bounds.Holds s.env f →
      Exec.steps p O (stmts D f l) s = Exec.steps p O l s
  | _, _, [], _, _, _ => rfl
  | D, f, st :: rest, s, hD, hf => by
      simp only [stmts, Exec.steps, rewriteStmt_step p O hD hf st, Option.bind_eq_bind]
      cases h : Exec.step p O s st with
      | none => rfl
      | some s' =>
          exact stmts_steps p O (D.after st) (Bounds.stmt f st).2 rest s'
            (Defs.valid_after (step_stepOK p O) hD h) ((Bounds.stmt_step p O hf st).2 s' h)

private theorem stmts_ledgerProblem : ∀ (D : Defs) (f : Bounds.UB) (l : List Stmt),
    (∀ s ∈ l, s.ledgerProblem = none) → ∀ s ∈ stmts D f l, s.ledgerProblem = none
  | _, _, [], _ => by simp [stmts]
  | D, f, st :: rest, h => by
      intro s hs
      simp only [stmts, List.mem_cons] at hs
      rcases hs with rfl | hs
      · have hst := h st (List.mem_cons_self ..)
        cases st with
        | assert cond msg =>
            unfold rewriteStmt rewriteGuarded
            repeat (first | split | rfl | exact hst)
        | constrain e r =>
            obtain ⟨e', r', hcon⟩ := rewriteStmt_constrain_cases D f e r
            rw [hcon]
            rfl
        | _ => exact hst
      · exact stmts_ledgerProblem _ _ rest (fun t ht => h t (List.mem_cons_of_mem _ ht)) s hs

end RangeOr

open Damp.Zkir (Prims)

/-- `Circuit.rangeOr` is sound for all hash implementations. -/
theorem Circuit.rangeOr_sound : Pass.Sound Circuit.rangeOr := by
  refine ⟨fun p c inputs priv pub => ?_, fun p O c inputs private_ ledger => ?_⟩
  · simp only [Circuit.run, Circuit.rangeOr, List.toList_toArray, Option.bind_eq_bind]
    cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
    | none => rfl
    | some env0 =>
        have h0 := Bounds.init_holds p c.inputs [] _ inputs (Bounds.holds_nil _) hb
        simp only [Option.bind_some]
        rw [RangeOr.stmts_exec p [] _ c.body.toList { env := env0, priv, pub }
          (Defs.valid_nil p _) h0]
  · simp only [Exec.run, Circuit.rangeOr, List.toList_toArray, Option.bind_eq_bind]
    cases hb : bindInputs p (fun _ => .native 0) c.inputs inputs with
    | none => rfl
    | some env0 =>
        have h0 := Bounds.init_holds p c.inputs [] _ inputs (Bounds.holds_nil _) hb
        simp only [Option.bind_some]
        rw [RangeOr.stmts_steps p O [] _ c.body.toList { env := env0, private_, ledger }
          (Defs.valid_nil p _) h0]

/-- `Circuit.rangeOr` keeps ledger statements well formed. -/
theorem Circuit.rangeOr_checkLedger (c : Circuit) (h : c.checkLedger = .ok ()) :
    c.rangeOr.checkLedger = .ok () := by
  simp only [Circuit.checkLedger, Circuit.rangeOr, List.toList_toArray] at h ⊢
  rw [Bounds.checkLedgerFrom_ok] at h ⊢
  exact RangeOr.stmts_ledgerProblem [] _ _ h

end Damp.IR
