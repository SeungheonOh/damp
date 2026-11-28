import Damp.Field

/-!
# Prime-field integral-domain property for `Fr`

Proves `Fr.mul_eq_zero : a * b = 0 → a = 0 ∨ b = 0` via a verified Pratt primality
certificate for `Fr.modulus`, using only core Lean `Init` primitives and standard axioms.
-/

namespace Damp.Fr

/-- `p > 1` has modular inverses for every nonzero residue in `[1, p - 1]`. -/
def HasInv (p : Nat) : Prop :=
  1 < p ∧ ∀ x : Nat, 0 < x → x < p → ∃ y : Nat, (x * y) % p = 1

theorem hasInv_two : HasInv 2 := by
  refine ⟨by decide, fun x hx0 hx2 => ⟨1, by omega⟩⟩

private theorem mod_mul_eq (a b m : Nat) : ((a % m) * b) % m = (a * b) % m := by
  rw [Nat.mul_mod (a % m) b m, Nat.mod_mod, ← Nat.mul_mod a b m]

private theorem mul_mod_eq (a b m : Nat) : (a * (b % m)) % m = (a * b) % m := by
  rw [Nat.mul_mod a (b % m) m, Nat.mod_mod, ← Nat.mul_mod a b m]

theorem hasInv_dvd_mul {q a b : Nat} (hq : HasInv q) (h : q ∣ a * b) :
    q ∣ a ∨ q ∣ b := by
  by_cases ha : q ∣ a
  · exact Or.inl ha
  · right
    have hq1 : 1 < q := hq.1
    have hmod_ne : a % q ≠ 0 := fun hz => ha (Nat.dvd_of_mod_eq_zero hz)
    have hpos : 0 < a % q := Nat.pos_of_ne_zero hmod_ne
    have hlt : a % q < q := Nat.mod_lt a (by omega)
    obtain ⟨y, hy⟩ := hq.2 (a % q) hpos hlt
    have hay : (a * y) % q = 1 := by
      rw [← mod_mul_eq, hy]
    have hab : (a * b) % q = 0 := Nat.mod_eq_zero_of_dvd h
    have hb : b % q = ((a * y % q) * b) % q := by
      rw [hay, Nat.one_mul]
    rw [mod_mul_eq, Nat.mul_assoc, Nat.mul_left_comm a y b, ← mul_mod_eq y (a * b) q,
        hab, Nat.mul_zero, Nat.zero_mod] at hb
    exact Nat.dvd_of_mod_eq_zero hb

private def listPowProd : List (Nat × Nat) → Nat
  | [] => 1
  | (q, k) :: qs => q ^ k * listPowProd qs

private theorem exists_dvd_of_mul_eq_pow_prod :
    ∀ (qs : List (Nat × Nat)) (m k : Nat),
      (∀ q e, (q, e) ∈ qs → HasInv q) →
      m * k = listPowProd qs →
      1 < k →
      ∃ q e, (q, e) ∈ qs ∧ q ∣ k
  | [], m, k, _, hprod, hk => by
      simp only [listPowProd] at hprod
      cases m with
      | zero => simp [Nat.zero_mul] at hprod
      | succ m' =>
          have h1 : k ≤ (m' + 1) * k := Nat.le_mul_of_pos_left k (Nat.succ_pos m')
          rw [hprod] at h1
          omega
  | (q, e) :: qs, m, k, hqs, hprod, hk => by
      have hq : HasInv q := hqs q e (by simp)
      have hqs' : ∀ q' e', (q', e') ∈ qs → HasInv q' := fun q' e' hmem => hqs q' e' (by simp [hmem])
      simp only [listPowProd] at hprod
      have hrec : ∀ (r m k : Nat),
          HasInv q →
          (∀ q' e', (q', e') ∈ qs → HasInv q') →
          m * k = q ^ r * listPowProd qs →
          1 < k →
          (q ∣ k) ∨ (∃ q' e', (q', e') ∈ qs ∧ q' ∣ k) := by
        intro r
        induction r with
        | zero =>
            intro m k _ hqs' hmk hk
            simp only [Nat.pow_zero, Nat.one_mul] at hmk
            right
            exact exists_dvd_of_mul_eq_pow_prod qs m k hqs' hmk hk
        | succ r ih =>
            intro m k hq hqs' hmk hk
            have hmk' : m * k = q * (q ^ r * listPowProd qs) := by
              rw [hmk, Nat.pow_succ', Nat.mul_assoc]
            have hdvd : q ∣ m * k := ⟨q ^ r * listPowProd qs, hmk'⟩
            rcases hasInv_dvd_mul hq hdvd with hqm | hqk
            · obtain ⟨m', hm'⟩ := hqm
              rw [hm', Nat.mul_assoc] at hmk'
              have hq0 : 0 < q := by have := hq.1; omega
              have hmk'' : m' * k = q ^ r * listPowProd qs := Nat.eq_of_mul_eq_mul_left hq0 hmk'
              exact ih m' k hq hqs' hmk'' hk
            · exact Or.inl hqk
      rcases hrec e m k hq hqs' hprod hk with hqk | ⟨q', e', hmem', hdvd'⟩
      · exact ⟨q, e, by simp, hqk⟩
      · exact ⟨q', e', by simp [hmem'], hdvd'⟩

private def removeNat (z v : Nat) : Nat :=
  if v < z then v else v - 1

private theorem removeNat_lt {k : Nat} (z v : Fin (k + 1)) (hne : v ≠ z) :
    removeNat z.val v.val < k := by
  have hz := z.isLt
  have hv := v.isLt
  have hneq : v.val ≠ z.val := fun heq => hne (Fin.ext heq)
  unfold removeNat
  split <;> omega

private theorem removeNat_inj {k : Nat} (z a b : Fin (k + 1))
    (ha : a ≠ z) (hb : b ≠ z) (h : removeNat z.val a.val = removeNat z.val b.val) : a = b := by
  have haz : a.val ≠ z.val := fun hv => ha (Fin.ext hv)
  have hbz : b.val ≠ z.val := fun hv => hb (Fin.ext hv)
  unfold removeNat at h
  split at h <;> split at h <;> apply Fin.ext <;> omega

private theorem no_inj_fin_gt :
    ∀ {m k : Nat}, k < m → ∀ f : Fin m → Fin k, Function.Injective f → False
  | 0, _, hlt, _, _ => by omega
  | m + 1, 0, _, f, _ => Fin.elim0 (f ⟨0, Nat.succ_pos m⟩)
  | m + 1, k + 1, hlt, f, hinj => by
      let z := f ⟨0, Nat.succ_pos m⟩
      have hne_succ : ∀ i : Fin m, f ⟨i.val + 1, by omega⟩ ≠ z := fun i heq => by
        have h0 := congrArg Fin.val (hinj heq)
        simp at h0
      let g : Fin m → Fin k := fun i =>
        ⟨removeNat z.val (f ⟨i.val + 1, by omega⟩).val,
          removeNat_lt z (f ⟨i.val + 1, by omega⟩) (hne_succ i)⟩
      have hginj : Function.Injective g := by
        intro i j hij
        have hv := congrArg Fin.val hij
        simp only [g] at hv
        have heq := removeNat_inj z _ _ (hne_succ i) (hne_succ j) hv
        have h0 := congrArg Fin.val (hinj heq)
        simp only at h0
        exact Fin.ext (by omega)
      exact no_inj_fin_gt (by omega) g hginj

private theorem fin_surj_of_inj {n : Nat} (f : Fin n → Fin n) (hinj : Function.Injective f) :
    Function.Surjective f := by
  intro y
  match n with
  | 0 => exact Fin.elim0 y
  | n' + 1 =>
      by_cases hex : ∃ i, f i = y
      · exact hex
      · exfalso
        have hne : ∀ i : Fin (n' + 1), f i ≠ y := fun i hi => hex ⟨i, hi⟩
        let g : Fin (n' + 1) → Fin n' := fun i =>
          ⟨removeNat y.val (f i).val, removeNat_lt y (f i) (hne i)⟩
        have hginj : Function.Injective g := fun i j hij => by
          have hv := congrArg Fin.val hij
          simp only [g] at hv
          exact hinj (removeNat_inj y _ _ (hne i) (hne j) hv)
        exact no_inj_fin_gt (Nat.lt_succ_self n') g hginj

private theorem pow_mod_mul_add {g p a b : Nat} :
    (g ^ (a + b)) % p = ((g ^ a % p) * (g ^ b % p)) % p := by
  rw [Nat.pow_add, Nat.mul_mod]

private theorem pow_mod_mul {g p a b : Nat} :
    (g ^ (a * b)) % p = ((g ^ a % p) ^ b) % p := by
  induction b with
  | zero => simp
  | succ b ih =>
      calc (g ^ (a * (b + 1))) % p
        _ = (g ^ (a * b) * g ^ a) % p := by rw [Nat.mul_succ, Nat.pow_add]
        _ = ((g ^ (a * b) % p) * (g ^ a % p)) % p := by rw [Nat.mul_mod]
        _ = (((g ^ a % p) ^ b % p) * (g ^ a % p)) % p := by rw [ih]
        _ = ((g ^ a % p) ^ b * (g ^ a % p)) % p := by rw [mod_mul_eq]
        _ = ((g ^ a % p) ^ (b + 1)) % p := by rw [← Nat.pow_succ]

private theorem pow_mod_gcd_one {g p : Nat} (hp : 1 < p) :
    ∀ a b : Nat, g ^ a % p = 1 → g ^ b % p = 1 → g ^ (Nat.gcd a b) % p = 1 := by
  intro a
  induction a using Nat.strongRecOn with
  | ind a ih =>
      intro b ha hb
      by_cases ha0 : a = 0
      · subst ha0; simp [Nat.gcd_zero_left, hb]
      · have hgcd : Nat.gcd a b = Nat.gcd (b % a) a := by
          conv => lhs; unfold Nat.gcd
          simp [ha0]
        rw [hgcd]
        have hlt : b % a < a := Nat.mod_lt b (Nat.pos_of_ne_zero ha0)
        have hba : g ^ (b % a) % p = 1 := by
          have hdiv : b = a * (b / a) + b % a := (Nat.div_add_mod b a).symm
          have hb' := hb
          conv at hb' => lhs; rw [hdiv, pow_mod_mul_add, pow_mod_mul, ha]
          have hpow1 : (1 : Nat) ^ (b / a) = 1 := Nat.one_pow _
          rw [hpow1, Nat.mod_eq_of_lt hp, Nat.one_mul, Nat.mod_mod] at hb'
          exact hb'
        exact ih (b % a) hlt a hba ha

private theorem pow_mod_ne_zero {g p k : Nat} (hp : 1 < p) (hg1 : g ^ (p - 1) % p = 1)
    (hk : k ≤ p - 1) : g ^ k % p ≠ 0 := by
  intro hz
  have h1 : g ^ (p - 1) % p = 0 := by
    have hsplit : p - 1 = k + (p - 1 - k) := by omega
    rw [hsplit, pow_mod_mul_add, hz, Nat.zero_mul, Nat.zero_mod]
  omega

theorem hasInv_of_lucas {p g : Nat} {qs : List (Nat × Nat)}
    (hp : 1 < p) (hqs_inv : ∀ q e, (q, e) ∈ qs → HasInv q)
    (hprod : listPowProd qs = p - 1)
    (hg1 : g ^ (p - 1) % p = 1)
    (hgq : ∀ q e, (q, e) ∈ qs → g ^ ((p - 1) / q) % p ≠ 1) : HasInv p := by
  refine ⟨hp, ?_⟩
  let f : Fin (p - 1) → Fin (p - 1) := fun k =>
    ⟨g ^ k.val % p - 1, by
      have hne : g ^ k.val % p ≠ 0 := pow_mod_ne_zero hp hg1 (by omega)
      have hlt : g ^ k.val % p < p := Nat.mod_lt _ (by omega)
      omega⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hiv : 0 < g ^ i.val % p := Nat.pos_of_ne_zero (pow_mod_ne_zero hp hg1 (by omega))
    have hjv : 0 < g ^ j.val % p := Nat.pos_of_ne_zero (pow_mod_ne_zero hp hg1 (by omega))
    have hval := congrArg Fin.val hij
    simp only [f] at hval
    have heq_mod : g ^ i.val % p = g ^ j.val % p := by omega
    suffices hle : ∀ a b : Fin (p - 1), a.val ≤ b.val →
        g ^ a.val % p = g ^ b.val % p → a = b by
      rcases Nat.le_total i.val j.val with h | h
      · exact hle i j h heq_mod
      · exact (hle j i h heq_mod.symm).symm
    intro a b hab hmod
    by_cases hsame : a.val = b.val
    · exact Fin.ext hsame
    · exfalso
      let d := b.val - a.val
      have hd_pos : 0 < d := by omega
      have hd_lt : d < p - 1 := by omega
      have hgd1 : g ^ d % p = 1 := by
        have hstep1 : (g ^ b.val * g ^ (p - 1 - a.val)) % p =
            (g ^ a.val * g ^ (p - 1 - a.val)) % p := by
          calc (g ^ b.val * g ^ (p - 1 - a.val)) % p
            _ = ((g ^ b.val % p) * g ^ (p - 1 - a.val)) % p := (mod_mul_eq _ _ p).symm
            _ = ((g ^ a.val % p) * g ^ (p - 1 - a.val)) % p := by rw [hmod]
            _ = (g ^ a.val * g ^ (p - 1 - a.val)) % p := mod_mul_eq _ _ p
        have hright : (g ^ a.val * g ^ (p - 1 - a.val)) % p = 1 := by
          have hs : a.val + (p - 1 - a.val) = p - 1 := by omega
          rw [← Nat.pow_add, hs, hg1]
        have hleft : (g ^ b.val * g ^ (p - 1 - a.val)) % p = g ^ d % p := by
          have hs : b.val + (p - 1 - a.val) = d + (p - 1) := by omega
          rw [← Nat.pow_add, hs, pow_mod_mul_add, hg1, Nat.mul_one, Nat.mod_mod]
        omega
      let m := Nat.gcd d (p - 1)
      have hm1 : g ^ m % p = 1 := pow_mod_gcd_one hp d (p - 1) hgd1 hg1
      have hmdvd_d : m ∣ d := Nat.gcd_dvd_left d (p - 1)
      have hmdvd_p : m ∣ p - 1 := Nat.gcd_dvd_right d (p - 1)
      have hm_le : m ≤ d := Nat.le_of_dvd hd_pos hmdvd_d
      have hm_lt : m < p - 1 := Nat.lt_of_le_of_lt hm_le hd_lt
      let k := (p - 1) / m
      have hmk : m * k = p - 1 := Nat.mul_div_cancel' hmdvd_p
      have hk_gt : 1 < k := by
        by_cases hk1 : 1 < k
        · exact hk1
        · exfalso
          have hk_le : k ≤ 1 := by omega
          have h1 : p - 1 ≤ m := by
            calc p - 1 = m * k := hmk.symm
            _ ≤ m * 1 := Nat.mul_le_mul_left m hk_le
            _ = m := Nat.mul_one m
          omega
      obtain ⟨q, e, hqmem, hqdvd⟩ :=
        exists_dvd_of_mul_eq_pow_prod qs m k hqs_inv (hmk.trans hprod.symm) hk_gt
      obtain ⟨r, hr⟩ := hqdvd
      have hq_pos : 0 < q := by have := (hqs_inv q e hqmem).1; omega
      have hp1_eq : (p - 1) = q * (m * r) := by
        rw [← hmk, hr, Nat.mul_left_comm]
      have hdiv_eq : (p - 1) / q = m * r := by
        rw [hp1_eq, Nat.mul_div_right _ hq_pos]
      have hcontra : g ^ ((p - 1) / q) % p = 1 := by
        rw [hdiv_eq, pow_mod_mul, hm1, Nat.one_pow, Nat.mod_eq_of_lt hp]
      exact hgq q e hqmem hcontra
  have hsurj := fin_surj_of_inj f hinj
  intro x hx0 hxp
  obtain ⟨k, hk⟩ := hsurj ⟨x - 1, by omega⟩
  have hgk : g ^ k.val % p = x := by
    have hne : g ^ k.val % p ≠ 0 := pow_mod_ne_zero hp hg1 (by omega)
    have hval := congrArg Fin.val hk
    simp only [f] at hval
    omega
  refine ⟨g ^ (p - 1 - k.val) % p, ?_⟩
  rw [← hgk, mod_mul_eq, mul_mod_eq, ← Nat.pow_add]
  have hs : k.val + (p - 1 - k.val) = p - 1 := by omega
  rw [hs, hg1]

private theorem pow_mod_base (b k m : Nat) : ((b % m) ^ k) % m = (b ^ k) % m := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc ((b % m) ^ (k + 1)) % m
        _ = ((b % m) ^ k * (b % m)) % m := by rw [Nat.pow_succ]
        _ = ((((b % m) ^ k) % m) * (b % m)) % m := (mod_mul_eq _ _ m).symm
        _ = ((b ^ k % m) * (b % m)) % m := by rw [ih]
        _ = (b ^ k * (b % m)) % m := mod_mul_eq _ _ m
        _ = (b ^ k * b) % m := mul_mod_eq _ _ m
        _ = (b ^ (k + 1)) % m := by rw [← Nat.pow_succ]

private def mulBitMod (acc base b m : Nat) : Nat :=
  if b == 1 then (acc * base) % m else acc

/-- Base-16 modular exponentiation (`e < 16 ^ fuel`): 65 steps suffice for 256-bit `e`. -/
def powModLoop : Nat → Nat → Nat → Nat → Nat → Option Nat
  | 0, acc, _, e, m => if e == 0 then some (acc % m) else none
  | fuel + 1, acc, base, e, m =>
      if e == 0 then some (acc % m)
      else
        let r := e % 16
        let b2 := (base * base) % m
        let b4 := (b2 * b2) % m
        let b8 := (b4 * b4) % m
        let b16 := (b8 * b8) % m
        let a1 := mulBitMod acc base (r % 2) m
        let a2 := mulBitMod a1 b2 ((r / 2) % 2) m
        let a4 := mulBitMod a2 b4 ((r / 4) % 2) m
        let a8 := mulBitMod a4 b8 ((r / 8) % 2) m
        powModLoop fuel a8 b16 (e / 16) m

theorem powModLoop_eq :
    ∀ fuel acc base e m v, powModLoop fuel acc base e m = some v → v = (acc * base ^ e) % m
  | 0, acc, base, e, m, v, h => by
      simp only [powModLoop] at h
      split at h
      · next he =>
          have he0 : e = 0 := beq_iff_eq.mp he
          subst he0
          simp only [Option.some.injEq] at h
          rw [← h, Nat.pow_zero, Nat.mul_one]
      · cases h
  | fuel + 1, acc, base, e, m, v, h => by
      simp only [powModLoop] at h
      split at h
      · next he =>
          have he0 : e = 0 := beq_iff_eq.mp he
          subst he0
          simp only [Option.some.injEq] at h
          rw [← h, Nat.pow_zero, Nat.mul_one]
      · next he =>
          have ih := powModLoop_eq fuel _ _ (e / 16) m v h
          rw [ih]
          have hb2 : (base * base) % m = base ^ 2 % m := by rw [Nat.pow_two]
          rw [hb2]
          have hb4 : ((base ^ 2 % m) * (base ^ 2 % m)) % m = base ^ 4 % m := by
            rw [mod_mul_eq, mul_mod_eq, ← Nat.pow_add]
          rw [hb4]
          have hb8 : ((base ^ 4 % m) * (base ^ 4 % m)) % m = base ^ 8 % m := by
            rw [mod_mul_eq, mul_mod_eq, ← Nat.pow_add]
          rw [hb8]
          have hb16 : ((base ^ 8 % m) * (base ^ 8 % m)) % m = base ^ 16 % m := by
            rw [mod_mul_eq, mul_mod_eq, ← Nat.pow_add]
          rw [hb16, ← mul_mod_eq _ ((base ^ 16 % m) ^ (e / 16)) m, pow_mod_base, ← Nat.pow_mul,
              mul_mod_eq]
          have hmBit : ∀ (a b c d m : Nat), (b = 0 ∨ b = 1) →
              (mulBitMod a (base ^ c % m) b m * base ^ d) % m =
                (a * base ^ (d + c * b)) % m := by
            intro a b c d m hb
            unfold mulBitMod
            rcases hb with rfl | rfl
            · simp
            · simp [Nat.mul_assoc, Nat.pow_add, Nat.mul_comm (base ^ d) (base ^ c)]
          have hmBit0 : ∀ (a b d m : Nat), (b = 0 ∨ b = 1) →
              (mulBitMod a base b m * base ^ d) % m = (a * base ^ (d + b)) % m := by
            intro a b d m hb
            unfold mulBitMod
            rcases hb with rfl | rfl
            · simp
            · simp [Nat.mul_assoc, Nat.pow_succ, Nat.mul_comm (base ^ d) base]
          rw [hmBit _ ((e % 16 / 8) % 2) 8 (16 * (e / 16)) m (by omega)]
          rw [hmBit _ ((e % 16 / 4) % 2) 4 _ m (by omega)]
          rw [hmBit _ ((e % 16 / 2) % 2) 2 _ m (by omega)]
          rw [hmBit0 _ (e % 16 % 2) _ m (by omega)]
          have he_eq : 16 * (e / 16) + 8 * ((e % 16 / 8) % 2) + 4 * ((e % 16 / 4) % 2) +
              2 * ((e % 16 / 2) % 2) + (e % 16 % 2) = e := by omega
          rw [show 16 * (e / 16) + 8 * (e % 16 / 8 % 2) + 4 * (e % 16 / 4 % 2) +
              2 * (e % 16 / 2 % 2) + e % 16 % 2 = e from he_eq]

private def listPowProdCheck : List (Nat × Nat) → Nat
  | [] => 1
  | (q, k) :: qs => q ^ k * listPowProdCheck qs

private theorem listPowProdCheck_eq (qs : List (Nat × Nat)) :
    listPowProdCheck qs = listPowProd qs := by
  induction qs with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨q, k⟩
      simp only [listPowProdCheck, listPowProd, ih]

private def checkAllMem (verified : List Nat) (qs : List (Nat × Nat)) : Bool :=
  qs.all fun qe => verified.elem qe.1

private theorem checkAllMem_sound {verified : List Nat} {qs : List (Nat × Nat)}
    (hinv : ∀ q ∈ verified, HasInv q) (h : checkAllMem verified qs = true) :
    ∀ q e, (q, e) ∈ qs → HasInv q := by
  intro q e hq
  simp only [checkAllMem, List.all_eq_true, List.elem_eq_contains, List.contains_iff_mem] at h
  exact hinv q (h (q, e) hq)

private def checkFactorExps (p g : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (q, _) :: qs =>
      if q == 0 then false
      else
        match powModLoop 65 1 g ((p - 1) / q) p with
        | some v => (v != 1) && checkFactorExps p g qs
        | none => false

private theorem checkFactorExps_sound {p g : Nat} (hp : 1 < p) :
    ∀ qs, checkFactorExps p g qs = true → ∀ q e, (q, e) ∈ qs → g ^ ((p - 1) / q) % p ≠ 1
  | [], _ => fun _ _ h => by simp at h
  | (q, e) :: qs, h => by
      simp only [checkFactorExps] at h
      split at h
      · contradiction
      · cases hpow : powModLoop 65 1 g ((p - 1) / q) p with
        | none => simp [hpow] at h
        | some v =>
            simp only [hpow, Bool.and_eq_true, bne_iff_ne] at h
            have hv := powModLoop_eq 65 1 g ((p - 1) / q) p v hpow
            rw [Nat.one_mul] at hv
            intro q' e' hmem
            simp only [List.mem_cons, Prod.mk.injEq] at hmem
            rcases hmem with ⟨rfl, rfl⟩ | hmem'
            · exact fun heq => h.1 (by omega)
            · exact checkFactorExps_sound hp qs h.2 q' e' hmem'

/-- A node `(p, g, qs)` in a bottom-up Pratt primality certificate chain, with `qs` as `(prime, exp)`. -/
abbrev PrattNode := Nat × Nat × List (Nat × Nat)

private def checkPrattOk : List Nat → List PrattNode → Bool
  | _, [] => true
  | acc, (p, g, qs) :: rest =>
      1 < p &&
      listPowProdCheck qs == p - 1 &&
      checkAllMem acc qs &&
      (powModLoop 65 1 g (p - 1) p == some 1) &&
      checkFactorExps p g qs &&
      checkPrattOk (p :: acc) rest

private theorem checkPrattOk_sound :
    ∀ nodes acc, (∀ q ∈ acc, HasInv q) → checkPrattOk acc nodes = true →
      ∀ node ∈ nodes, HasInv node.1
  | [], _, _, _ => fun _ h => by simp at h
  | (p, g, qs) :: rest, acc, hacc, h => by
      simp only [checkPrattOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      rcases h with ⟨⟨⟨⟨⟨hp1, hprod⟩, hall⟩, hg1⟩, hfac⟩, hrest⟩
      have hpInv : HasInv p := by
        have hprod' : listPowProd qs = p - 1 := by rw [← listPowProdCheck_eq]; exact hprod
        have hpow1 : g ^ (p - 1) % p = 1 := by
          cases hres : powModLoop 65 1 g (p - 1) p with
          | none => simp [hres] at hg1
          | some v =>
              simp only [hres, Option.some.injEq] at hg1
              have := powModLoop_eq 65 1 g (p - 1) p v hres
              rw [Nat.one_mul] at this
              omega
        exact hasInv_of_lucas hp1 (checkAllMem_sound hacc hall) hprod' hpow1
          (checkFactorExps_sound hp1 qs hfac)
      intro node hmem
      simp only [List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact hpInv
      · refine checkPrattOk_sound rest (p :: acc) ?_ hrest node hmem'
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hq'
        · exact hpInv
        · exact hacc q hq'

private def frPrattSmall : List PrattNode :=
  [ (3, 2, [(2, 1)])
  , (5, 2, [(2, 2)])
  , (7, 3, [(2, 1), (3, 1)])
  , (11, 2, [(2, 1), (5, 1)])
  , (13, 2, [(2, 2), (3, 1)])
  , (17, 3, [(2, 4)])
  , (19, 2, [(2, 1), (3, 2)])
  , (23, 5, [(2, 1), (11, 1)])
  , (29, 2, [(2, 2), (7, 1)])
  , (43, 3, [(2, 1), (3, 1), (7, 1)])
  , (47, 5, [(2, 1), (23, 1)])
  , (53, 2, [(2, 2), (13, 1)])
  , (73, 5, [(2, 3), (3, 2)])
  , (79, 3, [(2, 1), (3, 1), (13, 1)])
  , (89, 3, [(2, 3), (11, 1)])
  , (97, 5, [(2, 5), (3, 1)])
  , (179, 2, [(2, 1), (89, 1)])
  , (359, 7, [(2, 1), (179, 1)])
  , (449, 3, [(2, 6), (7, 1)])
  , (523, 2, [(2, 1), (3, 2), (29, 1)])
  , (1607, 5, [(2, 1), (11, 1), (73, 1)])
  , (10177, 7, [(2, 6), (3, 1), (53, 1)])
  , (18329, 3, [(2, 3), (29, 1), (79, 1)])
  , (20921, 3, [(2, 3), (5, 1), (523, 1)])
  , (47737, 5, [(2, 3), (3, 3), (13, 1), (17, 1)])
  , (110573, 3, [(2, 2), (7, 1), (11, 1), (359, 1)])
  , (125527, 5, [(2, 1), (3, 1), (20921, 1)])
  , (609743, 5, [(2, 1), (7, 1), (97, 1), (449, 1)])
  , (859267, 2, [(2, 1), (3, 2), (47737, 1)])
  , (906349, 2, [(2, 2), (3, 1), (47, 1), (1607, 1)])
  , (2508409, 11, [(2, 3), (3, 4), (7, 2), (79, 1)])
  , (2529403, 2, [(2, 1), (3, 1), (23, 1), (18329, 1)])
  , (2653753, 5, [(2, 3), (3, 1), (110573, 1)])
  , (52437899, 2, [(2, 1), (43, 1), (609743, 1)])
  , (63690073, 7, [(2, 3), (3, 1), (2653753, 1)])
  , (254760293, 2, [(2, 2), (63690073, 1)])
  ]

private def frModFactors : List (Nat × Nat) :=
  [(2, 32), (3, 1), (11, 1), (19, 1), (10177, 1), (125527, 1),
   (859267, 1), (906349, 2), (2508409, 1), (2529403, 1),
   (52437899, 1), (254760293, 2)]

private theorem fr_small_ok : checkPrattOk [2] frPrattSmall = true := by decide

private theorem fr_mod_prod_ok : (listPowProdCheck frModFactors == modulus - 1) = true := rfl
private theorem fr_mod_mem_ok :
    checkAllMem (2 :: frPrattSmall.map (·.1)) frModFactors = true := rfl
set_option maxRecDepth 2048 in
private theorem fr_mod_pow1_ok : powModLoop 65 1 7 (modulus - 1) modulus = some 1 := by decide
set_option maxRecDepth 2048 in
private theorem fr_mod_fac_ok : checkFactorExps modulus 7 frModFactors = true := by decide

/-- Every nonzero element of `Fr` has a multiplicative inverse modulo `Fr.modulus`. -/
theorem hasInv : HasInv modulus := by
  have hsmall := checkPrattOk_sound frPrattSmall [2] (fun q hq => by
    simp only [List.mem_singleton] at hq; subst hq; exact hasInv_two) fr_small_ok
  have hall_inv : ∀ q ∈ 2 :: frPrattSmall.map (·.1), HasInv q := by
    intro q hq
    simp only [List.mem_cons, List.mem_map] at hq
    rcases hq with rfl | ⟨node, hmem, rfl⟩
    · exact hasInv_two
    · exact hsmall node hmem
  have hmem := checkAllMem_sound hall_inv fr_mod_mem_ok
  have hprod : listPowProd frModFactors = modulus - 1 := by
    rw [← listPowProdCheck_eq]; exact beq_iff_eq.mp fr_mod_prod_ok
  have hp1 : 1 < modulus := by decide
  have hpow1 : 7 ^ (modulus - 1) % modulus = 1 := by
    have := powModLoop_eq 65 1 7 (modulus - 1) modulus 1 fr_mod_pow1_ok
    rw [Nat.one_mul] at this
    exact this.symm
  exact hasInv_of_lucas hp1 hmem hprod hpow1 (checkFactorExps_sound hp1 frModFactors fr_mod_fac_ok)

/-- `Fr` is an integral domain: `a * b = 0 → a = 0 ∨ b = 0`. -/
theorem mul_eq_zero {a b : Fr} (h : a * b = 0) : a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have ha0 : 0 < a.val := Nat.pos_of_ne_zero (fun hv => ha (ext (by rw [hv, val_zero])))
    obtain ⟨y, hy⟩ := hasInv.2 a.val ha0 a.isLt
    have hmul : (a.val * b.val) % modulus = 0 := by
      have hv : (a * b).val = (0 : Fr).val := congrArg (fun x : Fr => x.val) h
      change (ofNat (a.val * b.val)).val = (0 : Fr).val at hv
      simpa [ofNat, val_zero] using hv
    have hb : b.val = 0 := by
      calc b.val = b.val % modulus := (Nat.mod_eq_of_lt b.isLt).symm
      _ = (1 * b.val) % modulus := by rw [Nat.one_mul]
      _ = (((a.val * y) % modulus) * b.val) % modulus := by rw [hy]
      _ = ((a.val * y) * b.val) % modulus := by rw [mod_mul_eq]
      _ = (y * (a.val * b.val)) % modulus := by rw [Nat.mul_comm a.val y, Nat.mul_assoc]
      _ = (y * ((a.val * b.val) % modulus)) % modulus := by rw [← mul_mod_eq]
      _ = (y * 0) % modulus := by rw [hmul]
      _ = 0 := by simp
    exact ext (by rw [hb, val_zero])

/-- `a * b = 0 ↔ a = 0 ∨ b = 0` in `Fr`. -/
theorem mul_eq_zero_iff {a b : Fr} : a * b = 0 ↔ a = 0 ∨ b = 0 :=
  ⟨mul_eq_zero, fun h => by rcases h with rfl | rfl; exact zero_mul b; exact mul_zero a⟩

end Damp.Fr
