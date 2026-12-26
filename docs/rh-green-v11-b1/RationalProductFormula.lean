import Mathlib

/-!
# RationalProductFormula — Revision 11 (B1): Elementary `p`-adic Absolute Values & Product Formula on `ℚ`

Standalone, self-contained rational arithmetic foundation for **Revision 11 — B1**:

1. **`padicAbsRat p q`:** `|q|_p = p^{-ν_p(q)}` for `q ≠ 0` (and `0` for `q = 0`), with exact
   multiplicativity, inversion, power, positivity, and logarithm laws.
2. **`padicValRat_log_eq_sum` / `padicValRat_log_eq_finsum`:**
   for every `q : ℚ` with `q ≠ 0`,
   `log |q| = ∑_p ν_p(q) log p`.
3. **`rational_product_formula_finset` / `rational_product_formula_finsum`:**
   `log |q| + ∑_p log |q|_p = 0` (effectively finite sum over all primes `p : Nat.Primes`).
4. **Local integrality ring `IsPIntegral p q`:**
   `ℤ_{(p)} = {q ∈ ℚ : q = 0 ∨ 0 ≤ ν_p(q)}`, closed under `0, 1, ℤ, +, -, *, ∑, ∏`,
   and **`isPIntegral_det`**: every matrix with entries in `ℤ_{(p)}` has determinant in `ℤ_{(p)}`.

Zero `sorry`, zero extra axioms, zero external RH imports.
-/

set_option autoImplicit false
open scoped BigOperators
open Finset Real

namespace GreenV11.B1.ProductFormula

/-- The `p`-adic absolute value `|q|_p = p^{-ν_p(q)}` on `ℚ` (with `|0|_p = 0`). -/
noncomputable def padicAbsRat (p : ℕ) (q : ℚ) : ℝ :=
  if q = 0 then 0 else (p : ℝ) ^ (-(padicValRat p q))

theorem padicAbsRat_zero (p : ℕ) : padicAbsRat p 0 = 0 := by
  simp [padicAbsRat]

theorem padicAbsRat_of_ne_zero (p : ℕ) {q : ℚ} (hq : q ≠ 0) :
    padicAbsRat p q = (p : ℝ) ^ (-(padicValRat p q)) := by
  simp [padicAbsRat, hq]

theorem padicAbsRat_pos {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : q ≠ 0) :
    0 < padicAbsRat p q := by
  rw [padicAbsRat_of_ne_zero p hq]
  exact zpow_pos (by exact_mod_cast hp.pos) _

theorem padicAbsRat_nonneg (p : ℕ) (q : ℚ) : 0 ≤ padicAbsRat p q := by
  unfold padicAbsRat
  split_ifs
  · exact le_rfl
  · exact zpow_nonneg (Nat.cast_nonneg p) _

theorem padicAbsRat_one (p : ℕ) : padicAbsRat p 1 = 1 := by
  simp [padicAbsRat, padicValRat.one]

theorem padicAbsRat_mul {p : ℕ} (hp : p.Prime) (q₁ q₂ : ℚ) :
    padicAbsRat p (q₁ * q₂) = padicAbsRat p q₁ * padicAbsRat p q₂ := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases h1 : q₁ = 0
  · simp [h1, padicAbsRat_zero]
  by_cases h2 : q₂ = 0
  · simp [h2, padicAbsRat_zero]
  have h12 : q₁ * q₂ ≠ 0 := mul_ne_zero h1 h2
  rw [padicAbsRat_of_ne_zero p h12, padicAbsRat_of_ne_zero p h1, padicAbsRat_of_ne_zero p h2,
    padicValRat.mul h1 h2, neg_add, zpow_add₀ (by exact_mod_cast hp.ne_zero : (p : ℝ) ≠ 0)]

theorem padicAbsRat_inv {p : ℕ} (hp : p.Prime) (q : ℚ) :
    padicAbsRat p q⁻¹ = (padicAbsRat p q)⁻¹ := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hq : q = 0
  · simp [hq, padicAbsRat_zero]
  rw [padicAbsRat_of_ne_zero p (inv_ne_zero hq), padicAbsRat_of_ne_zero p hq,
    padicValRat.inv, neg_neg, zpow_neg, inv_inv]

theorem padicAbsRat_pow {p : ℕ} (hp : p.Prime) (q : ℚ) (k : ℕ) :
    padicAbsRat p (q ^ k) = (padicAbsRat p q) ^ k := by
  induction k with
  | zero => simp [padicAbsRat_one]
  | succ k ih => rw [pow_succ, pow_succ, padicAbsRat_mul hp, ih]

theorem padicAbsRat_zpow {p : ℕ} (hp : p.Prime) (q : ℚ) (k : ℤ) :
    padicAbsRat p (q ^ k) = (padicAbsRat p q) ^ k := by
  cases k with
  | ofNat n => simpa using padicAbsRat_pow hp q n
  | negSucc n =>
    simp only [zpow_negSucc]
    rw [padicAbsRat_inv hp, padicAbsRat_pow hp]

theorem padicValRat_zpow_eq {p : ℕ} (hp : p.Prime) {q : ℚ} (_hq : q ≠ 0) (k : ℤ) :
    padicValRat p (q ^ k) = k * padicValRat p q := by
  have : Fact p.Prime := ⟨hp⟩
  cases k with
  | ofNat n => simp [padicValRat.pow q]
  | negSucc n =>
    rw [zpow_negSucc, padicValRat.inv, padicValRat.pow q, Int.negSucc_eq]
    push_cast; ring

theorem padicAbsRat_prime_zpow {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (k : ℤ) :
    padicAbsRat p ((q : ℚ) ^ k) = if p = q then (p : ℝ) ^ (-k) else 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hq0 : ((q : ℚ) ^ k) ≠ 0 := zpow_ne_zero k (by exact_mod_cast hq.ne_zero)
  rw [padicAbsRat_of_ne_zero p hq0, padicValRat_zpow_eq hp (by exact_mod_cast hq.ne_zero) k]
  by_cases heq : p = q
  · subst heq
    simp [padicValRat.self hp.one_lt]
  · have hndvd : ¬p ∣ q := fun hd => heq ((Nat.prime_dvd_prime_iff_eq hp hq).mp hd)
    have hval : padicValRat p (q : ℚ) = 0 := by
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hndvd]; simp
    simp [heq, hval]

theorem log_padicAbsRat_eq {p : ℕ} (_hp : p.Prime) {q : ℚ} (hq : q ≠ 0) :
    Real.log (padicAbsRat p q) = -(padicValRat p q : ℝ) * Real.log (p : ℝ) := by
  rw [padicAbsRat_of_ne_zero p hq, Real.log_zpow]
  push_cast; rfl

/-! ### 1. Exact Product Formula on `ℚ` -/

/-- Prime-factor logarithm expansion for any nonzero natural number `n`. -/
theorem log_nat_eq_sum_padicValNat {n : ℕ} (hn : n ≠ 0) {P : Finset ℕ}
    (hP_prime : ∀ p ∈ P, p.Prime) (hsub : n.primeFactors ⊆ P) :
    Real.log (n : ℝ) = ∑ p ∈ P, (padicValNat p n : ℝ) * Real.log (p : ℝ) := by
  have hprod : ∏ p ∈ P, p ^ n.factorization p = n := by
    have h1 : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      have hf := Nat.prod_factorization_pow_eq_self hn
      rw [Finsupp.prod, Nat.support_factorization] at hf
      exact hf
    refine (Finset.prod_subset hsub ?_).symm.trans h1
    intro p _ hnot
    have hzero : n.factorization p = 0 :=
      Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnot)
    simp [hzero]
  have hprodR : (n : ℝ) = ∏ p ∈ P, (p : ℝ) ^ n.factorization p := by
    have := congrArg (fun k : ℕ => (k : ℝ)) hprod
    simpa [Nat.cast_prod, Nat.cast_pow] using this.symm
  rw [hprodR, Real.log_prod]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have : Fact p.Prime := ⟨hP_prime p hp⟩
    rw [Real.log_pow, Nat.factorization_def n (hP_prime p hp)]
  · intro p hp
    exact pow_ne_zero _ (by exact_mod_cast (hP_prime p hp).ne_zero)

/-- Helper: `ν_p(q) = ν_p(|q.num|) - ν_p(q.den)` for any prime `p` and nonzero `q : ℚ`. -/
theorem padicValRat_eq_num_sub_den {p : ℕ} (hp : p.Prime) {q : ℚ} (hq : q ≠ 0) :
    padicValRat p q = (padicValNat p q.num.natAbs : ℤ) - (padicValNat p q.den : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hq_eq : q = (q.num : ℚ) / (q.den : ℚ) := (Rat.num_div_den q).symm
  conv_lhs => rw [hq_eq]
  rw [padicValRat.div (by exact_mod_cast Rat.num_ne_zero.mpr hq) (by exact_mod_cast q.den_ne_zero),
    padicValRat.of_int, padicValRat.of_nat]
  rfl

/-- Exact finite-set valuation expansion `log |q| = ∑_{p ∈ P} ν_p(q) log p` for any `q ≠ 0`
and any finite set of primes `P` covering the prime factors of `|q.num|` and `q.den`. -/
theorem log_abs_rat_eq_sum_padicValRat {q : ℚ} (hq : q ≠ 0) {P : Finset ℕ}
    (hP_prime : ∀ p ∈ P, p.Prime)
    (hnum : q.num.natAbs.primeFactors ⊆ P)
    (hden : q.den.primeFactors ⊆ P) :
    Real.log |(q : ℝ)| = ∑ p ∈ P, (padicValRat p q : ℝ) * Real.log (p : ℝ) := by
  have hnum_ne : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have hden_ne : q.den ≠ 0 := q.den_ne_zero
  have habs : |(q : ℝ)| = (q.num.natAbs : ℝ) / (q.den : ℝ) := by
    rw [Rat.cast_def, abs_div]
    have hd : |(q.den : ℝ)| = (q.den : ℝ) := abs_of_pos (by exact_mod_cast q.den_pos)
    have hn : |(q.num : ℝ)| = (q.num.natAbs : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
    rw [hd, hn]
  rw [habs, Real.log_div (by exact_mod_cast hnum_ne) (by exact_mod_cast hden_ne),
    log_nat_eq_sum_padicValNat hnum_ne hP_prime hnum,
    log_nat_eq_sum_padicValNat hden_ne hP_prime hden,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [padicValRat_eq_num_sub_den (hP_prime p hp) hq]
  simp only [Int.cast_sub, Int.cast_natCast]; ring

/-- Helper: lift a `Finset ℕ` of primes to `Finset Nat.Primes`. -/
def primeFinset (S : Finset ℕ) : Finset Nat.Primes :=
  Finset.map (α := {n : ℕ // n.Prime}) (β := Nat.Primes)
    ⟨fun x => ⟨x.1, x.2⟩, fun _ _ h => Subtype.ext (congrArg (fun (q : Nat.Primes) => q.1) h)⟩
    (S.subtype Nat.Prime)

theorem mem_primeFinset {S : Finset ℕ} {p : Nat.Primes} : p ∈ primeFinset S ↔ p.1 ∈ S := by
  rw [primeFinset, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩; exact Finset.mem_subtype.mp hx
  · intro hp; exact ⟨⟨p.1, p.2⟩, Finset.mem_subtype.mpr hp, Subtype.ext rfl⟩

/-- Support of `p ↦ padicValRat p q` inside `Nat.Primes` is finite for every `q : ℚ`. -/
theorem finite_support_padicValRat (q : ℚ) :
    {p : Nat.Primes | padicValRat p.1 q ≠ 0}.Finite := by
  by_cases hq : q = 0
  · subst hq; simp [padicValRat.zero]
  let S : Finset ℕ := q.num.natAbs.primeFactors ∪ q.den.primeFactors
  refine (primeFinset S).finite_toSet.subset ?_
  intro p hp
  have : Fact p.1.Prime := ⟨p.2⟩
  rw [Finset.mem_coe, mem_primeFinset]
  by_contra hnot
  have hn : p.1 ∉ q.num.natAbs.primeFactors := fun h => hnot (Finset.mem_union_left _ h)
  have hd : p.1 ∉ q.den.primeFactors := fun h => hnot (Finset.mem_union_right _ h)
  have hnum_ne : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have hnd1 : ¬p.1 ∣ q.num.natAbs := fun hdv => hn (Nat.mem_primeFactors.mpr ⟨p.2, hdv, hnum_ne⟩)
  have hnd2 : ¬p.1 ∣ q.den := fun hdv => hd (Nat.mem_primeFactors.mpr ⟨p.2, hdv, q.den_ne_zero⟩)
  have hv : padicValRat p.1 q = 0 := by
    rw [padicValRat_eq_num_sub_den p.2 hq,
      padicValNat.eq_zero_of_not_dvd hnd1, padicValNat.eq_zero_of_not_dvd hnd2]; simp
  exact hp hv

/-- **Exact `finsum` valuation expansion:** `log |q| = ∑ᶠ p : Nat.Primes, ν_p(q) log p`. -/
theorem log_abs_rat_eq_finsum_padicValRat {q : ℚ} (hq : q ≠ 0) :
    Real.log |(q : ℝ)| = ∑ᶠ p : Nat.Primes, (padicValRat p.1 q : ℝ) * Real.log (p.1 : ℝ) := by
  let S : Finset ℕ := q.num.natAbs.primeFactors ∪ q.den.primeFactors
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => by
    rcases Finset.mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primeFactors h
    · exact Nat.prime_of_mem_primeFactors h
  have hsupp : Function.support (fun p : Nat.Primes => (padicValRat p.1 q : ℝ) * Real.log (p.1 : ℝ)) ⊆
      primeFinset S := by
    intro p hp
    simp only [Function.mem_support, ne_eq, mul_eq_zero, Int.cast_eq_zero, not_or] at hp
    rw [Finset.mem_coe, mem_primeFinset]
    by_contra hnot
    have : Fact p.1.Prime := ⟨p.2⟩
    have hn : p.1 ∉ q.num.natAbs.primeFactors := fun h => hnot (Finset.mem_union_left _ h)
    have hd : p.1 ∉ q.den.primeFactors := fun h => hnot (Finset.mem_union_right _ h)
    have hnum_ne : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
    have hnd1 : ¬p.1 ∣ q.num.natAbs := fun hdv => hn (Nat.mem_primeFactors.mpr ⟨p.2, hdv, hnum_ne⟩)
    have hnd2 : ¬p.1 ∣ q.den := fun hdv => hd (Nat.mem_primeFactors.mpr ⟨p.2, hdv, q.den_ne_zero⟩)
    apply hp.1
    rw [padicValRat_eq_num_sub_den p.2 hq,
      padicValNat.eq_zero_of_not_dvd hnd1, padicValNat.eq_zero_of_not_dvd hnd2]; simp
  rw [finsum_eq_sum_of_support_subset _ hsupp,
    log_abs_rat_eq_sum_padicValRat hq hS_prime Finset.subset_union_left Finset.subset_union_right]
  symm
  refine Finset.sum_nbij (fun p : Nat.Primes => p.1) ?_ ?_ ?_ ?_
  · intro p hp; exact mem_primeFinset.mp hp
  · intro p₁ _ p₂ _ heq; exact Subtype.ext heq
  · intro n hn; exact ⟨⟨n, hS_prime n hn⟩, mem_primeFinset.mpr hn, rfl⟩
  · intro _ _; rfl

/-- **Rational Product Formula (Finset form):**
`log |q| + ∑_{p ∈ P} log |q|_p = 0` for any nonzero `q : ℚ` and any finite prime set `P`
containing the prime factors of `|q.num|` and `q.den`. -/
theorem rational_product_formula_finset {q : ℚ} (hq : q ≠ 0) {P : Finset ℕ}
    (hP_prime : ∀ p ∈ P, p.Prime)
    (hnum : q.num.natAbs.primeFactors ⊆ P)
    (hden : q.den.primeFactors ⊆ P) :
    Real.log |(q : ℝ)| + ∑ p ∈ P, Real.log (padicAbsRat p q) = 0 := by
  rw [log_abs_rat_eq_sum_padicValRat hq hP_prime hnum hden]
  have hsum : ∑ p ∈ P, Real.log (padicAbsRat p q) =
      -(∑ p ∈ P, (padicValRat p q : ℝ) * Real.log (p : ℝ)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [log_padicAbsRat_eq (hP_prime p hp) hq]; ring
  linarith

/-- **Rational Product Formula (`finsum` form over all primes):**
`log |q| + ∑ᶠ p : Nat.Primes, log |q|_p = 0` for every `q : ℚ`, `q ≠ 0`. -/
theorem rational_product_formula_finsum {q : ℚ} (hq : q ≠ 0) :
    Real.log |(q : ℝ)| + ∑ᶠ p : Nat.Primes, Real.log (padicAbsRat p.1 q) = 0 := by
  rw [log_abs_rat_eq_finsum_padicValRat hq]
  have heq : (fun p : Nat.Primes => Real.log (padicAbsRat p.1 q)) =
      fun p : Nat.Primes => -((padicValRat p.1 q : ℝ) * Real.log (p.1 : ℝ)) := by
    ext p; rw [log_padicAbsRat_eq p.2 hq]; ring
  rw [heq, finsum_neg_distrib, add_neg_cancel]

/-! ### 2. The Local Ring `ℤ_{(p)} ⊂ ℚ` and Determinant Integrality -/

/-- Local ring `ℤ_{(p)} = {q ∈ ℚ : q = 0 ∨ 0 ≤ ν_p(q)}`. -/
def IsPIntegral (p : ℕ) (q : ℚ) : Prop :=
  q = 0 ∨ 0 ≤ padicValRat p q

theorem isPIntegral_zero (p : ℕ) : IsPIntegral p 0 := Or.inl rfl

theorem isPIntegral_one (p : ℕ) : IsPIntegral p 1 :=
  Or.inr (by simp [padicValRat.one])

theorem isPIntegral_natCast {p : ℕ} (hp : p.Prime) (n : ℕ) : IsPIntegral p (n : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  right; rw [padicValRat.of_nat]; exact Int.natCast_nonneg _

theorem isPIntegral_intCast {p : ℕ} (hp : p.Prime) (n : ℤ) : IsPIntegral p (n : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  right; rw [padicValRat.of_int]; exact Int.natCast_nonneg _

theorem IsPIntegral.neg {p : ℕ} {q : ℚ} (h : IsPIntegral p q) : IsPIntegral p (-q) := by
  rcases h with rfl | hv
  · exact Or.inl neg_zero
  · right; rwa [padicValRat.neg]

theorem IsPIntegral.add {p : ℕ} (hp : p.Prime) {a b : ℚ}
    (ha : IsPIntegral p a) (hb : IsPIntegral p b) : IsPIntegral p (a + b) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases ha with rfl | hva
  · simpa using hb
  rcases hb with rfl | hvb
  · exact by rw [add_zero]; exact Or.inr hva
  by_cases hab : a + b = 0
  · exact Or.inl hab
  · right; exact (le_min hva hvb).trans (padicValRat.min_le_padicValRat_add hab)

theorem IsPIntegral.sub {p : ℕ} (hp : p.Prime) {a b : ℚ}
    (ha : IsPIntegral p a) (hb : IsPIntegral p b) : IsPIntegral p (a - b) := by
  rw [sub_eq_add_neg]; exact ha.add hp hb.neg

theorem IsPIntegral.mul {p : ℕ} (hp : p.Prime) {a b : ℚ}
    (ha : IsPIntegral p a) (hb : IsPIntegral p b) : IsPIntegral p (a * b) := by
  have : Fact p.Prime := ⟨hp⟩
  rcases ha with rfl | hva
  · exact Or.inl (zero_mul b)
  rcases hb with rfl | hvb
  · exact Or.inl (mul_zero a)
  by_cases h1 : a = 0
  · exact Or.inl (by simp [h1])
  by_cases h2 : b = 0
  · exact Or.inl (by simp [h2])
  right; rw [padicValRat.mul h1 h2]; linarith

theorem isPIntegral_sum {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) {f : ι → ℚ}
    (hf : ∀ i ∈ s, IsPIntegral p (f i)) : IsPIntegral p (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [isPIntegral_zero]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add hp (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem isPIntegral_prod {p : ℕ} (hp : p.Prime) {ι : Type*} (s : Finset ι) {f : ι → ℚ}
    (hf : ∀ i ∈ s, IsPIntegral p (f i)) : IsPIntegral p (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [isPIntegral_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul hp (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- **Local determinant integrality:**
if every entry of `M : Matrix (Fin D) (Fin D) ℚ` lies in `ℤ_{(p)}`, then `det M ∈ ℤ_{(p)}`. -/
theorem isPIntegral_det {p D : ℕ} (hp : p.Prime) {M : Matrix (Fin D) (Fin D) ℚ}
    (hM : ∀ i j : Fin D, IsPIntegral p (M i j)) : IsPIntegral p M.det := by
  rw [Matrix.det_apply]
  refine isPIntegral_sum hp Finset.univ fun σ _ => ?_
  have hsgn : IsPIntegral p ((Equiv.Perm.sign σ : ℤ) : ℚ) := isPIntegral_intCast hp _
  have hprod : IsPIntegral p (∏ i : Fin D, M (σ i) i) :=
    isPIntegral_prod hp Finset.univ fun i _ => hM (σ i) i
  rw [Units.smul_def, zsmul_eq_mul]
  exact hsgn.mul hp hprod

/-- Nonzero `p`-integral determinant has nonnegative `p`-adic valuation `0 ≤ ν_p(det M)`. -/
theorem padicValRat_det_nonneg_of_isPIntegral {p D : ℕ} (hp : p.Prime) {M : Matrix (Fin D) (Fin D) ℚ}
    (hM : ∀ i j : Fin D, IsPIntegral p (M i j)) (hdet : M.det ≠ 0) :
    0 ≤ padicValRat p M.det := by
  rcases isPIntegral_det hp hM with h0 | hv
  · exact absurd h0 hdet
  · exact hv

end GreenV11.B1.ProductFormula
