import Mathlib

/-!
# FrobeniusNormalForm — Revision 11 (B3): Characteristic-`p` Formal Parameter & Exponential Valuation

Formalizes Part III (§§5–7) of **Revision 11 — B3**:

1. **Explicit formal solution of `S - S^{p^2} = X` over any `CharP R p` ring:**
   - `frobSeries R p := ∑_{j ≥ 0} X^{p^{2j}} : PowerSeries R`.
   - `constantCoeff_frobSeries`: `constantCoeff S = 0`.
   - `coeff_pow_p_of_char`: `coeff n (f^p) = if p ∣ n then (coeff (n/p) f)^p else 0`.
   - `frobSeries_sub_pow_eq_X`: `S - S^{p^2} = X`.
   - `frobSeries_eq_unique`: any `T : PowerSeries R` with `constantCoeff T = 0` and `T - T^{p^2} = X`
     equals `frobSeries R p` (no domain assumption needed!).
2. **Odd Frobenius couplings from `S^p · S`:**
   - `frobSeries_pow_p_coeff`: `coeff n (S^p) = if ∃ j, n = p^{2j+1} then 1 else 0`.
   - `frobSeries_coupling_ratio`: for `k ≤ j`, `p^{2j+1} = p^{2(j-k)+1} · p^{2k}` with odd exponent.
   - `odd_even_pow_sum_inj`: unique representation `p^{2j+1} + p^{2k}` for prime `p`.
   - `frobSeries_pow_p_mul_coeff`: `coeff (p^{2j+1} + p^{2k}) (S^p * S) = 1`.
3. **Legendre factorial valuation & normal-form exponential factor `E(X) = exp(κ ψ(X))`:**
   - `legendre_factorial_eq`: `(p - 1) * v_p(n!) = n - s_p(n)`.
   - `exp_kappa_pi_val_eq` & `exp_kappa_pi_val_nonneg`: for `v_p(κ π) = 1/(p-1)`,
     `v_p((κ π)^n / n!) = s_p(n) / (p - 1) ≥ 0`.
   - `padicValNat_factorial_p_add_one`: `v_p((p + 1)!) = 1`.
   - `exp_normal_form_deg_p_add_one_val`: `(-1 + 1/(p-1)) + v_p((p+1)!) = 1/(p-1)`.

*Scope note:* Part 3 concerns the exponential factor `E(X) = exp(κ ψ(X))` of the inert normal form;
it does NOT by itself prove cancellation control of the full theta jets or `HeightLe (6 B₀ - U)`.

Zero `sorry`, zero extra axioms, zero external RH imports.
-/

set_option autoImplicit false
open scoped BigOperators Classical
open Finset PowerSeries

namespace GreenV11.B3.Frobenius

private theorem charP_powerSeries {R : Type*} [CommRing R] (p : ℕ) [CharP R p] :
    CharP (PowerSeries R) p :=
  ⟨fun n => by
    have hC : (n : PowerSeries R) = PowerSeries.C (n : R) := by rw [map_natCast]
    rw [hC, show (0 : PowerSeries R) = PowerSeries.C (0 : R) by rw [map_zero]]
    exact (PowerSeries.C_injective.eq_iff).trans (CharP.cast_eq_zero_iff R p n)⟩

private theorem digits_sum_le_self (p n : ℕ) (hp : 1 < p) : (Nat.digits p n).sum ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · subst h0; simp
    · rw [Nat.digits_def' hp (Nat.pos_of_ne_zero h0), List.sum_cons]
      have hdiv_lt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) hp
      have hih := ih (n / p) hdiv_lt
      have hmod : p * (n / p) + n % p = n := Nat.div_add_mod n p
      have hmul_le : n / p ≤ p * (n / p) := Nat.le_mul_of_pos_left _ (by omega)
      omega

/-! ### 1. Characteristic-`p` Power Coefficient Identity -/

/-- For any commutative ring `R` of prime characteristic `p` and any `f : PowerSeries R`:
`coeff n (f^p) = if p ∣ n then (coeff (n / p) f)^p else 0`. -/
theorem coeff_pow_p_of_char {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (f : PowerSeries R) (n : ℕ) :
    coeff n (f ^ p) = if p ∣ n then (coeff (n / p) f) ^ p else 0 := by
  have hp : p.Prime := Fact.out
  have : CharP (PowerSeries R) p := charP_powerSeries p
  -- Truncate f modulo X^(n+1): f = poly + X^(n+1) * rem
  let poly : PowerSeries R := ∑ i ∈ Finset.range (n + 1), C (coeff i f) * X ^ i
  have hmod : ∀ k ≤ n, coeff k (f - poly) = 0 := fun k hk => by
    rw [map_sub, sub_eq_zero]
    simp only [poly, map_sum, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  have hdvd : (X : PowerSeries R) ^ (n + 1) ∣ (f - poly) :=
    PowerSeries.X_pow_dvd_iff.mpr fun k hk => hmod k (by omega)
  obtain ⟨rem, hrem⟩ := hdvd
  have hf_eq : f = poly + X ^ (n + 1) * rem := eq_add_of_sub_eq' hrem
  have hpow : f ^ p = poly ^ p + X ^ ((n + 1) * p) * rem ^ p := by
    rw [hf_eq, add_pow_char, mul_pow, ← pow_mul]
  rw [hpow, map_add]
  have htail : coeff n ((X : PowerSeries R) ^ ((n + 1) * p) * rem ^ p) = 0 := by
    apply PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _)
    nlinarith [hp.two_le]
  rw [htail, add_zero]
  have hpoly_pow : poly ^ p = ∑ i ∈ Finset.range (n + 1), C ((coeff i f) ^ p) * X ^ (i * p) := by
    change frobenius (PowerSeries R) p poly = _
    simp only [poly, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (C (coeff i f) * X ^ i) ^ p = C ((coeff i f) ^ p) * X ^ (i * p)
    rw [mul_pow, ← map_pow, ← pow_mul]
  rw [hpoly_pow, map_sum]
  by_cases hpdvd : p ∣ n
  · rw [ite_eq_left hpdvd]
    obtain ⟨m, hm_eq⟩ := hpdvd
    have hm_le : m < n + 1 := by
      have : m ≤ p * m := Nat.le_mul_of_pos_left m hp.pos
      omega
    rw [hm_eq, Nat.mul_div_cancel_left m hp.pos]
    rw [Finset.sum_eq_single m]
    · simp only [coeff_C_mul, coeff_X_pow]
      rw [ite_eq_left (mul_comm p m), mul_one]
    · intro i _ hi
      simp only [coeff_C_mul, coeff_X_pow]
      have hne : p * m ≠ i * p := fun heq =>
        hi (Nat.eq_of_mul_eq_mul_right hp.pos (by linarith))
      rw [ite_eq_right hne, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by rw [hm_eq] at hm_le; exact hm_le)) h
  · rw [ite_eq_right hpdvd]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [coeff_C_mul, coeff_X_pow]
    have hne : n ≠ i * p := fun heq => hpdvd ⟨i, by linarith⟩
    rw [ite_eq_right hne, mul_zero]

/-- Iterated characteristic-`p^2` power coefficient identity. -/
theorem coeff_pow_p_sq_of_char {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (f : PowerSeries R) (n : ℕ) :
    coeff n (f ^ (p ^ 2)) = if p ^ 2 ∣ n then (coeff (n / p ^ 2) f) ^ (p ^ 2) else 0 := by
  have hp : p.Prime := Fact.out
  have hpp : f ^ (p ^ 2) = (f ^ p) ^ p := by rw [← pow_mul, pow_two]
  rw [hpp, coeff_pow_p_of_char]
  by_cases h1 : p ∣ n
  · rw [ite_eq_left h1, coeff_pow_p_of_char]
    by_cases h2 : p ∣ n / p
    · have hsq : p ^ 2 ∣ n := by
        obtain ⟨k, hk⟩ := h1
        obtain ⟨m, hm⟩ := h2
        rw [hk, Nat.mul_div_cancel_left k hp.pos] at hm
        exact ⟨m, by rw [hk, hm, pow_two]; ring⟩
      rw [ite_eq_left h2, ite_eq_left hsq, ← pow_mul, ← pow_two, Nat.div_div_eq_div_mul, ← pow_two]
    · have hnsq : ¬ p ^ 2 ∣ n := fun hsq => h2 <| by
        obtain ⟨m, hm⟩ := hsq
        exact ⟨m, by rw [hm, pow_two, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]⟩
      rw [ite_eq_right h2, ite_eq_right hnsq, zero_pow hp.ne_zero]
  · have hnsq : ¬ p ^ 2 ∣ n := fun hsq => h1 (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hsq)
    rw [ite_eq_right h1, ite_eq_right hnsq]

/-! ### 2. Explicit Solution & Uniqueness of `S - S^{p^2} = X` -/

/-- Formal Frobenius series `S(X) = ∑_{j ≥ 0} X^{p^{2j}} : PowerSeries R`. -/
noncomputable def frobSeries (R : Type*) [CommRing R] (p : ℕ) : PowerSeries R :=
  PowerSeries.mk fun n => if ∃ j : ℕ, n = p ^ (2 * j) then 1 else 0

theorem coeff_frobSeries {R : Type*} [CommRing R] (p n : ℕ) :
    coeff n (frobSeries R p) = if ∃ j : ℕ, n = p ^ (2 * j) then 1 else 0 := by
  simp [frobSeries]

theorem constantCoeff_frobSeries {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] :
    constantCoeff (frobSeries R p) = 0 := by
  have hp : p.Prime := Fact.out
  rw [← coeff_zero_eq_constantCoeff, coeff_frobSeries]
  have hne : ¬ ∃ j : ℕ, 0 = p ^ (2 * j) := fun ⟨j, hj⟩ => (pow_ne_zero _ hp.ne_zero) hj.symm
  simp [hne]

theorem frobSeries_pow_p_coeff {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (n : ℕ) :
    coeff n ((frobSeries R p) ^ p) = if ∃ j : ℕ, n = p ^ (2 * j + 1) then 1 else 0 := by
  have hp : p.Prime := Fact.out
  rw [coeff_pow_p_of_char, coeff_frobSeries]
  by_cases h1 : p ∣ n
  · rw [ite_eq_left h1]
    have hiff : (∃ j : ℕ, n / p = p ^ (2 * j)) ↔ ∃ j : ℕ, n = p ^ (2 * j + 1) := by
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨j, ?_⟩
        have hn := Nat.mul_div_cancel' h1
        rw [hj, ← pow_succ'] at hn
        exact hn.symm
      · rintro ⟨j, hj⟩
        refine ⟨j, ?_⟩
        rw [hj, pow_succ', Nat.mul_div_cancel_left _ hp.pos]
    by_cases h2 : ∃ j : ℕ, n / p = p ^ (2 * j)
    · rw [ite_eq_left h2, ite_eq_left (hiff.mp h2), one_pow]
    · rw [ite_eq_right h2, ite_eq_right (mt hiff.mpr h2), zero_pow hp.ne_zero]
  · rw [ite_eq_right h1]
    have hno : ¬ ∃ j : ℕ, n = p ^ (2 * j + 1) := fun ⟨j, hj⟩ =>
      h1 ⟨p ^ (2 * j), by rw [hj, pow_succ']⟩
    rw [ite_eq_right hno]

theorem frobSeries_pow_p_sq_coeff {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (n : ℕ) :
    coeff n ((frobSeries R p) ^ (p ^ 2)) = if ∃ j : ℕ, n = p ^ (2 * (j + 1)) then 1 else 0 := by
  have hp : p.Prime := Fact.out
  rw [coeff_pow_p_sq_of_char, coeff_frobSeries]
  by_cases h1 : p ^ 2 ∣ n
  · rw [ite_eq_left h1]
    have hiff : (∃ j : ℕ, n / p ^ 2 = p ^ (2 * j)) ↔ ∃ j : ℕ, n = p ^ (2 * (j + 1)) := by
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨j, ?_⟩
        have hn := Nat.mul_div_cancel' h1
        rw [hj, ← pow_add, show 2 + 2 * j = 2 * (j + 1) by ring] at hn
        exact hn.symm
      · rintro ⟨j, hj⟩
        refine ⟨j, ?_⟩
        rw [hj, show 2 * (j + 1) = 2 + 2 * j by ring, pow_add,
            Nat.mul_div_cancel_left _ (pow_pos hp.pos 2)]
    by_cases h2 : ∃ j : ℕ, n / p ^ 2 = p ^ (2 * j)
    · rw [ite_eq_left h2, ite_eq_left (hiff.mp h2), one_pow]
    · rw [ite_eq_right h2, ite_eq_right (mt hiff.mpr h2), zero_pow (pow_ne_zero 2 hp.ne_zero)]
  · rw [ite_eq_right h1]
    have hno : ¬ ∃ j : ℕ, n = p ^ (2 * (j + 1)) := fun ⟨j, hj⟩ =>
      h1 ⟨p ^ (2 * j), by rw [hj, show 2 * (j + 1) = 2 + 2 * j by ring, pow_add]⟩
    rw [ite_eq_right hno]

/-- **Exact Frobenius Equation:** over any `CharP R p` ring, `S - S^{p^2} = X`. -/
theorem frobSeries_sub_pow_eq_X {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p] :
    frobSeries R p - (frobSeries R p) ^ (p ^ 2) = PowerSeries.X := by
  have hp : p.Prime := Fact.out
  ext n
  rw [map_sub, coeff_frobSeries, frobSeries_pow_p_sq_coeff, coeff_X]
  by_cases hn1 : n = 1
  · subst hn1
    have hA : ∃ j : ℕ, 1 = p ^ (2 * j) := ⟨0, by simp⟩
    have hB : ¬ ∃ j : ℕ, 1 = p ^ (2 * (j + 1)) := fun ⟨j, hj⟩ => by
      have hgt : 1 < p ^ (2 * (j + 1)) := one_lt_pow₀ hp.one_lt (by omega)
      omega
    simp [hA, hB]
  · rw [ite_eq_right hn1]
    have hiff : (∃ j : ℕ, n = p ^ (2 * j)) ↔ ∃ j : ℕ, n = p ^ (2 * (j + 1)) := by
      constructor
      · rintro ⟨j, hj⟩
        cases j with
        | zero => simp at hj; exact absurd hj hn1
        | succ m => exact ⟨m, hj⟩
      · rintro ⟨m, hm⟩
        exact ⟨m + 1, hm⟩
    by_cases hA : ∃ j : ℕ, n = p ^ (2 * j)
    · rw [ite_eq_left hA, ite_eq_left (hiff.mp hA), sub_self]
    · rw [ite_eq_right hA, ite_eq_right (mt hiff.mpr hA), sub_self]

/-- **Uniqueness** (over ANY `CommRing R` with `[CharP R p]`, no domain hypothesis required):
if `constantCoeff T = 0` and `T - T^{p^2} = X`, then `T = frobSeries R p`. -/
theorem frobSeries_eq_unique {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    {T : PowerSeries R} (h0 : constantCoeff T = 0)
    (heq : T - T ^ (p ^ 2) = PowerSeries.X) :
    T = frobSeries R p := by
  have hp : p.Prime := Fact.out
  have : CharP (PowerSeries R) p := charP_powerSeries p
  set D : PowerSeries R := T - frobSeries R p
  have hD_pow : D ^ (p ^ 2) = D := by
    have hsub_pow : D ^ (p ^ 2) = T ^ (p ^ 2) - (frobSeries R p) ^ (p ^ 2) := by
      dsimp [D]
      have hpp : ∀ x : PowerSeries R, x ^ (p ^ 2) = (x ^ p) ^ p := fun x => by rw [← pow_mul, pow_two]
      rw [hpp, sub_pow_char, sub_pow_char, ← hpp, ← hpp]
    rw [hsub_pow]
    have hS := frobSeries_sub_pow_eq_X (R := R) (p := p)
    have h1 : T - T ^ (p ^ 2) = frobSeries R p - (frobSeries R p) ^ (p ^ 2) := heq.trans hS.symm
    dsimp [D]
    linear_combination -h1
  have hD_zero : ∀ n : ℕ, coeff n D = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hn : n = 0
      · subst hn
        rw [coeff_zero_eq_constantCoeff]
        simp [D, h0, constantCoeff_frobSeries]
      · rw [← hD_pow, coeff_pow_p_sq_of_char]
        split_ifs with hdvd
        · have hlt : n / p ^ 2 < n :=
            Nat.div_lt_self (Nat.pos_of_ne_zero hn) (one_lt_pow₀ hp.one_lt (by decide : 2 ≠ 0))
          rw [ih (n / p ^ 2) hlt, zero_pow (pow_ne_zero 2 hp.ne_zero)]
        · rfl
  exact sub_eq_zero.mp (PowerSeries.ext hD_zero)

/-! ### 3. Odd Frobenius Couplings from `S^p · S` -/

/-- Exact odd-power ratio between the exponents of `S^p` and `S` for `k ≤ j`. -/
theorem frobSeries_coupling_ratio (p : ℕ) {j k : ℕ} (hkj : k ≤ j) :
    p ^ (2 * j + 1) = p ^ (2 * (j - k) + 1) * p ^ (2 * k) ∧ Odd (2 * (j - k) + 1) := by
  refine ⟨?_, ⟨j - k, rfl⟩⟩
  rw [← pow_add]
  congr 1; omega

/-- Uniqueness of representation `p^{2j+1} + p^{2k}` for prime `p` (distinct parity exponents). -/
theorem odd_even_pow_sum_inj {p : ℕ} [Fact p.Prime] {j₁ k₁ j₂ k₂ : ℕ}
    (heq : p ^ (2 * j₁ + 1) + p ^ (2 * k₁) = p ^ (2 * j₂ + 1) + p ^ (2 * k₂)) :
    j₁ = j₂ ∧ k₁ = k₂ := by
  have hp : p.Prime := Fact.out
  have hval_sum : ∀ a b : ℕ, a ≠ b → padicValNat p (p ^ a + p ^ b) = min a b := fun a b hab => by
    wlog hlt : a < b generalizing a b
    · have hgt : b < a := lt_of_le_of_ne (Nat.le_of_not_lt hlt) hab.symm
      rw [add_comm, min_comm]
      exact this b a hab.symm hgt
    rw [min_eq_left hlt.le]
    have hfac : p ^ a + p ^ b = p ^ a * (1 + p ^ (b - a)) := by
      rw [mul_add, mul_one, ← pow_add, Nat.add_sub_of_le hlt.le]
    have hndvd : ¬ p ∣ 1 + p ^ (b - a) := fun h => by
      have hp_dvd : p ∣ p ^ (b - a) := dvd_pow_self p (by omega)
      exact hp.not_dvd_one ((Nat.dvd_add_left hp_dvd).mp h)
    rw [hfac, padicValNat.mul (pow_ne_zero _ hp.ne_zero) (by positivity),
      padicValNat.prime_pow, padicValNat.eq_zero_of_not_dvd hndvd, add_zero]
  have hmin : min (2 * j₁ + 1) (2 * k₁) = min (2 * j₂ + 1) (2 * k₂) := by
    have h1 := hval_sum (2 * j₁ + 1) (2 * k₁) (by omega)
    have h2 := hval_sum (2 * j₂ + 1) (2 * k₂) (by omega)
    rw [← h1, ← h2, heq]
  have hinj : ∀ a b : ℕ, p ^ a = p ^ b → a = b := fun a b h =>
    Nat.pow_right_injective hp.two_le h
  by_cases hc1 : 2 * j₁ + 1 < 2 * k₁
  · have hm1 : min (2 * j₁ + 1) (2 * k₁) = 2 * j₁ + 1 := min_eq_left hc1.le
    by_cases hc2 : 2 * j₂ + 1 < 2 * k₂
    · have hm2 : min (2 * j₂ + 1) (2 * k₂) = 2 * j₂ + 1 := min_eq_left hc2.le
      have hj : j₁ = j₂ := by omega
      subst hj
      have hk : k₁ = k₂ := by
        have := hinj (2 * k₁) (2 * k₂) (by omega)
        omega
      exact ⟨rfl, hk⟩
    · have hm2 : min (2 * j₂ + 1) (2 * k₂) = 2 * k₂ := min_eq_right (by omega)
      omega
  · have hm1 : min (2 * j₁ + 1) (2 * k₁) = 2 * k₁ := min_eq_right (by omega)
    by_cases hc2 : 2 * j₂ + 1 < 2 * k₂
    · have hm2 : min (2 * j₂ + 1) (2 * k₂) = 2 * j₂ + 1 := min_eq_left hc2.le
      omega
    · have hm2 : min (2 * j₂ + 1) (2 * k₂) = 2 * k₂ := min_eq_right (by omega)
      have hk : k₁ = k₂ := by omega
      subst hk
      have hj : j₁ = j₂ := by
        have := hinj (2 * j₁ + 1) (2 * j₂ + 1) (by omega)
        omega
      exact ⟨hj, rfl⟩

/-- Every odd-coupling monomial `X^{p^{2j+1} + p^{2k}}` occurs in `S^p · S` with exact coefficient `1`. -/
theorem frobSeries_pow_p_mul_coeff {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (j k : ℕ) :
    coeff (p ^ (2 * j + 1) + p ^ (2 * k)) ((frobSeries R p) ^ p * frobSeries R p) = 1 := by
  rw [PowerSeries.coeff_mul]
  rw [Finset.sum_eq_single (p ^ (2 * j + 1), p ^ (2 * k))]
  · rw [frobSeries_pow_p_coeff, coeff_frobSeries]
    simp [show ∃ a, p ^ (2 * j + 1) = p ^ (2 * a + 1) from ⟨j, rfl⟩,
          show ∃ b, p ^ (2 * k) = p ^ (2 * b) from ⟨k, rfl⟩]
  · intro x hx hne
    rw [frobSeries_pow_p_coeff, coeff_frobSeries]
    by_cases ha : ∃ a, x.1 = p ^ (2 * a + 1)
    · by_cases hb : ∃ b, x.2 = p ^ (2 * b)
      · obtain ⟨a, ha'⟩ := ha
        obtain ⟨b, hb'⟩ := hb
        have hsum : x.1 + x.2 = p ^ (2 * j + 1) + p ^ (2 * k) :=
          Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        rw [ha', hb'] at hsum
        obtain ⟨rfl, rfl⟩ := odd_even_pow_sum_inj (p := p) hsum
        exact absurd (Prod.ext ha' hb') hne
      · simp [ha, hb]
    · simp [ha]
  · intro h
    exact absurd ((Finset.HasAntidiagonal.mem_antidiagonal (a := (p ^ (2 * j + 1), p ^ (2 * k)))).mpr rfl) h

/-! ### 4. Legendre Factorial Valuation & Normal-Form Exponential Factor -/

/-- Exact Legendre formula: `(p - 1) * v_p(n!) = n - s_p(n)`. -/
theorem legendre_factorial_eq {p : ℕ} [Fact p.Prime] (n : ℕ) :
    (p - 1) * padicValNat p n.factorial = n - (Nat.digits p n).sum := by
  have hp : p.Prime := Fact.out
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < p
    · have hfac : padicValNat p n.factorial = 0 :=
        padicValNat.eq_zero_of_not_dvd (mt hp.dvd_factorial.mp (not_le_of_gt hlt))
      rw [hfac, mul_zero]
      by_cases h0 : n = 0
      · subst h0; simp
      · rw [Nat.digits_of_lt p n h0 hlt]
        simp
    · have hge : p ≤ n := Nat.le_of_not_lt hlt
      have hn_pos : 0 < n := Nat.lt_of_lt_of_le hp.pos hge
      have hdiv_lt : n / p < n := Nat.div_lt_self hn_pos hp.one_lt
      have hstep_val : padicValNat p n.factorial = n / p + padicValNat p (n / p).factorial := by
        have h1 : padicValNat p n.factorial =
            ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i :=
          padicValNat_factorial (p := p) (n := n) (b := Nat.log p n + 1) (Nat.lt_succ_self _)
        have h2 : padicValNat p (n / p).factorial =
            ∑ i ∈ Finset.Ico 1 (Nat.log p (n / p) + 1), (n / p) / p ^ i :=
          padicValNat_factorial (p := p) (n := n / p) (b := Nat.log p (n / p) + 1) (Nat.lt_succ_self _)
        have hlog : Nat.log p n = Nat.log p (n / p) + 1 := Nat.log_of_one_lt_of_le hp.one_lt hge
        rw [h1, h2, hlog]
        set k := Nat.log p (n / p) + 1
        have hsplit : Finset.Ico 1 (k + 1) = insert 1 (Finset.Ico 2 (k + 1)) := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by rw [Finset.mem_Ico]; omega), pow_one]
        congr 1
        refine Finset.sum_nbij (· - 1) ?_ ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_Ico] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ heq
          rw [Finset.mem_coe, Finset.mem_Ico] at hi₁ hi₂; dsimp only at heq; omega
        · intro j hj
          rw [Finset.mem_coe, Finset.mem_Ico] at hj
          refine ⟨j + 1, ?_, by dsimp only; omega⟩
          rw [Finset.mem_coe, Finset.mem_Ico]; omega
        · intro i hi
          rw [Finset.mem_Ico] at hi
          have hi_eq : i = (i - 1) + 1 := by omega
          conv_lhs => rw [hi_eq, pow_succ', ← Nat.div_div_eq_div_mul]
      have hstep_dig : (Nat.digits p n).sum = n % p + (Nat.digits p (n / p)).sum := by
        rw [Nat.digits_def' hp.one_lt hn_pos, List.sum_cons]
      have hih := ih (n / p) hdiv_lt
      have hsum_le : (Nat.digits p (n / p)).sum ≤ n / p := digits_sum_le_self p (n / p) hp.one_lt
      have hdiv_mod : p * (n / p) + n % p = n := Nat.div_add_mod n p
      have hmul_le : n / p ≤ p * (n / p) := Nat.le_mul_of_pos_left _ hp.pos
      have hsub_le : n % p + (Nat.digits p (n / p)).sum ≤ n := by omega
      rw [hstep_val, hstep_dig, mul_add, hih]
      have hnat_eq : (p - 1) * (n / p) + (n / p - (Nat.digits p (n / p)).sum) =
          n - (n % p + (Nat.digits p (n / p)).sum) := by
        zify [hp.pos, hsum_le, hsub_le] at hdiv_mod ⊢
        linarith
      exact hnat_eq

/-- Exact valuation of `(κ π)^n / n!` when `v_p(κ π) = 1 / (p - 1)`:
`n / (p - 1) - v_p(n!) = s_p(n) / (p - 1)`. -/
theorem exp_kappa_pi_val_eq {p : ℕ} [Fact p.Prime] (n : ℕ) :
    (n : ℚ) / ((p : ℚ) - 1) - (padicValNat p n.factorial : ℚ) =
      ((Nat.digits p n).sum : ℚ) / ((p : ℚ) - 1) := by
  have hp : p.Prime := Fact.out
  have hp1 : (p : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
    linarith
  have hleg := legendre_factorial_eq (p := p) n
  have hsum_le : (Nat.digits p n).sum ≤ n := digits_sum_le_self p n hp.one_lt
  have hQ : ((p : ℚ) - 1) * (padicValNat p n.factorial : ℚ) =
      (n : ℚ) - ((Nat.digits p n).sum : ℚ) := by
    have hcast := congrArg (Nat.cast : ℕ → ℚ) hleg
    rw [Nat.cast_mul, Nat.cast_sub hp.pos, Nat.cast_sub hsum_le] at hcast
    simpa using hcast
  field_simp [hp1]
  linarith

/-- Nonnegativity of `v_p((κ π)^n / n!) = s_p(n) / (p - 1) ≥ 0` (integrality of `exp(κ π R(X))`). -/
theorem exp_kappa_pi_val_nonneg {p : ℕ} [Fact p.Prime] (n : ℕ) :
    0 ≤ (n : ℚ) / ((p : ℚ) - 1) - (padicValNat p n.factorial : ℚ) := by
  have hp : p.Prime := Fact.out
  rw [exp_kappa_pi_val_eq]
  refine div_nonneg (Nat.cast_nonneg _) ?_
  have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  linarith

/-- For any prime `p`, `v_p((p + 1)!) = 1`. -/
theorem padicValNat_factorial_p_add_one {p : ℕ} [Fact p.Prime] :
    padicValNat p (p + 1).factorial = 1 := by
  have hp : p.Prime := Fact.out
  have hleg := legendre_factorial_eq (p := p) (p + 1)
  have hdig : (Nat.digits p (p + 1)).sum = 2 := by
    rw [Nat.digits_def' hp.one_lt (by omega : 0 < p + 1)]
    have hmod : (p + 1) % p = 1 := by
      have : p + 1 = 1 + p * 1 := by ring
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.one_lt]
    have hdiv : (p + 1) / p = 1 := by
      have : p + 1 = 1 + p * 1 := by ring
      rw [this, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt hp.one_lt]
    rw [hmod, hdiv, Nat.digits_of_lt p 1 one_ne_zero hp.one_lt]
    simp
  rw [hdig] at hleg
  have : (p - 1) * padicValNat p (p + 1).factorial = (p - 1) * 1 := by omega
  exact Nat.eq_of_mul_eq_mul_left (by have := hp.two_le; omega) this

/-- For the degree-`(p+1)` term of the normal-form exponential factor `E(X) = exp(κ ψ(X))`:
`v_p(E^{(p+1)}(0)) = (-1 + 1/(p-1)) + v_p((p+1)!) = 1/(p-1)`. -/
theorem exp_normal_form_deg_p_add_one_val {p : ℕ} [Fact p.Prime] :
    (-1 + 1 / ((p : ℚ) - 1)) + (padicValNat p (p + 1).factorial : ℚ) =
      1 / ((p : ℚ) - 1) := by
  rw [padicValNat_factorial_p_add_one]
  norm_num

end GreenV11.B3.Frobenius
