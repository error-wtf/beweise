/-
ResidualFactor.lean — coefficient level of the positive diagonal/rest factorization (RH-01).
C_p(x,y) = 1 + xy/(1−x−y) = (1−xy)⁻¹ R_p(x,y),  R_p(x,y) = 1 + xy(x+y−xy)/(1−x−y).
Local coefficients: c(i,j) = binom(i+j−2, i−1) (i,j ≥ 1), c(0,0) = 1; r(i,j) = c(i,j) − c(i−1,j−1).
Proved: r ≥ 0, the constant term is 1, every other non-vanishing term has total degree ≥ 3,
c(i,j) = Σ_k r(i−k, j−k) (diagonal convolution), and on the critical diagonal x=y=p^{-1/2}
the residual factor is ≤ 1 + 15 p^{-3/2} for p ≥ 5 with summable excess.
-/
import Mathlib

open Nat Finset BigOperators Real

/-- Local transport coefficients of C_p(x,y) = 1 + xy/(1−x−y). -/
def transportCoeff (i j : ℕ) : ℤ :=
  if i = 0 ∧ j = 0 then 1 else if 0 < i ∧ 0 < j then (Nat.choose (i + j - 2) (i - 1) : ℤ) else 0

/-- Residual coefficients r(i,j) = c(i,j) − c(i−1,j−1). -/
def residualCoeff (i j : ℕ) : ℤ :=
  transportCoeff i j - (if 0 < i ∧ 0 < j then transportCoeff (i - 1) (j - 1) else 0)

theorem transportCoeff_choose {i j : ℕ} (hi : 0 < i) (hj : 0 < j) :
    transportCoeff i j = (Nat.choose (i + j - 2) (i - 1) : ℤ) := by
  unfold transportCoeff; simp [hi, hj, ne_of_gt]

theorem transportCoeff_zero_left {j : ℕ} (hj : j ≠ 0) : transportCoeff 0 j = 0 := by
  unfold transportCoeff; simp [hj]

theorem transportCoeff_zero_right {i : ℕ} (hi : i ≠ 0) : transportCoeff i 0 = 0 := by
  unfold transportCoeff; simp [hi]

theorem transportCoeff_origin : transportCoeff 0 0 = 1 := by unfold transportCoeff; simp

theorem choose_succ_succ_add (n k : ℕ) : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) := by
  simpa using Nat.choose_succ_succ n k


/-- Pascal-type bound used for nonnegativity: binom(i+j−2, i−1) ≥ binom(i+j−4, i−2) for i,j ≥ 2. -/
theorem choose_sub_two_le {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j) :
    Nat.choose (i + j - 4) (i - 2) ≤ Nat.choose (i + j - 2) (i - 1) := by
  have h1 : Nat.choose (i + j - 2) (i - 1) = Nat.choose (i + j - 2) (j - 1) := by
    rw [show i - 1 = (i + j - 2) - (j - 1) by omega, Nat.choose_symm (by omega)]
  have h2 : Nat.choose (i + j - 4) (i - 2) = Nat.choose (i + j - 4) (j - 2) := by
    rw [show i - 2 = (i + j - 4) - (j - 2) by omega, Nat.choose_symm (by omega)]
  have h3 : i + j - 2 = (i + j - 3) + 1 := by omega
  have h4 : j - 1 = (j - 2) + 1 := by omega
  have hp : Nat.choose (i + j - 2) (j - 1)
      = Nat.choose (i + j - 3) (j - 2) + Nat.choose (i + j - 3) (j - 1) := by
    rw [h3, h4, choose_succ_succ_add]
  have h5 : Nat.choose (i + j - 4) (j - 2) ≤ Nat.choose (i + j - 3) (j - 2) :=
    Nat.choose_le_choose (j - 2) (by omega)
  rw [h1, h2, hp]; omega

theorem residualCoeff_nonneg (i j : ℕ) : 0 ≤ residualCoeff i j := by
  unfold residualCoeff
  by_cases h : 0 < i ∧ 0 < j
  · rw [ite_eq_left h, transportCoeff_choose h.1 h.2]
    have hle : transportCoeff (i - 1) (j - 1) ≤ (Nat.choose (i + j - 2) (i - 1) : ℤ) := by
      by_cases hi : i = 1
      · subst hi
        by_cases hj : j = 1
        · subst hj; rw [transportCoeff_origin]; norm_num
        · rw [transportCoeff_zero_left (by omega)]; simp
      · by_cases hj : j = 1
        · subst hj; rw [transportCoeff_zero_right (by omega)]; simp
        · rw [transportCoeff_choose (by omega) (by omega)]
          have hb := choose_sub_two_le (i := i) (j := j) (by omega) (by omega)
          simp only [show i - 1 + (j - 1) - 2 = i + j - 4 by omega, show i - 1 - 1 = i - 2 by omega]
          exact_mod_cast hb
    omega
  · rw [ite_eq_right h]; unfold transportCoeff; split_ifs <;> simp

theorem residualCoeff_const : residualCoeff 0 0 = 1 := by
  unfold residualCoeff; simp [transportCoeff_origin]

theorem residualCoeff_one_one : residualCoeff 1 1 = 0 := by
  unfold residualCoeff
  rw [ite_eq_left (by norm_num), transportCoeff_choose (by norm_num) (by norm_num), transportCoeff_origin]
  norm_num

theorem residualCoeff_unit (j : ℕ) (hj : 2 ≤ j) : residualCoeff 1 j = 1 := by
  unfold residualCoeff
  have hpos : 0 < j := by omega
  have hne : j - 1 ≠ 0 := by omega
  simp [transportCoeff, hpos, hne]

theorem residualCoeff_zero_mixed (i j : ℕ) (h : i = 0 ∧ j ≠ 0 ∨ j = 0 ∧ i ≠ 0) : residualCoeff i j = 0 := by
  unfold residualCoeff
  rcases h with ⟨hi, hj⟩ | ⟨hj, hi⟩
  · rw [ite_eq_right (by simp [hi]), hi, transportCoeff_zero_left hj]; simp
  · rw [ite_eq_right (by simp [hj]), hj, transportCoeff_zero_right hi]; simp

/-- Every non-vanishing residual term other than the constant has total degree at least three. -/
theorem residualCoeff_degree (i j : ℕ) (hij : (i, j) ≠ (0, 0)) (h : residualCoeff i j ≠ 0) : 3 ≤ i + j := by
  by_cases hz : i = 0 ∨ j = 0
  · rcases hz with e | e
    · exact absurd (residualCoeff_zero_mixed i j (Or.inl ⟨e, fun ej => hij (by rw [e, ej] at *)⟩)) h
    · exact absurd (residualCoeff_zero_mixed i j (Or.inr ⟨e, fun ei => hij (by rw [e, ei] at *)⟩)) h
  · have hi : 0 < i := Nat.pos_of_ne_zero (fun e => hz (Or.inl e))
    have hj : 0 < j := Nat.pos_of_ne_zero (fun e => hz (Or.inr e))
    by_cases h11 : i = 1 ∧ j = 1
    · rw [h11.1, h11.2, residualCoeff_one_one] at h; exact absurd rfl h
    · omega

/-- Diagonal convolution: c(i,j) = Σ_{k ≤ min(i,j)} r(i−k, j−k). -/
theorem transportCoeff_convolution (m i j : ℕ) (h : min i j = m) :
    ∑ k ∈ range (m + 1), residualCoeff (i - k) (j - k) = transportCoeff i j := by
  induction m generalizing i j with
  | zero =>
    have hz : i = 0 ∨ j = 0 := by omega
    simp only [Nat.zero_add, range_one, sum_singleton]
    rcases hz with e | e
    · subst e; simp [residualCoeff, transportCoeff]
    · subst e; simp [residualCoeff, transportCoeff]
  | succ m ih =>
    have hi : 0 < i := by omega
    have hj : 0 < j := by omega
    have hm : min (i - 1) (j - 1) = m := by omega
    rw [Finset.sum_range_succ']
    rw [Finset.sum_congr rfl (fun k _ => by rw [show i - (k + 1) = (i - 1) - k by omega,
      show j - (k + 1) = (j - 1) - k by omega])]
    rw [ih (i - 1) (j - 1) hm]
    unfold residualCoeff
    rw [ite_eq_left ⟨hi, hj⟩]; simp only [Nat.sub_zero]; omega

/-- Critical-diagonal value of the residual factor, x = y = p^{-1/2}. -/
noncomputable def residualDiag (p : ℕ) : ℝ :=
  1 + (1 / Real.sqrt p) ^ 3 * (2 - 1 / Real.sqrt p) / (1 - 2 / Real.sqrt p)

theorem one_div_sqrt_le (p : ℕ) (hp : 5 ≤ p) : 1 / Real.sqrt p ≤ 13 / 29 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by have := hp; omega)
  have h1 : Real.sqrt 5 ≤ Real.sqrt p := Real.sqrt_le_sqrt (by exact_mod_cast hp)
  have h2 : 1 / Real.sqrt p ≤ 1 / Real.sqrt 5 := one_div_le_one_div_of_le (Real.sqrt_pos.2 (by norm_num)) h1
  have h3 : 29 / 13 ≤ Real.sqrt 5 := (Real.le_sqrt (by norm_num) (by norm_num)).2 (by norm_num)
  have h5 : (13 / 29 : ℝ) * (29 / 13) = 1 := by ring
  have hinv : (1 / Real.sqrt 5) * Real.sqrt 5 = 1 := by field_simp
  have hs5 : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have h4 : 1 / Real.sqrt 5 ≤ 13 / 29 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 29)]
    nlinarith [mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 13 / 29 by norm_num)]
  exact h2.trans h4

theorem residualDiag_bound (p : ℕ) (hp : 5 ≤ p) : residualDiag p ≤ 1 + 15 * (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by have := hp; omega)
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
  have ht : 0 < 1 / Real.sqrt p := one_div_pos.mpr hs
  have ht13 : 1 / Real.sqrt p ≤ 13 / 29 := one_div_sqrt_le p hp
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 29)] at ht13
  have h2 : (2 : ℝ) / Real.sqrt p = 2 * (1 / Real.sqrt p) := by ring
  have hden : 0 < 1 - 2 / Real.sqrt p := by
    have h : (13 : ℝ) * 2 < 29 := by norm_num
    nlinarith
  have hratio : (2 - 1 / Real.sqrt p) / (1 - 2 / Real.sqrt p) ≤ 15 := by
    rw [div_le_iff₀ hden]; nlinarith
  have hcube : (1 / Real.sqrt p) ^ 3 = (p : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have h1 : (1 / Real.sqrt p) ^ 3 = ((Real.sqrt p : ℝ) ^ (3 : ℕ))⁻¹ := by rw [one_div, inv_pow]
    have hs2 : Real.sqrt p = (p : ℝ) ^ ((1 : ℝ) / 2) := by rw [Real.sqrt_eq_rpow]
    have h3 : ((p : ℝ) ^ ((1 : ℝ) / 2)) ^ (3 : ℕ) = (p : ℝ) ^ ((3 : ℝ) / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]; congr 1; ring
    rw [h1, hs2, h3, ← Real.rpow_neg hp0.le]
  unfold residualDiag
  rw [mul_div_assoc]
  have hmul : (1 / Real.sqrt p) ^ 3 * ((2 - 1 / Real.sqrt p) / (1 - 2 / Real.sqrt p))
      ≤ (1 / Real.sqrt p) ^ 3 * 15 := mul_le_mul_of_nonneg_left hratio (by positivity)
  nlinarith [hcube]

theorem residualDiag_excess_nonneg (p : ℕ) (hp : 5 ≤ p) : 0 ≤ residualDiag p - 1 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (by have := hp; omega)
  have hs : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
  have ht13 : 1 / Real.sqrt p ≤ 13 / 29 := one_div_sqrt_le p hp
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 29)] at ht13
  have h2 : (2 : ℝ) / Real.sqrt p = 2 * (1 / Real.sqrt p) := by ring
  have hden : 0 < 1 - 2 / Real.sqrt p := by
    have h : (13 : ℝ) * 2 < 29 := by norm_num
    nlinarith
  have hnum : 0 ≤ 2 - 1 / Real.sqrt p := by
    have : (13 : ℝ) < 2 * 29 := by norm_num
    nlinarith
  unfold residualDiag
  have h : 0 ≤ (1 / Real.sqrt p) ^ 3 * ((2 - 1 / Real.sqrt p) / (1 - 2 / Real.sqrt p)) :=
    mul_nonneg (by positivity) (div_nonneg hnum hden.le)
  rw [mul_div_assoc]
  linarith

/-- The excess of the residual factors is summable over the primes p ≥ 5 (so Π R_p < ∞). -/
theorem residual_excess_summable :
    Summable fun n : ℕ => if Nat.Prime n ∧ 5 ≤ n then residualDiag n - 1 else 0 := by
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ (-(3 / 2 : ℝ))) := (Real.summable_nat_rpow).mpr (by norm_num)
  have h15 : Summable (fun n : ℕ => 15 * (n : ℝ) ^ (-(3 / 2 : ℝ))) := Summable.mul_left 15 hs
  refine Summable.of_norm_bounded (g := fun n : ℕ => 15 * (n : ℝ) ^ (-(3 / 2 : ℝ))) h15 ?_
  intro n
  split_ifs with h
  · rw [Real.norm_eq_abs, abs_of_nonneg (residualDiag_excess_nonneg n h.2)]
    have := residualDiag_bound n h.2
    linarith
  · simp only [norm_zero]; positivity

#print axioms residualCoeff_nonneg
#print axioms residualCoeff_const
#print axioms residualCoeff_one_one
#print axioms residualCoeff_unit
#print axioms residualCoeff_zero_mixed
#print axioms residualCoeff_degree
#print axioms transportCoeff_convolution
#print axioms residualDiag_bound
#print axioms residualDiag_excess_nonneg
#print axioms residual_excess_summable
