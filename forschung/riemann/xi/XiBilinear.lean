import XiCosh

/-!
Symmetrized signed integral for the actual transverse numerator.
All terms before and after symmetrization are absolutely integrable.
-/
noncomputable section
namespace RHPhaseParity
open Complex Set Filter MeasureTheory
open scoped ComplexConjugate Topology

/-- Two moment factors with opposite vertical phases. -/
def pair (n m : ℕ) (x t : ℝ) (p : ℝ × ℝ) : ℝ :=
  (moment n (x+t*I) p.1 * moment m (conj (x+t*I)) p.2).re

theorem pair_int (n m : ℕ) (x t : ℝ) : Integrable (pair n m x t) :=
  ((moment_int n (x+t*I)).mul_prod (moment_int m (conj (x+t*I)))).re

theorem pair_rep (n m : ℕ) (x t : ℝ) :
    (iteratedDeriv n X (x+t*I) * iteratedDeriv m X (conj (x+t*I))).re =
      4 * ∫ p : ℝ × ℝ, pair n m x t p := by
  let z := (x:ℂ)+t*I
  have he : (∫ p : ℝ × ℝ, pair n m x t p) =
      ((∫ v : ℝ, moment n z v) * (∫ w : ℝ, moment m (conj z) w)).re := by
    rw [← integral_prod_mul]
    exact integral_re ((moment_int n z).mul_prod (moment_int m (conj z)))
  rw [he, moment_rep, moment_rep]
  unfold z
  simp only [mul_re, mul_im, re_ofNat, im_ofNat]
  ring

theorem pair_real (n m : ℕ) (x t : ℝ) (p : ℝ × ℝ) :
    pair n m x t p = p.1^n * p.2^m * Real.exp (x*(p.1+p.2)) *
      Real.cos (t*(p.1-p.2)) * k p.1 * k p.2 := by
  let z := (x:ℂ)+t*I
  have he : moment n z p.1 * moment m (conj z) p.2 =
      (p.1:ℂ)^n*(p.2:ℂ)^m * exp (z*p.1+conj z*p.2) * k p.1 * k p.2 := by
    unfold moment
    rw [exp_add]
    ring
  change (moment n z p.1 * moment m (conj z) p.2).re = _
  rw [he, ← ofReal_pow, ← ofReal_pow, ← ofReal_mul]
  have hr : (z*p.1+conj z*p.2).re = x*(p.1+p.2) := by
    simp [z, mul_re]; ring
  have hi : (z*p.1+conj z*p.2).im = t*(p.1-p.2) := by
    simp [z, mul_im]; ring
  simp only [mul_re, ofReal_re, ofReal_im, exp_re, zero_mul, mul_zero, sub_zero, hr, hi]
  ring

/-- The nonoscillatory factor after averaging v ↔ w and x ↔ -x. -/
def W (x : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * (p.1+p.2) * Real.sinh (x*(p.1+p.2)) * k p.1 * k p.2

/-- All cancellations are retained. The cos term can take either sign. -/
def signedWeight (x t : ℝ) (p : ℝ × ℝ) : ℝ :=
  W x p * Real.cos (t * (p.1-p.2))

theorem signed_eq (x t : ℝ) :
    signedWeight x t = pair 1 0 x t + pair 0 1 x t - (pair 1 0 (-x) t + pair 0 1 (-x) t) := by
  funext p
  simp only [Pi.add_apply, Pi.sub_apply, pair_real, signedWeight, W, Real.sinh_eq, neg_mul]
  ring

theorem signed_int (x t : ℝ) : Integrable (signedWeight x t) := by
  rw [signed_eq]
  exact ((pair_int 1 0 x t).add (pair_int 0 1 x t)).sub
    ((pair_int 1 0 (-x) t).add (pair_int 0 1 (-x) t))

theorem pair_sum (x t : ℝ) :
    ∫ p : ℝ × ℝ, (pair 1 0 x t + pair 0 1 x t) p = P x t / 2 := by
  have h1 := pair_rep 1 0 x t
  have h2 := pair_rep 0 1 x t
  simp only [iteratedDeriv_one, iteratedDeriv_zero, X_conj, X_deriv_conj] at h1 h2
  have he : (X (x+t*I) * conj (deriv X (x+t*I))).re =
      (deriv X (x+t*I) * conj (X (x+t*I))).re := by
    simp only [mul_re, conj_re, conj_im]
    ring
  rw [he] at h2
  rw [integral_add' (pair_int _ _ _ _) (pair_int _ _ _ _), P]
  linarith

theorem P_signed (x t : ℝ) : P x t = ∫ p : ℝ × ℝ, signedWeight x t p := by
  rw [signed_eq, integral_sub' ((pair_int _ _ _ _).add (pair_int _ _ _ _))
      ((pair_int _ _ _ _).add (pair_int _ _ _ _)),
    pair_sum, pair_sum, P_horizontal]
  ring

theorem P_fubini (x t : ℝ) :
    P x t = ∫ v : ℝ, ∫ w : ℝ, signedWeight x t (v,w) := by
  rw [P_signed]
  exact integral_prod _ (signed_int x t)

theorem P_fubini_swap (x t : ℝ) :
    P x t = ∫ w : ℝ, ∫ v : ℝ, signedWeight x t (v,w) := by
  rw [P_signed]
  exact integral_prod_symm _ (signed_int x t)

theorem W_nonneg {x : ℝ} (hx : 0 ≤ x) (p : ℝ × ℝ) : 0 ≤ W x p := by
  apply mul_nonneg _ (k_pos _).le
  apply mul_nonneg _ (k_pos _).le
  rcases le_total 0 (p.1+p.2) with h|h
  · exact mul_nonneg (by positivity) (Real.sinh_nonneg_iff.mpr (mul_nonneg hx h))
  · exact mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h)
      (Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hx h))

theorem W_int (x : ℝ) : Integrable (W x) := by
  simpa only [show signedWeight x 0 = W x by funext p; simp [signedWeight]] using signed_int x 0

theorem P_total (x : ℝ) : P x 0 = ∫ p : ℝ × ℝ, W x p := by
  rw [P_signed]; simp [signedWeight]

theorem P_abs_bound {x : ℝ} (hx : 0 ≤ x) (t : ℝ) : |P x t| ≤ P x 0 := by
  rw [P_signed, P_total]
  refine abs_integral_le_integral_abs.trans (integral_mono (signed_int x t).abs (W_int x) ?_)
  intro p
  change |signedWeight x t p| ≤ W x p
  rw [signedWeight, abs_mul, abs_of_nonneg (W_nonneg hx p)]
  exact mul_le_of_le_one_right (W_nonneg hx p) (Real.abs_cos_le_one _)

end RHPhaseParity
#print axioms RHPhaseParity.pair_int
#print axioms RHPhaseParity.pair_rep
#print axioms RHPhaseParity.pair_real
#print axioms RHPhaseParity.signed_eq
#print axioms RHPhaseParity.signed_int
#print axioms RHPhaseParity.pair_sum
#print axioms RHPhaseParity.P_signed
#print axioms RHPhaseParity.P_fubini
#print axioms RHPhaseParity.P_fubini_swap
#print axioms RHPhaseParity.W_nonneg
#print axioms RHPhaseParity.W_int
#print axioms RHPhaseParity.P_total
#print axioms RHPhaseParity.P_abs_bound
