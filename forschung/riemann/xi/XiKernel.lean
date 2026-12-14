import XiPhase

/-!
The actual archived theta kernel, normalized to ξ. Uniform local bounds
from two real shifts give all moments and all complex derivatives.
-/
noncomputable section
namespace RHPhaseParity
open Complex Set Filter MeasureTheory RiemannXiKernel
open scoped ComplexConjugate Topology

/-- Real part of the unscaled kernel from the Mellin change of variables. -/
def k (v : ℝ) : ℝ := (kernel v).re

theorem k_real (v : ℝ) : (k v : ℂ) = kernel v := by
  have hc : conj (kernel v) = kernel v := by
    rw [kernel, map_mul, conj_ofReal, ThetaMellinHeight.thetaSeries_conj]
  exact Complex.ext rfl (by rw [ofReal_im, conj_eq_iff_im.mp hc])

theorem k_pos (v : ℝ) : 0 < k v := xi_kernel_positive v

theorem k_even (v : ℝ) : k (-v) = k v := by rw [k, k, xi_kernel_even]

/-- Exponential transform and its moment integrands over the full real line. -/
def moment (n : ℕ) (z : ℂ) (v : ℝ) : ℂ :=
  (v:ℂ)^n * (exp (z*v) * k v)

theorem moment_base (z : ℂ) :
    Integrable (moment 0 z) ∧ X z = 2 * ∫ v : ℝ, moment 0 z v := by
  have h := xi_fourier_kernel (-I*z)
  have he : I*(-I*z) = z := by linear_combination -z * I_sq
  simp only [xiFourier, param, he] at h
  simp only [moment, pow_zero, one_mul, k_real, X, xi, h.2, and_true]
  unfold moment
  simpa only [pow_zero, one_mul, k_real] using h.1

theorem moment_norm (n : ℕ) (z : ℂ) (v : ℝ) :
    ‖moment n z v‖ = |v|^n * Real.exp (z.re*v) * k v := by
  simp only [moment, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, norm_exp, mul_re,
    ofReal_re, ofReal_im, mul_zero, sub_zero, abs_of_pos (k_pos v), mul_assoc]

theorem moment_step (n : ℕ) (z : ℂ) (v : ℝ) :
    HasDerivAt (fun w : ℂ => moment n w v) (moment (n+1) z v) z := by
  have hd := ((((hasDerivAt_id' z).mul_const (v:ℂ)).cexp).mul_const (k v:ℂ)).const_mul ((v:ℂ)^n)
  convert hd using 1 <;> unfold moment <;> ring

theorem shift_bound {y x v : ℝ} (hl : x-1 < y) (hr : y < x+1) :
    |v| * Real.exp (y*v) ≤ Real.exp ((x+2)*v) + Real.exp ((x-2)*v) := by
  calc
    _ ≤ Real.exp |v| * Real.exp (y*v) :=
      mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp |v|]) (Real.exp_pos _).le
    _ ≤ _ := by
      rw [← Real.exp_add]
      rcases le_total 0 v with hv|hv
      · apply le_add_of_le_of_nonneg _ (Real.exp_pos _).le
        rw [Real.exp_le_exp, abs_of_nonneg hv]
        nlinarith
      · apply le_add_of_nonneg_of_le (Real.exp_pos _).le
        rw [Real.exp_le_exp, abs_of_nonpos hv]
        nlinarith

theorem moment_bound (n : ℕ) (z : ℂ) (v : ℝ) {y : ℂ}
    (hy : y ∈ Metric.ball z 1) :
    ‖moment (n+1) y v‖ ≤ ‖moment n (z+2) v‖ + ‖moment n (z-2) v‖ := by
  have hr := (abs_re_le_norm (y-z)).trans_lt (show ‖y-z‖ < 1 by
    simpa only [Metric.mem_ball, dist_eq_norm] using hy)
  rw [sub_re, abs_lt] at hr
  simp only [moment_norm, add_re, sub_re, re_ofNat, pow_succ]
  have h := shift_bound (v := v) (x := z.re) (y := y.re) (by linarith) (by linarith)
  have ht := mul_le_mul_of_nonneg_left h (show 0 ≤ |v|^n*k v by have := k_pos v; positivity)
  convert ht using 1 <;> ring

/-- Uniform domination on the open unit ball, with no bound depending on y. -/
theorem moment_diff {n : ℕ} (hi : ∀ z, Integrable (moment n z)) (z : ℂ) :
    Integrable (moment (n+1) z) ∧
    HasDerivAt (fun w => ∫ v : ℝ, moment n w v) (∫ v : ℝ, moment (n+1) z v) z := by
  apply hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := moment n) (F' := moment (n+1)) (Metric.ball_mem_nhds z zero_lt_one)
    (Eventually.of_forall (fun w => (hi w).aestronglyMeasurable)) (hi z) _ _
    ((hi (z+2)).norm.add (hi (z-2)).norm)
  · exact Eventually.of_forall fun v w _ => moment_step n w v
  · have hm := continuous_ofReal.aestronglyMeasurable (μ := (volume : Measure ℝ))
    have he : moment (n+1) z = Complex.ofReal * moment n z := by
      funext v
      rw [Pi.mul_apply, moment, moment, pow_succ]
      ring
    rw [he]
    exact hm.mul (hi z).aestronglyMeasurable
  · exact Eventually.of_forall fun v _ hy => moment_bound n z v hy

theorem moment_int (n : ℕ) (z : ℂ) : Integrable (moment n z) := by
  induction n generalizing z with
  | zero => exact (moment_base z).1
  | succ n ih => exact (moment_diff ih z).1

theorem moment_rep (n : ℕ) (z : ℂ) :
    iteratedDeriv n X z = 2 * ∫ v : ℝ, moment n z v := by
  induction n generalizing z with
  | zero => simpa only [iteratedDeriv_zero] using (moment_base z).2
  | succ n ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv n X = _ from funext ih]
    exact ((moment_diff (moment_int n) z).2.const_mul 2).deriv

theorem X_deriv_rep (z : ℂ) : deriv X z = 2 * ∫ v : ℝ, moment 1 z v := by
  simpa only [iteratedDeriv_one] using moment_rep 1 z

end RHPhaseParity
#print axioms RHPhaseParity.k_real
#print axioms RHPhaseParity.k_pos
#print axioms RHPhaseParity.k_even
#print axioms RHPhaseParity.moment_base
#print axioms RHPhaseParity.moment_norm
#print axioms RHPhaseParity.moment_step
#print axioms RHPhaseParity.shift_bound
#print axioms RHPhaseParity.moment_bound
#print axioms RHPhaseParity.moment_diff
#print axioms RHPhaseParity.moment_int
#print axioms RHPhaseParity.moment_rep
#print axioms RHPhaseParity.X_deriv_rep
