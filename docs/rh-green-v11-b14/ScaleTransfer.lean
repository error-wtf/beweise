import Mathlib
namespace PTATG.ScaleTransfer

theorem tilt (s d t x : ℝ) :
    Real.exp (-(s+d)*t) * Real.exp (-(1-(s+d))*(t-x)) =
    Real.exp (-d*x) * (Real.exp (-s*t) * Real.exp (-(1-s)*(t-x))) := by
  simp only [← Real.exp_add]
  congr 1
  ring

theorem localized_step (a b r : ℝ) :
    (a-r*b)^2 - a^2 = r^2*b^2-2*r*(a*b) := by ring

theorem shell_transfer (E : ℕ → ℝ) (C r : ℝ) (hc : 0 ≤ C)
    (hr : 0 ≤ r) (hlt : r < 1) (h : ∀ j, E j ≤ C*r^j) (m : ℕ) :
    ∑ j ∈ Finset.range m, E j ≤ C/(1-r) := by
  have aux : (1-r)*(∑ j ∈ Finset.range m, E j) ≤ C*(1-r^m) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, pow_succ]
      nlinarith [mul_le_mul_of_nonneg_left (h k) (sub_nonneg.mpr hlt.le)]
  rw [le_div_iff₀ (by linarith : 0 < 1-r)]
  nlinarith [mul_nonneg hc (pow_nonneg hr m)]

theorem log_barrier (a : ℝ) (ha : 0 < a) (x : ℝ) (hx : (2/a)^2 ≤ x) :
    Real.exp (a*x-Real.sqrt x) ≥ Real.exp (a*x/2) := by
  have h : 0 ≤ x := le_trans (sq_nonneg _) hx
  have q : 2/a ≤ Real.sqrt x := by
    nlinarith [Real.sq_sqrt h, Real.sqrt_nonneg x]
  have z := (div_le_iff₀ ha).mp q
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right z (Real.sqrt_nonneg x),
    congrArg (fun t => a*t) (Real.sq_sqrt h)]
end PTATG.ScaleTransfer
