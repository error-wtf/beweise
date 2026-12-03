import Mathlib

open Filter Set
open scoped Topology

namespace SSZP0ExactIsotropic

noncomputable def radius (l r : ℝ) := r * Real.exp (-l/r)

theorem isotropic_radius_derivative (l r : ℝ) (hr : 0 < r) :
    HasDerivAt (radius l) (Real.exp (-l/r)*(1+l/r)) r := by
  have hd := (hasDerivAt_const r (-l)).div (hasDerivAt_id r) hr.ne'
  have he := (hasDerivAt_id r).mul hd.exp
  convert he using 1
  · rfl
  · simp [Pi.div_apply]
    field_simp [hr.ne']

theorem isotropic_radius_strictMono (l : ℝ) (hl : 0 ≤ l) : StrictMonoOn (radius l) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi _) ?_ ?_
  · intro r hr
    exact (isotropic_radius_derivative l r hr).continuousAt.continuousWithinAt
  · rw [interior_Ioi]
    intro r hr
    have hr' : 0 < r := hr
    rw [(isotropic_radius_derivative l r hr').deriv]
    exact mul_pos (Real.exp_pos _) (by linarith [div_nonneg hl hr'.le])

/-- Pullback of the spatial coefficient and its angular normalization. -/
theorem isotropic_metric_pullback (l r : ℝ) (hr : 0 < r) :
    Real.exp (2*l/r) * (deriv (radius l) r)^2 = (1+l/r)^2 ∧
    Real.exp (2*l/r) * (radius l r)^2 = r^2 := by
  have he : Real.exp (2*l/r) * Real.exp (-l/r)^2 = 1 := by
    rw [pow_two, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    rw [show 2*l/r + -l/r + -l/r = 0 by ring, Real.exp_zero]
  rw [(isotropic_radius_derivative l r hr).deriv]
  constructor
  · rw [mul_pow, ← mul_assoc, he, one_mul]
  · rw [radius, mul_pow]
    calc Real.exp (2*l/r) * (r^2 * Real.exp (-l/r)^2) =
        r^2 * (Real.exp (2*l/r) * Real.exp (-l/r)^2) := by ring
      _ = _ := by rw [he, mul_one]

theorem asymptotic_normalization (l : ℝ) :
    Tendsto (fun r : ℝ => radius l r / r) atTop (𝓝 1) := by
  have hl : Tendsto (fun r : ℝ => -l/r) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero] using tendsto_const_nhds.mul (tendsto_inv_atTop_zero (𝕜 := ℝ))
  have he : Tendsto (fun r : ℝ => Real.exp (-l/r)) atTop (𝓝 1) := by
    simpa only [Real.exp_zero, Function.comp_def] using
      (Real.continuous_exp.continuousAt (x := 0)).tendsto.comp hl
  apply he.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  unfold radius
  field_simp [hr.ne']

end SSZP0ExactIsotropic
