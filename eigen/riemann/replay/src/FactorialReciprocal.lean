import LaguerrePringsheimBridge
import RiemannReduction

open Complex Set
open RHResearch.LaguerrePringsheim (toS toW toS_toW toS_inRight_iff toW_inDisk)

namespace RHResearch.FactorialKernel

/-- The normalized zeta function with its removable value built in algebraically. -/
noncomputable def regularized (s : ℂ) : ℂ :=
  ((s * (s-1) * completedRiemannZeta₀ s + 1) / s^3) * (Gammaℝ s)⁻¹

@[simp] theorem regularized_one : regularized 1 = 1 := by
  simp [regularized, Complex.Gammaℝ_one]

theorem regularized_eq {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    regularized s = (s-1) * riemannZeta s / s^2 := by
  have h : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
  rw [regularized, riemannZeta_def_of_ne_zero h0, completedRiemannZeta_eq, div_eq_mul_inv _ (Gammaℝ s)]
  rw [show (s-1) * ((completedRiemannZeta₀ s - 1/s - 1/(1-s)) * (Gammaℝ s)⁻¹) / s^2 =
      (((s-1) * (completedRiemannZeta₀ s - 1/s - 1/(1-s))) / s^2) * (Gammaℝ s)⁻¹ by ring]
  congr 1
  field_simp
  ring

theorem regularized_analytic {s : ℂ} (h0 : s ≠ 0) : AnalyticAt ℂ regularized s := by
  have hz := (analyticOnNhd_univ_iff_differentiable.mpr differentiable_completedZeta₀) s (mem_univ _)
  have hg := (analyticOnNhd_univ_iff_differentiable.mpr differentiable_Gammaℝ_inv) s (mem_univ _)
  exact ((((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul hz).add analyticAt_const).div
    (analyticAt_id.pow 3) (pow_ne_zero _ h0)).mul hg

theorem regularized_zero_iff {s : ℂ} (h0 : s ≠ 0) (h1 : s ≠ 1) :
    regularized s = 0 ↔ riemannZeta s = 0 := by
  rw [regularized_eq h0 h1, div_eq_zero_iff, mul_eq_zero]
  simp [sub_ne_zero.mpr h1, h0]

theorem xi_product {s : ℂ} (hs : 0 < s.re) :
    JumpTransfer.J s = s^3 / 4 * Gammaℝ s * regularized s := by
  have h0 : s ≠ 0 := by intro e; rw [e, Complex.zero_re] at hs; exact (lt_irrefl _ hs)
  have hg := Gammaℝ_ne_zero_of_re_pos hs
  rw [JumpTransfer.J_eq, ThetaXiContinuation.mellinExtension, regularized]
  field_simp

noncomputable def diskFunction (w : ℂ) : ℂ := regularized (toS w) / (1-w)

private theorem one_sub_ne_zero_of_norm {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := by
  intro h
  have e : w = 1 := (sub_eq_zero.mp h).symm
  simp [e] at hw

theorem diskFunction_analytic {w : ℂ} (hw : ‖w‖ < 1) : AnalyticAt ℂ diskFunction w := by
  have hn := one_sub_ne_zero_of_norm hw
  have hs := (toS_inRight_iff w (sub_ne_zero.mp hn).symm).mpr hw
  have hs0 : toS w ≠ 0 := by
    intro h
    rw [h, Complex.zero_re] at hs
    norm_num at hs
  have ha : AnalyticAt ℂ toS w :=
    analyticAt_const.add ((analyticAt_const.add analyticAt_id).div (analyticAt_const.sub analyticAt_id) hn)
  exact ((regularized_analytic hs0).comp ha).div (analyticAt_const.sub analyticAt_id) hn

/-- The whole-disk analytic inverse is still an explicit premise in the RH direction. -/
theorem rh_iff_disk_nonvanishing : RiemannHypothesis ↔ ∀ w : ℂ, ‖w‖ < 1 → diskFunction w ≠ 0 := by
  rw [RiemannReduction.rh_iff_right_strip_nonvanishing]
  constructor
  · intro h w hw
    have hn := one_sub_ne_zero_of_norm hw
    have hlo := (toS_inRight_iff w (sub_ne_zero.mp hn).symm).mpr hw
    unfold diskFunction
    apply div_ne_zero _ hn
    by_cases h1 : toS w = 1
    · simp [h1]
    have h0 : toS w ≠ 0 := by intro e; rw [e, Complex.zero_re] at hlo; norm_num at hlo
    rw [Ne, regularized_zero_iff h0 h1]
    by_cases hhi : (toS w).re < 1
    · exact h _ hlo hhi
    · exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt hhi)
  · intro h s hs hh hz
    have h0 : s ≠ 0 := by intro e; rw [e, Complex.zero_re] at hs; norm_num at hs
    have h1 : s ≠ 1 := by intro e; rw [e, Complex.one_re] at hh; norm_num at hh
    apply h (toW s) (toW_inDisk s hs)
    simp [diskFunction, toS_toW s hs, (regularized_zero_iff h0 h1).mpr hz]

theorem rh_iff_analytic_disk_reciprocal : RiemannHypothesis ↔
    ∃ D : ℂ → ℂ, AnalyticOnNhd ℂ D (Metric.ball 0 1) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) 1, diskFunction w * D w = 1 := by
  rw [rh_iff_disk_nonvanishing]
  constructor
  · intro h
    refine ⟨fun w => (diskFunction w)⁻¹, ?_, ?_⟩
    · intro w hw
      have hw' : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
      exact (diskFunction_analytic hw').inv (h w hw')
    · intro w hw
      have hw' : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
      exact mul_inv_cancel₀ (h w hw')
  · rintro ⟨D, _, hD⟩ w hw hz
    have he := hD w (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    rw [hz, zero_mul] at he
    exact zero_ne_one he

#print axioms regularized_one
#print axioms regularized_eq
#print axioms regularized_analytic
#print axioms regularized_zero_iff
#print axioms xi_product
#print axioms diskFunction_analytic
#print axioms rh_iff_disk_nonvanishing
#print axioms rh_iff_analytic_disk_reciprocal

end RHResearch.FactorialKernel
