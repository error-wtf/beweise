module

public import ThetaMellinHeight
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The real axis of the theta Mellin integral

Positivity can be established directly for real Mellin parameters. It does
not control cancellation for nonreal parameters.
-/

public section

namespace ThetaMellinRealAxis

open Complex MeasureTheory Set ThetaModeMellin ThetaMellinExchange
  ThetaSeriesDifferentiation ThetaMellinConvergence ThetaMellinHeight

private theorem thetaMode_factor (c t : ℝ) :
    thetaMode c t = ((c * t ^ 2 * (2 * (c * t ^ 2) - 3) * Real.exp (-(c * t ^ 2)) : ℝ) : ℂ) := by
  simp only [thetaMode, weightedGaussian, gaussian, negExp, Real.rpow_two,
    Complex.cpow_ofNat, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_sub, Complex.ofReal_ofNat]
  ring

private theorem thetaSeries_re_pos_large (t : ℝ) (ht : 1 ≤ t) : 0 < (thetaSeries t).re := by
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have ht2 : 1 ≤ t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
  have hm (n : ℕ) : 0 < (thetaMode (modeParameter n) t).re := by
    have hn : 1 ≤ ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_succ (Nat.zero_le n)
    have hn2 : 1 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (((n + 1 : ℕ) : ℝ) - 1)]
    have hc : Real.pi ≤ modeParameter n := by
      simpa only [modeParameter, mul_one] using mul_le_mul_of_nonneg_left hn2 Real.pi_pos.le
    have hc0 := Real.pi_pos.trans_le hc
    have hct : Real.pi ≤ modeParameter n * t ^ 2 := hc.trans (by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left ht2 hc0.le)
    rw [thetaMode_factor, Complex.ofReal_re]
    exact mul_pos (mul_pos (Real.pi_pos.trans_le hct) (by linarith [Real.pi_gt_three]))
      (Real.exp_pos _)
  have h2 := (gaussianMoment_summable 2 (t ^ 2) (sq_pos_of_pos ht0)).mul_left (2 * (t : ℂ) ^ 4)
  have h1 := (gaussianMoment_summable 1 (t ^ 2) (sq_pos_of_pos ht0)).mul_left (3 * (t : ℂ) ^ 2)
  have hs : Summable (fun n : ℕ => thetaMode (modeParameter n) t) := by
    refine (h2.sub h1).congr fun n => ?_
    simp only [thetaMode, weightedGaussian, gaussian, Real.rpow_two,
      Complex.cpow_ofNat, smul_eq_mul, momentMode, pow_one]
    ring
  have hr : Summable (fun n : ℕ => (thetaMode (modeParameter n) t).re) :=
    Complex.reCLM.summable hs
  rw [thetaSeries, Complex.re_tsum hs]
  exact (hm 0).trans_le (hr.le_tsum 0 fun n _ => (hm n).le)

/-- The differentiated theta profile is strictly positive in its real part. -/
theorem thetaSeries_re_pos (t : ℝ) (ht : 0 < t) : 0 < (thetaSeries t).re := by
  by_cases ht1 : 1 ≤ t
  · exact thetaSeries_re_pos_large t ht1
  · have hi := thetaSeries_re_pos_large t⁻¹ ((one_le_inv₀ ht).2 (le_of_lt (lt_of_not_ge ht1)))
    rw [thetaSeries_inv t ht, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hi
    by_contra! hn
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos ht.le hn)) hi

/-- The literal, absolutely convergent theta Mellin integral has strictly
positive real part at every real parameter. -/
theorem thetaSeries_mellin_re_pos_ofReal (x : ℝ) : 0 < (mellin thetaSeries (x : ℂ)).re := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F (t : ℝ) : ℂ := (t : ℂ) ^ ((x : ℂ) - 1) • thetaSeries t
  let g (t : ℝ) : ℝ := (F t).re
  have hi : Integrable F μ := thetaSeries_mellinConvergent (x : ℂ)
  have hgi : Integrable g μ := by simpa only [g, RCLike.re_eq_complex_re] using hi.re
  have hp (t : ℝ) (ht : 0 < t) : 0 < g t := by
    have he : (x : ℂ) - 1 = ((x - 1 : ℝ) : ℂ) := by simp
    change 0 < ((t : ℂ) ^ ((x : ℂ) - 1) • thetaSeries t).re
    rw [he, ← Complex.ofReal_cpow ht.le, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_pos (Real.rpow_pos_of_pos ht _) (thetaSeries_re_pos t ht)
  have hn : 0 ≤ᵐ[μ] g :=
    (ae_restrict_mem measurableSet_Ioi).mono fun t ht => (hp t (mem_Ioi.mp ht)).le
  have hs : Ioi (0 : ℝ) ⊆ Function.support g := fun t ht => (hp t (mem_Ioi.mp ht)).ne'
  have hm : 0 < μ (Ioi (0 : ℝ)) := by
    simp [μ, Real.volume_Ioi]
  have hg := (integral_pos_iff_support_of_nonneg_ae hn hgi).2 (hm.trans_le (measure_mono hs))
  have he : (∫ t, g t ∂μ) = (∫ t, F t ∂μ).re := by
    simpa only [g, RCLike.re_eq_complex_re] using integral_re hi
  change 0 < (∫ t, F t ∂μ).re
  exact he ▸ hg

/-- Real-axis positivity removes the boundary from the nonnegative-height target. -/
theorem rh_iff_theta_mellin_positive_im : RiemannHypothesis ↔
    (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → 0 < s.im → mellin thetaSeries s ≠ 0) := by
  rw [rh_iff_theta_mellin_nonnegative_im]
  refine ⟨fun h s h0 h1 hi => h s h0 h1 hi.le, ?_⟩
  intro h s h0 h1 hi
  by_cases he : s.im = 0
  · have hs : (s.re : ℂ) = s := Complex.ext (by simp) (by simp [he])
    have hp := thetaSeries_mellin_re_pos_ofReal s.re
    rw [hs] at hp
    intro hz
    rw [hz, Complex.zero_re] at hp
    exact (lt_irrefl _) hp
  · exact h s h0 h1 (lt_of_le_of_ne hi (Ne.symm he))

end ThetaMellinRealAxis
