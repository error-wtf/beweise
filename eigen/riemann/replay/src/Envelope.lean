import JumpTransport
open MeasureTheory Set Complex JumpTransfer ThetaModeMellin ThetaMellinExchange ThetaMellinRealAxis ThetaMellinConvergence ThetaMellinXi
namespace JumpEnvelope
noncomputable def mode (c t : ℝ) : ℝ := (2*c^2*t^4 - 3*c*t^2)*Real.exp (-(c*t^2))

theorem modeReal (c t : ℝ) : thetaMode c t = (mode c t : ℂ) := by
  simp only [mode, thetaMode, gaussian, negExp, weightedGaussian, smul_eq_mul, Real.rpow_two,
    Complex.cpow_ofNat, ofReal_mul, ofReal_sub, ofReal_pow, ofReal_ofNat]
  ring

theorem thetaReal (t : ℝ) : thetaSeries t = ((thetaSeries t).re : ℂ) := by
  have he : thetaSeries t = ((∑' n : ℕ, mode (modeParameter n) t : ℝ) : ℂ) := by
    unfold thetaSeries
    simp_rw [modeReal]
    exact (Complex.ofReal_tsum _).symm
  rw [he, ofReal_re]

theorem bound (s : ℂ) : ‖J s‖ ≤ (J (s.re : ℂ)).re := by
  simp_rw [J_eq, ← thetaSeries_mellin_eq_extension]
  let F (z : ℂ) (t : ℝ) := (t : ℂ) ^ (z-1) • thetaSeries t
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  change ‖∫ t, F s t ∂μ‖ ≤ (∫ t, F (s.re : ℂ) t ∂μ).re
  have hi : Integrable (F (s.re : ℂ)) μ := thetaSeries_mellinConvergent _
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  calc
    (∫ t, ‖F s t‖ ∂μ) = ∫ t, (F (s.re : ℂ) t).re ∂μ := by
      apply integral_congr_ae
      apply (ae_restrict_mem measurableSet_Ioi).mono
      intro t ht
      have hp : 0 < t := ht
      have he : (s.re : ℂ) - 1 = ((s.re - 1 : ℝ) : ℂ) := by simp
      simp only [F, smul_eq_mul, norm_mul, norm_cpow_eq_rpow_re_of_pos hp, sub_re, one_re,
        he, ← ofReal_cpow hp.le, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
      rw [thetaReal t, Complex.norm_real, Real.norm_of_nonneg (thetaSeries_re_pos t hp).le, ofReal_re]
    _ = _ := by simpa only [RCLike.re_eq_complex_re] using integral_re hi
#print axioms modeReal
#print axioms thetaReal
#print axioms bound
end JumpEnvelope
