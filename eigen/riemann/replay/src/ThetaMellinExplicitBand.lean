module

public import ThetaMellinBand
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # An explicit lower bound for the literal theta Mellin integral

A pointwise trigonometric majorant reduces the bound to three exact real
Mellin moments. It does not use sampling or fit any coefficient. -/

public section

namespace ThetaMellinExplicitBand

open Complex MeasureTheory Set ThetaMellinBand ThetaMellinConvergence
  ThetaMellinExchange ThetaMellinHeight ThetaMellinRealAxis ThetaMellinXi ThetaXiContinuation

private noncomputable def μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))

private noncomputable def g (s : ℂ) (t : ℝ) : ℝ :=
  (((t : ℂ) ^ (s - 1)) • thetaSeries t).re

private theorem g_integrable (s : ℂ) : Integrable (g s) μ := by
  have hi : Integrable (fun t : ℝ => (t : ℂ) ^ (s - 1) • thetaSeries t) μ :=
    thetaSeries_mellinConvergent s
  change Integrable (fun t : ℝ => (((t : ℂ) ^ (s - 1)) • thetaSeries t).re) μ
  simpa only [RCLike.re_eq_complex_re] using hi.re

private theorem integral_g (s : ℂ) : (∫ t, g s t ∂μ) = (mellin thetaSeries s).re := by
  have hi : Integrable (fun t : ℝ => (t : ℂ) ^ (s - 1) • thetaSeries t) μ :=
    thetaSeries_mellinConvergent s
  simpa only [g, μ, mellin, RCLike.re_eq_complex_re] using integral_re hi

private theorem g_eq (s : ℂ) {t : ℝ} (ht : 0 < t) :
    g s t = t ^ (s.re - 1) * Real.cos (Real.log t * s.im) * (thetaSeries t).re := by
  have him := Complex.conj_eq_iff_im.mp (thetaSeries_conj t)
  have hre : ((t : ℂ) ^ (s - 1)).re = t ^ (s.re - 1) * Real.cos (Real.log t * s.im) := by
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne'),
      ← Complex.ofReal_log ht.le, Complex.exp_re, Real.rpow_def_of_pos ht]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, zero_mul, sub_zero, add_zero]
  rw [g, smul_eq_mul, Complex.mul_re, hre, him, mul_zero, sub_zero]

private theorem g_ofReal (x : ℝ) {t : ℝ} (ht : 0 < t) :
    g (x : ℂ) t = t ^ (x - 1) * (thetaSeries t).re := by
  rw [g_eq _ ht]
  simp only [Complex.ofReal_re, Complex.ofReal_im, mul_zero, Real.cos_zero, mul_one]

private theorem log_majorant {t : ℝ} (ht : 0 < t) : |Real.log t| ≤ t + t⁻¹ - 1 := by
  have h₀ := Real.log_le_sub_one_of_pos ht
  have h₁ := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
  rw [Real.log_inv] at h₁
  exact abs_le.mpr ⟨by linarith [ht.le], by linarith [(inv_pos.mpr ht).le]⟩

private theorem power_bounds {t x : ℝ} (ht : 0 < t) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    t - t ^ 2 / 2 ≤ t ^ x ∧ t ^ x ≤ 1 + t := by
  by_cases h : t ≤ 1
  · have hlo := Real.rpow_le_rpow_of_exponent_ge ht h hx₁
    have hhi := Real.rpow_le_rpow_of_exponent_ge ht h hx₀
    rw [Real.rpow_one] at hlo
    rw [Real.rpow_zero] at hhi
    exact ⟨(by nlinarith [sq_nonneg t] : t - t ^ 2 / 2 ≤ t).trans hlo,
      hhi.trans (by linarith)⟩
  · have h' := le_of_lt (lt_of_not_ge h)
    have hlo := Real.rpow_le_rpow_of_exponent_le h' hx₀
    have hhi := Real.rpow_le_rpow_of_exponent_le h' hx₁
    rw [Real.rpow_zero] at hlo
    rw [Real.rpow_one] at hhi
    exact ⟨(by nlinarith [sq_nonneg (t - 1)] : t - t ^ 2 / 2 ≤ 1).trans hlo,
      hhi.trans (by linarith)⟩

private theorem pointwise_lower (s : ℂ) (h₀ : 0 ≤ s.re) (h₁ : s.re ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    g 1 t - (1 / 2 : ℝ) * g 2 t - |s.im| * (g (-1) t + g 2 t) ≤ g s t := by
  let θ := (thetaSeries t).re
  let z := Real.log t * s.im
  have hcos : 1 - Real.cos z ≤ |z| := by
    calc
      1 - Real.cos z ≤ |1 - Real.cos z| := le_abs_self _
      _ = |Real.cos z - 1| := abs_sub_comm _ _
      _ ≤ |z| := by simpa only [Real.cos_zero, sub_zero] using Real.abs_cos_sub_cos_le z 0
  have hloss : 1 - Real.cos z ≤ |s.im| * (t + t⁻¹ - 1) := by
    refine hcos.trans ?_
    dsimp only [z]
    rw [abs_mul, mul_comm |Real.log t|]
    exact mul_le_mul_of_nonneg_left (log_majorant ht) (abs_nonneg _)
  obtain ⟨hlo, hhi⟩ := power_bounds ht h₀ h₁
  have hprod := mul_le_mul hhi hloss (sub_nonneg.mpr (Real.cos_le_one z))
    (by linarith : (0 : ℝ) ≤ 1 + t)
  have hscalar : t - t ^ 2 / 2 - (1 + t) * (|s.im| * (t + t⁻¹ - 1)) ≤
      t ^ s.re * Real.cos z := by linarith only [hlo, hprod]
  have hθ : 0 ≤ θ / t := div_nonneg (thetaSeries_re_pos t ht).le ht.le
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right hscalar hθ).trans_eq ?_)
  · rw [show (-1 : ℂ) = ((-1 : ℝ) : ℂ) by simp,
      show (1 : ℂ) = ((1 : ℝ) : ℂ) by simp,
      show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num]
    simp only [g_ofReal _ ht, sub_self, Real.rpow_zero, one_mul,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one,
      show (-1 : ℝ) - 1 = -(2 : ℝ) by norm_num, Real.rpow_neg ht.le, Real.rpow_two]
    change θ - 1 / 2 * (t * θ) - |s.im| * ((t ^ 2)⁻¹ * θ + t * θ) ≤ _
    rw [← inv_pow]
    apply le_of_eq
    field_simp [ht.ne']
    ring
  · rw [g_eq _ ht, Real.rpow_sub_one ht.ne']
    change t ^ s.re * Real.cos z * (θ / t) = t ^ s.re / t * Real.cos z * θ
    ring

/-- A lower bound for the real part on the closed strip, with explicit height loss. -/
theorem thetaSeries_mellin_re_lower (s : ℂ) (h₀ : 0 ≤ s.re) (h₁ : s.re ≤ 1) :
    (1 / 4 : ℝ) - Real.pi / 24 - |s.im| * (Real.pi / 6) ≤ (mellin thetaSeries s).re := by
  -- Give linearity the pointwise forms used by the comparison, not Pi operations.
  have hsum : Integrable (fun t => g (-1) t + g 2 t) μ :=
    (g_integrable (-1)).add (g_integrable 2)
  have hleft : Integrable (fun t => g 1 t - (1 / 2 : ℝ) * g 2 t) μ :=
    (g_integrable 1).sub ((g_integrable 2).const_mul _)
  have hright : Integrable (fun t => |s.im| * (g (-1) t + g 2 t)) μ := hsum.const_mul _
  have hc : ∀ᵐ t ∂μ, g 1 t - (1 / 2 : ℝ) * g 2 t - |s.im| * (g (-1) t + g 2 t) ≤ g s t :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ ht => pointwise_lower s h₀ h₁ (mem_Ioi.mp ht)
  have hInt : (∫ t, g 1 t - (1 / 2 : ℝ) * g 2 t - |s.im| * (g (-1) t + g 2 t) ∂μ) ≤
      (∫ t, g s t ∂μ) :=
    integral_mono_ae (hleft.sub hright) (g_integrable s) hc
  rw [integral_sub hleft hright,
    integral_sub (f := g 1) (g := fun t => (1 / 2 : ℝ) * g 2 t)
      (g_integrable 1) ((g_integrable 2).const_mul _),
    integral_const_mul, integral_const_mul,
    integral_add (g_integrable (-1)) (g_integrable 2)] at hInt
  simp only [integral_g, thetaSeries_mellin_eq_extension,
    mellinExtension_one, mellinExtension_two, Complex.div_ofNat_re, Complex.one_re,
    Complex.ofReal_re] at hInt
  have hm : mellinExtension (-1) = (Real.pi : ℂ) / 12 := calc
    _ = mellinExtension (1 - (-1 : ℂ)) := (mellinExtension_one_sub _).symm
    _ = _ := by rw [show (1 - (-1 : ℂ)) = 2 by norm_num, mellinExtension_two]
  rw [hm, Complex.div_ofNat_re, Complex.ofReal_re] at hInt
  rw [← thetaSeries_mellin_eq_extension] at hInt
  linarith only [hInt]

/-- Certified on the closed rectangle, including both horizontal edges. -/
theorem thetaSeries_mellin_re_gt_one_fifth_band (s : ℂ) (h₀ : 0 ≤ s.re) (h₁ : s.re ≤ 1)
    (h : |s.im| ≤ 1 / 5) : (1 / 80 : ℝ) < (mellin thetaSeries s).re := by
  have hπ : 0 ≤ Real.pi / 6 := div_nonneg Real.pi_pos.le (by norm_num)
  have hloss := mul_le_mul_of_nonneg_right h hπ
  linarith only [thetaSeries_mellin_re_lower s h₀ h₁, hloss, Real.pi_lt_d2]

/-- The original explicit certificate, retained for existing consumers. -/
theorem thetaSeries_mellin_re_gt_explicit (s : ℂ) (h₀ : 0 ≤ s.re) (h₁ : s.re ≤ 1)
    (h : |s.im| ≤ 1 / 16) : (1 / 96 : ℝ) < (mellin thetaSeries s).re :=
  (by norm_num : (1 / 96 : ℝ) < 1 / 80).trans
    (thetaSeries_mellin_re_gt_one_fifth_band s h₀ h₁ (h.trans (by norm_num)))

/-- The new band discharges the low-height input; the rest remains unbounded. -/
theorem rh_iff_theta_mellin_above_one_fifth : RiemannHypothesis ↔
    (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → (1 / 5 : ℝ) < s.im →
      mellin thetaSeries s ≠ 0) := by
  refine rh_iff_theta_mellin_above_band (1 / 5) (by norm_num) fun s h₀ h₁ h => ?_
  have hlo : 0 ≤ s.re := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans h₀
  exact (by norm_num : (0 : ℝ) < 1 / 80).trans (thetaSeries_mellin_re_gt_one_fifth_band s hlo h₁ h)

/-- The explicit band discharges the entire low-height input, with no height
  restriction on the remaining upper region. -/
theorem rh_iff_theta_mellin_above_one_sixteenth : RiemannHypothesis ↔
    (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → (1 / 16 : ℝ) < s.im →
      mellin thetaSeries s ≠ 0) := by
  refine rh_iff_theta_mellin_above_band (1 / 16) (by norm_num) fun s h₀ h₁ h => ?_
  have hlo : 0 ≤ s.re := (by norm_num : (0 : ℝ) ≤ 1 / 2).trans h₀
  exact (by norm_num : (0 : ℝ) < 1 / 96).trans (thetaSeries_mellin_re_gt_explicit s hlo h₁ h)

end ThetaMellinExplicitBand
