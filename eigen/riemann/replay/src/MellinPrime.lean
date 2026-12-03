import MellinRamp
import JumpLog
import Mathlib.MeasureTheory.Integral.DominatedConvergence

open Complex MeasureTheory Set

namespace RHResearch

noncomputable def ramp (n : ℕ) (x : ℝ) : ℂ :=
  (Ioi (n : ℝ)).indicator (fun y => (y : ℂ) / (n : ℂ) - 1) x

noncomputable def weightedRamp (s : ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  JumpLog.Λc n * ramp n x * (x : ℂ) ^ (-s - 1)

/-- The nonzero terms are supported on `x > n`; there is never a `0⁻ˢ` term. -/
theorem weightedRamp_integral {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    let μ := volume.restrict (Ioi (1 : ℝ))
    Integrable (weightedRamp s n) μ ∧
      (∫ x, weightedRamp s n x ∂μ) = LSeries.term JumpLog.Λc s n / (s * (s - 1)) := by
  dsimp only
  by_cases hn : n = 0
  · subst n
    have hΛ : JumpLog.Λc 0 = 0 := by simp [JumpLog.Λc]
    have hz : weightedRamp s 0 = 0 := by funext x; simp [weightedRamp, hΛ]
    rw [hz]
    simp [LSeries.term]
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  have h1n : (1 : ℝ) ≤ n := by exact_mod_cast Nat.pos_of_ne_zero hn
  let f : ℝ → ℂ := fun x => ((x : ℂ) / (n : ℂ) - 1) * (x : ℂ)^(-s-1)
  have key : weightedRamp s n = (Ioi (n : ℝ)).indicator (fun x => JumpLog.Λc n * f x) := by
    funext x
    by_cases hx : x ∈ Ioi (n : ℝ) <;> simp [weightedRamp, ramp, f, hx, mul_assoc]
  rw [key, integrable_indicator_iff measurableSet_Ioi, integral_indicator measurableSet_Ioi,
    IntegrableOn, Measure.restrict_restrict measurableSet_Ioi,
    inter_eq_left.mpr (Ioi_subset_Ioi h1n), integral_const_mul]
  obtain ⟨hi, hv⟩ := mellinRamp hn' hs
  have hv' : (∫ x in Ioi (n : ℝ), f x) = (n : ℂ)^(-s)/(s*(s-1)) := by
    simpa [f] using hv
  rw [hv', LSeries.term_of_ne_zero hn, cpow_neg, div_eq_mul_inv (JumpLog.Λc n) ((n : ℂ)^s)]
  exact ⟨(by simpa [f, IntegrableOn] using hi.const_mul (JumpLog.Λc n)), by ring⟩

theorem weightedRamp_norm_cast (s : ℂ) (n : ℕ) (x : ℝ) :
    (‖weightedRamp s n x‖ : ℂ) = weightedRamp (s.re : ℂ) n x := by
  by_cases hn : n = 0
  · subst n
    simp [weightedRamp, JumpLog.Λc]
  by_cases hx : x ∈ Ioi (n : ℝ)
  · have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have hnx : (n : ℝ) < x := hx
    have hxp := hn'.trans hnx
    have hR : 0 ≤ x / (n : ℝ) - 1 := sub_nonneg.mpr ((le_div_iff₀ hn').2 (by simpa using hnx.le))
    have hrc : (x : ℂ) / (n : ℂ) - 1 = ((x / (n : ℝ) - 1 : ℝ) : ℂ) := by push_cast; rfl
    have hp : (‖(x : ℂ)^(-s-1)‖ : ℂ) = (x : ℂ)^(-(s.re : ℂ)-1) := by
      rw [norm_cpow_eq_rpow_re_of_pos hxp, sub_re, neg_re, one_re, ofReal_cpow hxp.le]
      push_cast
      rfl
    simp only [weightedRamp, ramp, indicator_of_mem hx, norm_mul, ofReal_mul, hp, hrc,
      Complex.norm_of_nonneg hR, JumpLog.Λc,
      Complex.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  · simp [weightedRamp, ramp, hx]

/-- Absolute summability of the individual L¹ norms, not merely termwise integrability. -/
theorem weightedRamp_summable {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ => ∫ x in Ioi (1 : ℝ), ‖weightedRamp s n x‖ := by
  let σ : ℂ := s.re
  have hσ : 1 < σ.re := by simpa [σ] using hs
  have H (n : ℕ) : Complex.ofReal (∫ x in Ioi (1 : ℝ), ‖weightedRamp s n x‖) =
      LSeries.term JumpLog.Λc σ n / (σ * (σ - 1)) := by
    rw [← integral_complex_ofReal]
    simp_rw [weightedRamp_norm_cast]
    exact (weightedRamp_integral hσ n).2
  have h (n : ℕ) : (∫ x in Ioi (1 : ℝ), ‖weightedRamp s n x‖) =
      ‖LSeries.term JumpLog.Λc σ n / (σ * (σ - 1))‖ := by
    rw [← H n, Complex.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
  simp_rw [h]
  exact ((JumpLog.expanded hσ).2.1.div_const (σ * (σ - 1))).norm

theorem primeMellin {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Ioi (1 : ℝ), ∑' n : ℕ, weightedRamp s n x) =
      LSeries JumpLog.Λc s / (s * (s - 1)) := by
  rw [← integral_tsum_of_summable_integral_norm
    (fun n => (weightedRamp_integral hs n).1) (weightedRamp_summable hs)]
  simp_rw [(weightedRamp_integral hs _).2]
  unfold LSeries
  simp only [div_eq_mul_inv, tsum_mul_right]

noncomputable def archLog (s : ℂ) : ℂ :=
  1/s + 1/(s-1) - (Real.log Real.pi : ℂ)/2 + digamma (s/2)/2

/-- Source-bound prime term of the corrected P transform. The Euler-domain
hypothesis and the nonzero denominator J(s) remain explicit. -/
theorem primeMellin_eq_jumpLog {s : ℂ} (hs : 1 < s.re) :
    JumpTransfer.J s ≠ 0 ∧
    (∫ x in Ioi (1 : ℝ), ∑' n : ℕ, weightedRamp s n x) =
      (archLog s - deriv JumpTransfer.J s / JumpTransfer.J s) / (s * (s - 1)) := by
  obtain ⟨hn, _, hlog⟩ := JumpLog.expanded hs
  refine ⟨hn, ?_⟩
  rw [primeMellin hs, hlog, archLog, sub_sub_cancel]

#print axioms weightedRamp_integral
#print axioms weightedRamp_summable
#print axioms primeMellin
#print axioms primeMellin_eq_jumpLog

end RHResearch
