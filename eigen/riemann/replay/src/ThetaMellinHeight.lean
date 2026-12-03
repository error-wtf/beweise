module

public import ThetaMellinReduction
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # Conjugation and an exact height split for the theta nonvanishing target

This file checks coverage and symmetry, not either nonvanishing premise.
The real axis and the height seam belong to the lower region.
-/

public section

namespace ThetaMellinHeight

open Complex MeasureTheory Set ThetaMellinExchange ThetaMellinReduction ThetaModeMellin
open scoped ComplexConjugate

/-- The literal theta series is real on real arguments. -/
theorem thetaSeries_conj (t : ℝ) : conj (thetaSeries t) = thetaSeries t := by
  unfold thetaSeries
  rw [Complex.conj_tsum]
  refine tsum_congr fun _ => ?_
  simp only [thetaMode, weightedGaussian, gaussian, negExp, Complex.cpow_ofNat, smul_eq_mul,
    map_sub, map_mul, map_pow, map_ofNat, Complex.conj_ofReal]

/-- The literal Mellin integral respects complex conjugation. -/
theorem thetaSeries_mellin_conj (s : ℂ) :
    mellin thetaSeries (conj s) = conj (mellin thetaSeries s) := by
  unfold mellin
  rw [← integral_conj]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  have harg : (t : ℂ).arg ≠ Real.pi := by
    rw [Complex.arg_ofReal_of_nonneg (mem_Ioi.mp ht).le]
    exact Real.pi_pos.ne
  have hpow : (t : ℂ) ^ (conj s - 1) = conj ((t : ℂ) ^ (s - 1)) := by
    have hs : conj s - 1 = conj (s - 1) := by simp
    rw [hs, Complex.cpow_conj _ _ harg, Complex.conj_ofReal]
  simp only [smul_eq_mul, hpow, map_mul, thetaSeries_conj]

/-- Conjugation covers negative heights; the real axis is kept in the premise. -/
theorem rh_iff_theta_mellin_nonnegative_im : RiemannHypothesis ↔
    (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → 0 ≤ s.im → mellin thetaSeries s ≠ 0) := by
  rw [rh_iff_theta_mellin_nonvanishing]
  refine ⟨fun h s h0 h1 _ => h s h0 h1, ?_⟩
  intro h s h0 h1
  by_cases hi : 0 ≤ s.im
  · exact h s h0 h1 hi
  · have hci : 0 ≤ (conj s).im := by
      rw [Complex.conj_im]
      exact neg_nonneg.mpr (le_of_not_ge hi)
    have hn := h (conj s) (by simpa only [Complex.conj_re] using h0)
      (by simpa only [Complex.conj_re] using h1) hci
    intro hz
    apply hn
    rw [thetaSeries_mellin_conj, hz, map_zero]

/-- A lower region containing the seam and a strict, unbounded upper region
jointly give the exact nonvanishing obligation. -/
theorem rh_iff_theta_mellin_height_split (T : ℝ) (hT : 0 ≤ T) : RiemannHypothesis ↔
    (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → 0 ≤ s.im → s.im ≤ T →
      mellin thetaSeries s ≠ 0) ∧
    (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → T < s.im → mellin thetaSeries s ≠ 0) := by
  rw [rh_iff_theta_mellin_nonnegative_im]
  constructor
  · intro h
    exact ⟨fun s h0 h1 hi _ => h s h0 h1 hi, fun s h0 h1 hi => h s h0 h1 (hT.trans hi.le)⟩
  · intro h s h0 h1 hi
    by_cases hle : s.im ≤ T
    · exact h.1 s h0 h1 hi hle
    · exact h.2 s h0 h1 (lt_of_not_ge hle)

end ThetaMellinHeight
