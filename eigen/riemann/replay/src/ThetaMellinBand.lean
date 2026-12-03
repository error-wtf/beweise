module

public import ThetaMellinRealAxis
import Mathlib.Topology.MetricSpace.Thickening

/-! # A uniform positive-height band for the literal theta Mellin integral

The band height is existential. An explicit numerical height would require
an additional quantitative estimate.
-/

public section

namespace ThetaMellinBand

open Complex Set ThetaMellinExchange ThetaMellinRealAxis ThetaMellinXi

/-- The integral has strictly positive real part on a whole closed band around
  the real segment `[1/2, 1]`. This is one height for the entire segment. -/
theorem thetaSeries_mellin_exists_positive_band : ∃ δ : ℝ, 0 < δ ∧
    ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 → |s.im| ≤ δ →
      0 < (mellin thetaSeries s).re := by
  let K : Set ℂ := Complex.ofReal '' Icc (1 / 2 : ℝ) 1
  let U : Set ℂ := {s | 0 < (mellin thetaSeries s).re}
  have hK : IsCompact K := (isCompact_Icc : IsCompact (Icc (1 / 2 : ℝ) 1)).image
    Complex.continuous_ofReal
  have ho : IsOpen U := isOpen_lt continuous_const
    (Complex.continuous_re.comp thetaSeries_mellin_entire.continuous)
  have hKU : K ⊆ U := by
    rintro _ ⟨x, _, rfl⟩
    exact thetaSeries_mellin_re_pos_ofReal x
  obtain ⟨δ, hδ, hU⟩ := hK.exists_cthickening_subset_open ho hKU
  refine ⟨δ, hδ, fun s h0 h1 him => hU ?_⟩
  have hmem : (s.re : ℂ) ∈ K := ⟨s.re, ⟨h0, h1⟩, rfl⟩
  have hs : s - (s.re : ℂ) = (s.im : ℂ) * I := by
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm]
    exact (Complex.re_add_im s).symm
  have hd : dist s (s.re : ℂ) = |s.im| := by
    rw [dist_eq_norm, hs, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  exact Metric.mem_cthickening_of_dist_le s (s.re : ℂ) δ K hmem (hd.symm ▸ him)

/-- A certified band discharges the entire low-height obligation, including
  its top edge. The remaining RH target is still unbounded above. -/
theorem rh_iff_theta_mellin_above_band (δ : ℝ) (hδ : 0 < δ)
    (hBand : ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ 1 → |s.im| ≤ δ →
      0 < (mellin thetaSeries s).re) :
    RiemannHypothesis ↔
      (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → δ < s.im → mellin thetaSeries s ≠ 0) := by
  rw [rh_iff_theta_mellin_positive_im]
  refine ⟨fun h s h0 h1 hi => h s h0 h1 (hδ.trans hi), ?_⟩
  intro h s h0 h1 hi
  by_cases hb : s.im ≤ δ
  · have hp := hBand s h0.le h1.le (by rwa [abs_of_pos hi])
    intro hz
    rw [hz, Complex.zero_re] at hp
    exact (lt_irrefl _) hp
  · exact h s h0 h1 (lt_of_not_ge hb)

end ThetaMellinBand
