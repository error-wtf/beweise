import V31Lower
open MeasureTheory SSZPaper.Korrektur.Analytic SSZPaper.Korrektur.Plateau SSZ.M1 Filter
namespace SSZ.V31
noncomputable section
variable (p : Parameters)
theorem ratio_barrier {Q : ℝ} (hq : 0 < Q) (h : quarticInfimum p Q = asymptoticPlateau p)
    (u : QuarticDomain p) :
    asymptoticPlateau p - field p u ≤ Q * Real.sqrt (ratio p u) := by
  linarith [general_recovery p u hq]

theorem saturation_iff_barrier :
    (∃ Q > 0, quarticInfimum p Q = asymptoticPlateau p) ↔
      ∃ B > 0, ∀ u : QuarticDomain p, asymptoticPlateau p - field p u ≤ B*Real.sqrt (ratio p u) := by
  constructor
  · rintro ⟨Q,hQ,h⟩
    exact ⟨Q,hQ,ratio_barrier p hQ h⟩
  rintro ⟨B,hB,h⟩
  let A := 1+p.m^2/mstar p^2
  have ha : 0 < A := by unfold A; positivity
  apply (saturation_iff_deficit p).mpr
  refine ⟨B^2*A,fun u => ?_⟩
  let t := matterT u.1.1 + weightedV p u.1.1 u.1.2
  let d := asymptoticPlateau p - field p u
  have hj := concrete_J_positive p u
  have ht : 0 ≤ t := add_nonneg (matterT_nonnegative _) (weightedV_nonnegative _ _ _)
  rw [show asymptoticPlateau p - H4 p u = d - t by unfold d t field H4; ring]
  by_cases hd : 0 < d
  · have hm : 0 < mstar p := Real.sqrt_pos.2 (sub_pos.mpr p.lamLt)
    have hc : 0 ≤ p.m^2/mstar p^2 := by positivity
    have hu : (∫ x, massSite p u x) ≤ p.m^2/mstar p^2 * weightedV p u.1.1 u.1.2 := by
      unfold weightedV
      rw [← integral_const_mul]
      apply integral_mono (mass_integrable p u) (u.2.1.2.2.2.1.const_mul _)
      intro x
      unfold massSite
      dsimp only
      rw [mul_left_comm (p.m^2/mstar p^2)]
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      have hh := mul_le_mul_of_nonneg_left (concrete_potential_lower p _ (density_nonnegative u.1.1 x)) hc
      rwa [← mul_assoc,div_mul_cancel₀ _ (pow_ne_zero _ hm.ne')] at hh
    have hl : linear p u ≤ A*t := by
      unfold linear A t
      linarith [mul_nonneg hc (matterT_nonnegative u.1.1),weightedV_nonnegative p u.1.1 u.1.2]
    have hs := pow_le_pow_left₀ hd.le (h u) 2
    rw [mul_pow,Real.sq_sqrt (ratio_positive p u).le,ratio,← mul_div_assoc,le_div_iff₀ hj] at hs
    have hh : J4 p u*d^2 ≤ B^2*A*t := by
      rw [mul_comm (J4 p u),mul_assoc]
      exact hs.trans (mul_le_mul_of_nonneg_left hl (sq_nonneg B))
    have hp : 0 < t := by
      by_contra! h0
      exact (not_lt.mpr (hh.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) h0))) (by positivity)
    exact deficit_of_weighted_bound hj hp hh
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith : d-t ≤ 0)).trans (by positivity)
end
end SSZ.V31
