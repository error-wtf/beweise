import korrektur.M1Felddifferenz
import korrektur.M1Kompaktheit
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology
noncomputable section
namespace SSZ.M1

theorem morrey_profile (u : SegmentProfile)
    (hu : Integrable (fun x => (fieldGradientSq u x)^2)) :
    ∀ᵐ x ∂volume, |u.y x|^3 ≤ morreyK * Real.sqrt (∫ z, fieldGradientSq u z) *
      Real.sqrt (∫ z, (fieldGradientSq u z)^2) := by
  have h6 : Integrable (fun x => |u.y x|^6) := by
    simpa only [Even.pow_abs (by decide : Even 6)] using integrable_pow_six_of_memLp_six u.yL6
  exact morreyMixed u.y u.grad u.yL6.aestronglyMeasurable
    (fun i => (u.gradL2 i).aestronglyMeasurable) h6 (integrable_fieldGradientSq u) hu u.weak

set_option maxHeartbeats 1000000 in
theorem morrey_shift_diff (y z : SegmentProfile) (a : Space)
    (hy : Integrable (fun x => (fieldGradientSq y x)^2))
    (hz : Integrable (fun x => (fieldGradientSq z x)^2)) :
    ∀ᵐ x ∂volume, |y.y (x+a) - z.y x|^3 ≤
      morreyK * Real.sqrt (fieldDistanceSq y z a) * Real.sqrt (fieldDistanceFourth y z a) := by
  have ha : Integrable (fun x => (fieldGradientSq (shiftSegment y a) x)^2) :=
    integrable_comp_add_right (F := fun x => (fieldGradientSq y x)^2) a hy
  exact morrey_profile (diffSegment (shiftSegment y a) z)
    (diff_four_integrable (shiftSegment y a) z ha hz)

theorem uniform_of_gradient_sq (u : ℕ → SegmentProfile) (z : SegmentProfile)
    (a : ℕ → Space) (B : ℝ)
    (hz : Integrable (fun x => (fieldGradientSq z x)^2))
    (hu : ∀ᶠ n in atTop, Integrable (fun x => (fieldGradientSq (u n) x)^2) ∧
      (∫ x, (fieldGradientSq (u n) x)^2) ≤ B)
    (hs : Tendsto (fun n => fieldDistanceSq (u n) z (a n)) atTop (𝓝 0)) :
    FieldUniformConvergence u z a := by
  let C := 8*(B + ∫ x, (fieldGradientSq z x)^2)
  have lim : Tendsto (fun n => morreyK * Real.sqrt (fieldDistanceSq (u n) z (a n)) *
      Real.sqrt C) atTop (𝓝 0) := by
    simpa using (hs.sqrt.const_mul morreyK).mul_const (Real.sqrt C)
  intro ε he
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hu.and (lim.eventually (gt_mem_nhds
    (show (0:ℝ) < ε^3 by positivity))))
  refine ⟨N,?_⟩
  intro n hn
  obtain ⟨⟨hi,hb⟩,hl⟩ := hN n hn
  have h4 : fieldDistanceFourth (u n) z (a n) ≤ C :=
    (distance_four_bound _ _ _ hi hz).trans (mul_le_mul_of_nonneg_left
      (add_le_add_left hb _) (by norm_num))
  have hk : 0 ≤ morreyK := by unfold morreyK; positivity
  filter_upwards [morrey_shift_diff (u n) z (a n) hi hz] with x hx
  have h := (hx.trans (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt h4) (mul_nonneg hk (Real.sqrt_nonneg _)))).trans (le_of_lt hl)
  exact le_of_not_gt fun hgt => (not_lt_of_ge h) (pow_lt_pow_left₀ hgt he.le (by decide))
end SSZ.M1
#print axioms SSZ.M1.morrey_profile
#print axioms SSZ.M1.morrey_shift_diff
#print axioms SSZ.M1.uniform_of_gradient_sq
