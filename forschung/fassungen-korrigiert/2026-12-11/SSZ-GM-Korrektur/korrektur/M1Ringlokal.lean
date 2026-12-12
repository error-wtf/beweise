import korrektur.M1Nichtdiffusion
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology
noncomputable section
namespace SSZ.M1


theorem ring_local_six (R : ℝ) (y : Space → ℝ) :
    (∫ x, |(Ring R).indicator y x|^6) = ∫ x in Ring R, |y x|^6 := by
  rw [← integral_indicator (ring_measurable R)]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ Ring R <;> simp [h]

theorem ring_local_quad {R C : ℝ} (hR : 0 < R) (hC : 0 < C) (y d : Space → ℝ)
    (hy : MemLp y 6 volume) (hd : AEStronglyMeasurable d volume)
    (hi : Integrable (fun z => |d z| ^ 3) volume)
    (hb : ∀ᵐ z ∂volume, z ∈ Ring R → |d z| ≤ C / R) :
    ∫ z in Ring R, |y z| ^ 2 * |d z| ^ 2 ∂volume ≤
      16 * C ^ 2 * (∫ z in Ring R, |y z| ^ 6 ∂volume) ^ ((1 : ℝ) / 3) := by
  have hm := MemLp.indicator (ring_measurable R).nullMeasurableSet hy
  have h6 := integrable_pow_six_of_memLp_six hm
  have h := ring_cut_quad hR hC _ d hm hd (by simpa only [Even.pow_abs (by decide : Even 6)] using h6) hi hb
  rw [ring_local_six] at h
  refine le_trans (le_of_eq ?_) h
  apply setIntegral_congr_fun (ring_measurable R)
  intro x hx
  simp [hx]

theorem ring_local_quart {R C : ℝ} (hR : 0 < R) (hC : 0 < C) (y d : Space → ℝ)
    (hy : MemLp y 6 volume) (hd : AEStronglyMeasurable d volume)
    (hi : Integrable (fun z => |d z| ^ 12) volume)
    (hb : ∀ᵐ z ∂volume, z ∈ Ring R → |d z| ≤ C / R) :
    ∫ z in Ring R, |y z| ^ 4 * |d z| ^ 4 ∂volume ≤
      4 * C ^ 4 / R ^ 3 * (∫ z in Ring R, |y z| ^ 6 ∂volume) ^ ((2 : ℝ) / 3) := by
  have hm := MemLp.indicator (ring_measurable R).nullMeasurableSet hy
  have h6 := integrable_pow_six_of_memLp_six hm
  have h := ring_cut_quart hR hC _ d hm hd (by simpa only [Even.pow_abs (by decide : Even 6)] using h6) hi hb
  rw [ring_local_six] at h
  refine le_trans (le_of_eq ?_) h
  apply setIntegral_congr_fun (ring_measurable R)
  intro x hx
  simp [hx]
end SSZ.M1
#print axioms SSZ.M1.ring_local_six
#print axioms SSZ.M1.ring_local_quad
#print axioms SSZ.M1.ring_local_quart
