import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

open Complex MeasureTheory Set

namespace RHResearch

/-- The actual weighted ramp, on the part of its support above the threshold.
The integrability conjunct prevents a totalized-integral false positive. -/
theorem mellinRamp {a : ℝ} (ha : 0 < a) {s : ℂ} (hs : 1 < s.re) :
    let f := fun x : ℝ => ((x : ℂ) / (a : ℂ) - 1) * (x : ℂ) ^ (-s - 1)
    IntegrableOn f (Ioi a) ∧
      (∫ x in Ioi a, f x) = (a : ℂ) ^ (-s) / (s * (s - 1)) := by
  dsimp only
  have ha0 : (a : ℂ) ≠ 0 := ofReal_ne_zero.mpr ha.ne'
  have hs0 : s ≠ 0 := by
    intro h
    rw [h, zero_re] at hs
    norm_num at hs
  have hs1 : s - 1 ≠ 0 := by
    intro h
    have e := congrArg Complex.re h
    simp at e
    linarith
  have h₁ : (-s).re < -1 := by rw [neg_re]; linarith
  have h₂ : (-s - 1).re < -1 := by rw [sub_re, neg_re, one_re]; linarith
  have i₁ := (integrableOn_Ioi_cpow_of_lt h₁ ha).const_mul ((a : ℂ)⁻¹)
  have i₂ := integrableOn_Ioi_cpow_of_lt h₂ ha
  have eqOn : ∀ x ∈ Ioi a, ((x : ℂ) / (a : ℂ) - 1) * (x : ℂ)^(-s-1) =
      (a : ℂ)⁻¹ * (x : ℂ)^(-s) - (x : ℂ)^(-s-1) := by
    intro x hx
    have hx0 : (x : ℂ) ≠ 0 := ofReal_ne_zero.mpr (ha.trans hx).ne'
    have hp : (x : ℂ) * (x : ℂ)^(-s-1) = (x : ℂ)^(-s) := by
      calc
        _ = (x : ℂ) ^ (1 : ℂ) * (x : ℂ)^(-s-1) := by rw [cpow_one]
        _ = (x : ℂ) ^ ((1 : ℂ) + (-s-1)) := (cpow_add _ _ hx0).symm
        _ = (x : ℂ)^(-s) := by congr 1; ring
    rw [sub_mul, one_mul, div_eq_mul_inv, mul_comm (x : ℂ), mul_assoc, hp]
  refine ⟨(integrableOn_congr_fun eqOn measurableSet_Ioi).mpr (i₁.sub i₂), ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi eqOn, integral_sub i₁ i₂,
    integral_const_mul, integral_Ioi_cpow_of_lt h₁ ha, integral_Ioi_cpow_of_lt h₂ ha]
  rw [show -s - 1 + 1 = -s by ring, cpow_add _ _ ha0, cpow_one]
  have hm : -s + 1 ≠ 0 := by
    rw [show -s + 1 = -(s - 1) by ring]
    exact neg_ne_zero.mpr hs1
  field_simp [ha0, hs0, hs1, hm]
  ring

#print axioms mellinRamp

end RHResearch
