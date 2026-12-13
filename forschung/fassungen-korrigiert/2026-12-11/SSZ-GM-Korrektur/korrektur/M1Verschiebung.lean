import korrektur.M1Entfernung
import korrektur.M1H1

/-! Translation invariance of the Lebesgue measure on `Space = Fin 3 → ℝ`.

    This is the foundation for the Lions/concentration-compactness argument that the
    open targets T01/T03/T04/T05/T07/T08/T09 reduce to. All identities are exact
    equalities of real Bochner integrals; no `sorry`, no new axioms. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set SSZPaper.Korrektur.Analytic
open scoped Topology BigOperators

namespace SSZ.M1

/-- Translation invariance of the Lebesgue measure: `∫ x, F (x + a) = ∫ x, F x`. -/
theorem integral_comp_add_right {F : Space → ℝ} (a : Space) (_hF : Integrable F) :
    ∫ x, F (x + a) ∂volume = ∫ x, F x ∂volume :=
  (measurePreserving_add_right volume a).integral_comp (measurableEmbedding_addRight a) F

/-- Same for the reversed translation `x ↦ F (x - a)`. -/
theorem integral_comp_sub_right {F : Space → ℝ} (a : Space) (_hF : Integrable F) :
    ∫ x, F (x - a) ∂volume = ∫ x, F x ∂volume :=
  (measurePreserving_sub_right volume a).integral_comp (measurableEmbedding_subRight a) F

/-- Integrability is preserved under translation. -/
theorem integrable_comp_add_right {F : Space → ℝ} (a : Space) (hF : Integrable F) :
    Integrable (fun x => F (x + a)) :=
  (measurePreserving_add_right volume a).integrable_comp_of_integrable hF

/-- Integrability is preserved under the reversed translation. -/
theorem integrable_comp_sub_right {F : Space → ℝ} (a : Space) (hF : Integrable F) :
    Integrable (fun x => F (x - a)) :=
  (measurePreserving_sub_right volume a).integrable_comp_of_integrable hF

/-- `L^p` membership is preserved under translation. -/
theorem memLp_comp_add_right {F : Space → ℝ} {p : ENNReal} (a : Space)
    (hF : MemLp F p volume) : MemLp (fun x => F (x + a)) p volume :=
  hF.comp_measurePreserving (measurePreserving_add_right volume a)

/-- `L^p` membership is preserved under the reversed translation. -/
theorem memLp_comp_sub_right {F : Space → ℝ} {p : ENNReal} (a : Space)
    (hF : MemLp F p volume) : MemLp (fun x => F (x - a)) p volume :=
  hF.comp_measurePreserving (measurePreserving_sub_right volume a)

end SSZ.M1

#print axioms SSZ.M1.integral_comp_add_right
#print axioms SSZ.M1.integral_comp_sub_right
#print axioms SSZ.M1.integrable_comp_add_right
#print axioms SSZ.M1.integrable_comp_sub_right
#print axioms SSZ.M1.memLp_comp_add_right
#print axioms SSZ.M1.memLp_comp_sub_right
