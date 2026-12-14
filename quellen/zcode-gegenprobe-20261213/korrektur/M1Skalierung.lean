import korrektur.M1Grund

/-! Skalierungswerkzeug (Ebene B) für die Kollapsfamilie von T02 in der korrigierten Implementierung.
    Herleitung: M1/HERLEITUNGEN/M1_T02_Kollaps.md, Abschnitt 1.
    Inhalt: Streckung x ↦ R⁻¹ • x wirkt auf Integrale (Faktor R³), auf klassische partielle
    Ableitungen (Kettenregel, Faktor R⁻¹) und auf Träger; dazu Quadratsumme der partiellen Ableitungen. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Metric SSZPaper.Korrektur.Analytic
open scoped ContDiff Topology BigOperators

namespace SSZ.M1

/-- Der Raum R³ in Koordinaten hat die Dimension 3. -/
theorem finrank_space : Module.finrank ℝ Space = 3 := by simp

/-- Skalierungsregel für Integrale (Lebesgue-Maß ist das Haar-Maß): ∫ F(R⁻¹ • x) dx = R³ ∫ F(x) dx. -/
theorem integral_scale {R : ℝ} (hR : 0 < R) (F : Space → ℝ) :
    ∫ x, F (R⁻¹ • x) = R^3 * ∫ x, F x := by
  rw [Measure.integral_comp_inv_smul, finrank_space, abs_of_pos (pow_pos hR 3), smul_eq_mul]

/-- Kettenregel für die Streckung: partielle Ableitung von x ↦ h(c • x). -/
theorem partialD_comp_smul {h : Space → ℝ} (hh : ContDiff ℝ ∞ h) {c : ℝ} (i : Fin 3) (x : Space) :
    partialD (fun x => h (c • x)) i x = c * partialD h i (c • x) := by
  have hsc : HasFDerivAt (fun x : Space => c • x) (c • ContinuousLinearMap.id ℝ Space) x := by
    simpa using ((c • ContinuousLinearMap.id ℝ Space).hasFDerivAt (x := x))
  have hc := ((hh.differentiable (by simp) (c • x)).hasFDerivAt).comp x hsc
  have e1 : (fderiv ℝ h (c • x)).comp (c • ContinuousLinearMap.id ℝ Space)
      = c • fderiv ℝ h (c • x) := by
    ext v
    simp
  rw [e1] at hc
  have hc' : HasFDerivAt (fun x => h (c • x)) (c • fderiv ℝ h (c • x)) x :=
    hc.congr_of_eventuallyEq (f₁ := fun x => h (c • x)) (Filter.Eventually.of_forall fun y => rfl)
  simp only [partialD]
  rw [hc'.fderiv, smul_apply, smul_eq_mul]

/-- Produktregel für konstante Faktoren: partielle Ableitung von x ↦ a * u x. -/
theorem partialD_const_mul {u : Space → ℝ} (hu : ContDiff ℝ ∞ u) (a : ℝ) (i : Fin 3) (x : Space) :
    partialD (fun x => a * u x) i x = a * partialD u i x := by
  have h := ((hu.differentiable (by simp) x).hasFDerivAt.const_mul a)
  simp only [partialD]
  rw [h.fderiv, smul_apply, smul_eq_mul]

/-- Glatte gestreckte Funktion. -/
theorem contDiff_comp_smul {h : Space → ℝ} (hh : ContDiff ℝ ∞ h) (c : ℝ) :
    ContDiff ℝ ∞ (fun x => h (c • x)) := hh.comp (ContDiff.const_smul c contDiff_id)

/-- Gestreckte kompakt getragene Funktion ist wieder kompakt getragen. -/
theorem hasCompactSupport_comp_smul {h : Space → ℝ} (hs : HasCompactSupport h) {c : ℝ} (hc : c ≠ 0) :
    HasCompactSupport (fun x => h (c • x)) := by
  have hK : IsCompact ((fun z : Space => c⁻¹ • z) '' tsupport h) :=
    hs.isCompact.image (by fun_prop)
  refine HasCompactSupport.intro' (K := (fun z : Space => c⁻¹ • z) '' tsupport h) hK hK.isClosed ?_
  intro x hx
  refine image_eq_zero_of_notMem_tsupport (fun hmem => hx ⟨c • x, hmem, ?_⟩)
  simp [smul_smul, inv_mul_cancel₀ hc]

/-- Quadratsumme der klassischen partiellen Ableitungen (Dichte der Gradientenenergie). -/
def gradSq (h : Space → ℝ) : Space → ℝ := fun x => ∑ i, (partialD h i x)^2

theorem gradSq_nonneg (h : Space → ℝ) (x : Space) : 0 ≤ gradSq h x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Streckung der Gradientenenergiedichte: |D(h(c • x))|² = c² |Dh(cx)|². -/
theorem gradSq_comp_smul {h : Space → ℝ} (hh : ContDiff ℝ ∞ h) {c : ℝ} (x : Space) :
    gradSq (fun x => h (c • x)) x = c^2 * gradSq h (c • x) := by
  simp only [gradSq, partialD_comp_smul hh, mul_pow, Finset.mul_sum]

/-- Konstanter Faktor in der Gradientenenergiedichte. -/
theorem gradSq_const_mul {u : Space → ℝ} (hu : ContDiff ℝ ∞ u) (a : ℝ) (x : Space) :
    gradSq (fun x => a * u x) x = a^2 * gradSq u x := by
  simp only [gradSq, partialD_const_mul hu, mul_pow, Finset.mul_sum]

theorem gradSq_integrable {h : Space → ℝ} (hh : ContDiff ℝ ∞ h) (hs : HasCompactSupport h) :
    Integrable (gradSq h) := by
  show Integrable (fun x => ∑ i, (partialD h i x)^2)
  simp only [← Finset.sum_apply]
  exact integrable_finsetSum' Finset.univ fun i _ =>
    integrable_sq_of_compact (partial_cont hh i) (partial_hasCompactSupport hs i)

/-- Gradientenenergie einer gestreckten Funktion: ∫|D(h(x/R))|² dx = R ∫|Dh|² dx. -/
theorem integral_gradSq_comp_smul {h : Space → ℝ} (hh : ContDiff ℝ ∞ h) {R : ℝ} (hR : 0 < R) :
    ∫ x, gradSq (fun x => h (R⁻¹ • x)) x = R * ∫ x, gradSq h x := by
  simp only [gradSq_comp_smul (c := R⁻¹) hh]
  rw [integral_const_mul, integral_scale hR (gradSq h)]
  have hR0 : R ≠ 0 := ne_of_gt hR
  field_simp

/-- L²-Masse einer gestreckten Funktion: ∫ h(x/R)² dx = R³ ∫ h² dx. -/
theorem integral_sq_comp_smul {h : Space → ℝ} {R : ℝ} (hR : 0 < R) :
    ∫ x, (h (R⁻¹ • x))^2 = R^3 * ∫ x, h x ^ 2 :=
  integral_scale hR (fun x => h x ^ 2)

end SSZ.M1

#print axioms SSZ.M1.finrank_space
#print axioms SSZ.M1.integral_scale
#print axioms SSZ.M1.partialD_comp_smul
#print axioms SSZ.M1.partialD_const_mul
#print axioms SSZ.M1.contDiff_comp_smul
#print axioms SSZ.M1.hasCompactSupport_comp_smul
#print axioms SSZ.M1.gradSq_comp_smul
#print axioms SSZ.M1.gradSq_const_mul
#print axioms SSZ.M1.gradSq_integrable
#print axioms SSZ.M1.integral_gradSq_comp_smul
#print axioms SSZ.M1.integral_sq_comp_smul
