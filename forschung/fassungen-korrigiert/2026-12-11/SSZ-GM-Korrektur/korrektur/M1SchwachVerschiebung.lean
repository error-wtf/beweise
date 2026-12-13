import korrektur.M1Verschiebung

/-! Translation of the weak-gradient relation.

    If `g` is a weak gradient of `f`, then the translated field `x ↦ g (x + a)` is a
    weak gradient of the translated field `x ↦ f (x + a)`. This is the change of
    variables `y = x + a` (translation invariance of the Lebesgue measure) applied to
    the defining identity of `WeakGradient`. It is the key ingredient for showing that
    the energy functionals are translation invariant, and hence for the compactness
    targets that measure a translated profile against a fixed limit. No `sorry`, no new
    axioms. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Filter Set SSZPaper.Korrektur.Analytic
open scoped Topology BigOperators ContDiff

namespace SSZ.M1

/-- A compactly supported function translated by `+a` is again compactly supported. -/
theorem hasCompactSupport_comp_add_right {test : Space → ℝ} (a : Space)
    (hts : HasCompactSupport test) : HasCompactSupport (fun x => test (x + a)) := by
  have hK : IsCompact ((fun z : Space => z - a) '' tsupport test) :=
    hts.isCompact.image (by fun_prop)
  refine HasCompactSupport.intro' (K := (fun z : Space => z - a) '' tsupport test) hK hK.isClosed ?_
  intro x hx
  refine image_eq_zero_of_notMem_tsupport (fun hmem => hx ⟨x + a, hmem, ?_⟩)
  simp

/-- A compactly supported function translated by `-a` is again compactly supported. -/
theorem hasCompactSupport_comp_sub_right {test : Space → ℝ} (a : Space)
    (hts : HasCompactSupport test) : HasCompactSupport (fun x => test (x - a)) := by
  have hK : IsCompact ((fun z : Space => z + a) '' tsupport test) :=
    hts.isCompact.image (by fun_prop)
  refine HasCompactSupport.intro' (K := (fun z : Space => z + a) '' tsupport test) hK hK.isClosed ?_
  intro x hx
  refine image_eq_zero_of_notMem_tsupport (fun hmem => hx ⟨x - a, hmem, ?_⟩)
  simp

/-- The test function `x ↦ test (x + a)` is again `C^∞`. -/
theorem contDiff_comp_add_right {test : Space → ℝ} (a : Space)
    (ht : ContDiff ℝ ∞ test) : ContDiff ℝ ∞ (fun x => test (x + a)) :=
  ht.comp (contDiff_id.add contDiff_const)

/-- The test function `x ↦ test (x - a)` is again `C^∞`. -/
theorem contDiff_comp_sub_right {test : Space → ℝ} (a : Space)
    (ht : ContDiff ℝ ∞ test) : ContDiff ℝ ∞ (fun x => test (x - a)) :=
  ht.comp (contDiff_id.sub contDiff_const)

/-- Unconditional change of variables for a translation `x ↦ x + a`. The underlying
    Mathlib lemma `MeasurePreserving.integral_comp` carries no integrability hypothesis,
    so this holds for every `F` (both sides are `0` when `F` is not integrable). -/
theorem cv_add_right {F : Space → ℝ} (a : Space) :
    ∫ x, F (x + a) ∂volume = ∫ x, F x ∂volume :=
  (measurePreserving_add_right volume a).integral_comp (measurableEmbedding_addRight a) F

/-- Unconditional change of variables for a translation `x ↦ x - a`. -/
theorem cv_sub_right {F : Space → ℝ} (a : Space) :
    ∫ x, F (x - a) ∂volume = ∫ x, F x ∂volume :=
  (measurePreserving_sub_right volume a).integral_comp (measurableEmbedding_subRight a) F

/-- Chain rule for the fderiv of a translated test function:
    `fderiv ℝ (test ∘ (· - a)) x = fderiv ℝ test (x - a)`. -/
theorem fderiv_trans_sub {test : Space → ℝ} (a : Space) (ht : ContDiff ℝ ∞ test) (x : Space) :
    fderiv ℝ (fun y => test (y - a)) x = fderiv ℝ test (x - a) := by
  have hdiff : DifferentiableAt ℝ test (x - a) := (ht.differentiable (by simp)) (x - a)
  have hinner : HasFDerivAt (fun y : Space => y - a) (ContinuousLinearMap.id ℝ Space) x :=
    (hasFDerivAt_id x).sub_const a
  have h2 : HasFDerivAt (test ∘ fun y => y - a)
      ((fderiv ℝ test (x - a)).comp (ContinuousLinearMap.id ℝ Space)) x :=
    hdiff.hasFDerivAt.comp x hinner
  exact h2.congr_fderiv (by simp) |>.fderiv

/-- Chain rule for the fderiv of a translated test function:
    `fderiv ℝ (test ∘ (· + a)) x = fderiv ℝ test (x + a)`. -/
theorem fderiv_trans_add {test : Space → ℝ} (a : Space) (ht : ContDiff ℝ ∞ test) (x : Space) :
    fderiv ℝ (fun y => test (y + a)) x = fderiv ℝ test (x + a) := by
  have hdiff : DifferentiableAt ℝ test (x + a) := (ht.differentiable (by simp)) (x + a)
  have hinner : HasFDerivAt (fun y : Space => y + a) (ContinuousLinearMap.id ℝ Space) x :=
    (hasFDerivAt_id x).add_const a
  have h2 : HasFDerivAt (test ∘ fun y => y + a)
      ((fderiv ℝ test (x + a)).comp (ContinuousLinearMap.id ℝ Space)) x :=
    hdiff.hasFDerivAt.comp x hinner
  exact h2.congr_fderiv (by simp) |>.fderiv

/-- The weak-gradient relation is preserved under translation of both the field and its
    gradient: `WeakGradient f g` implies `WeakGradient (f ∘ (+a)) (g ∘ (+a))`. -/
theorem weakGradient_comp_add_right {f : Space → ℝ} {g : Fin 3 → Space → ℝ}
    (a : Space) (h : WeakGradient f g) :
    WeakGradient (fun x => f (x + a)) (fun i x => g i (x + a)) := by
  intro i test ht hts
  -- Apply the defining relation to the translated test function `x ↦ test (x - a)`.
  have htrans := h i (fun x => test (x - a))
    (contDiff_comp_sub_right a ht) (hasCompactSupport_comp_sub_right a hts)
  -- Change of variables `x ↦ x + a` in the first integral, then the fderiv chain rule:
  -- the integrand `f x * fderiv(test(·-a)) x` becomes `f (x+a) * fderiv test x`.
  have hL : (∫ x, f x * (fderiv ℝ (fun y => test (y - a)) x) (Pi.single i (1:ℝ)) ∂volume)
      = ∫ x, f (x + a) * (fderiv ℝ test x) (Pi.single i (1:ℝ)) ∂volume := by
    rw [← cv_add_right a]
    congr 1; ext x
    rw [fderiv_trans_sub a ht]
    simp
  -- Change of variables `x ↦ x + a` in the second integral.
  have hR : (∫ x, g i x * test (x - a) ∂volume)
      = ∫ x, g i (x + a) * test x ∂volume := by
    rw [← cv_add_right a]
    congr 1; ext x
    simp
  rw [hL, hR] at htrans
  exact htrans

end SSZ.M1

#print axioms SSZ.M1.weakGradient_comp_add_right
#print axioms SSZ.M1.hasCompactSupport_comp_add_right
#print axioms SSZ.M1.hasCompactSupport_comp_sub_right
#print axioms SSZ.M1.contDiff_comp_add_right
#print axioms SSZ.M1.contDiff_comp_sub_right
#print axioms SSZ.M1.cv_add_right
#print axioms SSZ.M1.cv_sub_right
#print axioms SSZ.M1.fderiv_trans_sub
#print axioms SSZ.M1.fderiv_trans_add