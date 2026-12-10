import SSZPaperAll

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace T05Verschiebung

open SSZPaper
open SSZPaper.Analytic

/-! Dossier T05 CapCompactnessTarget: Verschiebungsinvarianz.
    Alles hier ist neu gegenueber den Typlisten:
    (a) Schwache Gradienten sind unter Rechtsverschiebung stabil
        (schwache Kettenregel an der verschobenen Testfunktion).
    (b) Verschobene Segment- und Materieprofile sind wieder Profile
        (MemLp-Transfer entlang der maßerhaltenden Verschiebung).
    (c) Die Kappschranke -cap <= y <= 0 a.e. bleibt unter Verschiebung erhalten.
    (d) Die Gravitationsenergie ist unter gemeinsamer Verschiebung invariant.
    (e) Volle Invarianz von CapAdmissible unter gemeinsamer Verschiebung. -/

/-- Rechtsverschiebung erhaelt das Lebesgue-Maß auf `Fin 3 → ℝ`. -/
theorem shift_preserving (a : Space) :
    MeasurePreserving (fun x : Space => x + a) volume volume :=
  measurePreserving_add_right volume a

/-- Ein a.e.-Fakt laesst sich entlang der Verschiebung um `a` transportieren. -/
theorem eventually_shift {P : Space → Prop} (a : Space)
    (hP : ∀ᵐ u ∂volume, P u) : ∀ᵐ x ∂volume, P (x + a) := by
  have hten := Measure.tendsto_ae_map (μ := volume) (f := fun x : Space => x + a)
    (measurable_add_const a).aemeasurable
  rw [map_add_right_eq_self volume a] at hten
  exact hten hP

/-- Schwache Gradienten unter Rechtsverschiebung: die schwache Ableitung des
    verschobenen Feldes ist die verschobene schwache Ableitung. Beweis durch
    Einsetzen der verschobenen Testfunktion plus Kettenregel an `u ↦ u - a`. -/
theorem weakGradient_shift {F : Space → ℝ} {grad : Fin 3 → Space → ℝ}
    (h : WeakGradient F grad) (a : Space) :
    WeakGradient (fun x => F (x + a)) (fun i x => grad i (x + a)) := by
  intro i test htest hsup
  have hφc : ContDiff ℝ ⊤ (fun u => test (u - a)) :=
    htest.comp (contDiff_id.sub contDiff_const)
  have hφs : HasCompactSupport (fun u => test (u - a)) :=
    hsup.comp_homeomorph (Homeomorph.subRight a)
  have hfd : ∀ u : Space, fderiv ℝ (fun u => test (u - a)) u = fderiv ℝ test (u - a) := by
    intro u
    have h1 : HasFDerivAt (fun v : Space => v - a) (ContinuousLinearMap.id ℝ Space) u :=
      (hasFDerivAt_id u).sub_const a
    have h2 := ((htest.differentiable (by simp)) (u - a)).hasFDerivAt.comp u h1
    have h3 := h2.congr_fderiv (by rw [ContinuousLinearMap.comp_id])
    exact h3.fderiv
  have h0 := h i (fun u => test (u - a)) hφc hφs
  have hbeta : (∫ x, F (x + a) * (fderiv ℝ test x) (Pi.single i (1 : ℝ)))
      = (∫ x, (fun u => F u * (fderiv ℝ test (u - a)) (Pi.single i (1 : ℝ))) (x + a)) := by
    congr 1
    funext x
    simp
  have eL : (∫ x, F (x + a) * (fderiv ℝ test x) (Pi.single i (1 : ℝ)))
      = (∫ x, F x * (fderiv ℝ (fun u => test (u - a)) x) (Pi.single i (1 : ℝ))) := by
    rw [hbeta,
      integral_add_right_eq_self
        (fun u => F u * (fderiv ℝ test (u - a)) (Pi.single i (1 : ℝ))) a]
    congr 1
    funext x
    rw [hfd x]
  have eR : (∫ x, grad i (x + a) * test x)
      = (∫ x, grad i x * test (x - a)) := by
    rw [← integral_add_right_eq_self (fun u => grad i u * test (u - a)) a]
    simp
  rw [eL, eR]
  exact h0

/-- Verschobenes Segmentprofil: wieder ein Segmentprofil. -/
def shiftSegment (y : SegmentProfile) (a : Space) : SegmentProfile where
  y := fun x => y.y (x + a)
  grad := fun i x => y.grad i (x + a)
  yL6 := y.yL6.comp_measurePreserving (shift_preserving a)
  gradL2 := fun i => (y.gradL2 i).comp_measurePreserving (shift_preserving a)
  weak := weakGradient_shift y.weak a

/-- Verschobenes Materieprofil: wieder ein Materieprofil. -/
def shiftMatter (f : MatterProfile) (a : Space) : MatterProfile where
  re :=
    { f := fun x => f.re.f (x + a)
      grad := fun i x => f.re.grad i (x + a)
      fL2 := f.re.fL2.comp_measurePreserving (shift_preserving a)
      gradL2 := fun i => (f.re.gradL2 i).comp_measurePreserving (shift_preserving a)
      weak := weakGradient_shift f.re.weak a }
  im :=
    { f := fun x => f.im.f (x + a)
      grad := fun i x => f.im.grad i (x + a)
      fL2 := f.im.fL2.comp_measurePreserving (shift_preserving a)
      gradL2 := fun i => (f.im.gradL2 i).comp_measurePreserving (shift_preserving a)
      weak := weakGradient_shift f.im.weak a }

/-- Verschiebung erhaelt Integrabilitaet. -/
theorem integrable_comp_shift (g : Space → ℝ) (a : Space) (hg : Integrable g volume) :
    Integrable (fun x => g (x + a)) volume :=
  (MeasurePreserving.integrable_comp (shift_preserving a) hg.aestronglyMeasurable).mpr hg

/-- Die Kappschranke bleibt unter Verschiebung erhalten. -/
theorem capBound_shift (y : SegmentProfile) (cap : ℝ) (a : Space)
    (h : ∀ᵐ x ∂volume, -cap ≤ y.y x ∧ y.y x ≤ 0) :
    ∀ᵐ x ∂volume, -cap ≤ (shiftSegment y a).y x ∧ (shiftSegment y a).y x ≤ 0 :=
  eventually_shift a h

/-- Die gewichtete Norm ist unter gemeinsamer Verschiebung invariant. -/
theorem weightedNorm_shift (f : MatterProfile) (y : SegmentProfile) (a : Space) :
    weightedNorm (shiftMatter f a) (shiftSegment y a) = weightedNorm f y :=
  integral_add_right_eq_self (fun u => Real.exp (-4 * y.y u) * density f u) a

/-- Das gewichtete Potentialintegral ist invariant. -/
theorem weightedV_shift (p : Parameters) (f : MatterProfile) (y : SegmentProfile) (a : Space) :
    weightedV p (shiftMatter f a) (shiftSegment y a) = weightedV p f y :=
  integral_add_right_eq_self (fun u => Real.exp (-2 * y.y u) * potential p (density f u)) a

/-- Der Materie-Gradiententerm ist invariant. -/
theorem matterT_shift (f : MatterProfile) (a : Space) :
    matterT (shiftMatter f a) = matterT f :=
  integral_add_right_eq_self (matterGradientSq f) a

/-- Der quadratische Feldterm W2 ist invariant. -/
theorem W2_shift (p : Parameters) (y : SegmentProfile) (a : Space) :
    W2 p (shiftSegment y a) = W2 p y := by
  unfold W2
  congr 1
  exact integral_add_right_eq_self (fieldGradientSq y) a

/-- Die Gravitationsenergie ist unter gemeinsamer Verschiebung invariant.
    Das ist der Grund, weshalb in T05 nur Translationen als Entartung auftreten. -/
theorem gravityEnergy_shift (p : Parameters) (Q : ℝ) (a : Space)
    (f : MatterProfile) (y : SegmentProfile) :
    gravityEnergy p Q (shiftMatter f a) (shiftSegment y a) = gravityEnergy p Q f y := by
  unfold gravityEnergy
  rw [weightedNorm_shift, matterT_shift, weightedV_shift, W2_shift]

/-- Volle Verschiebungsinvarianz der Kapadmissibilitaet. -/
theorem capAdmissible_shift (p : Parameters) (cap : ℝ) (a : Space)
    (f : MatterProfile) (y : SegmentProfile) (h : CapAdmissible p cap f y) :
    CapAdmissible p cap (shiftMatter f a) (shiftSegment y a) := by
  obtain ⟨⟨⟨hpos, hd, ht, hv⟩, hwn, hi1, hi2, hi3⟩, hcap⟩ := h
  have hpos' : 0 < normSq (shiftMatter f a) := by
    rw [show normSq (shiftMatter f a) = normSq f from
      integral_add_right_eq_self (density f) a]
    exact hpos
  have hd' := integrable_comp_shift (density f) a hd
  have ht' := integrable_comp_shift (matterGradientSq f) a ht
  have hv' := integrable_comp_shift (fun u => potential p (density f u)) a hv
  have hwn' : 0 < weightedNorm (shiftMatter f a) (shiftSegment y a) := by
    rw [weightedNorm_shift]
    exact hwn
  have hi1' := integrable_comp_shift (fun u => Real.exp (-4 * y.y u) * density f u) a hi1
  have hi2' := integrable_comp_shift
    (fun u => Real.exp (-2 * y.y u) * potential p (density f u)) a hi2
  have hi3' := integrable_comp_shift (fieldGradientSq y) a hi3
  have hcap' := capBound_shift y cap a hcap
  exact ⟨⟨⟨hpos', hd', ht', hv'⟩, hwn', hi1', hi2', hi3'⟩, hcap'⟩

end T05Verschiebung

#print axioms T05Verschiebung.shift_preserving
#print axioms T05Verschiebung.eventually_shift
#print axioms T05Verschiebung.weakGradient_shift
#print axioms T05Verschiebung.shiftSegment
#print axioms T05Verschiebung.shiftMatter
#print axioms T05Verschiebung.integrable_comp_shift
#print axioms T05Verschiebung.capBound_shift
#print axioms T05Verschiebung.weightedNorm_shift
#print axioms T05Verschiebung.weightedV_shift
#print axioms T05Verschiebung.matterT_shift
#print axioms T05Verschiebung.W2_shift
#print axioms T05Verschiebung.gravityEnergy_shift
#print axioms T05Verschiebung.capAdmissible_shift
