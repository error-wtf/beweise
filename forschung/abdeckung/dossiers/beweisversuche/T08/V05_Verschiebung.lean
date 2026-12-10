import SSZPaperAll

/-! T08 Beweisversuch V05: Verschiebungs-Urlehren.
    Der T08-Schlussteil vergleicht verschobene Profile mit einem Grenzprofil;
    der standardmäßige Konzentration-Kompaktheits-Weg benutzt überall
    Translationinvarianz des Lebesgue-Maßes. Hier werden die formalen
    Grundsteine gelegt: das Integral unter Translation ist invariant,
    Integrabilität bleibt erhalten, und jeder einzelne Integralbaustein des
    quartischen Funktionals (gewichtete Norm, gewichtetes Potential,
    Materie-Gradient, Feld-Gradient, quartischer Feldterm) ist
    translationsinvariant. Kategorie (a): neue Teilbeweise.
    Die Konstruktion verschobener Profile mit ihren MemLp-Nachweisen und
    schwachen Gradienten bleibt V06 vorbehalten. -/

noncomputable section
open MeasureTheory Filter Real

namespace T08.V05

abbrev Sp := SSZPaper.Analytic.Space

/-- Urlemma: das Lebesgue-Integral auf `Fin 3 → ℝ` ist invariant unter
    Translation. -/
theorem integral_shift_eq (g : Sp → ℝ) (a : Sp) :
    (∫ x, g (x + a) ∂volume) = ∫ x, g x ∂volume :=
  integral_add_right_eq_self g a

/-- Urlemma: Integrabilität bleibt unter Translation erhalten. -/
theorem integrable_shift {g : Sp → ℝ} (hg : Integrable g volume) (a : Sp) :
    Integrable (fun x => g (x + a)) volume :=
  Integrable.comp_add_right hg a

/-- Baustein 1: die gewichtete Ladungsnorm ist translationsinvariant. -/
theorem weightedNorm_shift (f : SSZPaper.Analytic.MatterProfile)
    (y : SSZPaper.Analytic.SegmentProfile) (a : Sp) :
    (∫ x, Real.exp (-4*y.y (x+a)) * SSZPaper.Analytic.density f (x+a) ∂volume)
      = SSZPaper.Analytic.weightedNorm f y :=
  integral_shift_eq (fun t => Real.exp (-4*y.y t) * SSZPaper.Analytic.density f t) a

/-- Baustein 2: das gewichtete Potentialintegral ist translationsinvariant. -/
theorem weightedV_shift (p : SSZPaper.Analytic.Parameters)
    (f : SSZPaper.Analytic.MatterProfile)
    (y : SSZPaper.Analytic.SegmentProfile) (a : Sp) :
    (∫ x, Real.exp (-2*y.y (x+a)) *
        SSZPaper.Analytic.potential p (SSZPaper.Analytic.density f (x+a)) ∂volume)
      = SSZPaper.Analytic.weightedV p f y :=
  integral_shift_eq (fun t => Real.exp (-2*y.y t) *
    SSZPaper.Analytic.potential p (SSZPaper.Analytic.density f t)) a

/-- Baustein 3: das Materie-Gradientintegral ist translationsinvariant. -/
theorem matterGradientSq_shift (f : SSZPaper.Analytic.MatterProfile) (a : Sp) :
    (∫ x, SSZPaper.Analytic.matterGradientSq f (x+a) ∂volume)
      = SSZPaper.Analytic.matterT f :=
  integral_shift_eq (SSZPaper.Analytic.matterGradientSq f) a

/-- Baustein 4: das Feld-Gradientintegral ist translationsinvariant. -/
theorem fieldGradientSq_shift (y : SSZPaper.Analytic.SegmentProfile) (a : Sp) :
    (∫ x, SSZPaper.Analytic.fieldGradientSq y (x+a) ∂volume)
      = ∫ x, SSZPaper.Analytic.fieldGradientSq y x ∂volume :=
  integral_shift_eq (SSZPaper.Analytic.fieldGradientSq y) a

/-- Baustein 5: das quartische Feldintegral ist translationsinvariant. -/
theorem fieldGradientFourth_shift (y : SSZPaper.Analytic.SegmentProfile) (a : Sp) :
    (∫ x, Real.exp (2*y.y (x+a)) * (SSZPaper.Analytic.fieldGradientSq y (x+a))^2
        ∂volume)
      = ∫ x, Real.exp (2*y.y x) * (SSZPaper.Analytic.fieldGradientSq y x)^2
        ∂volume :=
  integral_shift_eq (fun t => Real.exp (2*y.y t) *
    (SSZPaper.Analytic.fieldGradientSq y t)^2) a

/-- Konsequenz für W2: der Nennerform ist invariant, wenn Feld und Norm
    gemeinsam verschoben werden. -/
theorem W2_shift_integrand (p : SSZPaper.Analytic.Parameters)
    (y : SSZPaper.Analytic.SegmentProfile) (a : Sp) :
    ((∫ x, SSZPaper.Analytic.fieldGradientSq y (x+a) ∂volume)/(8*Real.pi*p.G))
      = SSZPaper.Analytic.W2 p y := by
  rw [fieldGradientSq_shift]
  rfl

/-- Konsequenz für W4: der quartische Feldterm ist invariant. -/
theorem W4_shift_integrand (p : SSZPaper.Analytic.Parameters)
    (y : SSZPaper.Analytic.SegmentProfile) (a : Sp) :
    (p.ell^2/(8*Real.pi*p.G)) *
      (∫ x, Real.exp (2*y.y (x+a)) *
        (SSZPaper.Analytic.fieldGradientSq y (x+a))^2 ∂volume)
      = SSZPaper.Analytic.W4 p y := by
  rw [fieldGradientFourth_shift]
  rfl

end T08.V05

#print axioms T08.V05.integral_shift_eq
#print axioms T08.V05.integrable_shift
#print axioms T08.V05.weightedNorm_shift
#print axioms T08.V05.weightedV_shift
#print axioms T08.V05.matterGradientSq_shift
#print axioms T08.V05.fieldGradientSq_shift
#print axioms T08.V05.fieldGradientFourth_shift
#print axioms T08.V05.W2_shift_integrand
#print axioms T08.V05.W4_shift_integrand
