import SSZPaperAll

set_option autoImplicit false

noncomputable section

open MeasureTheory

/-! T04 Beweisversuch 1: Grundeigenschaften von `matterDistanceSq`.
    Neuartige Teilbeweise (in den Typlisten nicht vorhanden):
      - matterDistanceSq ist nie negativ,
      - matterDistanceSq f f 0 = 0,
      - matterDistanceSq f g 0 = matterDistanceSq g f 0 (Symmetrie bei a = 0).
    Hinweis: `matterDistanceSq` ist das Quadrat des H^1-Abstands von
    `f ( · + a)` zu `g` (L^2-Anteil der Werte plus L^2-Anteil der
    Gradienten); es ist selbst kein Metrik-Abstand, sondern eine
    Quadratsumme. -/

namespace T04Beweisversuch

open SSZPaper.Analytic

theorem matterDistanceSq_nonneg (f g : MatterProfile) (a : Space) :
    0 ≤ matterDistanceSq f g a := by
  unfold matterDistanceSq
  refine add_nonneg ?_ ?_
  · exact integral_nonneg
      (fun x => add_nonneg (sq_nonneg _) (sq_nonneg _))
  · exact integral_nonneg
      (fun x => Finset.sum_nonneg fun i _ => add_nonneg (sq_nonneg _) (sq_nonneg _))

theorem matterDistanceSq_self_zero (f : MatterProfile) :
    matterDistanceSq f f 0 = 0 := by
  unfold matterDistanceSq
  have e1 : (fun x => (f.re.f (x + 0) - f.re.f x) ^ 2 +
      (f.im.f (x + 0) - f.im.f x) ^ 2) =ᵐ[volume] (fun _ => (0 : ℝ)) :=
    Filter.Eventually.of_forall (fun x => by ring)
  have e2 : (fun x => ∑ i : Fin 3, ((f.re.grad i (x + 0) - f.re.grad i x) ^ 2 +
      (f.im.grad i (x + 0) - f.im.grad i x) ^ 2)) =ᵐ[volume] (fun _ => (0 : ℝ)) :=
    Filter.Eventually.of_forall
      (fun x => Finset.sum_eq_zero fun i _ => by ring)
  rw [integral_congr_ae e1, integral_congr_ae e2]
  simp

theorem matterDistanceSq_symm_zero (f g : MatterProfile) :
    matterDistanceSq f g 0 = matterDistanceSq g f 0 := by
  unfold matterDistanceSq
  have e1 : (fun x => (f.re.f (x + 0) - g.re.f x) ^ 2 + (f.im.f (x + 0) - g.im.f x) ^ 2)
      =ᵐ[volume] (fun x => (g.re.f (x + 0) - f.re.f x) ^ 2 +
        (g.im.f (x + 0) - f.im.f x) ^ 2) :=
    Filter.Eventually.of_forall (fun x => by ring)
  have e2 : (fun x => ∑ i : Fin 3, ((f.re.grad i (x + 0) - g.re.grad i x) ^ 2 +
      (f.im.grad i (x + 0) - g.im.grad i x) ^ 2))
      =ᵐ[volume] (fun x => ∑ i : Fin 3, ((g.re.grad i (x + 0) - f.re.grad i x) ^ 2 +
        (g.im.grad i (x + 0) - f.im.grad i x) ^ 2)) :=
    Filter.Eventually.of_forall
      (fun x => Finset.sum_congr rfl fun i _ => by ring)
  rw [integral_congr_ae e1, integral_congr_ae e2]

end T04Beweisversuch

#print axioms T04Beweisversuch.matterDistanceSq_nonneg
#print axioms T04Beweisversuch.matterDistanceSq_self_zero
#print axioms T04Beweisversuch.matterDistanceSq_symm_zero
