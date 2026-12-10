import SSZPaperAll

set_option autoImplicit false

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace T05Basis

open SSZPaper
open SSZPaper.Analytic

/-! Dossier T05 CapCompactnessTarget: kleine, eigenstaendige Teilbeweise,
    die nicht in den Typlisten stehen.
    (a) Nichtnegativitaet der beiden Distanzintegrale.
    (b) Abstrakter Minimiererschluss E x <= e -> GlobalMinimum.
    (c) T05 liefert die Minimiererexistenz an der echten Infimumstelle.
    (d) Eine minimizing sequence bestimmt e eindeutig. -/

/-- Die Feld-Distanz `fieldDistanceSq` ist nichtnegativ (Summe von Quadraten
    unter dem Integral). -/
theorem fieldDistanceSq_nonneg (y z : SegmentProfile) (a : Space) :
    0 ≤ fieldDistanceSq y z a := by
  unfold fieldDistanceSq
  apply integral_nonneg
  intro x
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

/-- Die Materie-Distanz `matterDistanceSq` ist nichtnegativ. -/
theorem matterDistanceSq_nonneg (f g : MatterProfile) (a : Space) :
    0 ≤ matterDistanceSq f g a := by
  unfold matterDistanceSq
  refine add_nonneg ?_ ?_
  · apply integral_nonneg
    intro x
    exact add_nonneg (sq_nonneg (f.re.f (x + a) - g.re.f x))
      (sq_nonneg (f.im.f (x + a) - g.im.f x))
  · apply integral_nonneg
    intro x
    exact Finset.sum_nonneg fun i _ =>
      add_nonneg (sq_nonneg (f.re.grad i (x + a) - g.re.grad i x))
        (sq_nonneg (f.im.grad i (x + a) - g.im.grad i x))

/-- Die im Ziel auftretende Summe beider Distanzen ist nichtnegativ. -/
theorem capCompactnessDistance_nonneg (p : Parameters) (cap : ℝ) (_Q : ℝ)
    (seq : ℕ → CapDomain p cap) (u : CapDomain p cap)
    (index : ℕ → ℕ) (shift : ℕ → Space) (n : ℕ) :
    0 ≤ matterDistanceSq (seq (index n)).1.1 u.1.1 (shift n)
      + fieldDistanceSq (seq (index n)).1.2 u.1.2 (shift n) :=
  add_nonneg (matterDistanceSq_nonneg _ _ _) (fieldDistanceSq_nonneg _ _ _)

/-- Abstrakter Minimiererschluss: Liegt `x` unter dem Infimum `e`, so ist
    `x` globaler Minimierer. Genau dieser Schritt wird im Kompaktheitsziel
    am Ende benoetigt, wenn die Energie der (Teil-)folge gegen `e` faellt. -/
theorem global_minimum_of_le_infimum {X : Type*} (E : X → ℝ) (e : ℝ) (x : X)
    (he : SSZPaper.InfimumWitness E e) (hx : E x ≤ e) : SSZPaper.GlobalMinimum E x :=
  fun z => le_trans hx (he.1 z)

/-- Das Kompaktheitsziel T05 impliziert an jeder Stelle `e`, an der eine
    minimizing sequence existiert (also genau am Infimum), die Existenz eines
    globalen Minimierers. Das ist der Existenzteil von T04, ohne den
    Konvergenzanteil. -/
theorem cap_minimum_from_compactness (p : Parameters) (cap Q e : ℝ)
    (hcap : 0 < cap) (hQ : 0 < Q)
    (hi : SSZPaper.InfimumWitness (capFunctional p cap Q) e)
    (hc : CapCompactnessTarget p) :
    ∃ u, SSZPaper.GlobalMinimum (capFunctional p cap Q) u := by
  obtain ⟨seq, hs⟩ := SSZPaper.minimizing_sequence_from_witness _ _ hi
  obtain ⟨u, _, _, _, hm, _⟩ := hc cap hcap Q hQ e seq hs
  exact ⟨u, hm⟩

/-- Eine minimizing sequence bestimmt den Wert `e` eindeutig: `e` ist der
    Infimumswert. -/
theorem minimizing_sequence_determines_e {X : Type*} (E : X → ℝ) (e d : ℝ)
    (seq seq' : ℕ → X) (he : MinimizingSequence E e seq)
    (hd : MinimizingSequence E d seq') :
    e = d :=
  SSZPaper.infimum_witness_unique E e d he.1 hd.1

end T05Basis

#print axioms T05Basis.fieldDistanceSq_nonneg
#print axioms T05Basis.matterDistanceSq_nonneg
#print axioms T05Basis.capCompactnessDistance_nonneg
#print axioms T05Basis.global_minimum_of_le_infimum
#print axioms T05Basis.cap_minimum_from_compactness
#print axioms T05Basis.minimizing_sequence_determines_e
