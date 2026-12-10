import SSZPaperAll

/-! T08 Beweisversuch V04: Stabilität von `FieldUniformConvergence` unter
    Teilfolgenauswahl. Die T08-Konklusion fordert die uniforme Feldkonvergenz
    für die ausgewählte Teilfolge `(seq (index n))` mit den zugehörigen
    Verschiebungen `(shift (index n))`. Diese Reindexierung wird hier
    formal nachgewiesen: die Eigenschaft vererbt sich auf jede streng
    monotone Teilfolgenauswahl.
    Kategorie (a) im Dossier: neuer Teilbeweis.
    Bemerkung (dossierseitig, nicht formalisiert): uniforme a.e.-Konvergenz
    ist von den quadratischen und quartischen Distanzintegralen logisch
    UNABHAENGIG; jede der beiden T08-Konjunktionen traegt eigenstaendige
    analytische Last. -/

noncomputable section
open MeasureTheory Filter Real

namespace T08.V04

/-- Streng monotone Auswahlfunktionen auf ℕ sind punktweise oberhalb der
    Identität. -/
theorem strict_mono_id_le (index : ℕ → ℕ) (hmono : StrictMono index) :
    ∀ n, n ≤ index n :=
  StrictMono.id_le hmono

/-- `FieldUniformConvergence` vererbt sich auf Teilfolgen: ersetzt man die
    Folge und die Verschiebungen zugleich durch eine streng monotone
    Auswahlfunktion, bleibt die uniforme a.e.-Abschätzung erhalten.
    Genau diese Gestalt hat die vierte T08-Konjunktion. -/
theorem fieldUniformConvergence_subsequence
    (seq : ℕ → SSZPaper.Analytic.SegmentProfile)
    (y : SSZPaper.Analytic.SegmentProfile)
    (shift : ℕ → SSZPaper.Analytic.Space)
    (index : ℕ → ℕ) (hmono : StrictMono index)
    (h : SSZPaper.Analytic.FieldUniformConvergence seq y shift) :
    SSZPaper.Analytic.FieldUniformConvergence
      (fun n => seq (index n)) y (fun n => shift (index n)) := by
  intro eps heps
  obtain ⟨N, hN⟩ := h eps heps
  refine ⟨N, fun n hn => hN (index n) ?_⟩
  have h1 : N ≤ index N := strict_mono_id_le index hmono N
  rcases lt_or_eq_of_le hn with hlt | heq
  · exact le_trans h1 (le_of_lt (hmono hlt))
  · exact heq ▸ h1

/-- Spezialfall der Zielgestalt: mit der Identitätsauswahl passiert nichts. -/
theorem fieldUniformConvergence_id
    (seq : ℕ → SSZPaper.Analytic.SegmentProfile)
    (y : SSZPaper.Analytic.SegmentProfile)
    (shift : ℕ → SSZPaper.Analytic.Space)
    (h : SSZPaper.Analytic.FieldUniformConvergence seq y shift) :
    SSZPaper.Analytic.FieldUniformConvergence
      (fun n => seq n) y (fun n => shift n) := h

/-- Die uniforme Abschätzung ist aufwärts monoton in eps: gilt sie für ein
    eps > 0, gilt sie für jedes größere eps' mit derselben Schwelle N. -/
theorem fieldUniformConvergence_le_eps
    (seq : ℕ → SSZPaper.Analytic.SegmentProfile)
    (y : SSZPaper.Analytic.SegmentProfile)
    (shift : ℕ → SSZPaper.Analytic.Space)
    (h : SSZPaper.Analytic.FieldUniformConvergence seq y shift) :
    ∀ eps > 0, ∀ eps' ≥ eps, ∃ N : ℕ, ∀ n ≥ N,
      ∀ᵐ x ∂volume, |(seq n).y (x+shift n)-y.y x| ≤ eps' := by
  intro eps heps eps' heps'
  obtain ⟨N, hN⟩ := h eps heps
  exact ⟨N, fun n hn => (hN n hn).mono fun x hx => le_trans hx heps'⟩

end T08.V04

#print axioms T08.V04.strict_mono_id_le
#print axioms T08.V04.fieldUniformConvergence_subsequence
#print axioms T08.V04.fieldUniformConvergence_id
#print axioms T08.V04.fieldUniformConvergence_le_eps
