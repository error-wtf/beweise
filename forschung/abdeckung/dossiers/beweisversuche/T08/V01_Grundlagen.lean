import SSZPaperAll

/-! T08 Beweisversuch V01: Ordnungstheoretische und numerische Grundbausteine
    für `QuarticCompactnessTarget`.
    Alle Aussagen sind neue Teilbeweise (Kategorie (a) im Dossier): sie stehen
    in keinem der Typlisten-Sätze. Keine Zusatzvoraussetzung in den
    zielformelnahen Aussagen; Hilfsaussagen tragen ihre Voraussetzungen offen. -/

noncomputable section
open MeasureTheory Filter Real

namespace T08.V01

open SSZPaper

/-- Jede Minimierungsfolge trägt bereits einen Infimumszeugen. -/
theorem minimizing_sequence_gives_witness {X : Type*} (E : X → ℝ) (e : ℝ)
    (seq : ℕ → X) (h : SSZPaper.Analytic.MinimizingSequence E e seq) :
    SSZPaper.InfimumWitness E e := h.1

/-- Zwei Werte, für die es jeweils Minimierungsfolgen gibt, stimmen überein:
    der Parameter `e` in `QuarticCompactnessTarget` ist pro Ladung eindeutig
    bestimmt (der Quantor `∀ e` ist außerhalb dieses Werts leer). -/
theorem minimizing_sequence_value_unique {X : Type*} (E : X → ℝ) (e d : ℝ)
    (seq seq' : ℕ → X)
    (he : SSZPaper.Analytic.MinimizingSequence E e seq)
    (hd : SSZPaper.Analytic.MinimizingSequence E d seq') :
    e = d :=
  infimum_witness_unique E e d he.1 hd.1

/-- Eine Minimierungsfolge bleibt Minimierungsfolge unter jeder streng
    monotonen Teilfolgenauswahl mit demselben Wert `e`.
    Genau solche Teilfolgen fordert T08 in der Konklusion. -/
theorem minimizing_sequence_subsequence {X : Type*} (E : X → ℝ) (e : ℝ)
    (seq : ℕ → X) (index : ℕ → ℕ) (hmono : StrictMono index)
    (h : SSZPaper.Analytic.MinimizingSequence E e seq) :
    SSZPaper.Analytic.MinimizingSequence E e (fun n => seq (index n)) := by
  refine ⟨h.1, ?_⟩
  exact h.2.comp hmono.tendsto_atTop

/-- Minimierungsfolgen liegen schließlich beliebig nahe am Infimumswert. -/
theorem minimizing_sequence_eventually_close {X : Type*} (E : X → ℝ) (e : ℝ)
    (seq : ℕ → X) (h : SSZPaper.Analytic.MinimizingSequence E e seq) :
    ∀ eps > 0, ∃ N : ℕ, ∀ n ≥ N, E (seq n) < e + eps := by
  obtain ⟨hin, hT⟩ := h
  intro eps heps
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hT eps heps
  refine ⟨N, fun n hn => ?_⟩
  have hd := hN n hn
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hin.1 (seq n)))] at hd
  linarith

/-- Das quartische Funktional ist nichtnegativ (für alle reellen Q). -/
theorem quartic_functional_nonnegative (p : SSZPaper.Analytic.Parameters) (Q : ℝ)
    (u : SSZPaper.Analytic.QuarticDomain p) :
    0 ≤ SSZPaper.Analytic.quarticFunctional p Q u := by
  have hJ := u.2.1.2.1
  have hK : 0 ≤ Q^2/(4*SSZPaper.Analytic.weightedNorm u.1.1 u.1.2) :=
    div_nonneg (sq_nonneg Q) (by linarith)
  have hT := SSZPaper.Analytic.matterT_nonnegative u.1.1
  have hV := SSZPaper.Analytic.weightedV_nonnegative p u.1.1 u.1.2
  have hW2 := SSZPaper.Analytic.W2_nonnegative p u.1.2
  have hW4 := SSZPaper.Analytic.W4_nonnegative p u.1.2
  show 0 ≤ Q^2/(4*SSZPaper.Analytic.weightedNorm u.1.1 u.1.2)
    + SSZPaper.Analytic.matterT u.1.1
    + SSZPaper.Analytic.weightedV p u.1.1 u.1.2
    + SSZPaper.Analytic.W2 p u.1.2 + SSZPaper.Analytic.W4 p u.1.2
  linarith

/-- Das quartische Funktional ist für Q ≠ 0 strikt positiv; insbesondere
    für alle Ladungen 0 < Q < Q0 des Ziels. -/
theorem quartic_functional_strict_positive (p : SSZPaper.Analytic.Parameters)
    (Q : ℝ) (hQ : Q ≠ 0) (u : SSZPaper.Analytic.QuarticDomain p) :
    0 < SSZPaper.Analytic.quarticFunctional p Q u := by
  have hJ := u.2.1.2.1
  have hK : 0 < Q^2/(4*SSZPaper.Analytic.weightedNorm u.1.1 u.1.2) :=
    div_pos (sq_pos_of_ne_zero hQ) (by linarith)
  have hT := SSZPaper.Analytic.matterT_nonnegative u.1.1
  have hV := SSZPaper.Analytic.weightedV_nonnegative p u.1.1 u.1.2
  have hW2 := SSZPaper.Analytic.W2_nonnegative p u.1.2
  have hW4 := SSZPaper.Analytic.W4_nonnegative p u.1.2
  show 0 < Q^2/(4*SSZPaper.Analytic.weightedNorm u.1.1 u.1.2)
    + SSZPaper.Analytic.matterT u.1.1
    + SSZPaper.Analytic.weightedV p u.1.1 u.1.2
    + SSZPaper.Analytic.W2 p u.1.2 + SSZPaper.Analytic.W4 p u.1.2
  linarith

/-- Der Infimumswert eines strikt positiven Funktionals ist nichtnegativ.
    Für T08: der Parameter `e` genügt stets `0 ≤ e`. -/
theorem infimum_nonneg_of_strictly_positive {X : Type*} (E : X → ℝ)
    (e : ℝ) (hpos : ∀ x, 0 < E x) (h : SSZPaper.InfimumWitness E e) : 0 ≤ e := by
  by_contra hn
  have hn' : e < 0 := lt_of_not_ge hn
  obtain ⟨x, hx⟩ := h.2 (-e/2) (by linarith)
  linarith [hpos x]

/-- Kombination: der Wert `e` einer Minimierungsfolge des quartischen
    Funktionals bei Ladung Q ≠ 0 ist nichtnegativ. -/
theorem minimizing_value_nonneg (p : SSZPaper.Analytic.Parameters)
    (Q : ℝ) (hQ : Q ≠ 0) (e : ℝ) (seq : ℕ → SSZPaper.Analytic.QuarticDomain p)
    (h : SSZPaper.Analytic.MinimizingSequence (SSZPaper.Analytic.quarticFunctional p Q) e seq) :
    0 ≤ e := by
  refine infimum_nonneg_of_strictly_positive _ e ?_ h.1
  intro u
  exact quartic_functional_strict_positive p Q hQ u

/-- Der quartische Bereich ist nichtleer, sobald der flache Bereich es ist:
    das Vakuumprofil ist quartisch zulässig (Erbstück aus flatToQuartic). -/
theorem quartic_domain_nonempty_of_flat (p : SSZPaper.Analytic.Parameters)
    (h : Nonempty (SSZPaper.Analytic.FlatDomain p)) :
    Nonempty (SSZPaper.Analytic.QuarticDomain p) := by
  obtain ⟨f⟩ := h
  exact ⟨SSZPaper.Analytic.flatToQuartic p f⟩

end T08.V01

#print axioms T08.V01.minimizing_sequence_gives_witness
#print axioms T08.V01.minimizing_sequence_value_unique
#print axioms T08.V01.minimizing_sequence_subsequence
#print axioms T08.V01.minimizing_sequence_eventually_close
#print axioms T08.V01.quartic_functional_nonnegative
#print axioms T08.V01.quartic_functional_strict_positive
#print axioms T08.V01.infimum_nonneg_of_strictly_positive
#print axioms T08.V01.minimizing_value_nonneg
#print axioms T08.V01.quartic_domain_nonempty_of_flat
