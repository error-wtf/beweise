import SSZPaperAll

set_option autoImplicit false

/-! T09 Beweisversuch V02 (Teilbeweise, Kategorie (a)):
    Strukturaussagen ueber `FinitePlateauTarget`. Alle Saetze zerlegen die
    Konjunktion des Ziels in ihre Bestandteile und zeigen:
      1. Eine totale Zeugfunktion ist durch p eindeutig bestimmt
         (punktweise via infimum_witness_unique).
      2. Die Plateau-Konstante EStar ist Zeuge am Schwellwert QStar.
      3. Unterhalb des Schwellwerts ist e Q ≤ EStar automatisch
         (Monotonie der Infima in Q) – die Zielkonjunktion (C) fuegt
         nur die Strenge hinzu.
      4. Der Ausschluss-Konjunktiv (E) ("kein Minimierer fuer Q > QStar")
         folgt bereits aus Konjunktiv (A) + Konjunktiv (D) mittels des
         Mittelpunktarguments und `concrete_plateau_no_minimum`.
      5. Das Paar (EStar, QStar) ist eindeutig bestimmt, sofern das Ziel
         ueberhaupt erfuellbar ist.
    Alle Hypothesen sind Konjunktivbestandteile des Ziels selbst;
    keine zusaetzlichen analytischen Voraussetzungen. -/

namespace T09V02

open SSZPaper SSZPaper.Analytic SSZPaper.Plateau

/-- Transfer der Zeugeigenschaft auf die `energy`-Form (Baukasten). -/
theorem zeug_energy (p : Parameters) (Q e : ℝ)
    (h : InfimumWitness (quarticFunctional p Q) e) :
    InfimumWitness (SSZPaper.Plateau.energy (J4 p) (H4 p) (Q^2)) e := by
  have hE : quarticFunctional p Q = SSZPaper.Plateau.energy (J4 p) (H4 p) (Q^2) :=
    funext (concrete_energy_identity p Q)
  rw [hE] at h
  exact h

/-- 1. Totale Zeugfunktionen sind punktweise eindeutig. -/
theorem zeugfunktion_eindeutig (p : Parameters) (e e' : ℝ → ℝ)
    (hA : ∀ Q > 0, InfimumWitness (quarticFunctional p Q) (e Q))
    (hA' : ∀ Q > 0, InfimumWitness (quarticFunctional p Q) (e' Q)) :
    ∀ Q > 0, e Q = e' Q :=
  fun Q hQ => infimum_witness_unique _ _ _ (hA Q hQ) (hA' Q hQ)

/-- 2. EStar ist Zeuge des Infimums genau am Schwellwert. -/
theorem estar_ist_zeug (p : Parameters) (EStar QStar : ℝ) (e : ℝ → ℝ)
    (hA : ∀ Q > 0, InfimumWitness (quarticFunctional p Q) (e Q))
    (hD : ∀ Q, QStar ≤ Q → e Q = EStar)
    (hQS : 0 < QStar) :
    InfimumWitness (quarticFunctional p QStar) EStar := by
  have h1 := hA QStar hQS
  rw [hD QStar (le_refl QStar)] at h1
  exact h1

/-- 3. Unterhalb des Schwellwerts gilt e Q ≤ EStar automatisch. -/
theorem plateau_unten_beschaenkt (p : Parameters) (EStar QStar Q : ℝ) (e : ℝ → ℝ)
    (hA : ∀ Q > 0, InfimumWitness (quarticFunctional p Q) (e Q))
    (hD : ∀ Q, QStar ≤ Q → e Q = EStar)
    (hQS : 0 < QStar) (hQ0 : 0 < Q) (hQ : Q ≤ QStar) :
    e Q ≤ EStar := by
  have h1 := zeug_energy p Q (e Q) (hA Q hQ0)
  have h2 := zeug_energy p QStar EStar (estar_ist_zeug p EStar QStar e hA hD hQS)
  exact infimum_monotone (J4 p) (H4 p) (Q^2) (QStar^2) (e Q) EStar
    (concrete_J_positive p) (by nlinarith [hQ0]) h1 h2

/-- 4. (A) + (D) + QStar > 0 liefern den Ausschluss-Konjunktiv (E):
    kein globales Minimum fuer Q > QStar. Das Mittelpunkt-Argument
    benutzt `concrete_plateau_no_minimum`. -/
theorem ausschluss_aus_plateau (p : Parameters) (EStar QStar Q : ℝ) (e : ℝ → ℝ)
    (hA : ∀ Q > 0, InfimumWitness (quarticFunctional p Q) (e Q))
    (hD : ∀ Q, QStar ≤ Q → e Q = EStar)
    (hQS : 0 < QStar) (hQ : QStar < Q) :
    ¬ ∃ u, GlobalMinimum (quarticFunctional p Q) u := by
  have hQ0 : 0 < Q := by linarith
  have hq0 : 0 < (QStar + Q)/2 := by linarith
  have hqQ : (QStar + Q)/2 < Q := by linarith
  have hqS : QStar ≤ (QStar + Q)/2 := by linarith
  have wq : InfimumWitness (quarticFunctional p ((QStar+Q)/2)) EStar := by
    have h1 := hA ((QStar+Q)/2) hq0
    rw [hD ((QStar+Q)/2) hqS] at h1
    exact h1
  have wQ : InfimumWitness (quarticFunctional p Q) EStar := by
    have h1 := hA Q hQ0
    rw [hD Q (le_of_lt hQ)] at h1
    exact h1
  exact concrete_plateau_no_minimum p ((QStar+Q)/2) Q EStar hq0 hqQ wq wQ

/-- 5. Das Paar (EStar, QStar) ist eindeutig, wenn das Ziel ueberhaupt
    erfuellbar ist (Zwei-Instanzien-Argument ueber die Strenge in (C)). -/
theorem konstanten_eindeutig (p : Parameters) (EStar QStar EStar' QStar' : ℝ) (e e' : ℝ → ℝ)
    (hA : ∀ Q > 0, InfimumWitness (quarticFunctional p Q) (e Q))
    (hC : ∀ Q, 0 < Q → Q < QStar → e Q < EStar)
    (hD : ∀ Q, QStar ≤ Q → e Q = EStar)
    (hA' : ∀ Q > 0, InfimumWitness (quarticFunctional p Q) (e' Q))
    (hC' : ∀ Q, 0 < Q → Q < QStar' → e' Q < EStar')
    (hD' : ∀ Q, QStar' ≤ Q → e' Q = EStar')
    (hQS : 0 < QStar) (hQS' : 0 < QStar') :
    EStar = EStar' ∧ QStar = QStar' := by
  have hEq : ∀ Q > 0, e Q = e' Q := zeugfunktion_eindeutig p e e' hA hA'
  have hEe : EStar = EStar' := by
    rcases le_total QStar QStar' with hle | hle
    · have c1 : EStar = e QStar' := (hD QStar' hle).symm
      have c2 : e QStar' = e' QStar' := hEq QStar' hQS'
      have c3 : e' QStar' = EStar' := hD' QStar' (le_refl _)
      exact c1.trans (c2.trans c3)
    · have c1 : EStar' = e' QStar := (hD' QStar hle).symm
      have c2 : e' QStar = e QStar := (hEq QStar hQS).symm
      have c3 : e QStar = EStar := hD QStar (le_refl _)
      exact (c1.trans (c2.trans c3)).symm
  rcases le_total QStar QStar' with hle | hge
  · rcases lt_or_eq_of_le hle with hlt | hEqQ
    · exfalso
      have h2 : e' QStar < EStar' := hC' QStar hQS hlt
      have h1 : e QStar = EStar := hD QStar (le_refl _)
      have h3 : e' QStar = e QStar := (hEq QStar hQS).symm
      linarith
    · exact ⟨hEe, hEqQ⟩
  · rcases lt_or_eq_of_le hge with hlt' | hEqQ'
    · exfalso
      have h2 : e QStar' < EStar := hC QStar' hQS' hlt'
      have h1 : e' QStar' = EStar' := hD' QStar' (le_refl _)
      have h3 : e QStar' = e' QStar' := hEq QStar' hQS'
      linarith
    · exact ⟨hEe, hEqQ'.symm⟩

end T09V02

#print axioms T09V02.zeug_energy
#print axioms T09V02.zeugfunktion_eindeutig
#print axioms T09V02.estar_ist_zeug
#print axioms T09V02.plateau_unten_beschaenkt
#print axioms T09V02.ausschluss_aus_plateau
#print axioms T09V02.konstanten_eindeutig
