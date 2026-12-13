import SSZPaperAll
import V02_Struktur

set_option autoImplicit false

/-! T09 Beweisversuch V08 (Teilbeweise und Hilfslemmata, Kategorie (a)):
    Reduktionen, die die offenen analytischen Eingaenge von
    `FinitePlateauTarget` praezise lokalisieren:
      1. Das quartische Funktional ist punktweise nichtnegativ
         (fuenf nichtnegative Terme; der Ladungsterm ist >= 0).
      2. HILFSLEMMMA: Konjunktiv (A) des Ziels – eine totale
         Zeugfunktion `e` mit `∀ Q > 0, InfimumWitness ... (e Q)` –
         folgt bereits aus der Nichtleere der zulässigen Klasse.
         `Nonempty (QuarticDomain p)` ist im Repo NICHT bewiesen
         (kein konkretes admissibles Profil); deshalb Hilfslemma.
         Schwächer als die T06-Brücken aus SSZEnergyBridges, die
         zusaetzlich eine Lapse- oder Morrey-Schranke fordern und
         Striktpositivitaet liefern.
      3. HILFSLEMMMA: Boden + Deckel liefern die Konjunktive (D) und
         (E): ein einheitliches C > 0 mit punktweisem Boden
         `C ≤ quarticFunctional p Q u` fuer alle Q ≥ QStar und
         Deckel `e Q ≤ C` fuer alle Q ≥ QStar ergibt Plateau-Konstanz
         (plateau_from_upper_and_lower) und Minimierer-Ausschluss
         (V02.ausschluss_aus_plateau). Nicht geliefert wird (B)
         (EStar/p.m < QStar) sowie der Boden/Deckel selbst. -/

namespace T09V08

open SSZPaper SSZPaper.Analytic SSZPaper.Plateau

/-- 1. Punktweise Nichtnegativitaet des quartischen Funktionals
    (rein, ohne Zusatzvoraussetzung). -/
theorem funktional_nichtnegativ (p : Parameters) (Q : ℝ) (u : QuarticDomain p) :
    0 ≤ quarticFunctional p Q u := by
  have hJ : 0 < weightedNorm u.1.1 u.1.2 := u.2.1.2.1
  have h1 : 0 ≤ Q^2/(4*weightedNorm u.1.1 u.1.2) := by
    have h4 : 0 ≤ 4*weightedNorm u.1.1 u.1.2 := by nlinarith [hJ]
    exact div_nonneg (sq_nonneg Q) h4
  have h2 : 0 ≤ matterT u.1.1 := matterT_nonnegative u.1.1
  have h3 : 0 ≤ weightedV p u.1.1 u.1.2 := weightedV_nonnegative p u.1.1 u.1.2
  have h4 : 0 ≤ W2 p u.1.2 := W2_nonnegative p u.1.2
  have h5 : 0 ≤ W4 p u.1.2 := W4_nonnegative p u.1.2
  unfold quarticFunctional quarticEnergy gravityEnergy
  linarith

/-- 2. HILFSLEMMMA (zusaetzliche Voraussetzung `Nonempty`): die erste
    Konjunktiv des Ziels folgt aus Nichtleere der Klasse. -/
theorem zeugfunktion_aus_nichtleer (p : Parameters)
    (hne : Nonempty (QuarticDomain p)) :
    ∃ e : ℝ → ℝ, ∀ Q > 0, InfimumWitness (quarticFunctional p Q) (e Q) := by
  have hex : ∀ Q : ℝ, 0 < Q → ∃ w : ℝ, InfimumWitness (quarticFunctional p Q) w := by
    intro Q hQ
    have hb : ∀ u : QuarticDomain p, (0:ℝ) ≤ quarticFunctional p Q u :=
      fun u => funktional_nichtnegativ p Q u
    obtain ⟨w, _, hw⟩ := infimum_witness_from_lower_bound
      (quarticFunctional p Q) hne 0 hb
    exact ⟨w, hw⟩
  refine ⟨fun Q => Classical.epsilon
      (fun w : ℝ => InfimumWitness (quarticFunctional p Q) w), ?_⟩
  intro Q hQ
  exact Classical.epsilon_spec (hex Q hQ)

/-- 3a. Nichtleere der flachen Klasse zieht Nichtleere der quartischen
    Klasse (vacuum-Feld via flatToQuartic). -/
theorem nichtleer_von_flat (p : Parameters)
    (hf : Nonempty (FlatDomain p)) : Nonempty (QuarticDomain p) :=
  hf.map (flatToQuartic p)

/-- 3b. HILFSLEMMMA (zusaetzliche Voraussetzungen Boden/Deckel/Zeug-
    funktion): Konjunktiv (D) und Konjunktiv (E) des Ziels folgen aus
    einem einheitlichen positiven Boden-Deckel-Wert C oberhalb QStar. -/
theorem plateau_aus_boden_und_deckel (p : Parameters) (e : ℝ → ℝ) (C QStar : ℝ)
    (hA : ∀ Q > 0, InfimumWitness (quarticFunctional p Q) (e Q))
    (_hC : 0 < C) (hQS : 0 < QStar)
    (hboden : ∀ Q, QStar ≤ Q → ∀ u : QuarticDomain p, C ≤ quarticFunctional p Q u)
    (hdeckel : ∀ Q, QStar ≤ Q → e Q ≤ C) :
    (∀ Q, QStar ≤ Q → e Q = C) ∧
    (∀ Q, QStar < Q → ¬ ∃ u, GlobalMinimum (quarticFunctional p Q) u) := by
  have hD : ∀ Q, QStar ≤ Q → e Q = C := by
    intro Q hQ
    exact plateau_from_upper_and_lower (quarticFunctional p Q) (e Q) C
      (hA Q (lt_of_lt_of_le hQS hQ)) (hboden Q hQ) (hdeckel Q hQ)
  exact ⟨hD, fun Q hQ => T09V02.ausschluss_aus_plateau p C QStar Q e hA hD hQS hQ⟩

end T09V08

#print axioms T09V08.funktional_nichtnegativ
#print axioms T09V08.zeugfunktion_aus_nichtleer
#print axioms T09V08.nichtleer_von_flat
#print axioms T09V08.plateau_aus_boden_und_deckel
