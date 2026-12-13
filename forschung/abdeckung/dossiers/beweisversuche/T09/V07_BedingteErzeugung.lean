import SSZPaperAll
import V02_Struktur

set_option autoImplicit false

/-! T09 Beweisversuch V07 (Teilbeweise, Kategorie (a)):
    Bedingte Erzeugung des Ziels und Restzerlegung.
    WICHTIG: Der erste Satz ist ein HILFSLEMMMA mit zusaetzlichen
    Voraussetzungen (Plateau-Konstanz, Minimiererexistenz unterhalb
    des Schwellwerts, Strenge). Er beweist das Ziel NICHT; er zeigt
    genau, welche Konjunktive des Ziels nach dem heutigen Stand
    ungestuetzt bleiben:
      - (A) Zeugfunktion fuer alle Q > 0  [= T06-Eingang, offen]
      - (D) Plateau-Konstanz              [offen, ungestuetzt]
      - Minimiererexistenz unterhalb QStar [= T07/T08-Eingang, offen]
      - Strenge e Q < EStar unterhalb QStar [offen]
    Der Ausschluss-Konjunktiv (E) wird hier NICHT vorausgesetzt,
    sondern aus (A)+(D) abgeleitet (V02). Weiterhin:
      2. punktweise Positivitaet des Funktionals (rein, beweisbar),
      3. Nichtnegativitaet jeder totalen Zeugfunktion (rein),
      4. Rueckgewinnung der Zeugfunktion aus dem Ziel (Struktur). -/

namespace T09V07

open SSZPaper SSZPaper.Analytic SSZPaper.Plateau

/-- HILFSLEMMMA (zusaetzliche Voraussetzungen, keine Zielerfuellung):
    Aus Zeugfunktion + Plateau-Konstanz + Strenge + Minimierern
    unterhalb QStar folgt das Ziel; der Ausschluss-Konjunktiv (E)
    wird abgeleitet, nicht vorausgesetzt. -/
theorem ziel_aus_plateau (p : Parameters) (e : ℝ → ℝ) (EStar QStar : ℝ)
    (hA : ∀ Q > 0, InfimumWitness (quarticFunctional p Q) (e Q))
    (hE : 0 < EStar) (hQS : 0 < QStar)
    (hB : EStar / p.m < QStar)
    (hStr : ∀ Q, 0 < Q → Q < QStar → e Q < EStar)
    (hMin : ∀ Q, 0 < Q → Q < QStar → ∃ u, GlobalMinimum (quarticFunctional p Q) u)
    (hConst : ∀ Q, QStar ≤ Q → e Q = EStar) :
    FinitePlateauTarget p := by
  unfold FinitePlateauTarget
  refine ⟨EStar, hE, QStar, hQS, e, hA, hB, ?_, hConst, ?_⟩
  · exact fun Q h0 hlt => ⟨hStr Q h0 hlt, hMin Q h0 hlt⟩
  · intro Q hQ
    exact T09V02.ausschluss_aus_plateau p EStar QStar Q e hA hConst hQS hQ

/-- Das quartische Funktional ist fuer Q > 0 punktweise strikt positiv:
    der Ladungsterm Q^2/(4·J4) ist strikt positiv, alle uebrigen Terme
    sind nichtnegativ (Bausteine aus SSZEnergyBridges). -/
theorem funktional_positiv (p : Parameters) (Q : ℝ) (hQ : 0 < Q) (u : QuarticDomain p) :
    0 < quarticFunctional p Q u := by
  have hJ : 0 < weightedNorm u.1.1 u.1.2 := u.2.1.2.1
  have hQ2 : 0 < Q^2 := pow_pos hQ 2
  unfold quarticFunctional quarticEnergy gravityEnergy
  have h1 : 0 < Q^2/(4*weightedNorm u.1.1 u.1.2) :=
    div_pos hQ2 (by nlinarith [hJ])
  have h2 : 0 ≤ matterT u.1.1 := matterT_nonnegative u.1.1
  have h3 : 0 ≤ weightedV p u.1.1 u.1.2 := weightedV_nonnegative p u.1.1 u.1.2
  have h4 : 0 ≤ W2 p u.1.2 := W2_nonnegative p u.1.2
  have h5 : 0 ≤ W4 p u.1.2 := W4_nonnegative p u.1.2
  linarith

/-- Jede totale Zeugfunktion ist nichtnegativ: aus der Zeugeigenschaft
    (GLB-Charakter) und der punktweisen Positivitaet. -/
theorem zeugfunktion_nichtnegativ (p : Parameters) (e : ℝ → ℝ)
    (hA : ∀ Q > 0, InfimumWitness (quarticFunctional p Q) (e Q)) :
    ∀ Q > 0, 0 ≤ e Q := by
  intro Q hQ
  by_contra hn
  have hneg : e Q < 0 := by linarith
  obtain ⟨u, hu⟩ := (hA Q hQ).2 (-e Q/2) (by linarith)
  have hp := funktional_positiv p Q hQ u
  linarith

/-- Rueckgewinnung: das Ziel liefert eine totale Zeugfunktion;
    oberhalb des Schwellwerts ist sie strikt positiv (= EStar),
    unterhalb nur nichtnegativ (die Positivitaet unterhalb QStar
    folgt aus den Zielkonjunktiven NICHT – Formulierungsbeobachtung,
    s. Dossier Abschnitt 3). -/
theorem zeugfunktion_aus_ziel (p : Parameters) (h : FinitePlateauTarget p) :
    ∃ EStar QStar : ℝ, 0 < EStar ∧ 0 < QStar ∧ ∃ e : ℝ → ℝ,
      (∀ Q > 0, InfimumWitness (quarticFunctional p Q) (e Q)) ∧
      (∀ Q > 0, 0 ≤ e Q) ∧
      (∀ Q, QStar ≤ Q → 0 < e Q) := by
  unfold FinitePlateauTarget at h
  obtain ⟨EStar, hE, QStar, hQS, e, hA, hB, hC, hD, hE2⟩ := h
  have hnn := zeugfunktion_nichtnegativ p e hA
  refine ⟨EStar, QStar, hE, hQS, e, hA, hnn, ?_⟩
  intro Q hQ
  rw [hD Q hQ]
  exact hE

end T09V07

#print axioms T09V07.ziel_aus_plateau
#print axioms T09V07.funktional_positiv
#print axioms T09V07.zeugfunktion_nichtnegativ
#print axioms T09V07.zeugfunktion_aus_ziel
