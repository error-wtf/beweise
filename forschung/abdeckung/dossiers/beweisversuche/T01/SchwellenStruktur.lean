import SSZClosureLogic

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace SSZPaper.Analytic

/-! T01 FlatThresholdTarget – Beweisversuch "SchwellenStruktur".
    (1) Eindeutigkeit der Schwellenladung: die Zielklauseln 2 und 3
        bestimmen Qc eindeutig, sobald die Infimumsfunktion e festliegt.
        Das zeigt, dass die Zielkonjunktion scharf ist und keine
        freie Wahl von Qc zulaesst.
    (2) HILFSLEMMMA mit Zusatzvoraussetzung (deutlich so benannt): die
        Dilatationshypothese `hscale` auf der Profilebene ist ein hier
        NICHT bewiesener analytischer Satz (Sammeldossier Abschnitt 1,
        Identitaet (S); Abschnitt 7.1). Das Lemma ist die Spezialisierung
        des vorhandenen `SSZPaper.no_minimizer_below_threshold` auf das
        freie Funktional.
    Aussage (1) ist nicht in den Typlisten; Aussage (2) ist eine
    Reproduktion mit offener Hypothese. -/

theorem t01_flat_threshold_unique (p : Parameters) (e : ℝ → ℝ) (Qc1 Qc2 : ℝ)
    (h1 : 0 < Qc1) (h2 : 0 < Qc2)
    (k1 : (∀ Q, 0 < Q → Q ≤ Qc1 → e Q = p.m * Q) ∧
          (∀ Q, Qc1 < Q → e Q < p.m * Q))
    (k2 : (∀ Q, 0 < Q → Q ≤ Qc2 → e Q = p.m * Q) ∧
          (∀ Q, Qc2 < Q → e Q < p.m * Q)) :
    Qc1 = Qc2 := by
  rcases lt_trichotomy Qc1 Qc2 with h | h | h
  · have hmid_pos : 0 < (Qc1 + Qc2) / 2 := by linarith
    have hgt : Qc1 < (Qc1 + Qc2) / 2 := by linarith
    have hle : (Qc1 + Qc2) / 2 ≤ Qc2 := by linarith
    have hA := k1.2 _ hgt
    have hB := k2.1 _ hmid_pos hle
    linarith
  · exact h
  · have hmid_pos : 0 < (Qc1 + Qc2) / 2 := by linarith
    have hgt : Qc2 < (Qc1 + Qc2) / 2 := by linarith
    have hle : (Qc1 + Qc2) / 2 ≤ Qc1 := by linarith
    have hA := k2.2 _ hgt
    have hB := k1.1 _ hmid_pos hle
    linarith

/-- HILFSLEMMMA mit Zusatzvoraussetzung: `hscale` (Dilatation auf der
    Profilebene) ist nicht bewiesen. -/
theorem t01_flat_no_minimizer_with_dilation_hypothesis
    (p : Parameters) (Q Qc : ℝ) (hQ : Q < Qc)
    (hfree : ∀ q, Q ≤ q → q < Qc → ∀ f : FlatDomain p,
      p.m * q ≤ flatFunctional p q f)
    (hscale : ∀ f : FlatDomain p, ∀ q, Q < q → q < Qc →
      flatFunctional p Q f = p.m * Q →
      ∃ g : FlatDomain p, flatFunctional p q g < p.m * q) :
    ¬ ∃ f : FlatDomain p, flatFunctional p Q f = p.m * Q :=
  SSZPaper.no_minimizer_below_threshold (flatFunctional p) p.m Q Qc hQ hfree hscale

end SSZPaper.Analytic

#print axioms SSZPaper.Analytic.t01_flat_threshold_unique
#print axioms SSZPaper.Analytic.t01_flat_no_minimizer_with_dilation_hypothesis
