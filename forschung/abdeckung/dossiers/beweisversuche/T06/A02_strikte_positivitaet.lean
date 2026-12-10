import SSZPaperAll

set_option autoImplicit false

noncomputable section

open SSZPaper.Analytic

/-! A02 – neuer Teilbeweis (Kategorie a). Keine zulaessige Konfiguration
    im QuarticDomain hat Energie 0 oder negative Energie, wenn Q > 0.
    Das folgt aus `gravity_energy_strict_positive` und `W4_nonnegative`.
    Wichtig: Das ist nur Punkt-Positivitaet; daraus folgt NICHT die
    Positivitaet des Infimums (dazu braeuchte man eine gleichmaessige
    untere Schranke a > 0 mit a ≤ E u fuer alle u). -/

theorem quartic_functional_strictly_positive (p : Parameters) (Q : ℝ) (hQ : 0 < Q)
    (u : QuarticDomain p) : 0 < quarticFunctional p Q u := by
  have h1 := gravity_energy_strict_positive p Q hQ u.1.1 u.1.2 u.2.1
  have h2 := W4_nonnegative p u.1.2
  unfold quarticFunctional quarticEnergy
  linarith

theorem no_admissible_configuration_with_zero_energy (p : Parameters) (Q : ℝ)
    (hQ : 0 < Q) (u : QuarticDomain p) : quarticFunctional p Q u ≠ 0 := by
  have hpos := quartic_functional_strictly_positive p Q hQ u
  intro h
  rw [h] at hpos
  exact lt_irrefl (0:ℝ) hpos

#print axioms quartic_functional_strictly_positive
#print axioms no_admissible_configuration_with_zero_energy
