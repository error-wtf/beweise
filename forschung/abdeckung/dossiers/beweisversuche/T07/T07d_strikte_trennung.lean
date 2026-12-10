import SSZPaperAll

set_option autoImplicit false

/-! T07, Beweisversuch d (neuer Teilbeweis):
    Existiert an der groesseren Ladung Q ein Minimierer, so sind die
    Infimumswerte an 0 < q < Q strikt getrennt: e(q) < e(Q).
    Begründung: Gleichheit der Zeugen waere nach
    `SSZPaper.Plateau.concrete_plateau_no_minimum` mit der Existenz des
    Minimierers unvereinbar; Monotonie liefert `SSZPaper.Plateau.infimum_monotone`
    ueber `SSZPaper.Plateau.concrete_energy_identity`.
    Konsequenz fuer T07: Auf dem kleinen-Ladungsbereich, in dem Minimierer
    existieren, ist die Infimumfunktion strikt monoton. -/

namespace SSZPaper.Analytic

theorem quartic_minimizer_separates_infima (p : Parameters) (q Q e_q e_Q : ℝ)
    (hq : 0 < q) (hQ : q < Q)
    (heq : SSZPaper.InfimumWitness (quarticFunctional p q) e_q)
    (heQ : SSZPaper.InfimumWitness (quarticFunctional p Q) e_Q)
    (hmin : ∃ u, SSZPaper.GlobalMinimum (quarticFunctional p Q) u) :
    e_q < e_Q := by
  have hj : ∀ u : QuarticDomain p, 0 < SSZPaper.Plateau.J4 p u :=
    fun u => SSZPaper.Plateau.concrete_J_positive p u
  have h1 : SSZPaper.InfimumWitness
      (SSZPaper.Plateau.energy (SSZPaper.Plateau.J4 p) (SSZPaper.Plateau.H4 p) (q^2)) e_q := by
    have h : quarticFunctional p q =
        SSZPaper.Plateau.energy (SSZPaper.Plateau.J4 p) (SSZPaper.Plateau.H4 p) (q^2) :=
      funext (SSZPaper.Plateau.concrete_energy_identity p q)
    rw [← h]
    exact heq
  have h2 : SSZPaper.InfimumWitness
      (SSZPaper.Plateau.energy (SSZPaper.Plateau.J4 p) (SSZPaper.Plateau.H4 p) (Q^2)) e_Q := by
    have h : quarticFunctional p Q =
        SSZPaper.Plateau.energy (SSZPaper.Plateau.J4 p) (SSZPaper.Plateau.H4 p) (Q^2) :=
      funext (SSZPaper.Plateau.concrete_energy_identity p Q)
    rw [← h]
    exact heQ
  have hsq : q^2 < Q^2 := by
    have h := mul_pos (sub_pos.mpr hQ) (show 0 < Q + q by linarith)
    nlinarith
  have hmono : e_q ≤ e_Q :=
    SSZPaper.Plateau.infimum_monotone _ _ _ _ _ _ hj hsq.le h1 h2
  have hne : e_q ≠ e_Q := by
    intro hEq
    exact SSZPaper.Plateau.concrete_plateau_no_minimum p q Q e_Q hq hQ
      (hEq ▸ heq) heQ hmin
  exact lt_of_le_of_ne hmono hne

end SSZPaper.Analytic

#print axioms SSZPaper.Analytic.quartic_minimizer_separates_infima
