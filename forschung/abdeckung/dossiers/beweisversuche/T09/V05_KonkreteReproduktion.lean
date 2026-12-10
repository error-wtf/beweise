import SSZPaperAll

set_option autoImplicit false

/-! T09 Beweisversuch V05 (Reproduktionen, Kategorie (b)):
    Die drei konkreten Bruecken-Saetze aus SSZQuarticPlateau.lean
    (concrete_J_positive, concrete_energy_identity,
    concrete_plateau_no_minimum) werden mit woertlich uebereinstimmenden
    Aussagen ueber die ORIGINAL-Objekte `SSZPaper.Plateau.J4`,
    `SSZPaper.Plateau.H4`, `SSZPaper.Plateau.energy` und neu geschriebenen
    Beweisen reproduziert. Zweck: bestaetigen, dass die Identitaet
    quarticFunctional p Q u = energy (J4 p) (H4 p) (Q^2) u und der
    Ausschluss des Minimierers bei konstantem Infimum kernelgeprueft
    gelten. Keine neuen Aussagen. -/

namespace T09V05

open SSZPaper SSZPaper.Analytic SSZPaper.Plateau

/-- Reproduktion: J4 ist auf dem QuarticDomain positiv. -/
theorem concrete_J_positive (p : Parameters) (u : QuarticDomain p) :
    0 < J4 p u := u.2.1.2.1

/-- Reproduktion: Energieidentitaet zwischen quarticFunctional und
    der abstrakten energy-Form mit s = Q^2. -/
theorem concrete_energy_identity (p : Parameters) (Q : ℝ) (u : QuarticDomain p) :
    quarticFunctional p Q u = SSZPaper.Plateau.energy (J4 p) (H4 p) (Q^2) u := by
  unfold quarticFunctional quarticEnergy gravityEnergy SSZPaper.Plateau.energy J4 H4
  ring

/-- Reproduktion: gleiches Infimum bei zwei Ladungen schliesst den
    Minimierer bei der groesseren Ladung aus. -/
theorem concrete_plateau_no_minimum (p : Parameters) (q Q E : ℝ)
    (hq : 0 < q) (hQ : q < Q)
    (heq : SSZPaper.InfimumWitness (quarticFunctional p q) E)
    (heQ : SSZPaper.InfimumWitness (quarticFunctional p Q) E) :
    ¬ ∃ u, GlobalMinimum (quarticFunctional p Q) u := by
  have ht : SSZPaper.InfimumWitness (SSZPaper.Plateau.energy (J4 p) (H4 p) (q^2)) E := by
    have h : quarticFunctional p q = SSZPaper.Plateau.energy (J4 p) (H4 p) (q^2) :=
      funext (concrete_energy_identity p q)
    rw [← h]
    exact heq
  have hs : SSZPaper.InfimumWitness (SSZPaper.Plateau.energy (J4 p) (H4 p) (Q^2)) E := by
    have h : quarticFunctional p Q = SSZPaper.Plateau.energy (J4 p) (H4 p) (Q^2) :=
      funext (concrete_energy_identity p Q)
    rw [← h]
    exact heQ
  have hsq : q^2 < Q^2 := by
    have h := mul_pos (sub_pos.mpr hQ) (show 0 < Q + q by linarith)
    nlinarith
  have hex : ¬ ∃ x, GlobalMinimum (SSZPaper.Plateau.energy (J4 p) (H4 p) (Q^2)) x :=
    plateau_excludes_attainment (J4 p) (H4 p) (Q^2) (q^2) E
      (concrete_J_positive p) hsq ht hs
  have hid : quarticFunctional p Q = SSZPaper.Plateau.energy (J4 p) (H4 p) (Q^2) :=
    funext (concrete_energy_identity p Q)
  rw [← hid] at hex
  exact hex

end T09V05

#print axioms T09V05.concrete_J_positive
#print axioms T09V05.concrete_energy_identity
#print axioms T09V05.concrete_plateau_no_minimum
