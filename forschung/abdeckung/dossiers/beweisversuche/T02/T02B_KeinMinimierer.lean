import SSZAnalyticTargets
import SSZEnergyBridges

/-! T02 Versuch B: Die zweite Konjunktion des Ziels als eigenstaendiger,
    auf das Gravitationsfunktional spezialisierter Satz: Aus dem
    Infimumswitness beim Wert 0 und der strikten Positivitaet folgt die
    Nichtexistenz eines globalen Minimierers.
    Klassifikation: (a) neuer Teilbeweis (die Aussage mit genau diesem Typ
    ist nicht in den Typlisten; sie kombiniert SSZPaper.minimizer_attains_infimum
    mit SSZPaper.Analytic.gravity_energy_strict_positive). -/

set_option autoImplicit false

noncomputable section

namespace T02B
open SSZPaper.Analytic

/-- Zweite Konjunktion von T02: Gibt es zum Wert 0 einen Infimumswitness des
    unbeschaenkten Gravitationsfunktionals, so gibt es bei 0 < Q keinen
    globalen Minimierer. -/
theorem no_minimizer_of_infimum_witness (p : Parameters) (Q : ℝ) (hQ : 0 < Q)
    (hw : SSZPaper.InfimumWitness (gravityFunctional p Q) 0) :
    ¬ ∃ u, SSZPaper.GlobalMinimum (gravityFunctional p Q) u := by
  rintro ⟨u, hu⟩
  have hpos : 0 < gravityFunctional p Q u :=
    gravity_energy_strict_positive p Q hQ u.1.1 u.1.2 u.2
  have hnull : gravityFunctional p Q u = 0 :=
    SSZPaper.minimizer_attains_infimum (gravityFunctional p Q) 0 u hw hu
  linarith

end T02B

#print axioms T02B.no_minimizer_of_infimum_witness
