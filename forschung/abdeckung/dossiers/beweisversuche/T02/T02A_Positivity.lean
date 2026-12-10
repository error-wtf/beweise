import SSZAnalyticTargets
import SSZEnergyBridges

/-! T02 Versuch A: Strenge Positivitaet des unbeschaenkten Gravitations-
    funktionals auf der zulaessigen Klasse (Subtyp-Niveau) sowie
    Nichtnegativitaet fuer jedes Q ohne Vorzeichenbeschraenkung.
    Klassifikation: (b) Reproduktion von
    SSZPaper.Analytic.gravity_energy_strict_positive auf Subtyp-Niveau
    (der zweite Satz ist ein unmittelbares Korollar der Termzerlegung). -/

set_option autoImplicit false

noncomputable section

namespace T02A
open SSZPaper.Analytic

/-- Fuer jede Ladung Q > 0 ist das Gravitationsfunktional auf der gesamten
    zulaessigen Klasse strikt positiv. Dies ist die Formel
    `forall u : GravityDomain p, 0 < gravityFunctional p Q u`,
    die im Ziel T02 die untere Schranke des Infimumswitness traegt. -/
theorem gravity_functional_strict_positive (p : Parameters) (Q : ℝ) (hQ : 0 < Q)
    (u : GravityDomain p) : 0 < gravityFunctional p Q u :=
  gravity_energy_strict_positive p Q hQ u.1.1 u.1.2 u.2

/-- Unabhaengig vom Vorzeichen von Q ist das Funktional nichtnegativ, weil
    alle vier Terme nichtnegativ sind (Ladungsterm wegen
    0 < weightedNorm aus der Zulaessigkeit). -/
theorem gravity_functional_nonnegative (p : Parameters) (Q : ℝ)
    (u : GravityDomain p) : 0 ≤ gravityFunctional p Q u := by
  have hJ : 0 < weightedNorm u.1.1 u.1.2 := u.2.2.1
  have h1 : 0 ≤ Q^2/(4*weightedNorm u.1.1 u.1.2) := by positivity
  have hsum : 0 ≤ matterT u.1.1 + weightedV p u.1.1 u.1.2 + W2 p u.1.2 :=
    add_nonneg (add_nonneg (matterT_nonnegative u.1.1)
      (weightedV_nonnegative p u.1.1 u.1.2)) (W2_nonnegative p u.1.2)
  show 0 ≤ Q^2/(4*weightedNorm u.1.1 u.1.2) + matterT u.1.1 +
      weightedV p u.1.1 u.1.2 + W2 p u.1.2
  linarith

end T02A

#print axioms T02A.gravity_functional_strict_positive
#print axioms T02A.gravity_functional_nonnegative
