import korrektur.M1Grund

/-! Quartisches positives Infimum (T06) in der korrigierten Implementierung – Reduktion.

    Die Brücke `quartic_positive_infimum_from_morrey` (korrektur/SSZEnergyBridges.lean) verlangt für jedes Q > 0
    eine Konstante C > 0 mit `MorreyCubeBound p Q C`. Dieses Modul isoliert die analytische Verpflichtung in der
    Gestalt, in der sie aus der Morrey-Abschätzung kommt: die Lapse-Funktion v = (1 − e^{y/2})₊ ist fast überall
    durch C (W₂ + W₄) beschränkt. Die übrigen Energiebeiträge (Coulomb-Term, kinetische Materieterme, gewichtetes
    Potenzial) sind nichtnegativ, die gewichtete Norm ist strikt positiv; also folgt die Würfelschranke.

    Herleitung: HERLEITUNGEN/M1_T06_Morrey.md, Abschnitt 1. Kein sorry, kein Axiom, keine Zusatzvoraussetzung. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set SSZPaper.Korrektur.Analytic
open scoped ContDiff Topology

namespace SSZ.M1

/-- Analytische Kernverpflichtung von T06 (einseitige Morrey-Abschätzung in Würfelform, auf admittierte Profile
    bezogen): Für jedes quartisch admittierte Profil (f, y) ist die dritte Potenz der Lapse-Funktion
    v = (1 − e^{y/2})₊ fast überall durch C (W₂ + W₄) beschränkt. -/
def LapseCubeEstimate (p : Parameters) (C : ℝ) : Prop :=
  ∀ u : QuarticDomain p, ∀ᵐ x ∂volume,
    (max 0 (1-Real.exp (u.1.2.y x/2)))^3 ≤ C*(W2 p u.1.2 + W4 p u.1.2)

/-- Die Gravitationsenergien W₂ und W₄ werden vom quartischen Funktional dominiert: alle übrigen Beiträge sind
    nichtnegativ und der Coulomb-Term ist wegen der strikt positiven gewichteten Norm nichtnegativ. -/
theorem quartic_energy_ge (p : Parameters) (Q : ℝ) (u : QuarticDomain p) :
    W2 p u.1.2 + W4 p u.1.2 ≤ quarticFunctional p Q u := by
  have hpos : 0 < weightedNorm u.1.1 u.1.2 := u.2.1.2.1
  have h1 := matterT_nonnegative u.1.1
  have h2 := W2_nonnegative p u.1.2
  have h3 := W4_nonnegative p u.1.2
  have h4 := weightedV_nonnegative p u.1.1 u.1.2
  have h5 : 0 ≤ Q^2/(4*weightedNorm u.1.1 u.1.2) := by positivity
  unfold quarticFunctional quarticEnergy gravityEnergy
  linarith

/-- Aus der Würfelschranke für die Lapse-Funktion folgt die Würfelschranke des Brückenmoduls für jede Ladung. -/
theorem morreyCubeBound_of_lapse_cube (p : Parameters) {C : ℝ} (hC : 0 ≤ C)
    (h : LapseCubeEstimate p C) : ∀ Q > 0, MorreyCubeBound p Q C := by
  intro Q hQ u
  filter_upwards [h u] with x hx
  exact hx.trans (mul_le_mul_of_nonneg_left (quartic_energy_ge p Q u) hC)

/-- T06 aus der Lapse-Würfelschranke (Zieltyp unverändert). -/
theorem quartic_positive_infimum_of_lapse_cube (p : Parameters) {C : ℝ} (hC : 0 < C)
    (h : LapseCubeEstimate p C) : QuarticPositiveInfimumTarget p :=
  quartic_positive_infimum_from_morrey p (nonempty_quarticDomain p)
    (fun Q hQ => ⟨C, hC, morreyCubeBound_of_lapse_cube p hC.le h Q hQ⟩)

end SSZ.M1

#print axioms SSZ.M1.quartic_energy_ge
#print axioms SSZ.M1.morreyCubeBound_of_lapse_cube
#print axioms SSZ.M1.quartic_positive_infimum_of_lapse_cube
