import SSZClosureLogic

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace SSZPaper.Analytic

/-! T01 FlatThresholdTarget – Beweisversuch "Vorzeichen".
    Vorzeichen und strenge Positivitaet der freien Energie auf der
    zulaessigen Klasse. Nicht in den Typlisten enthalten (geprueft am
    10.12.2026 gegen SSZ-GM.txt: dort existieren nur
    `gravity_energy_strict_positive` und `capped_functional_positive`,
    aber kein Positivitaetssatz fuer `flatEnergy`). -/

theorem t01_matterV_nonnegative (p : Parameters) (f : MatterProfile) :
    0 ≤ matterV p f := by
  unfold matterV
  apply integral_nonneg
  intro x
  exact concrete_potential_nonnegative p (density f x) (density_nonnegative f x)

theorem t01_charge_term_nonnegative (p : Parameters) (Q : ℝ) (f : FlatDomain p) :
    0 ≤ Q ^ 2 / (4 * normSq f.1) := by
  have hI : 0 ≤ normSq f.1 := le_of_lt f.2.1
  exact div_nonneg (sq_nonneg Q) (by linarith)

theorem t01_flat_energy_nonnegative (p : Parameters) (Q : ℝ) (f : FlatDomain p) :
    0 ≤ flatEnergy p Q f.1 := by
  unfold flatEnergy
  linarith [t01_matterV_nonnegative p f.1, matterT_nonnegative f.1,
    t01_charge_term_nonnegative p Q f]

theorem t01_flat_energy_strict_positive (p : Parameters) (Q : ℝ) (hQ : Q ≠ 0)
    (f : FlatDomain p) :
    0 < flatEnergy p Q f.1 := by
  have hIp : 0 < normSq f.1 := f.2.1
  have hI : 0 < 4 * normSq f.1 := by linarith
  have h2 : 0 < Q ^ 2 := by
    rcases lt_trichotomy Q 0 with h | h | h
    · have hp : 0 < -Q := neg_pos.mpr h
      have hx : 0 < (-Q) * (-Q) := mul_pos hp hp
      rw [neg_mul_neg, ← pow_two] at hx
      exact hx
    · exact absurd h hQ
    · exact pow_pos h 2
  have hterm : 0 < Q ^ 2 / (4 * normSq f.1) := div_pos h2 hI
  unfold flatEnergy
  linarith [t01_matterV_nonnegative p f.1, matterT_nonnegative f.1, hterm]

end SSZPaper.Analytic

#print axioms SSZPaper.Analytic.t01_matterV_nonnegative
#print axioms SSZPaper.Analytic.t01_charge_term_nonnegative
#print axioms SSZPaper.Analytic.t01_flat_energy_nonnegative
#print axioms SSZPaper.Analytic.t01_flat_energy_strict_positive
