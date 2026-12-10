import SSZPaperAll

set_option autoImplicit false

noncomputable section

open MeasureTheory
open SSZPaper.Analytic

/-! A03 – neuer Teilbeweis (Kategorie a). Quartische Energie-Unterschranke
    unter einer Lapse-Unterschranke, jetzt inklusive des W4-Terms.
    `gravity_energy_lower_of_lapse` liefert die Schranke nur fuer das
    Gravitationsfunktional; hier wird sie um `W4 ≥ 0` verlaengert.
    Korollar: unter `LowEnergyLapse` gilt mstar p * Q / 4 + W4 ≤ E. -/

theorem quartic_functional_lower_of_lapse (p : Parameters) (d Q : ℝ)
    (u : QuarticDomain p) (hd : 0 < d)
    (hl : ∀ᵐ x ∂volume, d ≤ Real.exp (u.1.2.y x)) :
    mstar p * d * Q + matterT u.1.1 + W2 p u.1.2 + W4 p u.1.2 ≤
      quarticFunctional p Q u := by
  have hg := gravity_energy_lower_of_lapse p d Q u.1.1 u.1.2 u.2.1 hd hl
  have hw := W4_nonnegative p u.1.2
  unfold quarticFunctional quarticEnergy
  linarith

theorem quartic_lower_quarter_with_W4 (p : Parameters) (Q E0 : ℝ)
    (hl : LowEnergyLapse p Q E0) (u : QuarticDomain p)
    (hu : quarticFunctional p Q u ≤ E0) :
    mstar p * Q / 4 + W4 p u.1.2 ≤ quarticFunctional p Q u := by
  have h := quartic_functional_lower_of_lapse p (1 / 4 : ℝ) Q u (by norm_num) (hl u hu)
  have hmt := matterT_nonnegative u.1.1
  have hw2 := W2_nonnegative p u.1.2
  have heq : mstar p * (1 / 4 : ℝ) * Q = mstar p * Q / 4 := by ring
  rw [heq] at h
  linarith

#print axioms quartic_functional_lower_of_lapse
#print axioms quartic_lower_quarter_with_W4
