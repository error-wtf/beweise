import SSZPaperAll

set_option autoImplicit false

/-! T07, Beweisversuch k (neuer Teilbeweis):
    Redundanz der Positivitaetsklausel: Existiert zu `InfimumWitness` ein
    globaler Minimierer, so ist der Zeugenwert `e` der Energie des
    Minimierers (`SSZPaper.minimizer_attains_infimum`) und als Wert des
    quartischen Funktionals strikt positiv
    (`gravity_energy_strict_positive` plus `W4_nonnegative`; der
    quartische Ladungsterm `Q^2/(4*weightedNorm)` ist wegen
    `0 < weightedNorm` strikt positiv, alle uebrigen Terme nichtnegativ).
    Wahrheitspruefung zu T07, Abschnitt 3: die Konjunkte `0 < e` der
    Zielaussage ist gegeben die uebrigen Konjunkte (`0 < Q` ist
    Parameterfeld, `∃ u, GlobalMinimum` ist Zielsbestandteil) ueberfluessig;
    die Schranke `e < p.m * Q` ist dagegen nicht redundant (siehe
    Versuch a: sie braucht das Bindungsprofil). -/

namespace SSZPaper.Analytic

theorem quartic_minimum_energy_positive (p : Parameters) (Q e : ℝ)
    (hQ : 0 < Q) (u : QuarticDomain p)
    (hi : SSZPaper.InfimumWitness (quarticFunctional p Q) e)
    (hm : SSZPaper.GlobalMinimum (quarticFunctional p Q) u) :
    quarticFunctional p Q u = e ∧ 0 < e := by
  have he := SSZPaper.minimizer_attains_infimum _ e u hi hm
  refine ⟨he, ?_⟩
  rw [← he]
  have hfun : quarticFunctional p Q u = quarticEnergy p Q u.1.1 u.1.2 := rfl
  rw [hfun]
  have hz : quarticEnergy p Q u.1.1 u.1.2 =
      gravityEnergy p Q u.1.1 u.1.2 + W4 p u.1.2 := rfl
  rw [hz]
  linarith [gravity_energy_strict_positive p Q hQ u.1.1 u.1.2 u.2.1,
    W4_nonnegative p u.1.2]

end SSZPaper.Analytic

#print axioms SSZPaper.Analytic.quartic_minimum_energy_positive
