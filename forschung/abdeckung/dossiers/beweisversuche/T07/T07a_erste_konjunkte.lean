import SSZPaperAll

set_option autoImplicit false

/-! T07, Beweisversuch a (neuer Teilbeweis):
    Die ladungsabhaengigen Konjunktionen von `QuarticSmallChargeTarget`
    (Existenz des Infimumzeugen, `0 < e`, `e < p.m * Q`) folgen fuer jede
    feste Ladung bereits aus `QuarticPositiveInfimumTarget` (T06) und einem
    strikten Bindungstestprofil - ohne jede Kompaktheit. Das Minimierer-
    Konjunkt von T07 bleibt offen. -/

namespace SSZPaper.Analytic

theorem quartic_small_charge_bound_from_binding (p : Parameters)
    (hp : QuarticPositiveInfimumTarget p)
    (hbind : ∀ Q > 0, ∃ u : QuarticDomain p,
      quarticFunctional p Q u < p.m * Q)
    (Q : ℝ) (hQ : 0 < Q) :
    ∃ e, SSZPaper.InfimumWitness (quarticFunctional p Q) e ∧
      0 < e ∧ e < p.m * Q := by
  obtain ⟨e, he, hi⟩ := hp Q hQ
  obtain ⟨u, hu⟩ := hbind Q hQ
  exact ⟨e, hi, he, lt_of_le_of_lt (hi.1 u) hu⟩

end SSZPaper.Analytic

#print axioms SSZPaper.Analytic.quartic_small_charge_bound_from_binding
