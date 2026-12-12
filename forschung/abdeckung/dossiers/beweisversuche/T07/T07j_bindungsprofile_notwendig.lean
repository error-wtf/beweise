import SSZPaperAll

set_option autoImplicit false

/-! T07, Beweisversuch j (neuer Teilbeweis):
    Notwendigkeit der Bindungshypothese: Aus `QuarticSmallChargeTarget`
    selbst folgen die strikten Bindungstestprofile auf (0, Q0) -
    über die Approximationsklausel von `InfimumWitness` (zweite Konjunkt)
    und die strikte Schranke `e < p.m * Q`. Damit ist die Hypothese
    `hbind` der Reduktion `quartic_existence_from_compactness`
    (Typliste SSZ-GM.txt Zeile 281) nicht nur hinreichend, sondern auf dem
    kleinen-Ladungsbereich genau die aus T07 herleitbare Bedingung:
    T07 zerfaellt in diesem Sinn in positive Infimumswerte, Bindungsprofile
    und Minimiererexistenz ohne Uberschuss an Voraussetzung. -/

namespace SSZPaper.Analytic

theorem quartic_small_charge_binding_profiles (p : Parameters)
    (h : QuarticSmallChargeTarget p) :
    ∃ Q0 > 0, ∀ Q, 0 < Q → Q < Q0 →
      ∃ u : QuarticDomain p, quarticFunctional p Q u < p.m * Q := by
  obtain ⟨Q0, hQ0, hrest⟩ := h
  refine ⟨Q0, hQ0, ?_⟩
  intro Q hQ hsmall
  obtain ⟨e, hi, _he, hb, _⟩ := hrest Q hQ hsmall
  obtain ⟨u, hu⟩ := hi.2 (p.m * Q - e) (sub_pos.mpr hb)
  exact ⟨u, by linarith⟩

end SSZPaper.Analytic

#print axioms SSZPaper.Analytic.quartic_small_charge_binding_profiles
