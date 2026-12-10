import SSZPaperAll

set_option autoImplicit false

noncomputable section

open SSZPaper.Analytic

/-! A01 – Reproduktion (Kategorie b). Die beiden in `SSZEnergyBridges.lean`
    bereits vorhandenen Reduktionen des Ziels
    `QuarticPositiveInfimumTarget` werden hier eigenstaendig nachgebaut
    (gleiche Aussagen, eigener Beweistext), um zu zeigen, dass sie wirklich
    aus den vorhandenen Bausteinen folgen. Kein neues mathematisches
    Ergebnis; das Ziel bleibt bedingt an zwei unproven Eingaben:
    `Nonempty (QuarticDomain p)` und `LowEnergyLapse` bzw.
    `MorreyCubeBound`. -/

theorem reduktion_aus_lapse (p : Parameters)
    (hne : Nonempty (QuarticDomain p))
    (hL : ∀ Q > 0, ∃ E0 > 0, LowEnergyLapse p Q E0) :
    QuarticPositiveInfimumTarget p := by
  intro Q hQ
  obtain ⟨E0, hE0, hl⟩ := hL Q hQ
  obtain ⟨a, ha, hbound⟩ := quartic_functional_positive_bound p Q E0 hQ hE0 hl
  obtain ⟨e, hea, hi⟩ :=
    infimum_witness_from_lower_bound (quarticFunctional p Q) hne a hbound
  exact ⟨e, lt_of_lt_of_le ha hea, hi⟩

theorem reduktion_aus_morrey (p : Parameters)
    (hne : Nonempty (QuarticDomain p))
    (hM : ∀ Q > 0, ∃ C > 0, MorreyCubeBound p Q C) :
    QuarticPositiveInfimumTarget p := by
  apply reduktion_aus_lapse p hne
  intro Q hQ
  obtain ⟨C, hC, h⟩ := hM Q hQ
  exact ⟨1 / (8 * C), by positivity, morrey_cube_yields_lapse p Q C hC h⟩

#print axioms reduktion_aus_lapse
#print axioms reduktion_aus_morrey
#print axioms SSZPaper.Analytic.quartic_positive_infimum_from_lapse
#print axioms SSZPaper.Analytic.quartic_positive_infimum_from_morrey
