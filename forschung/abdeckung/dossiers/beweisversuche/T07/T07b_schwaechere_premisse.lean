import SSZPaperAll

set_option autoImplicit false

/-! T07, Beweisversuch b (neuer Teilbeweis):
    Variante von `quartic_existence_from_compactness` (SSZClosureLogic.lean,
    Zeilen 203-218) mit genuin schwaecherer Voraussetzung: Das strikte
    Bindungstestprofil wird nur auf dem festen Intervall (0, Qc) gebraucht,
    nicht fuer alle Ladungen. Das Q0 des Ziels wird dann min Q0(Kompaktheit),
    Qc. Beweisschritte identisch mit dem vorhandenen Satz, aber mit
    `min`-Zusammensetzung. -/

namespace SSZPaper.Analytic

theorem quartic_existence_from_compactness_small (p : Parameters) (Qc : ℝ)
    (hQc : 0 < Qc)
    (hp : QuarticPositiveInfimumTarget p)
    (hbind : ∀ Q, 0 < Q → Q < Qc → ∃ u : QuarticDomain p,
      quarticFunctional p Q u < p.m * Q)
    (hc : QuarticCompactnessTarget p) :
    QuarticSmallChargeTarget p := by
  obtain ⟨Q0, hQ0, hc'⟩ := hc
  refine ⟨min Q0 Qc, lt_min hQ0 hQc, ?_⟩
  intro Q hQ hsmall
  obtain ⟨e, he, hi⟩ := hp Q hQ
  obtain ⟨u, hu⟩ := hbind Q hQ (lt_of_lt_of_le hsmall (min_le_right _ _))
  have hb := lt_of_le_of_lt (hi.1 u) hu
  obtain ⟨seq, hs⟩ := SSZPaper.minimizing_sequence_from_witness _ _ hi
  obtain ⟨v, _, _, _, hm, _, _⟩ :=
    hc' Q hQ (lt_of_lt_of_le hsmall (min_le_left _ _)) e seq hs
  exact ⟨e, hi, he, hb, v, hm⟩

end SSZPaper.Analytic

#print axioms SSZPaper.Analytic.quartic_existence_from_compactness_small
