import SSZPaperAll

set_option autoImplicit false

/-! T07, Beweisversuch i (Reproduktion):
    Wörtliche Nachführung des Satzes `SSZPaper.Analytic.quartic_existence_from_compactness`
    aus `SSZClosureLogic.lean` (Zeilen 203-218, Typliste SSZ-GM.txt Zeile 281):
    T07 folgt aus T06 (`QuarticPositiveInfimumTarget`), einem strikten
    Bindungstestprofil fuer jede positive Ladung und dem Kompaktheitsziel T08.
    Die reproduzierte Aussage ist Wort fuer Wort die der Typliste; der Beweis
    ist hier neu geschrieben (andere Taktikstruktur) und beruft sich nicht
    auf den Originalsatz. Sie zeigt die Zerlegung von T07 in genau drei
    Eingaben; keine dieser drei ist im Korpus bewiesen. -/

namespace SSZPaper.Analytic

theorem quartic_existence_from_compactness_repro (p : Parameters)
    (hp : QuarticPositiveInfimumTarget p)
    (hbind : ∀ Q > 0, ∃ u : QuarticDomain p,
      quarticFunctional p Q u < p.m * Q)
    (hc : QuarticCompactnessTarget p) :
    QuarticSmallChargeTarget p := by
  obtain ⟨Q0, hQ0, hcomp⟩ := hc
  refine ⟨Q0, hQ0, fun Q hQ hsmall => ?_⟩
  obtain ⟨e, he, hi⟩ := hp Q hQ
  obtain ⟨u, hu⟩ := hbind Q hQ
  have hb : e < p.m * Q := lt_of_le_of_lt (hi.1 u) hu
  obtain ⟨seq, hseq⟩ := SSZPaper.minimizing_sequence_from_witness _ _ hi
  obtain ⟨v, _, _, _, hmin, _, _⟩ := hcomp Q hQ hsmall e seq hseq
  exact ⟨e, hi, he, hb, v, hmin⟩

end SSZPaper.Analytic

#print axioms SSZPaper.Analytic.quartic_existence_from_compactness_repro
