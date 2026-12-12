import SSZPaperAll

set_option autoImplicit false

/-! T07, Beweisversuch l (neuer Teilbeweis):
    Schärfste Form der Reduktionskette: Alle drei analytischen Eingaben
    werden nur auf dem kleinen-Ladungsintervall (0, Q0) gebraucht, und statt
    des vollen Kompaktheitsziels T08 genuegt dessen Minimiererexistenzteil
    (fuer minimierende Folgen aus dem Infimumzeugen). Gegenueber
    `quartic_existence_from_compactness` (Typliste SSZ-GM.txt Zeile 281:
    T06 und Bindung fuer ALLE Ladungen, T08 voll) und gegenueber Versuch b
    (T06 und T08 voll) ist jede Hypothese hier echt geschwaecht; die
    Beweisstruktur (Infimumzeugen, dann approximierende Folge nach
    `minimizing_sequence_from_witness`, dann Minimierer) ist dieselbe. -/

namespace SSZPaper.Analytic

theorem quartic_small_charge_from_local_pieces (p : Parameters) (Q0 : ℝ)
    (hQ0 : 0 < Q0)
    (hp : ∀ Q, 0 < Q → Q < Q0 →
      ∃ e > 0, SSZPaper.InfimumWitness (quarticFunctional p Q) e)
    (hbind : ∀ Q, 0 < Q → Q < Q0 → ∃ u : QuarticDomain p,
      quarticFunctional p Q u < p.m * Q)
    (hcomp : ∀ Q, 0 < Q → Q < Q0 → ∀ e : ℝ, ∀ seq : ℕ → QuarticDomain p,
      MinimizingSequence (quarticFunctional p Q) e seq →
      ∃ u, SSZPaper.GlobalMinimum (quarticFunctional p Q) u) :
    QuarticSmallChargeTarget p := by
  refine ⟨Q0, hQ0, ?_⟩
  intro Q hQ hsmall
  obtain ⟨e, he, hi⟩ := hp Q hQ hsmall
  obtain ⟨u, hu⟩ := hbind Q hQ hsmall
  have hb := lt_of_le_of_lt (hi.1 u) hu
  obtain ⟨seq, hs⟩ := SSZPaper.minimizing_sequence_from_witness _ _ hi
  obtain ⟨v, hm⟩ := hcomp Q hQ hsmall e seq hs
  exact ⟨e, hi, he, hb, v, hm⟩

end SSZPaper.Analytic

#print axioms SSZPaper.Analytic.quartic_small_charge_from_local_pieces
