import SSZPaperAll
import V01_Grundlagen
import B01_profil_kollaps

/-! Sonde W08 – Widerlegung der formalen Zielformulierung T08
    (`QuarticCompactnessTarget`), entwickelt im Arbeitsbereich
    widerlegung-t08/ (11.12.2026). Voraussetzungen:
    - `B01_profil_kollaps` (bytegleiche Kopie aus beweisversuche/T06,
      SHA-256 7fb6fc9bef987290da3fa4090ce121e7f3c3a62a4655b329c21e3c49e83c4c6d):
      Kollapsfamilie, `quartic_functional_nonnegative`,
      `quartic_functional_arbitrarily_small`.
    - `V01_Grundlagen` (unveraenderter Beweisversuch des Ordners T08):
      `T08.V01.quartic_functional_strict_positive` (punktmassige strikte
      Positivitaet fuer Q <> 0).
    Beweisidee (T06-Dossier § 3.4): das formale Infimum ist 0; zu `e = 0`
    liefert `SSZPaper.minimizing_sequence_from_witness` eine minimierende
    Folge; die geforderte `GlobalMinimum`-Konklusion erzwinge
    `E u = 0` (minimizer_attains_infimum), widerspricht der punktmassigen
    strikten Positivitaet. Kein axiom, kein sorry. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory SSZPaper.Analytic

/-- Das formale Infimum des quartischen Funktionals ist 0 (aus der
    Kollapsfamilie B01). -/
theorem w08_infimum_zero (p : Parameters) (Q : ℝ) :
    SSZPaper.InfimumWitness (quarticFunctional p Q) 0 :=
  ⟨fun u => quartic_functional_nonnegative p Q u, fun eps heps => by
    obtain ⟨u, hu⟩ := quartic_functional_arbitrarily_small p Q eps heps
    exact ⟨u, by linarith⟩⟩

/-- Das Ziel T08 ist formal falsch. -/
theorem w08_t08_false (p : Parameters) : ¬ QuarticCompactnessTarget p := by
  intro h
  obtain ⟨Q0, hQ0, rest⟩ := h
  have hQ : (0 : ℝ) < Q0 / 2 := by linarith
  have hs : Q0 / 2 < Q0 := by linarith
  have hz := w08_infimum_zero p (Q0 / 2)
  obtain ⟨seq, hseq⟩ :=
    SSZPaper.minimizing_sequence_from_witness (quarticFunctional p (Q0 / 2)) 0 hz
  obtain ⟨u, index, shift, -, hgm, -, -⟩ :=
    rest (Q0 / 2) hQ hs 0 seq hseq
  have hatt := SSZPaper.minimizer_attains_infimum (quarticFunctional p (Q0 / 2)) 0 u hz hgm
  have hpos := T08.V01.quartic_functional_strict_positive p (Q0 / 2) (ne_of_gt hQ) u
  linarith

#print axioms w08_infimum_zero
#print axioms w08_t08_false
