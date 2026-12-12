import SSZPaperAll
import B01_profil_kollaps

/-! W01 – Widerlegung der formalen Zielformulierung von T07 (Nachtrag der Koordination, 11.12.2026).
    Dieser Block ist der einzige Zusatz: Die beiden Importzeilen oben und alles unterhalb dieses Blocks sind
    die Sonde C der Gegenprüfung T07 (Arbeitsbereich gegenpruefung-t07/module/sonde_c.lean, SHA-256
    ae61443f2b753d3f4b95e03e70cc89d563c198d33715240da8751baec79eaa2a), wörtlich übernommen.
    Die Voraussetzung `B01_profil_kollaps` ist eine bytegleiche Kopie aus beweisversuche/T06
    (SHA-256 7fb6fc9bef987290da3fa4090ce121e7f3c3a62a4655b329c21e3c49e83c4c6d).
    Kein axiom, kein sorry. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory SSZPaper.Analytic

/-! Sonde C der Gegenprüfung T07 (Ordner gegenpruefung-t07, 2026-12-11).
    Frage (b)/(c) des Gegenprüfungsaufrufs: Ist die Kollapsfamilie aus
    beweisversuche/T06/B01_profil_kollaps.lean für `QuarticAdmissible`
    zulässig, und was folgt daraus für `QuarticSmallChargeTarget`?

    Vorgehen: B01 wurde von mir gegen die Lauf-12-Bauausgaben nach-übersetzt
    (ENDE 0; 51 Axiomzeilen, sämtlich [propext, Classical.choice,
    Quot.sound]); hier wird ausschließlich sein kompiliertes
    `quartic_functional_arbitrarily_small` benutzt. Die Nichtnegativität des
    Funktionals leite ich selbst aus Korpus-Sätzen her (kein B01-Satz).
    Ergebnis: aus Beliebig-Kleinheit plus Zeugen-Eindeutigkeit folgt
    ¬ QuarticSmallChargeTarget p. Kein axiom, kein sorry. -/

/-- Selbst hergeleitet (nur Korpus): das quartische Funktional ist
    punktvoll nichtnegativ. -/
theorem sonde_quartic_nonneg (p : Parameters) (Q : ℝ) (u : QuarticDomain p) :
    0 ≤ quarticFunctional p Q u := by
  have hwn : 0 < weightedNorm u.1.1 u.1.2 := u.2.1.2.1
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hq : 0 ≤ Q ^ 2 / (4 * weightedNorm u.1.1 u.1.2) :=
    div_nonneg (sq_nonneg Q) (le_of_lt (mul_pos h4 hwn))
  unfold quarticFunctional quarticEnergy gravityEnergy
  linarith [hq, matterT_nonnegative u.1.1, weightedV_nonnegative p u.1.1 u.1.2,
    W2_nonnegative p u.1.2, W4_nonnegative p u.1.2]

/-- Allgemeiner Schluss: beliebig kleine zulässige Energien + Zeugen-
    Eindeutigkeit machen die Zielkonjunktion `0 < e` unerfüllbar. -/
theorem sonde_T07_false_of_small (p : Parameters)
    (hsmall : ∀ Q eps : ℝ, 0 < eps → ∃ u : QuarticDomain p,
      quarticFunctional p Q u < eps) :
    ¬ QuarticSmallChargeTarget p := by
  intro h
  obtain ⟨Q0, hQ0, rest⟩ := h
  have hQ : (0 : ℝ) < Q0 / 2 := by linarith
  have hs : Q0 / 2 < Q0 := by linarith
  obtain ⟨e, hi, he0, _, _⟩ := rest (Q0 / 2) hQ hs
  have hz : SSZPaper.InfimumWitness (quarticFunctional p (Q0 / 2)) 0 :=
    ⟨fun u => sonde_quartic_nonneg p (Q0 / 2) u, fun eps heps => by
      obtain ⟨u, hu⟩ := hsmall (Q0 / 2) eps heps
      exact ⟨u, by linarith⟩⟩
  have huniq := SSZPaper.infimum_witness_unique (quarticFunctional p (Q0 / 2)) e 0 hi hz
  exact (ne_of_gt he0) huniq

/-- Angewandt auf die B01-Kollapsfamilie: das Ziel T07 ist als formale
    Aussage falsch. -/
theorem sonde_T07_falsch (p : Parameters) : ¬ QuarticSmallChargeTarget p :=
  sonde_T07_false_of_small p (fun Q eps heps =>
    quartic_functional_arbitrarily_small p Q eps heps)

#print axioms sonde_quartic_nonneg
#print axioms sonde_T07_false_of_small
#print axioms sonde_T07_falsch
