import SSZPaperAll
import B01_profil_kollaps

/-! W01 – Widerlegung der formalen Zielformulierung von T09
    (`SSZPaper.Plateau.FinitePlateauTarget`, SSZQuarticPlateau.lean:210-217;
    Nachtrag 2 der Koordination: Kollapsbefund, 11.12.2026).

    Grundlage: B01_profil_kollaps (bytegleiche Kopie aus beweisversuche/T06,
    SHA-256 7fb6fc9bef987290da3fa4090ce121e7f3c3a62a4655b329c21e3c49e83c4c6d)
    liefert Nichtnegativitaet und Beliebig-Kleinheit des quartischen
    Funktionals; daraus folgt hier der Nullzeugen `InfimumWitness E_Q 0`
    fuer jedes Q. Mit der Zeugen-Eindeutigkeit (`infimum_witness_unique`)
    erzwingt Konjunktiv (A) `e Q = 0` fuer alle Q > 0, Konjunktiv (D) am
    Punkt `Q = QStar > 0` damit `EStar = 0` – im Widerspruch zur
    Bereichsbedingung `EStar > 0`. Zusaetzlich dokumentiert:
    Konjunktiv (C) widerspricht der punktweisen strikten Positivitaet
    (`w01_kein_globalminimum`); Konjunktiv (E) ist im formalen Modell
    dagegen wahr (es gibt ueberhaupt kein globales Minimum).

    Vorher als Sonde `sonde_w09.lean` im Arbeitsbereich
    widerlegung-t09/ gegen die Lauf-12-Bauausgaben geprueft (ENDE 0,
    08:25:18-08:25:21 UTC); identischer Beweistext. Kein axiom, kein
    sorry, keine Zusatzvoraussetzungen. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory SSZPaper.Analytic

/-- Das formale Infimum des quartischen Funktionals ist 0 (aus B01:
    Nichtnegativitaet + Beliebig-Kleinheit). -/
theorem w01_infimum_null (p : Parameters) (Q : ℝ) :
    SSZPaper.InfimumWitness (quarticFunctional p Q) 0 :=
  ⟨fun u => quartic_functional_nonnegative p Q u, fun eps heps => by
    obtain ⟨u, hu⟩ := quartic_functional_arbitrarily_small p Q eps heps
    exact ⟨u, by linarith⟩⟩

/-- Punktvoll strikt positive Energie für Q > 0 (wie V07.funktional_positiv). -/
theorem w01_funktional_strikt_positiv (p : Parameters) (Q : ℝ) (hQ : 0 < Q)
    (u : QuarticDomain p) : 0 < quarticFunctional p Q u := by
  have hwn : 0 < weightedNorm u.1.1 u.1.2 := u.2.1.2.1
  have hq : (0:ℝ) < Q ^ 2 / (4 * weightedNorm u.1.1 u.1.2) :=
    div_pos (pow_pos hQ 2) (mul_pos (by norm_num : (0:ℝ) < 4) hwn)
  unfold quarticFunctional quarticEnergy gravityEnergy
  linarith [hq, matterT_nonnegative u.1.1, weightedV_nonnegative p u.1.1 u.1.2,
    W2_nonnegative p u.1.2, W4_nonnegative p u.1.2]

/-- Kein globales Minimum für Q > 0: Minimierer träfe den Zeugenwert 0,
    widerspricht der punktweisen strikten Positivität. -/
theorem w01_kein_globalminimum (p : Parameters) (Q : ℝ) (hQ : 0 < Q) :
    ¬ ∃ u, SSZPaper.GlobalMinimum (quarticFunctional p Q) u := by
  rintro ⟨u, hu⟩
  have hnull : quarticFunctional p Q u = 0 :=
    SSZPaper.minimizer_attains_infimum (quarticFunctional p Q) 0 u
      (w01_infimum_null p Q) hu
  have hpos := w01_funktional_strikt_positiv p Q hQ u
  linarith

/-- Das Ziel T09 ist als formale Aussage falsch: (A) erzwingt mit der
    Zeugen-Eindeutigkeit `e QStar = 0`, (D) am Punkt QStar erzwingt
    `e QStar = EStar`, zusammen `EStar = 0` im Widerspruch zu `EStar > 0`. -/
theorem w01_ziel_falsch (p : Parameters) :
    ¬ SSZPaper.Plateau.FinitePlateauTarget p := by
  intro h
  obtain ⟨EStar, hEpos, QStar, hQpos, e, hzeug, _, _, hplateau, _⟩ := h
  have hze : SSZPaper.InfimumWitness (quarticFunctional p QStar) (e QStar) :=
    hzeug QStar hQpos
  have hnull : e QStar = 0 :=
    SSZPaper.infimum_witness_unique (quarticFunctional p QStar) (e QStar) 0 hze
      (w01_infimum_null p QStar)
  rw [hplateau QStar (le_refl QStar)] at hnull
  exact absurd hnull (ne_of_gt hEpos)

#print axioms w01_infimum_null
#print axioms w01_funktional_strikt_positiv
#print axioms w01_kein_globalminimum
#print axioms w01_ziel_falsch
