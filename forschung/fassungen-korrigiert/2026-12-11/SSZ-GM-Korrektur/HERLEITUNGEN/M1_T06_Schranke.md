# M1 – T06: ausdrückliche untere Schranke des quartischen Funktionals (Korollar)

Herleitung: ZCode (im Auftrag von Lino und Carmen Casu). Stand 2026-12-11T22:57:21Z (UTC, gemessen).
Ebene A zum Modul `korrektur.M1T06Schranke` (`m1/ssz/korrektur/M1T06Schranke.lean`, SHA-256
`63ad9bc926668b35d1d75ade324bb5a376ecf4ae04128d3e00d3ace7d8603222`, 5 Theoreme). Anlass: Das Prüfdokument
„SSZ – Nachprüfung des aktuellen Forschungsarchivs vom 11.12.2026“ (D-AUF-08) gibt für T06 die eckige Schranke
min{ℓ/(288√3·G), m*·Q/4} an; sie war in der formalen Kette nur stückweise enthalten (quartic_functional_gap mit
unbestimmtem E₀). Dieses Modul löst sie als eigener Satz.

**Prüfstand (nur Verifiziertes).** Ebene 1 (Kernel): Sonde `korrektur/SondeT06Schranke` ENDE 0 um 22:24:21Z; Modulbau
ENDE 0 um 22:24:39Z (`-DwarningAsError=true`, Toolchain `leanprover--lean4---v4.35.0-rc4`). Ebene 2: `#print axioms`
über alle 5 Theoreme des Moduls: ausnahmslos `[propext, Classical.choice, Quot.sound]`.
Ebene 3 (Compile, Volldiagnose, Leanexport, Nanoda): pruefung-korrektur-5 (20 Module STRENG_NANODA, 22:25:13–22:38:58Z,
699 Nanoda-Sätze; korrektur.M1T06Schranke 12/12 Deklarationen, 0 fehlend, 0 fremde Axiome) und nach der Umbenennung in
korrektur.M1Kern erneut pruefung-korrektur-6 (20 Module STRENG_NANODA, 22:42:15–22:57:21Z, 699 Nanoda-Sätze;ebenfalls 12/12).
Quelle unverändert `63ad9bc926668b35d1d75ade324bb5a376ecf4ae04128d3e00d3ace7d8603222` in beiden Läufen.

## 1. Aussage

Für alle Parameter p (m > 0, 0 < λ < m², b > 0, G > 0, ℓ > 0), alle Ladungen Q > 0 und jedes quartisch admittierte
Profil u = (f, y):

    min{ ℓ/(288√3·G), m*·Q/4 } ≤ E_Q⁽⁴⁾(u) = quarticFunctional p Q u,        `quartic_energy_explicit_lower`

und es gibt einen Infimumszeugen e ≥ min{…} (`SSZPaper.InfimumWitness`: e ist größte untere Schranke des Funktionals):

    0 < min{ ℓ/(288√3·G), m*·Q/4 }  ∧  ∃ e, min{…} ≤ e ∧ InfimumWitness (quarticFunctional p Q) e,   `quartic_infimum_explicit`

Dabei ist m* = √(m² − λ). Die erste Zahl stammt aus der Morrey-Abschätzung (1/(8·C_M) mit C_M = 36√3·G/ℓ), die zweite
aus der Materieenergie. Die Schranke ist ausdrücklich, aber nicht scharf.

## 2. Beweis

Sei C := morreyC p = 36√3·G/ℓ > 0, E₀ := 1/(8C) = ℓ/(288√3·G).

**(1) Würfelschranke.** Für u ∈ QuarticDomain p gilt fast überall
z(x)³ ≤ C·(W₂ p y + W₄ p y) mit z := (1 − e^{y/2})₊ (`lapse_cube_estimate_of_morrey`, korrektur.M1Morrey: aus
`morreyMixed` für die Lapse-Funktion v = 2(1 − e^{t/2})/(1 + e^t) und `majorantChainRule`), und
W₂ + W₄ ≤ E_Q⁽⁴⁾(u) (`quartic_energy_ge`, korrektur.M1T06: Coulomb-Term ≥ 0 wegen weightedNorm > 0; matterT ≥ 0;
weightedV ≥ 0). Also z³ ≤ C·E_Q⁽⁴⁾(u) fast überall (`MorreyCubeBound p Q C`; `morreyCubeBound_of_lapse_cube`).

**(2) Niedrigenergie-Lapse-Schranke.** Ist E_Q⁽⁴⁾(u) ≤ E₀, so z³ ≤ C·E₀ = 1/8, also z ≤ 1/2 (für z > 1/2 wäre z³ > 1/8),
also 1 − e^{y/2} ≤ 1/2, also e^{y/2} ≥ 1/2, also e^y ≥ 1/4 fast überall (`lapse_from_cube_bound`,
`morrey_cube_yields_lapse`, korrektur.SSZEnergyBridges).

**(3) Materieenergie unter der Lapse-Schranke.** Mit d := 1/4 und e^y ≥ d fast überall:
- `weighted_integrated_lower`: (m*·d)²·N_w ≤ V_w mit N_w := ∫ e^{−4y}ρ, V_w := ∫ e^{−2y}·V(ρ).
  (Punktweise (m*)²·d²·e^{−4y}·ρ ≤ (m*)²·e^{−2y}·ρ ≤ e^{−2y}·V(ρ), weil d ≤ e^y und (m*)²·ρ ≤ V(ρ).)
- `SSZPaper.charge_lower_bound`: c·Q ≤ Q²/(4·N_w) + c²·N_w für c := m*·d (das ist (Q/(2√N_w) − c√N_w)² ≥ 0).
- Zusammengenommen (`gravity_energy_lower_of_lapse`): m*·Q/4 = c·Q ≤ Q²/(4N_w) + c²N_w ≤ Q²/(4N_w) + V_w ≤ E_Q⁽³⁾(u) ≤ E_Q⁽⁴⁾(u).

**(4) Fallunterscheidung.** Ist E_Q⁽⁴⁾(u) ≤ E₀, so nach (2), (3) m*·Q/4 ≤ E_Q⁽⁴⁾(u); ist E₀ < E_Q⁽⁴⁾(u), so trivial.
In beiden Fällen min{E₀, m*·Q/4} ≤ E_Q⁽⁴⁾(u) (`quartic_functional_gap`, `SSZPaper.quartic_gap_from_small_energy`).
Einsetzen von E₀ = ℓ/(288√3·G) (`eins_durch_acht_morreyC`: 8·36 = 288) gibt `quartic_energy_explicit_lower`.

**(5) Infimum.** `infimum_witness_from_lower_bound` (Vollständigkeit von ℝ): ist a ≤ E auf der nichtleeren
Domäne, so gibt es e ≥ a mit InfimumWitness E e; Nichtleere durch `nonempty_quarticDomain`. Positivität:
ℓ, G, m* > 0, Q > 0. ∎

## 3. Semantik (Prüfebene 4)

- Die Konstante ℓ/(288√3·G) hängt nicht von Q ab; m*·Q/4 wächst linear mit Q. Für kleine Q ist die Materieenergie die
  kleinere Schranke (wie im flachen Modell mit Infimum m·Q: dort ist m* = m, und die Abschätzung ist um den Faktor 4
  gröber, weil sie nur die untere Lapse-Schranke und das arithmetisch-geometrische Mittel benutzt).
- Nicht behauptet wird: Existenz eines Minimierers, Kompaktheit, Schärfe der Konstanten (T07, T08; D-AUF-08 P1).
- Die funktionale Definition (quarticFunctional, Domäne, Energien) ist unverändert die der Korrekturfassung.

## 4. Fünf getrennte Kategorien

**(1) Wiederverwendete Mathlib-Sätze:** keine über die bereits in der Kette verwendeten hinaus (die Brücke benutzt
`Real.exp_add`, Quadratungleichungen; siehe Mathlib-Protokolle der Module SSZEnergyBridges und SSZRegularization).

**(2) Eigene Hilfssätze (neu, kernelgeprüft):** `morreyC_pos`, `eins_durch_acht_morreyC`, `lowEnergyLapse_of_morrey`.

**(3) Eigene analytische Forschungsresultate:** `quartic_energy_explicit_lower`, `quartic_infimum_explicit` –
Korollare des bewiesenen T06; der analytische Gehalt stammt aus morreyMixed und der bereits geprüften Brücke.

**(4) Vollständig bewiesene ursprüngliche Hauptziele:** T02, T06 (unverändert).

**(5) Offene Beweisverpflichtungen:** schärfere Konstanten C₋ = 81√3G/(32ℓ), C± = 81√3G/(16ℓ) (D-AUF-08 P1);
globale obere Feldschranke (P2); T07, T08 (P3); T09 (P4).

## 5. Prüfstand im Detail

| Ebene | Gegenstand | Stand |
|---|---|---|
| 1 Kernel | Sonde ENDE 0, 22:24:21Z; Modul korrektur.M1T06Schranke ENDE 0, 22:24:39Z | erledigt |
| 2 Axiome | 5 Abfragen im Modul: nur propext, Classical.choice, Quot.sound | erledigt |
| 3 Nanoda | pruefung-korrektur-5 (22:25:13–22:38:58Z) und pruefung-korrektur-6 (22:42:15–22:57:21Z): je 20 Module STRENG_NANODA, 699 Nanoda-Sätze; korrektur.M1T06Schranke 12/12 | erledigt |
| 5 Repo | Gruppenlauf des Repo-Werkzeugs forschung/replay.py --nur SSZ-GM-Korrektur: ABGESCHLOSSEN 22:42:23–22:50:49Z (25 Module, 802 Theoreme, 802 Nanoda) | erledigt |
| 4 Semantik | Abschnitt 3 | erledigt (Dokument) |
