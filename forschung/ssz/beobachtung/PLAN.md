# SSZ, Michelson–Morley, Sagnac und Beobachtungsunterbestimmtheit – Bestandsaufnahme und Arbeitsplan

Stand: 10. Dezember 2026 (ZCode, Koordination); den Stand der Arbeit nennt der letzte Eintrag des Protokolls in Abschnitt 6. Kein Abschluss: Dieser Ordner hält den Stand eines neuen
Forschungs- und Formalisierungsauftrags fest, der den Masterprompt ergänzt ([Auftragskopie](AUFTRAG_ERWEITERUNG_2026-12-10.md),
SHA-256 `2dea9df7631616504b37f22dfe26b7377c2ea5be27c69bfa639d3da788325561`). Autoren der SSZ-Formalisierungen sind
Lino Casu und Carmen Casu mit den Werkzeugen ChatGPT/Bingsi, Hermes, ZCode und Codex; die ursprüngliche SSZ-Theorie und
ihre physikalische Intuition stammen von Carmen. Neue Texte in diesem Ordner sind nicht von Carmen autorisiert.

Das Arbeitsjournal des Gesamtauftrags liegt unter `forschung/abdeckung/audit/` (Einträge `EXT-00` ff.). Alles hier ist
Arbeitsstand, bis es den Prüfungen in Abschnitt 4 standgehalten hat.

## 1. Was schon bewiesen ist (Bestand vom 10.12.2026)

Alle 15 im Auftrag genannten Sätze stehen im strikten Replay (Lauf 11) und sind kernelgeprüft; die Axiombasis ist in
jedem Fall `[propext, Classical.choice, Quot.sound]`. Zehn sind zusätzlich mit Nanoda nachgerechnet, fünf liegen in
teilweise geprüften Modulen (`NANODA_VERIFICATION.json`). Schreibweise: T± = L/(c ∓ v), T₀ = L/c, γ(β) = (1−β²)^(−1/2),
η(β) = artanh β.

| Datei (SHA-256) | Satz | Aussage |
|---|---|---|
| `traversal-uhr/SagnacFactorization.lean` (`94a46ae3…6931`, 279 Zeilen, 12 Sätze, Namensraum `InnerSegmentation`) | `galilean_acoustic_counterexample` | Für L, c_s > 0, \|v\| < c_s und **keine** Zeitdilatation (D_gal = 1): √(T₊T₋)/T₀ = γ(v/c_s), τ± = T₀·cosh η·e^(±η), τ₊τ₋ = T₀²γ² |
| | `sagnac_geom_mean`, `sagnac_arith_mean` | √(T₊T₋)/T₀ = γ(v/c); (T₊+T₋)/(2T₀) = γ(v/c)² |
| | `sagnac_rapidity_factorization` | T± = T₀·cosh η·e^(±η) |
| | `proper_time_identities` | Mit D_in = 1/cosh η: τ± = T₀·e^(±η); τ₊τ₋ = T₀²; τ₊+τ₋ = 2T₀γ; τ₊−τ₋ = 2T₀γβ; c(τ₊+τ₋)/2 = γL |
| `carmen-core/CarmenCore/Factorization.lean` (`fe62dc81…0b19`, 62 Zeilen, 7 Sätze, Namensraum `CarmenCore`) | `total_rate_degeneracy` | totalRate (k·i) (o/k) = totalRate i o für i, o, k ≠ 0 |
| | `factors_not_identified` | totalRate 1 2 = totalRate 2 1 ∧ 1 ≠ 2 |
| | `factorization_rectangle`, `rectangle_factorization` | Produktform ⇔ Rechteckidentität D_{ij}D_{kl} = D_{il}D_{kj}; Rückrichtung unter D_{i₀j₀} ≠ 0 |
| | `factorization_unique_normalized` | a_{i₀} = a'_{i₀} = 1, b_{j₀} ≠ 0, a_i b_j = a'_i b'_j ⇒ a = a' ∧ b = b' |
| `traversal-uhr/InnerOuterSegmentation.lean` (`fb4825bc…0c7`, 185 Zeilen, 7 Sätze, Namensraum `InnerSegmentation`) | `gauge_ambiguity` | 1/(h·S_i·(S_o/h)) = 1/(S_i·S_o) für h > 0 |
| | `gauge_factor_exists` | 1/(S_i1·S_o1) = 1/(S_i2·S_o2) ⇒ es gibt h > 0 mit S_i2 = h·S_i1 ∧ S_o2 = S_o1/h |
| | `stationary_metric_factorization` | √(A − B(Ω−ϖ)²/c²) = √A·√(1 − v_local²/c²) = 1/(S_in·S_out) |
| | `coord_vs_local_velocity_mismatch` | Mit A ≠ 1 ist √(A − BΩ²/c²) ≠ √A·√(1 − (√B·Ω)²/c²) |
| | `three_platform_acceleration_invariance` | a_i = γ²v²/R_i: a₁/a₂ = R₂/R₁; R₁ ≠ R₂ ⇒ a₁ ≠ a₂ |

Einordnung für den neuen Auftrag: Der Bestand enthält (a) den einfachsten Fall „O(A) = O(B) ⇏ A = B“ (Gesamtrate
identifiziert die Faktoren nicht), (b) die Eichgruppe der Segmentierung mit Invariante und vollständiger Orbitzuordnung
für positive Faktoren, (c) die Identifizierungsseite (Rechteckkriterium, Eindeutigkeit nach Normierung) und (d) das
akustische Gegenmodell zur Rapiditätsfaktorisierung. Nicht vorhanden sind: allgemeine Beobachtungsräume, Michelson–Morley
in den Modellen A bis F, Reihenentwicklungen mit Restgliedern, der gemeinsame Rahmen Sagnac/Michelson–Morley, der
Korrelationskern aus V16 in Lean, Braneworld-Geometrie, experimentelle Grenzen und die Unterscheidung der vier
Äquivalenzbegriffe. Die Sobolev–Morrey-Abschätzungen in `SSZEnergyBridges.lean` sind davon zu trennen.

## 2. Bauplan der Lean-Module (Ordnervorschlag; Namen sind Vorschläge des Auftrags)

Neue Gruppe `SSZ-Beobachtung` in `forschung/module.json` mit Quellwurzel `forschung/ssz/beobachtung/`, damit jeder Satz in
den strikten Replay geht (Kernel, Axiomabfrage, Nanoda). Vorgesehen, in Abhängigkeitsreihenfolge:

1. `ObservationalEquivalence.lean` – Zustandsraum, Beobachtungsabbildung, Beobachtungsäquivalenz, Klassen, Quotient;
   Rekonstruktion ⇔ Injektivität; Nichtinjektivität ⇔ kein Links-Inverses.
2. `Identifiability.lean` – gemeinsame Injektivität einer Familie von Observablen, trennende Familien, verborgene
   Parameter, Hierarchie der vier Äquivalenzbegriffe (mathematisch, physikalisch, empirisch für eine Experimentklasse,
   Übereinstimmung einzelner Messwerte) mit Implikationen und Gegenbeispielen für die Umkehrungen.
3. `InverseObservableStability.lean` – Stabilität bei endlicher Messgenauigkeit (Modul einer inversen Abbildung),
   injektiv, aber instabil (Gegenbeispiel).
4. `SegmentationGauge.lean` – volle Transformationsgruppe von D = 1/(S_in·S_out), Orbits, Invarianten, Normierungen als
   Schnitte, Fortführung der vorhandenen drei Sätze; Trennung redundanter Parametrisierung und physikalisch verschiedener
   Zustände.
5. `InterferometerGeometry.lean`, `MichelsonMorley.lean` – exakte Laufzeiten in den Modellen A bis F, beliebige
   Orientierung, Hin- und Rückweg, Phasenverschiebung; Taylorentwicklung mit Gültigkeitsbereich; Nullresultatbedingungen.
6. `GalileanCountermodels.lean`, `LorentzAetherEquivalence.lean`, `SynchronizationGauge.lean` – Gegenmodelle zu A,
   Äquivalenz B/C unter Kompensation, Synchronisationskonventionen.
7. `SagnacMichelsonComparison.lean` – T±, Summe und Differenz, gerade und ungerade Anteile, Reihen mit Konvergenz und
   exaktem Restglied; Trennung Rotation und Translation; was zusätzliche Beobachtungen unterscheiden.
8. `CorrelationIdentifiability.lean` – I(β), G(β), Reihen, Mittelung als Informationsverlust, Vorzeichenverlust gerader
   Observablen, Umkehrung und Fehlerverstärkung, Winkelmomente; Anschluss an den Korrelationskern aus V16.
9. `BraneworldGeometry.lean`, `BraneworldObservability.lean` – M⁴ × S¹, induzierte Brane-Metrik, globale Brechung der
   Lorentzsymmetrie bei bewegter Brane, Bulk-Kausalität als Überlichtausbreitung auf der Brane (Greene, Kabat, Levin,
   Menon, arXiv:2206.13590v2, Gleichungen 1–12), Beobachtungssektor-Satz („blinde Aliens“).
10. `ExperimentalBounds.lean` – exakte inverse Schranke Δc/c = γ − 1 ⇒ β, Fehlerfortpflanzung; Zuordnung zu SSZ nur mit
    genannter physikalischer Annahme.
11. `SSZObservationalSynthesis.lean` – Zusammenschau; konstruktive Möglichkeiten und Ausschlusssätze.

## 3. Arbeitsgruppen (Auftrag Abschnitt 12)

| Gruppe | Thema | Module | Stand |
|---|---|---|---|
| A | Michelson–Morley und Interferometergeometrie | 5, 6 | in Arbeit seit 20:18 UTC (erste Datei `InterferometerGeometry.lean`) |
| B | Sagnac, Laufzeitreihen, Eigenzeit | 7 | Auftrag geschrieben (`auftraege/gruppe-B.md` im Arbeitsbereich), Start bei freiem Platz |
| C | Beobachtungsäquivalenz, inverse Probleme | 1–3 | in Arbeit seit 20:12 UTC (erste Datei `ObservationalEquivalence.lean`) |
| D | Braneworld, verborgene Referenzstruktur, Kausalität | 9 | Auftrag geschrieben; Originalquelle lokal gesichert (siehe Protokoll) |
| E | innere und äußere Segmentierung | 4 | offen |
| F | Korrelationsgeometrie und Informationsrekonstruktion | 8 | offen |
| G | experimentelle Grenzen und Literatur | 10 | Auftrag geschrieben (Netz nur lesend für öffentliche Quellen) |
| H | unabhängige Kritik, Gegenbeispiele, Verifikation | alle | offen |

Harte Regeln für jede Gruppe: kein `sorry`, `admit`, `axiom`, `native_decide`, keine Linter-Abschaltung, keine
Zirkelschlüsse; keine bloßen Zahlenidentitäten anstelle der Sätze; zu jedem Satz eine deutsche Begleitnotiz mit
Voraussetzungen, Aussage in Worten und dem, was er nicht zeigt; jede Datei mit `#print axioms` für jeden Satz.

## 4. Prüfungen, die jede Gruppe bestehen muss

1. Striker Replay der Gruppe (`forschung/replay.py`, Lauf gegen `forschung/module.json`), Endecode 0.
2. Axiom-Audit: nur die drei erlaubten Axiome, für jeden Satz.
3. Nanoda-Replay für öffentliche Sätze, soweit unterstützt.
4. Semantischer Vergleich: jede formalisierte Aussage wird ihrer mathematischen Originalaussage (Manuskript, Paper mit
   Gleichungsnummer oder Textstelle) gegenübergestellt; Abweichungen in Stärke oder Inhalt werden benannt.
5. Unabhängige Gegenprüfung durch Gruppe H (eigener Arbeiter, liest Quelle und Lean-Datei).

## 5. Abgaben (Auftrag Abschnitt 13)

Manuskript „Segmented Spacetime – Observational Underdetermination, Hidden Structure and Relativistic Identifiability“
(LaTeX und PDF), eigenständiges Lean-Projekt (Modulliste, Pins, Belege, Prüfsummen), Reproduktionsprogramme, symbolische
und numerische Kontrollen, Quellenverzeichnis, Proof-Coverage-Matrix, Voraussetzungsregister, Gegenbeispielregister,
Register offener Fragen, experimentelle Falsifikationsmatrix, korrigiertes versioniertes Forschungsarchiv, aktualisierte
TOA-Synthese, englische Kurzfassung. Alle: offen.

## 6. Protokoll

- 10.12.2026, 19:40 UTC: Auftrag erhalten und als `EXT-00` ins Journal aufgenommen; Auftragskopie abgelegt.
- 10.12.2026, 20:00 UTC: Die 15 genannten Sätze im Replay-Beleg nachgeschlagen (Abschnitt 1). Originalpaper gefunden:
  arXiv:2206.13590v2 (Greene, Kabat, Levin, Menon, 2022); Gleichungen 1–12 gelesen (Metrik, Boost, Identifikation,
  induzierte Brane-Metrik, Brane-Kausalität \|x′\| ≤ t′ gegen Bulk-Kausalität \|x′\| ≤ γt′).
- 10.12.2026, 20:12 und 20:18 UTC: Gruppen C (Beobachtungsäquivalenz, Identifizierbarkeit, Stabilität) und A
  (Interferometergeometrie, Michelson–Morley, Ätheräquivalenz, Synchronisationseichung, verborgene Struktur) gestartet;
  Arbeitsbereich außerhalb des Repos mit Bauskript gegen die Bauausgaben von Lauf 11 und Kurzanleitung.
- 10.12.2026, 20:36 UTC: Schlagwortsuche nach verwandten Aussagen über alle 513 Textgrundlagen der Abdeckung (18 Muster,
  Tabelle im Arbeitsbereich `notizen/SUCHE_VERWANDTE_schlagworte.md`): Michelson, Morley, Kennedy–Thorndike, Ives–Stilwell,
  Fizeau, Braneworld, Greene, Unterbestimmtheit und Beobachtungsäquivalenz haben keinen Treffer; Sagnac 349 Zeilen in
  63 Dateien, artanh 101 in 60, Identifizierbarkeit 159 in 64. Das ist eine Vorarbeit: Ein fehlender Treffer schließt eine
  verwandte Aussage unter anderer Bezeichnung nicht aus, ein Treffer beweist keine; die inhaltliche Prüfung steht aus.
- 10.12.2026, 20:42 UTC: Originalquelle Greene, Kabat, Levin, Menon (arXiv:2206.13590v2) als LaTeX-Quelle und PDF in den
  Arbeitsbereich geladen (Hashes im Arbeitsbereich `quellen/QUELLEN.md`; nicht im Repo). Gleichungsnummern (1) bis (14) an der
  Reihenfolge der `equation`-Umgebungen nachgezählt; (13) und (14) sind die Einhüllende, im Auftrag nicht genannt.
- 10.12.2026, 20:46 UTC: Auftragsdateien der Gruppen B, D, E, F, G, H geschrieben (Arbeitsbereich `auftraege/`). Korrektur der
  Kurzanleitung: Modulnamen sind `SagnacFactorization`, `InnerOuterSegmentation`, `CarmenCore.Factorization` (nicht
  `InnerSegmentation`); Bauskript baut nur noch tatsächlich importierte eigene Module neu. Kein Satz der neuen Gruppen ist
  bisher abgenommen.
