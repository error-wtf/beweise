# Mathematische Prüfung der Originalarbeiten

KI-assistierter Forschungsstand vom 13. Dezember 2026. Die Arbeiten bleiben unverändert.
Eine formale Herleitung betrifft genau die Aussage mit den im Lean-Typ aufgeführten
Voraussetzungen. Die Interpretation der Variablen und empirische Modellannahmen sind
eigenständige Fragen. Reparaturkandidaten sind keine Autorenerklärung.

| Fundstelle und Herleitung | Lean-Quellen | Grenze |
|---|---|---|
| [D035, D044, D046, D048](Winkel.md) | [Winkel](Winkel.lean) | Winkel, Periodenanteil und Wachstum getrennt |
| [D044, alle 34 Seiten](D044_DETAIL.md) | [Segmentgesetz](Segmentgesetz.lean) | Frequenz, endliche Moden, Mehrdeutigkeit und Energiedefinition |
| [D048 S. 17–19](Spirale.md) | [Spirale](Spirale.lean) | Zwei verschiedene Normierungen, keine Entscheidung über die Absicht |
| [D064 und D042](P3_Originalpruefung.md) | [Helizitaet](Helizitaet.lean), [Bezugsrahmen](Bezugsrahmen.lean) | Dispersion ab der Quadratik, lokale kollineare Geschwindigkeiten |
| [D052 und D053](P3_Originalpruefung.md) | [Linienabgleich](Linienabgleich.lean), [Nebelprofil](Nebelprofil.lean) | Rundungsintervalle, Profil, Einheiten und Parametergrenzen |
| [D045](D045.md) | [Lichtlaufzeit](Lichtlaufzeit.lean) | Schwellenradius und Gegenmodelle |
| [D049](D049_Dualitaet.md) | [DualVelocities](DualVelocities.lean), [Tabellenkontrolle](Tabellenkontrolle.lean) | Außenraum und Tabellenwerte |

Die [Zählkontrolle](../../abdeckung/dossiers/ORIGINAL_AUDIT_BATCH1_20261213.md)
rekonstruiert die ursprüngliche Zuordnung. Die [Quellenstichproben](STICHPROBEN_17.md),
die [Radialskala und Frequenzverhältnisse](Radialskala.md) sowie die
[ergänzenden Seitenbefunde](Ergaenzungen.md) zeigen weiteren Prüfbedarf.
Der Vollständigkeitsnachweis für alle 24 Arbeiten steht aus.

Exakte Typen und Axiome sind im [Satzregister](../../SATZREGISTER.md) unter
SSZ-Originale nachzuschlagen. Die zugehörigen Prüfprotokolle sind über die
[Quittung](../../belege/quittung.json) gebunden. Aus der Anzahl der Sätze lässt
sich kein Anteil vollständig bewiesener Originalaussagen berechnen.

Ergänzende Seitenprotokolle betreffen [D035, D046 und D048](Winkelquellen.md),
[D042 und D064](Einfall.md) sowie [D052 und D053](Gruppenfrequenz.md).
Sie enthalten auch analytische Prüfpunkte, für die noch kein Lean-Beweis vorliegt.

Seit dem 14.12.2026 ergänzt [BasicsFundament.lean](BasicsFundament.lean) (14 `#print axioms`-Theoreme, 34 Replay-Theoreme, `STRENG_NANODA`) die Grundlagen zu D036/D044: `quarter_turn_reference_four` (`N₀ = 4`), `clockRateInOut_*` & `inner_outer_gauge_non_uniqueness`, `energy_frequency_no_double_correction`, `coherent_vs_incoherent_real` & `interference_counterexamples` sowie den gewichteten tetraedrischen Segmenttensor `(S, A, B, C)` (`weightedTetMat_explicit_SABC`, `weightedTetMat_isotropic_iff`, `weightedTetMat_posDef`, `weightedTetMat_diag_equal_and_gap`, `antiTransitionMat_antisym_and_nonunique`).

