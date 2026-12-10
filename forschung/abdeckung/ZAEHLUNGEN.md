# Erklärung der Zählungen

Alle Zahlen stammen aus der Quittung und den Typprotokollen des aktuellen Laufs (2026-12-10T13:27:09Z). Erzeugt von `tools/build_verification.py`; Tabellen in [ZAEHLUNGEN.json](ZAEHLUNGEN.json).

## Die verschiedenen Zahlen des Laufs

| Zahl | Bedeutung |
|---|---|
| 194 | geführte Einträge in der Quittung: 185 gezählte Forschungsmodule, 4 Basismodule, 4 Tore und 1 Ausnahmen; die Modulliste `forschung/module.json` führt jede Lean-Datei einmal |
| 2586 | Theoreme in den gezählten Forschungsmodulen: Diagnose jedes Theorems im Lauf, einschließlich automatisch erzeugter Hilfssätze der Taktiken und als `private` erklärter Sätze |
| 2601 | Einträge im Typprotokoll aller Gruppen: die 2586 Theoreme der Forschungsmodule plus 15 Theoreme der Basismodule. Vier Namen stehen in zwei Gruppen: `VolterraCore.*` in Mathverify und in den eigenen Quellsätzen (gleiche Quelle an zwei Orten, bytegleich) |
| 2444 | öffentliche Sätze, die Nanoda zusätzlich nachgerechnet hat: 2586 abzüglich 142 privater Deklarationen der Forschungsmodule |
| 1258 | Sätze, die im Quelltext der Forschungsmodule ausdrücklich deklariert sind. Von den übrigen 1328 tragen 1087 Namen im gesamten Typprotokoll einen führenden Unterstrich (automatisch erzeugte Hilfssätze: `_simp` aus Vereinfachungstaktiken, `_proof` aus Beweistaktiken); die übrigen sind weitere automatisch erzeugte oder private Deklarationen |
| 625 | davon Quelltext-Sätze in den SSZ-Gruppen: Gesamtmanuskript V1–V12 340, Carmen Core 0.4 213, Phasenmodelle V16–V24 72 |
| 772 | Abfragen (`#check`, `#print axioms` und gleichartige) im Quelltext der gezählten Module |

## Gruppe für Gruppe

| Gruppe | Einträge | gezählt | Theoreme | Quelltext-Sätze | Typprotokoll | Unterstrich-Namen | privat | Nanoda |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Mathverify | 33 | 33 | 302 | 144 | 302 | 138 | 0 | 302 |
| RH | 13 | 13 | 129 | 69 | 129 | 53 | 11 | 118 |
| RH-Eigen | 53 | 53 | 528 | 251 | 528 | 205 | 111 | 417 |
| SSZ-Core | 14 | 14 | 467 | 213 | 467 | 219 | 0 | 467 |
| SSZ-Fassungen | 10 | 10 | 0 | 0 | 0 | 0 | 0 | 0 |
| SSZ-GM | 25 | 25 | 594 | 340 | 594 | 210 | 0 | 594 |
| SSZ-Portal | 10 | 10 | 115 | 40 | 115 | 30 | 6 | 109 |
| SSZ-Uhr | 14 | 13 | 321 | 118 | 321 | 179 | 12 | 295 |
| SSZ-V16 | 2 | 2 | 21 | 13 | 21 | 8 | 0 | 21 |
| SSZ-V17 | 1 | 1 | 8 | 8 | 8 | 0 | 0 | 8 |
| SSZ-V18 | 1 | 1 | 8 | 8 | 8 | 0 | 0 | 8 |
| SSZ-V19 | 1 | 1 | 10 | 10 | 10 | 0 | 0 | 10 |
| SSZ-V20 | 1 | 1 | 7 | 7 | 7 | 0 | 0 | 7 |
| SSZ-V21 | 1 | 1 | 9 | 7 | 9 | 2 | 0 | 9 |
| SSZ-V22 | 1 | 1 | 13 | 6 | 13 | 7 | 0 | 13 |
| SSZ-V23 | 1 | 1 | 14 | 7 | 14 | 7 | 0 | 14 |
| SSZ-V24 | 1 | 1 | 14 | 6 | 14 | 8 | 0 | 14 |
| SSZ-Verwandt | 4 | 4 | 40 | 17 | 40 | 21 | 2 | 38 |
| Tor-Kontrollen | 1 | 0 | 1 | 1 | 1 | 0 | 0 | 0 |
| **Summe** | 187 | 185 | 2601 | 1265 | 2601 | 1087 | 142 | 2444 |

## Frühere Läufe (historische Vergleichszahlen aus dem Änderungsprotokoll)

| Lauf | Gruppen | gezählte Module | Theoreme | Quelltext-Sätze | Nanoda |
|---|---:|---:|---:|---:|---:|
| 1 (10.12., vormittags; nur `forschung/` und Mathverify-Schnappschuss) | 14 | 108 | 1903 | 950 | 1880 |
| 2 (10.12.; eigene Quellsätze und vier verwandte Beweise) | 17 | 175 | 2586 | 1258 | 2444 |
| 3 (10.12.; Sammeldateien der Fassungen v1 bis v11) | 18 | 185 | 2586 | 1258 | 2444 |
| 4 (10.12.; neuntes Ziel im Tor) – dieser Lauf | 18 | 185 | 2586 | 1258 | 2444 |

Die Differenzen sind Zuwächse an Quelltext bei unveränderter Zählweise. 1903 − 1880 = 23 war die Zahl privater Sätze des ersten Laufs; 113 war die Zahl geführter Dateien und 108 die Zahl gezählter Module (der Unterschied: Basismodule, Tor, Ausnahme).

## Was keine dieser Zahlen sagt

Keine Zahl misst, wie viel von den mathematischen Aussagen der Manuskripte formal bewiesen ist. Ein Ziffernsatz wie `1 + 3 * (-1 / 3) = 0` zählt als Theorem genau so wie ein struktureller Satz. Der semantische Abdeckungsaudit ([MANUSCRIPT_PROOF_COVERAGE.md](MANUSCRIPT_PROOF_COVERAGE.md)) ordnet jede Manuskriptaussage einem Lean-Satz zu.
