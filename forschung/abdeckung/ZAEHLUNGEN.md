# Erklärung der Zählungen

Alle Zahlen stammen aus der Quittung und den Typprotokollen des aktuellen Laufs (2026-12-13T20:39:28Z). Erzeugt von `tools/build_verification.py`; Tabellen in [ZAEHLUNGEN.json](ZAEHLUNGEN.json).

## Die verschiedenen Zahlen des Laufs

| Zahl | Bedeutung |
|---|---|
| 464 | geführte Einträge in der Quittung: 340 gezählte Forschungsmodule, 4 Basismodule, 14 Tore und 0 Ausnahmen; die Modulliste `forschung/module.json` führt jede Lean-Datei einmal |
| 4556 | Theoreme in den gezählten Forschungsmodulen: Diagnose jedes Theorems im Lauf, einschließlich automatisch erzeugter Hilfssätze der Taktiken und als `private` erklärter Sätze |
| 4903 | Einträge im Typprotokoll aller Gruppen: die 4556 Theoreme der Forschungsmodule plus 347 Theoreme der Basismodule. Vier Namen stehen in zwei Gruppen: `VolterraCore.*` in Mathverify und in den eigenen Quellsätzen (gleiche Quelle an zwei Orten, bytegleich) |
| 4365 | öffentliche Sätze, die Nanoda zusätzlich nachgerechnet hat: 4556 abzüglich 191 privater Deklarationen der Forschungsmodule |
| 2387 | Sätze, die im Quelltext der Forschungsmodule ausdrücklich deklariert sind. Von den übrigen 2169 tragen 1755 Namen im gesamten Typprotokoll einen führenden Unterstrich (automatisch erzeugte Hilfssätze: `_simp` aus Vereinfachungstaktiken, `_proof` aus Beweistaktiken); die übrigen sind weitere automatisch erzeugte oder private Deklarationen |
| 745 | davon Quelltext-Sätze in den SSZ-Gruppen: Gesamtmanuskript V1–V12 340, Carmen Core 0.4 213, Phasenmodelle V16–V24 72, Originalarbeiten 120 |
| 1741 | Abfragen (`#check`, `#print axioms` und gleichartige) im Quelltext der gezählten Module |

## Gruppe für Gruppe

| Gruppe | Einträge | gezählt | Theoreme | Quelltext-Sätze | Typprotokoll | Unterstrich-Namen | privat | Nanoda |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Mathverify | 33 | 33 | 302 | 144 | 302 | 138 | 0 | 302 |
| Mathverify-Arbeitsbestand | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| Mathverify-SondeArbeitsbestand | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| Mathverify-Vorlagen | 1 | 0 | 10 | 7 | 10 | 2 | 0 | 10 |
| RH | 13 | 13 | 129 | 69 | 129 | 53 | 11 | 118 |
| RH-Eigen | 53 | 53 | 528 | 251 | 528 | 205 | 111 | 417 |
| RH-LeanBruecke | 2 | 2 | 15 | 12 | 15 | 1 | 4 | 11 |
| SSZ-AbnahmeNegativ | 8 | 8 | 41 | 11 | 41 | 9 | 0 | 41 |
| SSZ-Abschluss | 4 | 3 | 59 | 26 | 59 | 11 | 6 | 53 |
| SSZ-ArbeitsFassungen | 4 | 4 | 10 | 5 | 10 | 1 | 0 | 10 |
| SSZ-Core | 14 | 14 | 467 | 213 | 467 | 219 | 0 | 467 |
| SSZ-Einzelbezug | 8 | 7 | 104 | 44 | 104 | 49 | 5 | 99 |
| SSZ-Fassungen | 10 | 10 | 0 | 0 | 0 | 0 | 0 | 0 |
| SSZ-GM | 25 | 25 | 594 | 340 | 594 | 210 | 0 | 594 |
| SSZ-GM-Korrektur | 60 | 60 | 1025 | 643 | 1025 | 275 | 0 | 1025 |
| SSZ-Identifizierbarkeit | 9 | 6 | 92 | 31 | 92 | 58 | 0 | 92 |
| SSZ-NachtragMason | 15 | 15 | 114 | 61 | 114 | 41 | 31 | 83 |
| SSZ-NachtragSagnac | 3 | 3 | 11 | 8 | 11 | 3 | 0 | 11 |
| SSZ-Operatoren | 17 | 14 | 126 | 73 | 126 | 39 | 0 | 126 |
| SSZ-Originale | 10 | 10 | 197 | 120 | 197 | 60 | 0 | 197 |
| SSZ-Portal | 10 | 10 | 115 | 40 | 115 | 30 | 6 | 109 |
| SSZ-PortalHistorisch | 1 | 1 | 4 | 3 | 4 | 1 | 0 | 4 |
| SSZ-ProfilQNM | 12 | 8 | 80 | 52 | 80 | 16 | 1 | 79 |
| SSZ-Pruefquellen | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| SSZ-RadialP0 | 13 | 2 | 58 | 47 | 58 | 11 | 22 | 36 |
| SSZ-Teile | 3 | 3 | 169 | 85 | 169 | 25 | 0 | 169 |
| SSZ-TransportErg | 5 | 1 | 27 | 18 | 27 | 8 | 0 | 27 |
| SSZ-TransportFehler | 4 | 2 | 3 | 3 | 3 | 0 | 0 | 3 |
| SSZ-TraversalKernel | 1 | 0 | 12 | 4 | 12 | 0 | 2 | 10 |
| SSZ-TraversalKernelV1 | 1 | 0 | 22 | 5 | 22 | 10 | 0 | 22 |
| SSZ-Traversalsegmente | 7 | 4 | 123 | 55 | 123 | 48 | 3 | 120 |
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
| **Summe** | 377 | 340 | 4903 | 2578 | 4903 | 1755 | 216 | 4672 |

## Frühere Läufe (historische Vergleichszahlen aus dem Änderungsprotokoll)

| Lauf | Gruppen | gezählte Module | Theoreme | Quelltext-Sätze | Nanoda |
|---|---:|---:|---:|---:|---:|
| 1 (10.12., vormittags; nur `forschung/` und Mathverify-Schnappschuss) | 14 | 108 | 1903 | 950 | 1880 |
| 2 (10.12.; eigene Quellsätze und vier verwandte Beweise) | 17 | 175 | 2586 | 1258 | 2444 |
| 3 (10.12.; Sammeldateien der Fassungen v1 bis v11) | 18 | 185 | 2586 | 1258 | 2444 |
| 4 bis 11 (10.12.; neuntes Ziel im Tor, Torkontrollen, kommentarbewusstes Replay-Werkzeug) | 18 | 185 | 2586 | 1258 | 2444 |
| Aktueller Lauf (2026-12-13) | 37 | 340 | 4556 | 2387 | 4365 |

Die Differenzen sind Zuwächse an Quelltext bei unveränderter Zählweise. 1903 − 1880 = 23 war die Zahl privater Sätze des ersten Laufs; 113 war die Zahl geführter Dateien und 108 die Zahl gezählter Module (der Unterschied: Basismodule, Tor, Ausnahme).

## Was keine dieser Zahlen sagt

Keine Zahl misst, wie viel von den mathematischen Aussagen der Manuskripte formal bewiesen ist. Ein Ziffernsatz wie `1 + 3 * (-1 / 3) = 0` zählt als Theorem genau so wie ein struktureller Satz. Der semantische Abdeckungsaudit ([MANUSCRIPT_PROOF_COVERAGE.md](MANUSCRIPT_PROOF_COVERAGE.md)) ordnet jede Manuskriptaussage einem Lean-Satz zu.
