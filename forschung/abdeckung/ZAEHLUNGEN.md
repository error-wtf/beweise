# Erklärung der Zählungen

Alle Zahlen stammen aus der Quittung und den Typprotokollen des aktuellen Laufs (2026-12-21T15:38:02Z). Erzeugt von `tools/build_verification.py`; Tabellen in [ZAEHLUNGEN.json](ZAEHLUNGEN.json).

## Die verschiedenen Zahlen des Laufs

| Zahl | Bedeutung |
|---|---|
| 582 | geführte Einträge in der Quittung: 458 gezählte Forschungsmodule, 4 Basismodule, 14 Tore und 0 Ausnahmen; die Modulliste `forschung/module.json` führt jede Lean-Datei einmal |
| 7823 | Theoreme in den gezählten Forschungsmodulen: Diagnose jedes Theorems im Lauf, einschließlich automatisch erzeugter Hilfssätze der Taktiken und als `private` erklärter Sätze |
| 8170 | Einträge im Typprotokoll aller Gruppen: die 7823 Theoreme der Forschungsmodule plus 347 Theoreme der Basismodule. Vier Namen stehen in zwei Gruppen: `VolterraCore.*` in Mathverify und in den eigenen Quellsätzen (gleiche Quelle an zwei Orten, bytegleich) |
| 7823 | alle Theoreme der gezählten Forschungsmodule, die Nanoda zusätzlich nachgerechnet hat (`nanoda_umfang: alle_theoreme`, einschließlich 784 privater Deklarationen) |
| 4046 | Sätze, die im Quelltext der Forschungsmodule ausdrücklich deklariert sind. Von den übrigen 3777 tragen 3067 Namen im gesamten Typprotokoll einen führenden Unterstrich (automatisch erzeugte Hilfssätze: `_simp` aus Vereinfachungstaktiken, `_proof` aus Beweistaktiken); die übrigen sind weitere automatisch erzeugte oder private Deklarationen |
| 939 | davon Quelltext-Sätze in den SSZ-Gruppen: Gesamtmanuskript V1–V12 340, Carmen Core 0.4 228, Phasenmodelle V16–V24 72, Originalarbeiten 299 |
| 2345 | Abfragen (`#check`, `#print axioms` und gleichartige) im Quelltext der gezählten Module |

## Gruppe für Gruppe

| Gruppe | Einträge | gezählt | Theoreme | Quelltext-Sätze | Typprotokoll | Unterstrich-Namen | privat | Nanoda |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Mathverify | 33 | 33 | 304 | 146 | 304 | 138 | 0 | 304 |
| Mathverify-Arbeitsbestand | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| Mathverify-SondeArbeitsbestand | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| Mathverify-Vorlagen | 1 | 0 | 10 | 7 | 10 | 2 | 0 | 10 |
| RH | 24 | 24 | 486 | 188 | 486 | 268 | 62 | 486 |
| RH-Eigen | 53 | 53 | 528 | 251 | 528 | 205 | 111 | 528 |
| RH-LeanBruecke | 2 | 2 | 15 | 12 | 15 | 1 | 4 | 15 |
| RH-PTATG | 3 | 3 | 130 | 51 | 130 | 70 | 42 | 130 |
| RH-Xi | 10 | 10 | 142 | 115 | 142 | 13 | 5 | 142 |
| SSZ-AbnahmeNegativ | 8 | 8 | 41 | 11 | 41 | 9 | 0 | 41 |
| SSZ-Abschluss | 4 | 3 | 59 | 26 | 59 | 11 | 6 | 59 |
| SSZ-ArbeitsFassungen | 4 | 4 | 10 | 5 | 10 | 1 | 0 | 10 |
| SSZ-Core | 16 | 16 | 490 | 228 | 490 | 227 | 0 | 490 |
| SSZ-Einzelbezug | 8 | 7 | 104 | 44 | 104 | 49 | 5 | 104 |
| SSZ-Fassungen | 10 | 10 | 0 | 0 | 0 | 0 | 0 | 0 |
| SSZ-Fusion | 3 | 3 | 54 | 28 | 54 | 15 | 4 | 54 |
| SSZ-GM | 25 | 25 | 594 | 340 | 594 | 210 | 0 | 594 |
| SSZ-GM-Korrektur | 105 | 105 | 1877 | 1010 | 1877 | 705 | 167 | 1877 |
| SSZ-Identifizierbarkeit | 9 | 6 | 92 | 31 | 92 | 58 | 0 | 92 |
| SSZ-NachtragMason | 15 | 15 | 114 | 61 | 114 | 41 | 31 | 114 |
| SSZ-NachtragSagnac | 3 | 3 | 11 | 8 | 11 | 3 | 0 | 11 |
| SSZ-Operatoren | 17 | 14 | 126 | 73 | 126 | 39 | 0 | 126 |
| SSZ-Originale | 23 | 23 | 528 | 299 | 528 | 154 | 4 | 528 |
| SSZ-Portal | 10 | 10 | 115 | 40 | 115 | 30 | 6 | 115 |
| SSZ-PortalHistorisch | 1 | 1 | 4 | 3 | 4 | 1 | 0 | 4 |
| SSZ-ProfilQNM | 12 | 8 | 80 | 52 | 80 | 16 | 1 | 80 |
| SSZ-Pruefquellen | 2 | 2 | 0 | 0 | 0 | 0 | 0 | 0 |
| SSZ-RadialP0 | 13 | 2 | 58 | 47 | 58 | 11 | 22 | 58 |
| SSZ-Teile | 3 | 3 | 169 | 85 | 169 | 25 | 0 | 169 |
| SSZ-TransportErg | 5 | 1 | 27 | 18 | 27 | 8 | 0 | 27 |
| SSZ-TransportFehler | 4 | 2 | 3 | 3 | 3 | 0 | 0 | 3 |
| SSZ-TraversalKernel | 1 | 0 | 12 | 4 | 12 | 0 | 2 | 12 |
| SSZ-TraversalKernelV1 | 1 | 0 | 22 | 5 | 22 | 10 | 0 | 22 |
| SSZ-Traversalsegmente | 7 | 4 | 123 | 55 | 123 | 48 | 3 | 123 |
| SSZ-Uhr | 17 | 16 | 445 | 152 | 445 | 246 | 27 | 445 |
| SSZ-V16 | 2 | 2 | 21 | 13 | 21 | 8 | 0 | 21 |
| SSZ-V17 | 1 | 1 | 8 | 8 | 8 | 0 | 0 | 8 |
| SSZ-V18 | 1 | 1 | 8 | 8 | 8 | 0 | 0 | 8 |
| SSZ-V19 | 1 | 1 | 10 | 10 | 10 | 0 | 0 | 10 |
| SSZ-V20 | 1 | 1 | 7 | 7 | 7 | 0 | 0 | 7 |
| SSZ-V21 | 1 | 1 | 9 | 7 | 9 | 2 | 0 | 9 |
| SSZ-V22 | 1 | 1 | 13 | 6 | 13 | 7 | 0 | 13 |
| SSZ-V23 | 1 | 1 | 14 | 7 | 14 | 7 | 0 | 14 |
| SSZ-V24 | 1 | 1 | 14 | 6 | 14 | 8 | 0 | 14 |
| SSZ-V25 | 28 | 28 | 1252 | 749 | 1252 | 400 | 305 | 1252 |
| SSZ-Verwandt | 4 | 4 | 40 | 17 | 40 | 21 | 2 | 40 |
| Tor-Kontrollen | 1 | 0 | 1 | 1 | 1 | 0 | 0 | 1 |
| **Summe** | 495 | 458 | 8170 | 4237 | 8170 | 3067 | 809 | 8170 |

## Frühere Läufe (historische Vergleichszahlen aus dem Änderungsprotokoll)

| Lauf | Gruppen | gezählte Module | Theoreme | Quelltext-Sätze | Nanoda |
|---|---:|---:|---:|---:|---:|
| 1 (10.12., vormittags; nur `forschung/` und Mathverify-Schnappschuss) | 14 | 108 | 1903 | 950 | 1880 |
| 2 (10.12.; eigene Quellsätze und vier verwandte Beweise) | 17 | 175 | 2586 | 1258 | 2444 |
| 3 (10.12.; Sammeldateien der Fassungen v1 bis v11) | 18 | 185 | 2586 | 1258 | 2444 |
| 4 bis 11 (10.12.; neuntes Ziel im Tor, Torkontrollen, kommentarbewusstes Replay-Werkzeug) | 18 | 185 | 2586 | 1258 | 2444 |
| Aktueller Lauf (2026-12-21) | 41 | 458 | 7823 | 4046 | 7823 |

Die Differenzen sind Zuwächse an Quelltext bei unveränderter Zählweise. 1903 − 1880 = 23 war die Zahl privater Sätze des ersten Laufs; 113 war die Zahl geführter Dateien und 108 die Zahl gezählter Module (der Unterschied: Basismodule, Tor, Ausnahme).

## Was keine dieser Zahlen sagt

Keine Zahl misst, wie viel von den mathematischen Aussagen der Manuskripte formal bewiesen ist. Ein Ziffernsatz wie `1 + 3 * (-1 / 3) = 0` zählt als Theorem genau so wie ein struktureller Satz. Der semantische Abdeckungsaudit ([MANUSCRIPT_PROOF_COVERAGE.md](MANUSCRIPT_PROOF_COVERAGE.md)) ordnet jede Manuskriptaussage einem Lean-Satz zu.
