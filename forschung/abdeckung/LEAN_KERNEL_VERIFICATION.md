# Kernel-Verifikation je Deklaration

Stand des strikten Replays: 2026-12-19T06:53:11Z, Beleg `belege/replay-20261219` (ABGESCHLOSSEN), Lean Lean (version 4.35.0-rc4, x86_64-unknown-linux-gnu, commit c29b6dda4f7c20e3eeaa717c4e565663c5cfa364, Release).
Erzeugt von `tools/build_verification.py` aus der Quittung und den Typprotokollen; Maschinenfassung [LEAN_KERNEL_VERIFICATION.json](LEAN_KERNEL_VERIFICATION.json).

**7190 Einträge im Typprotokoll (6972 verschiedene Namen): 7190 LEAN_OK, 0 mit fremden Axiomen, 0 nicht im strengen Lauf.**

| Gruppe | Module | gezählt | Theoreme (Quittung) | Typprotokoll | davon LEAN_OK |
|---|---:|---:|---:|---:|---:|
| Mathverify | 33 | 33 | 304 | 304 | 304 |
| Mathverify-Arbeitsbestand | 0 | 0 | 0 | 0 | 0 |
| Mathverify-SondeArbeitsbestand | 0 | 0 | 0 | 0 | 0 |
| Mathverify-Vorlagen | 1 | 0 | 10 | 10 | 10 |
| RH | 24 | 24 | 486 | 486 | 486 |
| RH-Eigen | 53 | 53 | 528 | 528 | 528 |
| RH-LeanBruecke | 2 | 2 | 15 | 15 | 15 |
| RH-PTATG | 3 | 3 | 130 | 130 | 130 |
| RH-Xi | 10 | 10 | 142 | 142 | 142 |
| SSZ-AbnahmeNegativ | 8 | 8 | 41 | 41 | 41 |
| SSZ-Abschluss | 4 | 3 | 59 | 59 | 59 |
| SSZ-ArbeitsFassungen | 4 | 4 | 10 | 10 | 10 |
| SSZ-Core | 16 | 16 | 490 | 490 | 490 |
| SSZ-Einzelbezug | 8 | 7 | 104 | 104 | 104 |
| SSZ-Fassungen | 10 | 10 | 0 | 0 | 0 |
| SSZ-Fusion | 3 | 3 | 54 | 54 | 54 |
| SSZ-GM | 25 | 25 | 594 | 594 | 594 |
| SSZ-GM-Korrektur | 87 | 87 | 1269 | 1269 | 1269 |
| SSZ-Identifizierbarkeit | 9 | 6 | 92 | 92 | 92 |
| SSZ-NachtragMason | 15 | 15 | 114 | 114 | 114 |
| SSZ-NachtragSagnac | 3 | 3 | 11 | 11 | 11 |
| SSZ-Operatoren | 17 | 14 | 126 | 126 | 126 |
| SSZ-Originale | 23 | 23 | 528 | 528 | 528 |
| SSZ-Portal | 10 | 10 | 115 | 115 | 115 |
| SSZ-PortalHistorisch | 1 | 1 | 4 | 4 | 4 |
| SSZ-ProfilQNM | 12 | 8 | 80 | 80 | 80 |
| SSZ-Pruefquellen | 2 | 2 | 0 | 0 | 0 |
| SSZ-RadialP0 | 13 | 2 | 58 | 58 | 58 |
| SSZ-Teile | 3 | 3 | 169 | 169 | 169 |
| SSZ-TransportErg | 5 | 1 | 27 | 27 | 27 |
| SSZ-TransportFehler | 4 | 2 | 3 | 3 | 3 |
| SSZ-TraversalKernel | 1 | 0 | 12 | 12 | 12 |
| SSZ-TraversalKernelV1 | 1 | 0 | 22 | 22 | 22 |
| SSZ-Traversalsegmente | 7 | 4 | 123 | 123 | 123 |
| SSZ-Uhr | 17 | 16 | 445 | 445 | 445 |
| SSZ-V16 | 2 | 2 | 21 | 21 | 21 |
| SSZ-V17 | 1 | 1 | 8 | 8 | 8 |
| SSZ-V18 | 1 | 1 | 8 | 8 | 8 |
| SSZ-V19 | 1 | 1 | 10 | 10 | 10 |
| SSZ-V20 | 1 | 1 | 7 | 7 | 7 |
| SSZ-V21 | 1 | 1 | 9 | 9 | 9 |
| SSZ-V22 | 1 | 1 | 13 | 13 | 13 |
| SSZ-V23 | 1 | 1 | 14 | 14 | 14 |
| SSZ-V24 | 1 | 1 | 14 | 14 | 14 |
| SSZ-V25 | 21 | 21 | 880 | 880 | 880 |
| SSZ-Verwandt | 4 | 4 | 40 | 40 | 40 |
| Tor-Kontrollen | 1 | 0 | 1 | 1 | 1 |

## Abweichungen und Ausnahmen

- Nicht im strengen Lauf: 40 Module (identisch, kontrolle, tor, vorlage). Die zwei Tore sind bewusst rot; ihre Gründe stehen in der Quittung.
- Im Quelltext deklarierte Axiome: 1.
- Module mit `#print axioms`-Abfragen zu Konstanten anderer Module: 36 (`SSZ-ArbeitsFassungen/CheckScope`, `SSZ-Core/Audit`, `SSZ-Einzelbezug/AxiomsCheck`, `SSZ-Einzelbezug/CheckConditioning`, `SSZ-Einzelbezug/CheckSegmentedEnergyExact`, `SSZ-Identifizierbarkeit/axiom_check`, `SSZ-Identifizierbarkeit/axiom_check_nogo`, `SSZ-Identifizierbarkeit/e9cadbc84612.axiom_check`, `SSZ-Identifizierbarkeit/nogo_axiom_check`, `SSZ-Identifizierbarkeit/rank2_axiom_check`, `SSZ-NachtragMason/CheckE067MasonAlgebra`, `SSZ-NachtragMason/CheckMasonCertificate`, `SSZ-NachtragMason/CheckMasonNeumann`, `SSZ-NachtragMason/CheckMasonResolventRefined`, `SSZ-NachtragMason/MasonGeneral.Main`, `SSZ-NachtragMason/Neumann.AxiomCheck`, `SSZ-Operatoren/CheckDynamicSchur`, `SSZ-Operatoren/CheckMultiField`, `SSZ-Operatoren/CheckNonlinear`, `SSZ-Operatoren/CheckRadial`, `SSZ-Operatoren/E067_LEAN_B_Consumer`, `SSZ-Portal/Check`, `SSZ-PortalHistorisch/10cca1b0b9dc.Check`, `SSZ-PortalHistorisch/b78ee50a52cd.Check`, `SSZ-PortalHistorisch/d5227e195889.Check`, `SSZ-ProfilQNM/CheckP0`, `SSZ-ProfilQNM/CheckQNMFluxOrientation`, `SSZ-ProfilQNM/CheckSSZProfileComparison`, `SSZ-ProfilQNM/ca73181f4439.CheckSSZProfileDisambiguation@103b192f5603.SSZProfileDisambiguation`, `SSZ-ProfilQNM/ca73181f4439.CheckSSZProfileDisambiguation@368a32a2c764.SSZProfileDisambiguation`, `SSZ-ProfilQNM/ca73181f4439.CheckSSZProfileDisambiguation@3d2d8122a72d.SSZProfileDisambiguation`, `SSZ-Pruefquellen/NamedAxiomReadback`, `SSZ-RadialP0/AxiomCheck`, `SSZ-TransportFehler/640911706a83.CheckRichardsonErrorBound`, `SSZ-Traversalsegmente/CheckReferenceWalk`, `SSZ-V16/Audit`).
- Negativkontrollen des Laufs: {'axiom_sichtbar': True, 'sorry_rot': True, 'nanoda_lehnt_ab': True}.
- Namen, die in zwei Gruppen stehen: 156 (`ClosureEvidence.nodeReady.eq_1` in `SSZ-Abschluss/8702c2c14213.ClosureEvidence` und `SSZ-Abschluss/ClosureEvidence`, Quellen verschieden; `ClosureEvidence.ready_iff` in `SSZ-Abschluss/8702c2c14213.ClosureEvidence` und `SSZ-Abschluss/ClosureEvidence`, Quellen verschieden; `ClosureEvidence.ready_iff._simp_1_2` in `SSZ-Abschluss/8702c2c14213.ClosureEvidence` und `SSZ-Abschluss/ClosureEvidence`, Quellen verschieden; `ClosureEvidence.ready_iff._simp_1_3` in `SSZ-Abschluss/8702c2c14213.ClosureEvidence` und `SSZ-Abschluss/ClosureEvidence`, Quellen verschieden).

## Grenzen

- LEAN_OK heißt: Die Deklaration wurde im strikten Lauf mit -DwarningAsError=true elaboriert; ein sorry oder ein admit hätte den Lauf beendet. Ihre Axiombasis enthält nur propext, Classical.choice und Quot.sound.
- LEAN_OK sagt nichts über die mathematische Bedeutung: Auch eine Zifferngleichung ist LEAN_OK. Ob ein Lean-Satz eine Manuskriptaussage beweist, untersucht der semantische Abdeckungsaudit (MANUSCRIPT_PROOF_COVERAGE.md).
- Leere Typprotokolle (Module ohne eigene Theoreme) sind über ihren Hash nicht eindeutig zuordenbar und hier nicht aufgeführt: 97 Dateien.
