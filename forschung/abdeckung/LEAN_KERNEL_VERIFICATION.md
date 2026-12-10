# Kernel-Verifikation je Deklaration

Stand des strikten Replays: 2026-12-10T22:44:48Z, Beleg `belege/replay-20261210` (ABGESCHLOSSEN), Lean Lean (version 4.35.0-rc4, x86_64-unknown-linux-gnu, commit c29b6dda4f7c20e3eeaa717c4e565663c5cfa364, Release).
Erzeugt von `tools/build_verification.py` aus der Quittung und den Typprotokollen; Maschinenfassung [LEAN_KERNEL_VERIFICATION.json](LEAN_KERNEL_VERIFICATION.json).

**3180 Einträge im Typprotokoll (3156 verschiedene Namen): 3180 LEAN_OK, 0 mit fremden Axiomen, 0 nicht im strengen Lauf.**

| Gruppe | Module | gezählt | Theoreme (Quittung) | Typprotokoll | davon LEAN_OK |
|---|---:|---:|---:|---:|---:|
| Mathverify | 33 | 33 | 302 | 302 | 302 |
| Mathverify-Arbeitsbestand | 0 | 0 | 0 | 0 | 0 |
| Mathverify-SondeArbeitsbestand | 0 | 0 | 0 | 0 | 0 |
| Mathverify-Vorlagen | 0 | 0 | 0 | 0 | 0 |
| RH | 13 | 13 | 129 | 129 | 129 |
| RH-Eigen | 53 | 53 | 528 | 528 | 528 |
| RH-LeanBruecke | 2 | 2 | 15 | 15 | 15 |
| SSZ-AbnahmeNegativ | 8 | 8 | 41 | 41 | 41 |
| SSZ-Abschluss | 3 | 3 | 51 | 51 | 51 |
| SSZ-ArbeitsFassungen | 4 | 4 | 10 | 10 | 10 |
| SSZ-Core | 14 | 14 | 467 | 467 | 467 |
| SSZ-Einzelbezug | 7 | 7 | 92 | 92 | 92 |
| SSZ-Fassungen | 10 | 10 | 0 | 0 | 0 |
| SSZ-GM | 25 | 25 | 594 | 594 | 594 |
| SSZ-Identifizierbarkeit | 6 | 6 | 41 | 41 | 41 |
| SSZ-NachtragMason | 15 | 15 | 114 | 114 | 114 |
| SSZ-NachtragSagnac | 3 | 3 | 11 | 11 | 11 |
| SSZ-Operatoren | 14 | 14 | 107 | 107 | 107 |
| SSZ-Portal | 10 | 10 | 115 | 115 | 115 |
| SSZ-PortalHistorisch | 1 | 1 | 4 | 4 | 4 |
| SSZ-ProfilQNM | 8 | 8 | 48 | 48 | 48 |
| SSZ-Pruefquellen | 2 | 2 | 0 | 0 | 0 |
| SSZ-RadialP0 | 2 | 2 | 5 | 5 | 5 |
| SSZ-TransportErg | 1 | 1 | 7 | 7 | 7 |
| SSZ-TransportFehler | 2 | 2 | 1 | 1 | 1 |
| SSZ-TraversalKernel | 0 | 0 | 0 | 0 | 0 |
| SSZ-TraversalKernelV1 | 0 | 0 | 0 | 0 | 0 |
| SSZ-Traversalsegmente | 4 | 4 | 32 | 32 | 32 |
| SSZ-Uhr | 14 | 13 | 321 | 321 | 321 |
| SSZ-V16 | 2 | 2 | 21 | 21 | 21 |
| SSZ-V17 | 1 | 1 | 8 | 8 | 8 |
| SSZ-V18 | 1 | 1 | 8 | 8 | 8 |
| SSZ-V19 | 1 | 1 | 10 | 10 | 10 |
| SSZ-V20 | 1 | 1 | 7 | 7 | 7 |
| SSZ-V21 | 1 | 1 | 9 | 9 | 9 |
| SSZ-V22 | 1 | 1 | 13 | 13 | 13 |
| SSZ-V23 | 1 | 1 | 14 | 14 | 14 |
| SSZ-V24 | 1 | 1 | 14 | 14 | 14 |
| SSZ-Verwandt | 4 | 4 | 40 | 40 | 40 |
| Tor-Kontrollen | 1 | 0 | 1 | 1 | 1 |

## Abweichungen und Ausnahmen

- Nicht im strengen Lauf: 115 Module (ausgenommen, tor). Die zwei Tore sind bewusst rot; ihre Gründe stehen in der Quittung.
- Im Quelltext deklarierte Axiome: 0.
- Module mit `#print axioms`-Abfragen zu Konstanten anderer Module: 25 (`SSZ-ArbeitsFassungen/CheckScope`, `SSZ-Core/Audit`, `SSZ-Einzelbezug/AxiomsCheck`, `SSZ-Einzelbezug/CheckConditioning`, `SSZ-Einzelbezug/CheckSegmentedEnergyExact`, `SSZ-Identifizierbarkeit/nogo_axiom_check`, `SSZ-Identifizierbarkeit/rank2_axiom_check`, `SSZ-NachtragMason/CheckE067MasonAlgebra`, `SSZ-NachtragMason/CheckMasonCertificate`, `SSZ-NachtragMason/CheckMasonNeumann`, `SSZ-NachtragMason/CheckMasonResolventRefined`, `SSZ-NachtragMason/MasonGeneral.Main`, `SSZ-NachtragMason/Neumann.AxiomCheck`, `SSZ-Operatoren/CheckDynamicSchur`, `SSZ-Operatoren/CheckMultiField`, `SSZ-Operatoren/CheckRadial`, `SSZ-Operatoren/E067_LEAN_B_Consumer`, `SSZ-Portal/Check`, `SSZ-ProfilQNM/CheckP0`, `SSZ-ProfilQNM/CheckQNMFluxOrientation`, `SSZ-ProfilQNM/CheckSSZProfileComparison`, `SSZ-Pruefquellen/NamedAxiomReadback`, `SSZ-RadialP0/AxiomCheck`, `SSZ-Traversalsegmente/CheckReferenceWalk`, `SSZ-V16/Audit`).
- Negativkontrollen des Laufs: {'axiom_sichtbar': True, 'sorry_rot': True, 'nanoda_lehnt_ab': True}.
- Namen, die in zwei Gruppen stehen: 20 (`E067LeanA.Z_positivity` in `Mathverify/Mathverify.E067_LEAN_A_Cone` und `SSZ-Operatoren/E067_LEAN_A_Cone`, Quellen verschieden; `E067LeanA.det_smul_three` in `Mathverify/Mathverify.E067_LEAN_A_Cone` und `SSZ-Operatoren/E067_LEAN_A_Cone`, Quellen verschieden; `E067LeanA.no_other_roots` in `Mathverify/Mathverify.E067_LEAN_A_Cone` und `SSZ-Operatoren/E067_LEAN_A_Cone`, Quellen verschieden; `E067LeanA.symbol_under_identity` in `Mathverify/Mathverify.E067_LEAN_A_Cone` und `SSZ-Operatoren/E067_LEAN_A_Cone`, Quellen verschieden).

## Grenzen

- LEAN_OK heißt: Die Deklaration wurde im strikten Lauf mit -DwarningAsError=true elaboriert; ein sorry oder ein admit hätte den Lauf beendet. Ihre Axiombasis enthält nur propext, Classical.choice und Quot.sound.
- LEAN_OK sagt nichts über die mathematische Bedeutung: Auch eine Zifferngleichung ist LEAN_OK. Ob ein Lean-Satz eine Manuskriptaussage beweist, untersucht der semantische Abdeckungsaudit (MANUSCRIPT_PROOF_COVERAGE.md).
- Leere Typprotokolle (Module ohne eigene Theoreme) sind über ihren Hash nicht eindeutig zuordenbar und hier nicht aufgeführt: 49 Dateien.
