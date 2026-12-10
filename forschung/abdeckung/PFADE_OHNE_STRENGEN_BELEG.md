# Lean-Pfade ohne strengen Replay-Beleg

Erzeugt von `tools/classify_unverified.py` aus dem Belegindex (434 Pfade) und der Quittung des strikten Replays vom 2026-12-10T13:27:09Z. Maschinenlesbar: [PFADE_OHNE_STRENGEN_BELEG.json](PFADE_OHNE_STRENGEN_BELEG.json).

**236 Pfade** tragen den strengen Beleg, **198** nicht (davon 175 ohne jeden erfassten Lauf). Gezählt werden Pfade, nicht Sätze. „Ohne Beleg“ heißt nicht „falsch“, sondern: In keinem erfassten strengen Lauf gewesen.

## Klassen

| Klasse | Pfade | davon nur ältere Läufe | eigene Sätze | Definitionen | `example` | Bedeutung |
|---|---:|---:|---:|---:|---:|---|
| `TOR_BEWUSST_ROT` | 6 | 2 | 7 | 0 | 2 | Tor oder Ausnahme des strikten Replays: bewusst rot, kein Beweis |
| `BYTEGLEICH_MIT_STRENGER_QUELLE` | 0 | 0 | 0 | 0 | 0 | SHA-256 wie eine Quelle des strikten Replays |
| `NEGATIVKONTROLLE` | 15 | 0 | 15 | 13 | 3 | Abnahme- und Negativtests; die Datei soll scheitern oder ein Scheitern prüfen |
| `MIT_AXIOMDEKLARATION` | 1 | 0 | 2 | 0 | 0 | erklärt mindestens ein `axiom`; kann den strikten Replay nicht bestehen |
| `MIT_SORRY` | 1 | 0 | 7 | 6 | 0 | enthält `sorry` außerhalb von Kommentaren; kann den strikten Replay nicht bestehen |
| `SONDE` | 30 | 0 | 0 | 0 | 0 | Prüfskript (`run_cmd`/`run_meta`) ohne eigene Sätze |
| `PRUEFSTUECK` | 27 | 0 | 0 | 0 | 0 | nur Importe, `example`, `#check`, `#print`; keine benannte Deklaration |
| `NUR_DEFINITIONEN` | 18 | 2 | 0 | 1 | 46 | Definitionen oder `example`, aber kein benannter Satz |
| `EIGENE_SAETZE` | 100 | 19 | 549 | 214 | 19 | mindestens ein `theorem`/`lemma` ohne strengen Beleg |

Die erste passende Regel gewinnt. `private`-Sätze sind in den Sätzen enthalten. Ältere Läufe sind Builds mit Axiomabfragen oder Modulaudits vom 2. und 3.12.2026; sie bleiben als Historie sichtbar und ersetzen den strikten Replay nicht.

## `TOR_BEWUSST_ROT` (6 Pfade)

| Pfad | Sätze | Def. | `example` | ältere Läufe |
|---|---:|---:|---:|---|
| `eigen/methodik/math-verify/Mathverify/GoalTest.lean` | 2 | 0 | 1 | Mathverify-Replay 03.12. (NEGATIVE_CONTROL_OK) |
| `forschung/abdeckung/tor-kontrollen/TorKontrolle_Falsch_Geschwaecht.lean` | 1 | 0 | 0 | — |
| `forschung/abdeckung/tor-kontrollen/TorKontrolle_Falsch_Praemisse.lean` | 2 | 0 | 0 | — |
| `forschung/ssz/gesamtmanuskript/SSZExactClosureGate.lean` | 0 | 0 | 0 | — |
| `forschung/ssz/gesamtmanuskript/SSZPlateauGate.lean` | 0 | 0 | 0 | — |
| `projekte/mathverify/Mathverify/GoalTest.lean` | 2 | 0 | 1 | Mathverify-Replay 03.12. (NEGATIVE_CONTROL_OK) |

## `NEGATIVKONTROLLE` (15 Pfade)

| Pfad | Sätze | Def. | `example` | ältere Läufe |
|---|---:|---:|---:|---|
| `eigen/ssz-verwandt/abnahme-und-negativtests/14fe98f08246/RejectSorry.lean` | 0 | 0 | 0 | — |
| `eigen/ssz-verwandt/abnahme-und-negativtests/22923531d2f2/AcceptGood.lean` | 0 | 0 | 0 | — |
| `eigen/ssz-verwandt/abnahme-und-negativtests/558d0134c51d/ScientificVerdictSeparation.lean` | 1 | 3 | 0 | — |
| `eigen/ssz-verwandt/abnahme-und-negativtests/670d97f6c8bd/Indirect.lean` | 2 | 0 | 0 | — |
| `eigen/ssz-verwandt/abnahme-und-negativtests/6f4ec5a70cf3/DirtyBase.lean` | 2 | 0 | 0 | — |
| `eigen/ssz-verwandt/abnahme-und-negativtests/84c250ce0656/MutationTestSoundness.lean` | 1 | 1 | 0 | — |
| `eigen/ssz-verwandt/abnahme-und-negativtests/916e6a1cc9b8/RejectOracle.lean` | 0 | 0 | 0 | — |
| `eigen/ssz-verwandt/abnahme-und-negativtests/95f3481dc2e4/ReleaseAuthorizationSoundness.lean` | 3 | 3 | 0 | — |
| `eigen/ssz-verwandt/abnahme-und-negativtests/9a6944f663dc/VerificationTrustBoundary.lean` | 1 | 0 | 0 | — |
| `eigen/ssz-verwandt/abnahme-und-negativtests/c4dc8d2306b1/SourceArtifactBinding.lean` | 1 | 2 | 0 | — |
| `eigen/ssz-verwandt/abnahme-und-negativtests/d777470ce32d/ExpectedFailureSemantics.lean` | 3 | 2 | 0 | — |
| `eigen/ssz-verwandt/abnahme-und-negativtests/e15a1320e4ec/AxiomPolicySoundness.lean` | 1 | 2 | 0 | — |
| `eigen/ssz/ergaenzungen/arbeitsfassungen/e73b79cbf7a7/Negative.lean` | 0 | 0 | 1 | — |
| `eigen/ssz/traversal/traversal_kernel_20261106/lean/NegativeControl.lean` | 0 | 0 | 1 | — |
| `eigen/ssz/traversal/traversal_kernel_v1_20261106/lean/NegativeControl.lean` | 0 | 0 | 1 | — |

## `MIT_AXIOMDEKLARATION` (1 Pfade)

| Pfad | Sätze | Def. | `example` | ältere Läufe |
|---|---:|---:|---:|---|
| `eigen/ssz/ergaenzungen/pruefquellen/6eb6796203e3/KernelIndependenceFixture.lean` | 2 | 0 | 0 | — |

## `MIT_SORRY` (1 Pfade)

| Pfad | Sätze | Def. | `example` | ältere Läufe |
|---|---:|---:|---:|---|
| `eigen/ssz-verwandt/abschluss-und-kondition/4a046a89dadb/ClosureEvaluatorSoundness.red.lean` | 7 | 6 | 0 | — |

## `SONDE` (30 Pfade)

| Pfad | Sätze | Def. | `example` | ältere Läufe |
|---|---:|---:|---:|---|
| `eigen/ssz/ergaenzungen/pruefquellen/074f75565a3f/E067_LEAN_A_Cone.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/09fbfd5b63f9/SszP0Isotropic.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/0f3a27ce5f38/SszItem9Unterbestimmung.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/0f6764c78318/OperatorEquiv.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/128518df8d39/SszFinal.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/190ef21b069a/ConstraintElim.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/276b86ca6f86/SszP0Isotropic.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/2a2d577ceab8/SagnacFormal.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/2a83f22469cd/E067A2Kinetic.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/4225ba7dcb8e/Sylvester3x3.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/4eb08160462d/SszP0Metrics.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/4f995d1ad7f5/SszFinal.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/571117dfe413/LyapunovEntriesHminus.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/57bab3d373c9/SszP0Metrics.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/5f0d2b977204/SSZKineticPos.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/6382bb154b91/SszFinal2.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/6ea1506103f3/EnergyConservation.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/7a2d7b337b18/E067_LEAN_A_Cone.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/7a41979af709/OperatorEquiv.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/81126719cd10/EnergyConservation.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/888725dd8d67/SagnacFormal.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/88940bcdfcfe/MasonResolvent.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/90ce5e5fff51/Sylvester3x3.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/bdeab0cbf02a/SszItem9Unterbestimmung.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/c5fe03d56711/MasonResolvent.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/d827c8921387/ConstraintElim.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/e39d8bf785ff/LyapunovEntriesHminus.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/ea0d669bf91c/SSZKineticPos.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/f8bb1baefd88/E067A2Kinetic.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/fc99370ca07c/SszFinal2.lean` | 0 | 0 | 0 | — |

## `PRUEFSTUECK` (27 Pfade)

| Pfad | Sätze | Def. | `example` | ältere Läufe |
|---|---:|---:|---:|---|
| `eigen/ssz-verwandt/abschluss-und-kondition/5f104154dc6f/AxiomsCheck.lean` | 0 | 0 | 0 | — |
| `eigen/ssz-verwandt/radiale-transformation/3c70bb37cf40/AxiomCheck.lean` | 0 | 0 | 0 | — |
| `eigen/ssz-verwandt/segmentenergie/f26b08a2970e/CheckSegmentedEnergyExact.lean` | 0 | 0 | 0 | — |
| `eigen/ssz-verwandt/spektral-und-gitter/8e18454b020a/RadialCoverCertificate.lean` | 0 | 0 | 0 | — |
| `eigen/ssz-verwandt/transport-fehler/38f06f733e2e/CheckRichardsonErrorBound.lean` | 0 | 0 | 0 | — |
| `eigen/ssz-verwandt/transport-fehler/640911706a83/CheckRichardsonErrorBound.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/identifizierbarkeit/0ede83fedc94/probe1.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/identifizierbarkeit/4a5502516f3a/rank2_axiom_check.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/identifizierbarkeit/9c213d6e59e6/nogo_axiom_check.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/identifizierbarkeit/b310b8524994/axiom_check.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/identifizierbarkeit/b3c61017e818/probe3.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/identifizierbarkeit/e793a7e9b0bc/probe2.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/identifizierbarkeit/e9cadbc84612/axiom_check.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/identifizierbarkeit/f420d90eb8da/axiom_check_nogo.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/portal-historisch/10cca1b0b9dc/Check.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/portal-historisch/b78ee50a52cd/Check.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/portal-historisch/d5227e195889/Check.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/profile-qnm/507c148b5d10/CheckSSZProfileComparison.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/profile-qnm/ba54d22ea38c/CheckQNMFluxOrientation.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/profile-qnm/ca73181f4439/CheckSSZProfileDisambiguation.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/profile-qnm/cbd6b8712c4e/CheckSSZProfileDisambiguation.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/profile-qnm/d3664f00e4ee/CheckQNMFluxOrientation.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/1667deca6f50/probe_api_20261025.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/pruefquellen/4f71cf045688/NamedAxiomReadback.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/nachtraege/NACHTRAG_MASON_GATE_V2/ClaimSnapshot.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/MasonGeneral/Main.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/Neumann/AxiomCheck.lean` | 0 | 0 | 0 | — |

## `NUR_DEFINITIONEN` (18 Pfade)

| Pfad | Sätze | Def. | `example` | ältere Läufe |
|---|---:|---:|---:|---|
| `eigen/methodik/math-verify/Mathverify/Probe.lean` | 0 | 0 | 1 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `eigen/ssz-verwandt/abschluss-und-kondition/601119ceaf10/CheckConditioning.lean` | 0 | 0 | 1 | — |
| `eigen/ssz-verwandt/abschluss-und-kondition/7c97ccf12681/GraphParity.lean` | 0 | 1 | 0 | — |
| `eigen/ssz/ergaenzungen/arbeitsfassungen/14b7f8e14ab0/CheckScope.lean` | 0 | 0 | 4 | — |
| `eigen/ssz/ergaenzungen/arbeitsfassungen/7f25b30974f7/Positive.lean` | 0 | 0 | 2 | — |
| `eigen/ssz/ergaenzungen/identifizierbarkeit/36fe31df1caf/probe4.lean` | 0 | 0 | 1 | — |
| `eigen/ssz/ergaenzungen/operatoren/22a564747c0e/CheckDynamicSchur.lean` | 0 | 0 | 4 | — |
| `eigen/ssz/ergaenzungen/operatoren/2832fca2757d/CheckMultiField.lean` | 0 | 0 | 1 | — |
| `eigen/ssz/ergaenzungen/operatoren/ebb7304335a0/CheckNonlinear.lean` | 0 | 0 | 2 | — |
| `eigen/ssz/ergaenzungen/operatoren/eecd7b34b3b4/CheckRadial.lean` | 0 | 0 | 3 | — |
| `eigen/ssz/ergaenzungen/profile-qnm/d0c16cefe4e3/CheckP0.lean` | 0 | 0 | 2 | — |
| `eigen/ssz/ergaenzungen/traversal-segmente/7d3a3c79199b/CheckReferenceWalk.lean` | 0 | 0 | 2 | — |
| `eigen/ssz/nachtraege/NACHTRAG_MASON_E067_20261124/formal/CheckE067MasonAlgebra.lean` | 0 | 0 | 5 | — |
| `eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/CheckMasonNeumann.lean` | 0 | 0 | 4 | — |
| `eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/CheckE067MasonAlgebra.lean` | 0 | 0 | 5 | — |
| `eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/CheckMasonCertificate.lean` | 0 | 0 | 5 | — |
| `eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/CheckSagnac.lean` | 0 | 0 | 3 | — |
| `projekte/mathverify/Mathverify/Probe.lean` | 0 | 0 | 1 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |

## `EIGENE_SAETZE` (100 Pfade)

| Pfad | Sätze | Def. | `example` | ältere Läufe |
|---|---:|---:|---:|---|
| `eigen/riemann/lean-bridge/LyapunovEntries.lean` | 3 | 0 | 0 | Mathverify-Replay 03.12. (BUILT_AND_AUDITED) |
| `eigen/riemann/lean-bridge/VolterraSourceControl.lean` | 11 | 5 | 0 | — |
| `eigen/riemann/lean-bridge/VolterraSourceMatching.lean` | 1 | 0 | 0 | — |
| `eigen/riemann/math-verify/Mathverify/E067RH_Volterra.lean` | 3 | 2 | 0 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `eigen/riemann/math-verify/Mathverify/LyapunovEntries.lean` | 3 | 0 | 0 | Mathverify-Replay 03.12. (BUILT_AND_AUDITED) |
| `eigen/ssz-verwandt/abschluss-und-kondition/6c8dc8aa32f6/ClosureReference.lean` | 4 | 5 | 0 | — |
| `eigen/ssz-verwandt/radiale-transformation/039bef9441e0/RadialP0.lean` | 4 | 0 | 0 | — |
| `eigen/ssz-verwandt/radiale-transformation/5bcff67b4aa2/RadialP0.lean` | 4 | 0 | 0 | — |
| `eigen/ssz-verwandt/radiale-transformation/7591362ae382/RadialP0.lean` | 4 | 0 | 0 | — |
| `eigen/ssz-verwandt/radiale-transformation/79f4766876d1/RadialP0.lean` | 4 | 0 | 0 | — |
| `eigen/ssz-verwandt/radiale-transformation/7be8d74ff14e/RadialP0.lean` | 3 | 0 | 0 | — |
| `eigen/ssz-verwandt/radiale-transformation/80bea535773b/RadialP0.lean` | 4 | 0 | 0 | — |
| `eigen/ssz-verwandt/radiale-transformation/8c4b56770a20/RadialP0.lean` | 4 | 0 | 0 | — |
| `eigen/ssz-verwandt/radiale-transformation/e1aeb89cd61b/RadialP0.lean` | 4 | 0 | 0 | — |
| `eigen/ssz-verwandt/radiale-transformation/e25f4c9de876/RadialP0.lean` | 4 | 0 | 0 | — |
| `eigen/ssz-verwandt/radiale-transformation/eba77e366e6c/RadialP0.lean` | 4 | 0 | 0 | — |
| `eigen/ssz-verwandt/radiale-transformation/f01b286538a4/RadialP0.lean` | 4 | 0 | 0 | — |
| `eigen/ssz-verwandt/radiale-transformation/f3c178f173e4/RadialP0.lean` | 4 | 0 | 0 | — |
| `eigen/ssz-verwandt/segmentenergie/d3e89976f10f/SegmentedEnergyExact.lean` | 3 | 0 | 0 | — |
| `eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean` | 31 | 6 | 0 | — |
| `eigen/ssz-verwandt/transport-fehler/33d38444681b/RichardsonErrorBound.lean` | 1 | 1 | 0 | — |
| `eigen/ssz-verwandt/transport-fehler/556b16668281/RichardsonErrorBound.lean` | 1 | 1 | 0 | — |
| `eigen/ssz-verwandt/transport-fehler/70ed0052feca/RichardsonErrorBound.lean` | 1 | 1 | 0 | — |
| `eigen/ssz/Mathverify/E067B2A3Derivative.lean` | 16 | 5 | 0 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `eigen/ssz/Mathverify/E067_LEAN_B_Reduction.lean` | 2 | 6 | 0 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `eigen/ssz/Mathverify/SpectralDiagnostics.lean` | 6 | 0 | 0 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `eigen/ssz/Mathverify/SszItem9Unterbestimmung.lean` | 9 | 3 | 0 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `eigen/ssz/Mathverify/Sylvester3x3.lean` | 4 | 2 | 0 | Mathverify-Replay 03.12. (BUILT_AND_AUDITED) |
| `eigen/ssz/ergaenzungen/abschluss/309415bfd2d1/ClosureEvaluatorSoundness.lean` | 7 | 6 | 0 | — |
| `eigen/ssz/ergaenzungen/abschluss/497d7a3da03d/ClosureEvidence.lean` | 3 | 1 | 2 | — |
| `eigen/ssz/ergaenzungen/abschluss/84764591a798/RecursiveOperatorClosure.lean` | 12 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/abschluss/8702c2c14213/ClosureEvidence.lean` | 4 | 2 | 2 | — |
| `eigen/ssz/ergaenzungen/arbeitsfassungen/3321134e4598/SSZCounterexamples.lean` | 4 | 4 | 0 | — |
| `eigen/ssz/ergaenzungen/arbeitsfassungen/cd37e8883df5/RayleighCoverBounds.lean` | 1 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/identifizierbarkeit/107cd7d527d4/dn_closure.lean` | 8 | 5 | 0 | — |
| `eigen/ssz/ergaenzungen/identifizierbarkeit/4729d786aead/nogo_stack.lean` | 5 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/identifizierbarkeit/66f63284d434/chain_v2.lean` | 8 | 4 | 0 | — |
| `eigen/ssz/ergaenzungen/identifizierbarkeit/8c2593b92711/chain_v1.lean` | 2 | 2 | 0 | — |
| `eigen/ssz/ergaenzungen/identifizierbarkeit/9557e559fc7d/rank2_main.lean` | 4 | 2 | 0 | — |
| `eigen/ssz/ergaenzungen/identifizierbarkeit/d60f17da3248/nogo_rank1.lean` | 4 | 1 | 0 | — |
| `eigen/ssz/ergaenzungen/operatoren/1a53d26ec2df/SSZMultiFieldSpectral.lean` | 2 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/operatoren/4c43ac909cc1/SSZKineticPos.lean` | 2 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/operatoren/5be7d44901c9/E067B2A3Radial.lean` | 5 | 5 | 0 | — |
| `eigen/ssz/ergaenzungen/operatoren/5e6fd39e4928/E067_LEAN_B_Reduction.lean` | 2 | 6 | 0 | — |
| `eigen/ssz/ergaenzungen/operatoren/678228cc3898/ConstraintConditioning.lean` | 2 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/operatoren/6c1521b49d59/SSZNonlinearDecoupling.lean` | 6 | 1 | 0 | — |
| `eigen/ssz/ergaenzungen/operatoren/73b41eb2453a/E067NeutralMaxwell.lean` | 5 | 6 | 0 | — |
| `eigen/ssz/ergaenzungen/operatoren/92e21a8ac474/E067A2KonformBedingt.lean` | 5 | 1 | 3 | — |
| `eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean` | 26 | 4 | 0 | — |
| `eigen/ssz/ergaenzungen/operatoren/c1ad6a4538ae/E067_LEAN_B_Reduction.lean` | 2 | 6 | 0 | — |
| `eigen/ssz/ergaenzungen/operatoren/cde3c921f615/E067_LEAN_A_Cone.lean` | 4 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/operatoren/d529c8b15fdd/MoreResults.lean` | 2 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/operatoren/de4908455f14/DynamicSchurEquivalence.lean` | 8 | 8 | 0 | — |
| `eigen/ssz/ergaenzungen/operatoren/fcaea9c8aa32/E067_LEAN_B_Consumer.lean` | 2 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/portal-historisch/c0d633934b01/RegularArealCenterNoGo.lean` | 3 | 1 | 0 | — |
| `eigen/ssz/ergaenzungen/profile-qnm/0bb1bc2b03c2/SSZP0CircularOrbits.lean` | 8 | 4 | 0 | — |
| `eigen/ssz/ergaenzungen/profile-qnm/103b192f5603/SSZProfileDisambiguation.lean` | 7 | 2 | 0 | — |
| `eigen/ssz/ergaenzungen/profile-qnm/20c69d84bb9d/ProfileOrigin.lean` | 4 | 2 | 0 | — |
| `eigen/ssz/ergaenzungen/profile-qnm/368a32a2c764/SSZProfileDisambiguation.lean` | 7 | 2 | 0 | — |
| `eigen/ssz/ergaenzungen/profile-qnm/3d2d8122a72d/SSZProfileDisambiguation.lean` | 7 | 2 | 0 | — |
| `eigen/ssz/ergaenzungen/profile-qnm/7987c3aa08c5/SSZP0ExactIsotropic.lean` | 4 | 1 | 0 | — |
| `eigen/ssz/ergaenzungen/profile-qnm/7ec425a01508/SSZProfileComparison.lean` | 5 | 2 | 0 | — |
| `eigen/ssz/ergaenzungen/profile-qnm/7f50b4033502/QNMFluxOrientation.lean` | 5 | 1 | 0 | — |
| `eigen/ssz/ergaenzungen/profile-qnm/dd976e7a27cb/QNMFluxOrientation.lean` | 5 | 1 | 0 | — |
| `eigen/ssz/ergaenzungen/transport/0a0572adce7c/ppn_beta_extraction.lean` | 5 | 1 | 0 | — |
| `eigen/ssz/ergaenzungen/transport/2b102047e8f6/SagnacFormal.lean` | 1 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/transport/4f6f28b13a2a/a0_s5_b_nicht_kovariant.lean` | 8 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/transport/8ef5005a0f04/kink_nullmode.lean` | 2 | 1 | 0 | — |
| `eigen/ssz/ergaenzungen/transport/b82cbbe03478/t14_underdetermination.lean` | 2 | 1 | 0 | — |
| `eigen/ssz/ergaenzungen/traversal-segmente/0db6382a76b1/DiscreteLaplacianExact.lean` | 31 | 6 | 0 | — |
| `eigen/ssz/ergaenzungen/traversal-segmente/44e590c36567/SSZSegmentationMeasure.lean` | 8 | 5 | 0 | — |
| `eigen/ssz/ergaenzungen/traversal-segmente/532480f6788c/DynamicTraversal.lean` | 5 | 3 | 0 | — |
| `eigen/ssz/ergaenzungen/traversal-segmente/643f7519fabc/TraversalKernelV1.lean` | 4 | 3 | 0 | — |
| `eigen/ssz/ergaenzungen/traversal-segmente/985f2cfd8f34/negative_control_v1.lean` | 1 | 1 | 0 | — |
| `eigen/ssz/ergaenzungen/traversal-segmente/a06ffca716ac/TraversalRecurrenceScope.lean` | 4 | 3 | 0 | — |
| `eigen/ssz/ergaenzungen/traversal-segmente/d78129b673a9/SegmentationControls.lean` | 3 | 0 | 1 | — |
| `eigen/ssz/nachtraege/NACHTRAG_MASON_E067_20261124/formal/E067MasonAlgebra.lean` | 4 | 6 | 0 | — |
| `eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/MasonGeneral/Loop.lean` | 9 | 7 | 0 | — |
| `eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/Neumann/Basic.lean` | 16 | 1 | 0 | — |
| `eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/CheckMasonResolventRefined.lean` | 1 | 1 | 11 | — |
| `eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/MasonResolventRefined.lean` | 8 | 4 | 0 | — |
| `eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/E067MasonAlgebra.lean` | 4 | 6 | 0 | — |
| `eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/E067P5ActionBlock.lean` | 3 | 3 | 0 | — |
| `eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonFinite.lean` | 3 | 0 | 0 | — |
| `eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonSingular.lean` | 12 | 1 | 0 | — |
| `eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/e067/E067_LEAN_B_Reduction_v2.lean` | 2 | 6 | 0 | — |
| `eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/e067/original/E067_LEAN_B_Reduction.lean` | 2 | 6 | 0 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SpectralDiagnostics.lean` | 6 | 0 | 0 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/Sylvester3x3.lean` | 4 | 2 | 0 | Mathverify-Replay 03.12. (BUILT_AND_AUDITED) |
| `eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/Sagnac_Emitter_Receiver_Kinematics.lean` | 6 | 3 | 0 | — |
| `eigen/ssz/traversal/traversal_kernel_20261106/lean/TraversalKernel.lean` | 4 | 3 | 0 | — |
| `eigen/ssz/traversal/traversal_kernel_v1_20261106/lean/DynamicTraversal.lean` | 5 | 3 | 0 | — |
| `projekte/mathverify/Mathverify/E067B2A3Derivative.lean` | 16 | 5 | 0 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `projekte/mathverify/Mathverify/E067RH_Volterra.lean` | 3 | 2 | 0 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `projekte/mathverify/Mathverify/E067_LEAN_B_Reduction.lean` | 2 | 6 | 0 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `projekte/mathverify/Mathverify/LyapunovEntries.lean` | 3 | 0 | 0 | Mathverify-Replay 03.12. (BUILT_AND_AUDITED) |
| `projekte/mathverify/Mathverify/SpectralDiagnostics.lean` | 6 | 0 | 0 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `projekte/mathverify/Mathverify/SszItem9Unterbestimmung.lean` | 9 | 3 | 0 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `projekte/mathverify/Mathverify/Sylvester3x3.lean` | 4 | 2 | 0 | Mathverify-Replay 03.12. (BUILT_AND_AUDITED) |
| `projekte/mathverify/archiv/abweichend/Mathverify/SszItem9Unterbestimmung.lean` | 7 | 1 | 0 | Mathverify-Replay 03.12. (BUILT_AND_AUDITED) |
