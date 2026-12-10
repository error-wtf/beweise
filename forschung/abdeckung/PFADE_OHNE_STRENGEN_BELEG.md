# Lean-Pfade ohne strengen Replay-Beleg

Erzeugt von `tools/classify_unverified.py` aus dem Belegindex (434 Pfade) und der Quittung des strikten Replays vom 2026-12-10T22:44:48Z. Maschinenlesbar: [PFADE_OHNE_STRENGEN_BELEG.json](PFADE_OHNE_STRENGEN_BELEG.json).

**319 Pfade** tragen den strengen Beleg, **115** nicht (davon 92 ohne jeden erfassten Lauf). Gezählt werden Pfade, nicht Sätze. „Ohne Beleg“ heißt nicht „falsch“, sondern: In keinem erfassten strengen Lauf gewesen.

## Klassen

| Klasse | Pfade | davon nur ältere Läufe | eigene Sätze | Definitionen | `example` | Bedeutung |
|---|---:|---:|---:|---:|---:|---|
| `TOR_BEWUSST_ROT` | 114 | 23 | 293 | 94 | 14 | Tor oder Ausnahme des strikten Replays: bewusst rot, kein Beweis |
| `BYTEGLEICH_MIT_STRENGER_QUELLE` | 0 | 0 | 0 | 0 | 0 | SHA-256 wie eine Quelle des strikten Replays |
| `NEGATIVKONTROLLE` | 0 | 0 | 0 | 0 | 0 | Abnahme- und Negativtests; die Datei soll scheitern oder ein Scheitern prüfen |
| `MIT_AXIOMDEKLARATION` | 0 | 0 | 0 | 0 | 0 | erklärt mindestens ein `axiom`; kann den strikten Replay nicht bestehen |
| `MIT_SORRY` | 1 | 0 | 7 | 6 | 0 | enthält `sorry` außerhalb von Kommentaren; kann den strikten Replay nicht bestehen |
| `SONDE` | 0 | 0 | 0 | 0 | 0 | Prüfskript (`run_cmd`/`run_meta`) ohne eigene Sätze |
| `PRUEFSTUECK` | 0 | 0 | 0 | 0 | 0 | nur Importe, `example`, `#check`, `#print`; keine benannte Deklaration |
| `NUR_DEFINITIONEN` | 0 | 0 | 0 | 0 | 0 | Definitionen oder `example`, aber kein benannter Satz |
| `EIGENE_SAETZE` | 0 | 0 | 0 | 0 | 0 | mindestens ein `theorem`/`lemma` ohne strengen Beleg |

Die erste passende Regel gewinnt. `private`-Sätze sind in den Sätzen enthalten. Ältere Läufe sind Builds mit Axiomabfragen oder Modulaudits vom 2. und 3.12.2026; sie bleiben als Historie sichtbar und ersetzen den strikten Replay nicht.

## `TOR_BEWUSST_ROT` (114 Pfade)

| Pfad | Sätze | Def. | `example` | ältere Läufe |
|---|---:|---:|---:|---|
| `eigen/methodik/math-verify/Mathverify/GoalTest.lean` | 2 | 0 | 1 | Mathverify-Replay 03.12. (NEGATIVE_CONTROL_OK) |
| `eigen/methodik/math-verify/Mathverify/Probe.lean` | 0 | 0 | 1 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `eigen/riemann/lean-bridge/LyapunovEntries.lean` | 3 | 0 | 0 | Mathverify-Replay 03.12. (BUILT_AND_AUDITED) |
| `eigen/riemann/math-verify/Mathverify/E067RH_Volterra.lean` | 3 | 2 | 0 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `eigen/riemann/math-verify/Mathverify/LyapunovEntries.lean` | 3 | 0 | 0 | Mathverify-Replay 03.12. (BUILT_AND_AUDITED) |
| `eigen/ssz-verwandt/abnahme-und-negativtests/14fe98f08246/RejectSorry.lean` | 0 | 0 | 0 | — |
| `eigen/ssz-verwandt/abnahme-und-negativtests/670d97f6c8bd/Indirect.lean` | 2 | 0 | 0 | — |
| `eigen/ssz-verwandt/abnahme-und-negativtests/6f4ec5a70cf3/DirtyBase.lean` | 2 | 0 | 0 | — |
| `eigen/ssz-verwandt/abnahme-und-negativtests/916e6a1cc9b8/RejectOracle.lean` | 0 | 0 | 0 | — |
| `eigen/ssz-verwandt/radiale-transformation/039bef9441e0/RadialP0.lean` | 4 | 0 | 0 | — |
| `eigen/ssz-verwandt/radiale-transformation/5bcff67b4aa2/RadialP0.lean` | 4 | 0 | 0 | — |
| `eigen/ssz-verwandt/radiale-transformation/7591362ae382/RadialP0.lean` | 4 | 0 | 0 | — |
| `eigen/ssz-verwandt/radiale-transformation/79f4766876d1/RadialP0.lean` | 4 | 0 | 0 | — |
| `eigen/ssz-verwandt/radiale-transformation/7be8d74ff14e/RadialP0.lean` | 3 | 0 | 0 | — |
| `eigen/ssz-verwandt/radiale-transformation/8c4b56770a20/RadialP0.lean` | 4 | 0 | 0 | — |
| `eigen/ssz-verwandt/radiale-transformation/e1aeb89cd61b/RadialP0.lean` | 4 | 0 | 0 | — |
| `eigen/ssz-verwandt/radiale-transformation/e25f4c9de876/RadialP0.lean` | 4 | 0 | 0 | — |
| `eigen/ssz-verwandt/radiale-transformation/eba77e366e6c/RadialP0.lean` | 4 | 0 | 0 | — |
| `eigen/ssz-verwandt/radiale-transformation/f01b286538a4/RadialP0.lean` | 4 | 0 | 0 | — |
| `eigen/ssz-verwandt/radiale-transformation/f3c178f173e4/RadialP0.lean` | 4 | 0 | 0 | — |
| `eigen/ssz-verwandt/spektral-und-gitter/8e18454b020a/RadialCoverCertificate.lean` | 0 | 0 | 0 | — |
| `eigen/ssz-verwandt/transport-fehler/33d38444681b/RichardsonErrorBound.lean` | 1 | 1 | 0 | — |
| `eigen/ssz-verwandt/transport-fehler/640911706a83/CheckRichardsonErrorBound.lean` | 0 | 0 | 0 | — |
| `eigen/ssz-verwandt/transport-fehler/70ed0052feca/RichardsonErrorBound.lean` | 1 | 1 | 0 | — |
| `eigen/ssz/Mathverify/E067B2A3Derivative.lean` | 16 | 5 | 0 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `eigen/ssz/Mathverify/E067_LEAN_B_Reduction.lean` | 2 | 6 | 0 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `eigen/ssz/Mathverify/SpectralDiagnostics.lean` | 6 | 0 | 0 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `eigen/ssz/Mathverify/SszItem9Unterbestimmung.lean` | 9 | 3 | 0 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `eigen/ssz/Mathverify/Sylvester3x3.lean` | 4 | 2 | 0 | Mathverify-Replay 03.12. (BUILT_AND_AUDITED) |
| `eigen/ssz/ergaenzungen/abschluss/8702c2c14213/ClosureEvidence.lean` | 4 | 2 | 2 | — |
| `eigen/ssz/ergaenzungen/arbeitsfassungen/e73b79cbf7a7/Negative.lean` | 0 | 0 | 1 | — |
| `eigen/ssz/ergaenzungen/identifizierbarkeit/0ede83fedc94/probe1.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/identifizierbarkeit/107cd7d527d4/dn_closure.lean` | 8 | 5 | 0 | — |
| `eigen/ssz/ergaenzungen/identifizierbarkeit/4729d786aead/nogo_stack.lean` | 5 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/identifizierbarkeit/66f63284d434/chain_v2.lean` | 8 | 4 | 0 | — |
| `eigen/ssz/ergaenzungen/identifizierbarkeit/b310b8524994/axiom_check.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/identifizierbarkeit/b3c61017e818/probe3.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/identifizierbarkeit/e793a7e9b0bc/probe2.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/identifizierbarkeit/e9cadbc84612/axiom_check.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/identifizierbarkeit/f420d90eb8da/axiom_check_nogo.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/operatoren/6c1521b49d59/SSZNonlinearDecoupling.lean` | 6 | 1 | 0 | — |
| `eigen/ssz/ergaenzungen/operatoren/92e21a8ac474/E067A2KonformBedingt.lean` | 5 | 1 | 3 | — |
| `eigen/ssz/ergaenzungen/operatoren/c1ad6a4538ae/E067_LEAN_B_Reduction.lean` | 2 | 6 | 0 | — |
| `eigen/ssz/ergaenzungen/operatoren/ebb7304335a0/CheckNonlinear.lean` | 0 | 0 | 2 | — |
| `eigen/ssz/ergaenzungen/portal-historisch/10cca1b0b9dc/Check.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/portal-historisch/b78ee50a52cd/Check.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/portal-historisch/d5227e195889/Check.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/profile-qnm/103b192f5603/SSZProfileDisambiguation.lean` | 7 | 2 | 0 | — |
| `eigen/ssz/ergaenzungen/profile-qnm/368a32a2c764/SSZProfileDisambiguation.lean` | 7 | 2 | 0 | — |
| `eigen/ssz/ergaenzungen/profile-qnm/3d2d8122a72d/SSZProfileDisambiguation.lean` | 7 | 2 | 0 | — |
| `eigen/ssz/ergaenzungen/profile-qnm/7f50b4033502/QNMFluxOrientation.lean` | 5 | 1 | 0 | — |
| `eigen/ssz/ergaenzungen/profile-qnm/ca73181f4439/CheckSSZProfileDisambiguation.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/profile-qnm/cbd6b8712c4e/CheckSSZProfileDisambiguation.lean` | 0 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/profile-qnm/d3664f00e4ee/CheckQNMFluxOrientation.lean` | 0 | 0 | 0 | — |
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
| `eigen/ssz/ergaenzungen/pruefquellen/6eb6796203e3/KernelIndependenceFixture.lean` | 2 | 0 | 0 | — |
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
| `eigen/ssz/ergaenzungen/transport/2b102047e8f6/SagnacFormal.lean` | 1 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/transport/4f6f28b13a2a/a0_s5_b_nicht_kovariant.lean` | 8 | 0 | 0 | — |
| `eigen/ssz/ergaenzungen/transport/8ef5005a0f04/kink_nullmode.lean` | 2 | 1 | 0 | — |
| `eigen/ssz/ergaenzungen/transport/b82cbbe03478/t14_underdetermination.lean` | 2 | 1 | 0 | — |
| `eigen/ssz/ergaenzungen/traversal-segmente/0db6382a76b1/DiscreteLaplacianExact.lean` | 31 | 6 | 0 | — |
| `eigen/ssz/ergaenzungen/traversal-segmente/532480f6788c/DynamicTraversal.lean` | 5 | 3 | 0 | — |
| `eigen/ssz/ergaenzungen/traversal-segmente/643f7519fabc/TraversalKernelV1.lean` | 4 | 3 | 0 | — |
| `eigen/ssz/ergaenzungen/traversal-segmente/985f2cfd8f34/negative_control_v1.lean` | 1 | 1 | 0 | — |
| `eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/e067/original/E067_LEAN_B_Reduction.lean` | 2 | 6 | 0 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SpectralDiagnostics.lean` | 6 | 0 | 0 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/Sylvester3x3.lean` | 4 | 2 | 0 | Mathverify-Replay 03.12. (BUILT_AND_AUDITED) |
| `eigen/ssz/traversal/traversal_kernel_20261106/lean/NegativeControl.lean` | 0 | 0 | 1 | — |
| `eigen/ssz/traversal/traversal_kernel_20261106/lean/TraversalKernel.lean` | 4 | 3 | 0 | — |
| `eigen/ssz/traversal/traversal_kernel_v1_20261106/lean/DynamicTraversal.lean` | 5 | 3 | 0 | — |
| `eigen/ssz/traversal/traversal_kernel_v1_20261106/lean/NegativeControl.lean` | 0 | 0 | 1 | — |
| `forschung/abdeckung/tor-kontrollen/TorKontrolle_Falsch_Geschwaecht.lean` | 1 | 0 | 0 | — |
| `forschung/abdeckung/tor-kontrollen/TorKontrolle_Falsch_Praemisse.lean` | 2 | 0 | 0 | — |
| `forschung/ssz/gesamtmanuskript/SSZExactClosureGate.lean` | 0 | 0 | 0 | — |
| `forschung/ssz/gesamtmanuskript/SSZPlateauGate.lean` | 0 | 0 | 0 | — |
| `projekte/mathverify/Mathverify/E067B2A3Derivative.lean` | 16 | 5 | 0 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `projekte/mathverify/Mathverify/E067RH_Volterra.lean` | 3 | 2 | 0 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `projekte/mathverify/Mathverify/E067_LEAN_B_Reduction.lean` | 2 | 6 | 0 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `projekte/mathverify/Mathverify/GoalTest.lean` | 2 | 0 | 1 | Mathverify-Replay 03.12. (NEGATIVE_CONTROL_OK) |
| `projekte/mathverify/Mathverify/LyapunovEntries.lean` | 3 | 0 | 0 | Mathverify-Replay 03.12. (BUILT_AND_AUDITED) |
| `projekte/mathverify/Mathverify/Probe.lean` | 0 | 0 | 1 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `projekte/mathverify/Mathverify/SpectralDiagnostics.lean` | 6 | 0 | 0 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `projekte/mathverify/Mathverify/SszItem9Unterbestimmung.lean` | 9 | 3 | 0 | Mathverify-Replay 03.12. (ELABORATION_FAILED) |
| `projekte/mathverify/Mathverify/Sylvester3x3.lean` | 4 | 2 | 0 | Mathverify-Replay 03.12. (BUILT_AND_AUDITED) |
| `projekte/mathverify/archiv/abweichend/Mathverify/SszItem9Unterbestimmung.lean` | 7 | 1 | 0 | Mathverify-Replay 03.12. (BUILT_AND_AUDITED) |

## `MIT_SORRY` (1 Pfade)

| Pfad | Sätze | Def. | `example` | ältere Läufe |
|---|---:|---:|---:|---|
| `eigen/ssz-verwandt/abschluss-und-kondition/4a046a89dadb/ClosureEvaluatorSoundness.red.lean` | 7 | 6 | 0 | — |
