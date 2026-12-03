# SSZ-Dateiindex – Quellen und Fassungen

[Leseführung und mathematische Grenzen](SSZ.md) · [Maschinenlesbare Herkunft](../register/ssz-provenienz.json) · [Prüfstatus](PRUEFSTATUS.md)

170 Dateien unter `eigen/ssz/`. Im abgeglichenen Zusatzkorpus sind 118 byteverschiedene Dateien neu aufgenommen und 53 bereits im Repo vertreten. Das sind keine Theoremzahlen.

Erfasst: 101 Verzeichnisse, 90 äußere Container, 51 byteverschiedene geprüfte verschachtelte Container (1178 Fundstellen).

Im ersten Lauf ungeöffnet: 1 großer äußerer TAR-Container, 317 verschachtelte Fundstellen in TAR-Eltern und 1 verschachtelter Container über der Größen-/Formatgrenze; 6 weitere Archivmitglieder auf tieferer Ebene in den eindeutigen verschachtelten Containern. Die [separate TAR-Nachprüfung](SSZ-VERWANDT-REGISTER.md) erfasst inzwischen den großen Container und eine zusätzliche passende Archivebene in den TAR-Eltern. Keine Vollständigkeitszusage über alle Archive, fremde Rechner oder alle Git-Historien.

Im Vorauswahlkorpus nicht übernommen: 61 Hashes. Gründe (können sich überschneiden): `OUT_OF_SCOPE_MIXED` 38, `OUT_OF_SCOPE_RH` 15, `SEPARATE_RH` 4, `THIRD_PARTY_UNCLEARED` 4. Bibliotheks-/Build-Verzeichnisse wurden nicht als eigene Beweisquellen eingelesen.

Ein ZIP-Zeitstempel hat keine belegte Zone. Datierung und Quellenzuordnung sind in den Modulseiten und im Register getrennt verzeichnet. Der Veröffentlichungsstand des Archivs ist kein individuelles Urheberdatum.

## Abschluss und Evidenzlogik

| Fassung | SHA-256 (Anfang) | Archivstatus | Einzelnachweise |
|---|---|---|---|
| [`ClosureEvaluatorSoundness.lean`](../eigen/ssz/ergaenzungen/abschluss/309415bfd2d1/ClosureEvaluatorSoundness.lean) | `309415bfd2d1` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__abschluss__309415bfd2d1__ClosureEvaluatorSoundness.md) |
| [`ClosureEvidence.lean`](../eigen/ssz/ergaenzungen/abschluss/497d7a3da03d/ClosureEvidence.lean) | `497d7a3da03d` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__abschluss__497d7a3da03d__ClosureEvidence.md) |
| [`ClosureEvidence.lean`](../eigen/ssz/ergaenzungen/abschluss/8702c2c14213/ClosureEvidence.lean) | `8702c2c14213` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__abschluss__8702c2c14213__ClosureEvidence.md) |
| [`RecursiveOperatorClosure.lean`](../eigen/ssz/ergaenzungen/abschluss/84764591a798/RecursiveOperatorClosure.lean) | `84764591a798` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__abschluss__84764591a798__RecursiveOperatorClosure.md) |

## Weitere SSZ-Arbeitsfassungen

| Fassung | SHA-256 (Anfang) | Archivstatus | Einzelnachweise |
|---|---|---|---|
| [`AxiomCheck.lean`](../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/Neumann/AxiomCheck.lean) | `57fd15af4a2d` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__nachtraege__NACHTRAG_MASON_LOOP_NEUMANN__formal__Neumann__AxiomCheck.md) |
| [`Basic.lean`](../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/Neumann/Basic.lean) | `875ceeed4a9e` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__nachtraege__NACHTRAG_MASON_LOOP_NEUMANN__formal__Neumann__Basic.md) |
| [`Basic.lean`](../eigen/ssz/Mathverify/Basic.lean) | `a88fef4d3efa` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__Mathverify__Basic.md) |
| [`CheckScope.lean`](../eigen/ssz/ergaenzungen/arbeitsfassungen/14b7f8e14ab0/CheckScope.lean) | `14b7f8e14ab0` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__arbeitsfassungen__14b7f8e14ab0__CheckScope.md) |
| [`ClaimSnapshot.lean`](../eigen/ssz/nachtraege/NACHTRAG_MASON_GATE_V2/ClaimSnapshot.lean) | `552aedba5d59` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__nachtraege__NACHTRAG_MASON_GATE_V2__ClaimSnapshot.md) |
| [`EndpointBounds.lean`](../eigen/riemann/lean-bridge/EndpointBounds.lean) | `132b188d2643` | bytegleich vorhanden | [Modulseite](../docs/module/riemann__lean-bridge__EndpointBounds.md) |
| [`EnergyReduction.lean`](../eigen/riemann/lean-bridge/EnergyReduction.lean) | `eda102a09c30` | bytegleich vorhanden | [Modulseite](../docs/module/riemann__lean-bridge__EnergyReduction.md) |
| [`GbetaMonotone.lean`](../eigen/riemann/lean-bridge/GbetaMonotone.lean) | `10a1fd1bd862` | bytegleich vorhanden | [Modulseite](../docs/module/riemann__lean-bridge__GbetaMonotone.md) |
| [`HminusFull.lean`](../eigen/riemann/lean-bridge/HminusFull.lean) | `94a176217a8a` | bytegleich vorhanden | [Modulseite](../docs/module/riemann__lean-bridge__HminusFull.md) |
| [`HplusFull.lean`](../eigen/riemann/lean-bridge/HplusFull.lean) | `8d3872d6eef1` | bytegleich vorhanden | [Modulseite](../docs/module/riemann__lean-bridge__HplusFull.md) |
| [`Loop.lean`](../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/MasonGeneral/Loop.lean) | `9eeb1be3af75` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__nachtraege__NACHTRAG_MASON_LOOP_NEUMANN__formal__MasonGeneral__Loop.md) |
| [`LyapunovEntries.lean`](../eigen/riemann/lean-bridge/LyapunovEntries.lean) | `ea9373918c1a` | bytegleich vorhanden | [Modulseite](../docs/module/riemann__lean-bridge__LyapunovEntries.md) |
| [`LyapunovEntriesHminus.lean`](../eigen/riemann/lean-bridge/LyapunovEntriesHminus.lean) | `1e522e908773` | bytegleich vorhanden | [Modulseite](../docs/module/riemann__lean-bridge__LyapunovEntriesHminus.md) |
| [`Main.lean`](../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/MasonGeneral/Main.lean) | `aeba5c126c48` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__nachtraege__NACHTRAG_MASON_LOOP_NEUMANN__formal__MasonGeneral__Main.md) |
| [`Negative.lean`](../eigen/ssz/ergaenzungen/arbeitsfassungen/e73b79cbf7a7/Negative.lean) | `e73b79cbf7a7` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__arbeitsfassungen__e73b79cbf7a7__Negative.md) |
| [`OperatorEquiv.lean`](../eigen/ssz/Mathverify/OperatorEquiv.lean) | `5b2a57184cb3` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__Mathverify__OperatorEquiv.md) |
| [`Positive.lean`](../eigen/ssz/ergaenzungen/arbeitsfassungen/7f25b30974f7/Positive.lean) | `7f25b30974f7` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__arbeitsfassungen__7f25b30974f7__Positive.md) |
| [`Probe.lean`](../eigen/methodik/math-verify/Mathverify/Probe.lean) | `750e9bd70530` | bytegleich vorhanden | [Modulseite](../docs/module/methodik__math-verify__Mathverify__Probe.md) |
| [`Proof.lean`](../eigen/methodik/math-verify/Mathverify/Proof.lean) | `798df8cbfbf4` | bytegleich vorhanden | [Modulseite](../docs/module/methodik__math-verify__Mathverify__Proof.md) |
| [`RayleighCoverBounds.lean`](../eigen/ssz/ergaenzungen/arbeitsfassungen/cd37e8883df5/RayleighCoverBounds.lean) | `cd37e8883df5` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__arbeitsfassungen__cd37e8883df5__RayleighCoverBounds.md) |
| [`SSZCounterexamples.lean`](../eigen/ssz/ergaenzungen/arbeitsfassungen/3321134e4598/SSZCounterexamples.lean) | `3321134e4598` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__arbeitsfassungen__3321134e4598__SSZCounterexamples.md) |
| [`SszFinal.lean`](../eigen/ssz/Mathverify/SszFinal.lean) | `fc3b5b9c9c53` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__Mathverify__SszFinal.md) |
| [`SszFinal2.lean`](../eigen/ssz/Mathverify/SszFinal2.lean) | `26336c4d9390` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__Mathverify__SszFinal2.md) |
| [`Sylvester3x3.lean`](../eigen/ssz/Mathverify/Sylvester3x3.lean) | `43934630b766` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__Mathverify__Sylvester3x3.md) |
| [`VolterraCore.lean`](../eigen/riemann/lean-bridge/VolterraCore.lean) | `0d46fc464dac` | bytegleich vorhanden | [Modulseite](../docs/module/riemann__lean-bridge__VolterraCore.md) |
| [`EnergyConservation.lean`](../eigen/ssz/Mathverify/EnergyConservation.lean) | `d3698f91c1e6` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__Mathverify__EnergyConservation.md) |

## D/N, Rang und Identifizierbarkeit

| Fassung | SHA-256 (Anfang) | Archivstatus | Einzelnachweise |
|---|---|---|---|
| [`axiom_check.lean`](../eigen/ssz/ergaenzungen/identifizierbarkeit/b310b8524994/axiom_check.lean) | `b310b8524994` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__identifizierbarkeit__b310b8524994__axiom_check.md) |
| [`axiom_check.lean`](../eigen/ssz/ergaenzungen/identifizierbarkeit/e9cadbc84612/axiom_check.lean) | `e9cadbc84612` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__identifizierbarkeit__e9cadbc84612__axiom_check.md) |
| [`axiom_check_nogo.lean`](../eigen/ssz/ergaenzungen/identifizierbarkeit/f420d90eb8da/axiom_check_nogo.lean) | `f420d90eb8da` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__identifizierbarkeit__f420d90eb8da__axiom_check_nogo.md) |
| [`chain_v1.lean`](../eigen/ssz/ergaenzungen/identifizierbarkeit/8c2593b92711/chain_v1.lean) | `8c2593b92711` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__identifizierbarkeit__8c2593b92711__chain_v1.md) |
| [`chain_v2.lean`](../eigen/ssz/ergaenzungen/identifizierbarkeit/66f63284d434/chain_v2.lean) | `66f63284d434` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__identifizierbarkeit__66f63284d434__chain_v2.md) |
| [`dn_closure.lean`](../eigen/ssz/ergaenzungen/identifizierbarkeit/107cd7d527d4/dn_closure.lean) | `107cd7d527d4` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__identifizierbarkeit__107cd7d527d4__dn_closure.md) |
| [`nogo_axiom_check.lean`](../eigen/ssz/ergaenzungen/identifizierbarkeit/9c213d6e59e6/nogo_axiom_check.lean) | `9c213d6e59e6` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__identifizierbarkeit__9c213d6e59e6__nogo_axiom_check.md) |
| [`nogo_rank1.lean`](../eigen/ssz/ergaenzungen/identifizierbarkeit/d60f17da3248/nogo_rank1.lean) | `d60f17da3248` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__identifizierbarkeit__d60f17da3248__nogo_rank1.md) |
| [`nogo_stack.lean`](../eigen/ssz/ergaenzungen/identifizierbarkeit/4729d786aead/nogo_stack.lean) | `4729d786aead` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__identifizierbarkeit__4729d786aead__nogo_stack.md) |
| [`probe1.lean`](../eigen/ssz/ergaenzungen/identifizierbarkeit/0ede83fedc94/probe1.lean) | `0ede83fedc94` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__identifizierbarkeit__0ede83fedc94__probe1.md) |
| [`probe2.lean`](../eigen/ssz/ergaenzungen/identifizierbarkeit/e793a7e9b0bc/probe2.lean) | `e793a7e9b0bc` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__identifizierbarkeit__e793a7e9b0bc__probe2.md) |
| [`probe3.lean`](../eigen/ssz/ergaenzungen/identifizierbarkeit/b3c61017e818/probe3.lean) | `b3c61017e818` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__identifizierbarkeit__b3c61017e818__probe3.md) |
| [`probe4.lean`](../eigen/ssz/ergaenzungen/identifizierbarkeit/36fe31df1caf/probe4.lean) | `36fe31df1caf` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__identifizierbarkeit__36fe31df1caf__probe4.md) |
| [`rank2_axiom_check.lean`](../eigen/ssz/ergaenzungen/identifizierbarkeit/4a5502516f3a/rank2_axiom_check.lean) | `4a5502516f3a` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__identifizierbarkeit__4a5502516f3a__rank2_axiom_check.md) |
| [`rank2_main.lean`](../eigen/ssz/ergaenzungen/identifizierbarkeit/9557e559fc7d/rank2_main.lean) | `9557e559fc7d` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__identifizierbarkeit__9557e559fc7d__rank2_main.md) |

## Operatoren, Zwangsreduktion und Spektrum

| Fassung | SHA-256 (Anfang) | Archivstatus | Einzelnachweise |
|---|---|---|---|
| [`CheckDynamicSchur.lean`](../eigen/ssz/ergaenzungen/operatoren/22a564747c0e/CheckDynamicSchur.lean) | `22a564747c0e` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__operatoren__22a564747c0e__CheckDynamicSchur.md) |
| [`CheckE067MasonAlgebra.lean`](../eigen/ssz/nachtraege/NACHTRAG_MASON_E067_20261124/formal/CheckE067MasonAlgebra.lean) | `f2205587fb14` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__nachtraege__NACHTRAG_MASON_E067_20261124__formal__CheckE067MasonAlgebra.md) |
| [`CheckMasonCertificate.lean`](../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/CheckMasonCertificate.lean) | `29ed1ae5a0e2` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__nachtraege__NACHTRAG_MASON_ZERTIFIKAT_20261124__formal__CheckMasonCertificate.md) |
| [`CheckMasonNeumann.lean`](../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/CheckMasonNeumann.lean) | `67a3456f3850` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__nachtraege__NACHTRAG_MASON_LOOP_NEUMANN__formal__CheckMasonNeumann.md) |
| [`CheckMasonResolventRefined.lean`](../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/CheckMasonResolventRefined.lean) | `74e0c61a887f` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__nachtraege__NACHTRAG_MASON_RESOLVENTE_V2__formal__CheckMasonResolventRefined.md) |
| [`CheckMultiField.lean`](../eigen/ssz/ergaenzungen/operatoren/2832fca2757d/CheckMultiField.lean) | `2832fca2757d` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__operatoren__2832fca2757d__CheckMultiField.md) |
| [`CheckNonlinear.lean`](../eigen/ssz/ergaenzungen/operatoren/ebb7304335a0/CheckNonlinear.lean) | `ebb7304335a0` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__operatoren__ebb7304335a0__CheckNonlinear.md) |
| [`CheckRadial.lean`](../eigen/ssz/ergaenzungen/operatoren/eecd7b34b3b4/CheckRadial.lean) | `eecd7b34b3b4` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__operatoren__eecd7b34b3b4__CheckRadial.md) |
| [`ConstraintConditioning.lean`](../eigen/ssz/ergaenzungen/operatoren/678228cc3898/ConstraintConditioning.lean) | `678228cc3898` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__operatoren__678228cc3898__ConstraintConditioning.md) |
| [`ConstraintElim.lean`](../eigen/ssz/Mathverify/ConstraintElim.lean) | `0735abbe7b5b` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__Mathverify__ConstraintElim.md) |
| [`ContinuousSpectralCertificate.lean`](../eigen/ssz/ergaenzungen/operatoren/979416dd77cf/ContinuousSpectralCertificate.lean) | `979416dd77cf` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__operatoren__979416dd77cf__ContinuousSpectralCertificate.md) |
| [`DynamicSchurEquivalence.lean`](../eigen/ssz/ergaenzungen/operatoren/de4908455f14/DynamicSchurEquivalence.lean) | `de4908455f14` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__operatoren__de4908455f14__DynamicSchurEquivalence.md) |
| [`E067A2Kinetic.lean`](../eigen/ssz/Mathverify/E067A2Kinetic.lean) | `1f4019575699` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__Mathverify__E067A2Kinetic.md) |
| [`E067A2KonformBedingt.lean`](../eigen/ssz/ergaenzungen/operatoren/92e21a8ac474/E067A2KonformBedingt.lean) | `92e21a8ac474` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__operatoren__92e21a8ac474__E067A2KonformBedingt.md) |
| [`E067B2A3Derivative.lean`](../eigen/ssz/Mathverify/E067B2A3Derivative.lean) | `3195a7bce959` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__Mathverify__E067B2A3Derivative.md) |
| [`E067B2A3Radial.lean`](../eigen/ssz/ergaenzungen/operatoren/5be7d44901c9/E067B2A3Radial.lean) | `5be7d44901c9` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__operatoren__5be7d44901c9__E067B2A3Radial.md) |
| [`E067MasonAlgebra.lean`](../eigen/ssz/nachtraege/NACHTRAG_MASON_E067_20261124/formal/E067MasonAlgebra.lean) | `96fe7a29b3b0` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__nachtraege__NACHTRAG_MASON_E067_20261124__formal__E067MasonAlgebra.md) |
| [`E067NeutralMaxwell.lean`](../eigen/ssz/ergaenzungen/operatoren/73b41eb2453a/E067NeutralMaxwell.lean) | `73b41eb2453a` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__operatoren__73b41eb2453a__E067NeutralMaxwell.md) |
| [`E067P5ActionBlock.lean`](../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/E067P5ActionBlock.lean) | `b7fe6e7ed885` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__nachtraege__NACHTRAG_MASON_ZERTIFIKAT_20261124__formal__E067P5ActionBlock.md) |
| [`E067_LEAN_A_Cone.lean`](../eigen/ssz/Mathverify/E067_LEAN_A_Cone.lean) | `9f1c95614785` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__Mathverify__E067_LEAN_A_Cone.md) |
| [`E067_LEAN_A_Cone.lean`](../eigen/ssz/ergaenzungen/operatoren/cde3c921f615/E067_LEAN_A_Cone.lean) | `cde3c921f615` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__operatoren__cde3c921f615__E067_LEAN_A_Cone.md) |
| [`E067_LEAN_B_Consumer.lean`](../eigen/ssz/ergaenzungen/operatoren/fcaea9c8aa32/E067_LEAN_B_Consumer.lean) | `fcaea9c8aa32` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__operatoren__fcaea9c8aa32__E067_LEAN_B_Consumer.md) |
| [`E067_LEAN_B_Reduction.lean`](../eigen/ssz/ergaenzungen/operatoren/5e6fd39e4928/E067_LEAN_B_Reduction.lean) | `5e6fd39e4928` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__operatoren__5e6fd39e4928__E067_LEAN_B_Reduction.md) |
| [`E067_LEAN_B_Reduction.lean`](../eigen/ssz/ergaenzungen/operatoren/c1ad6a4538ae/E067_LEAN_B_Reduction.lean) | `c1ad6a4538ae` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__operatoren__c1ad6a4538ae__E067_LEAN_B_Reduction.md) |
| [`E067_LEAN_B_Reduction.lean`](../eigen/ssz/Mathverify/E067_LEAN_B_Reduction.lean) | `e5dbd272afa6` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__Mathverify__E067_LEAN_B_Reduction.md) |
| [`E067_LEAN_B_Reduction_v2.lean`](../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/e067/E067_LEAN_B_Reduction_v2.lean) | `77a102baf39d` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__nachtraege__NACHTRAG_SAGNAC_E067_20261124__e067__E067_LEAN_B_Reduction_v2.md) |
| [`MasonFinite.lean`](../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonFinite.lean) | `9a4c717d34ca` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__nachtraege__NACHTRAG_MASON_ZERTIFIKAT_20261124__formal__MasonFinite.md) |
| [`MasonResolvent.lean`](../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/MasonResolvent.lean) | `66c02642a251` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__nachtraege__NACHTRAG_MASON_RESOLVENTE_V2__formal__MasonResolvent.md) |
| [`MasonResolventRefined.lean`](../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/MasonResolventRefined.lean) | `2033b3e3268d` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__nachtraege__NACHTRAG_MASON_RESOLVENTE_V2__formal__MasonResolventRefined.md) |
| [`MasonSingular.lean`](../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonSingular.lean) | `b0480e9d5255` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__nachtraege__NACHTRAG_MASON_ZERTIFIKAT_20261124__formal__MasonSingular.md) |
| [`MoreResults.lean`](../eigen/ssz/ergaenzungen/operatoren/d529c8b15fdd/MoreResults.lean) | `d529c8b15fdd` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__operatoren__d529c8b15fdd__MoreResults.md) |
| [`SSZKineticPos.lean`](../eigen/ssz/ergaenzungen/operatoren/4c43ac909cc1/SSZKineticPos.lean) | `4c43ac909cc1` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__operatoren__4c43ac909cc1__SSZKineticPos.md) |
| [`SSZKineticPos.lean`](../eigen/ssz/Mathverify/SSZKineticPos.lean) | `c36c6eca0ccb` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__Mathverify__SSZKineticPos.md) |
| [`SSZMultiFieldSpectral.lean`](../eigen/ssz/ergaenzungen/operatoren/1a53d26ec2df/SSZMultiFieldSpectral.lean) | `1a53d26ec2df` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__operatoren__1a53d26ec2df__SSZMultiFieldSpectral.md) |
| [`SSZNonlinearDecoupling.lean`](../eigen/ssz/ergaenzungen/operatoren/6c1521b49d59/SSZNonlinearDecoupling.lean) | `6c1521b49d59` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__operatoren__6c1521b49d59__SSZNonlinearDecoupling.md) |
| [`SchurHminus.lean`](../eigen/riemann/lean-bridge/SchurHminus.lean) | `849ad429bcd2` | bytegleich vorhanden | [Modulseite](../docs/module/riemann__lean-bridge__SchurHminus.md) |
| [`SchurMinusFull.lean`](../eigen/riemann/lean-bridge/SchurMinusFull.lean) | `692074b482f0` | bytegleich vorhanden | [Modulseite](../docs/module/riemann__lean-bridge__SchurMinusFull.md) |
| [`SpectralDiagnostics.lean`](../eigen/ssz/Mathverify/SpectralDiagnostics.lean) | `26c0385e7d18` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__Mathverify__SpectralDiagnostics.md) |

## Historische Portal-Fassungen

| Fassung | SHA-256 (Anfang) | Archivstatus | Einzelnachweise |
|---|---|---|---|
| [`Check.lean`](../eigen/ssz/ergaenzungen/portal-historisch/10cca1b0b9dc/Check.lean) | `10cca1b0b9dc` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__portal-historisch__10cca1b0b9dc__Check.md) |
| [`Check.lean`](../eigen/ssz/ergaenzungen/portal-historisch/b78ee50a52cd/Check.lean) | `b78ee50a52cd` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__portal-historisch__b78ee50a52cd__Check.md) |
| [`Check.lean`](../eigen/ssz/ergaenzungen/portal-historisch/d5227e195889/Check.lean) | `d5227e195889` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__portal-historisch__d5227e195889__Check.md) |
| [`RegularArealCenterNoGo.lean`](../eigen/ssz/ergaenzungen/portal-historisch/c0d633934b01/RegularArealCenterNoGo.lean) | `c0d633934b01` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__portal-historisch__c0d633934b01__RegularArealCenterNoGo.md) |

## Portal V2: Regularität und Modellgrenzen

| Fassung | SHA-256 (Anfang) | Archivstatus | Einzelnachweise |
|---|---|---|---|
| [`CanonicalJets.lean`](../eigen/ssz/ergaenzungen/portal-v2/CanonicalJets.lean) | `0dfba5a172a5` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__portal-v2__CanonicalJets.md) |
| [`CanonicalRegistryBinding.lean`](../eigen/ssz/ergaenzungen/portal-v2/CanonicalRegistryBinding.lean) | `061d928f1ca6` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__portal-v2__CanonicalRegistryBinding.md) |
| [`Check.lean`](../eigen/ssz/ergaenzungen/portal-v2/Check.lean) | `62b0820a18e6` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__portal-v2__Check.md) |
| [`CheckAllSeamScales.lean`](../eigen/ssz/ergaenzungen/portal-v2/CheckAllSeamScales.lean) | `ae1bdb83d725` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__portal-v2__CheckAllSeamScales.md) |
| [`CheckScopeAndSeams.lean`](../eigen/ssz/ergaenzungen/portal-v2/CheckScopeAndSeams.lean) | `d6430cda2a0f` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__portal-v2__CheckScopeAndSeams.md) |
| [`HermiteBridgeExact.lean`](../eigen/ssz/ergaenzungen/portal-v2/HermiteBridgeExact.lean) | `e1fa6f625e62` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__portal-v2__HermiteBridgeExact.md) |
| [`RegularityGlue.lean`](../eigen/ssz/ergaenzungen/portal-v2/RegularityGlue.lean) | `0ea6fc1a5d16` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__portal-v2__RegularityGlue.md) |
| [`ResearchClaimRegistry.lean`](../eigen/ssz/ergaenzungen/portal-v2/ResearchClaimRegistry.lean) | `b8066dc1f6b0` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__portal-v2__ResearchClaimRegistry.md) |
| [`SSZCanonicalModel.lean`](../eigen/ssz/ergaenzungen/portal-v2/SSZCanonicalModel.lean) | `117ae9cd8523` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__portal-v2__SSZCanonicalModel.md) |
| [`SSZCanonicalRegularity.lean`](../eigen/ssz/ergaenzungen/portal-v2/SSZCanonicalRegularity.lean) | `57c81533b69a` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__portal-v2__SSZCanonicalRegularity.md) |

## Profile, P0, Orbitbedingungen und QNM

| Fassung | SHA-256 (Anfang) | Archivstatus | Einzelnachweise |
|---|---|---|---|
| [`CheckP0.lean`](../eigen/ssz/ergaenzungen/profile-qnm/d0c16cefe4e3/CheckP0.lean) | `d0c16cefe4e3` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__profile-qnm__d0c16cefe4e3__CheckP0.md) |
| [`CheckQNMFluxOrientation.lean`](../eigen/ssz/ergaenzungen/profile-qnm/ba54d22ea38c/CheckQNMFluxOrientation.lean) | `ba54d22ea38c` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__profile-qnm__ba54d22ea38c__CheckQNMFluxOrientation.md) |
| [`CheckQNMFluxOrientation.lean`](../eigen/ssz/ergaenzungen/profile-qnm/d3664f00e4ee/CheckQNMFluxOrientation.lean) | `d3664f00e4ee` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__profile-qnm__d3664f00e4ee__CheckQNMFluxOrientation.md) |
| [`CheckSSZProfileComparison.lean`](../eigen/ssz/ergaenzungen/profile-qnm/507c148b5d10/CheckSSZProfileComparison.lean) | `507c148b5d10` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__profile-qnm__507c148b5d10__CheckSSZProfileComparison.md) |
| [`CheckSSZProfileDisambiguation.lean`](../eigen/ssz/ergaenzungen/profile-qnm/ca73181f4439/CheckSSZProfileDisambiguation.lean) | `ca73181f4439` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__profile-qnm__ca73181f4439__CheckSSZProfileDisambiguation.md) |
| [`CheckSSZProfileDisambiguation.lean`](../eigen/ssz/ergaenzungen/profile-qnm/cbd6b8712c4e/CheckSSZProfileDisambiguation.lean) | `cbd6b8712c4e` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__profile-qnm__cbd6b8712c4e__CheckSSZProfileDisambiguation.md) |
| [`P0NoGo.lean`](../eigen/riemann/lean-bridge/P0NoGo.lean) | `fa2b1cfd94d1` | bytegleich vorhanden | [Modulseite](../docs/module/riemann__lean-bridge__P0NoGo.md) |
| [`ProfileOrigin.lean`](../eigen/ssz/ergaenzungen/profile-qnm/20c69d84bb9d/ProfileOrigin.lean) | `20c69d84bb9d` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__profile-qnm__20c69d84bb9d__ProfileOrigin.md) |
| [`QNMFluxOrientation.lean`](../eigen/ssz/ergaenzungen/profile-qnm/7f50b4033502/QNMFluxOrientation.lean) | `7f50b4033502` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__profile-qnm__7f50b4033502__QNMFluxOrientation.md) |
| [`QNMFluxOrientation.lean`](../eigen/ssz/ergaenzungen/profile-qnm/dd976e7a27cb/QNMFluxOrientation.lean) | `dd976e7a27cb` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__profile-qnm__dd976e7a27cb__QNMFluxOrientation.md) |
| [`SSZP0CircularOrbits.lean`](../eigen/ssz/ergaenzungen/profile-qnm/0bb1bc2b03c2/SSZP0CircularOrbits.lean) | `0bb1bc2b03c2` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__profile-qnm__0bb1bc2b03c2__SSZP0CircularOrbits.md) |
| [`SSZP0ExactIsotropic.lean`](../eigen/ssz/ergaenzungen/profile-qnm/7987c3aa08c5/SSZP0ExactIsotropic.lean) | `7987c3aa08c5` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__profile-qnm__7987c3aa08c5__SSZP0ExactIsotropic.md) |
| [`SSZProfileComparison.lean`](../eigen/ssz/ergaenzungen/profile-qnm/7ec425a01508/SSZProfileComparison.lean) | `7ec425a01508` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__profile-qnm__7ec425a01508__SSZProfileComparison.md) |
| [`SSZProfileDisambiguation.lean`](../eigen/ssz/ergaenzungen/profile-qnm/103b192f5603/SSZProfileDisambiguation.lean) | `103b192f5603` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__profile-qnm__103b192f5603__SSZProfileDisambiguation.md) |
| [`SSZProfileDisambiguation.lean`](../eigen/ssz/ergaenzungen/profile-qnm/368a32a2c764/SSZProfileDisambiguation.lean) | `368a32a2c764` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__profile-qnm__368a32a2c764__SSZProfileDisambiguation.md) |
| [`SSZProfileDisambiguation.lean`](../eigen/ssz/ergaenzungen/profile-qnm/3d2d8122a72d/SSZProfileDisambiguation.lean) | `3d2d8122a72d` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__profile-qnm__3d2d8122a72d__SSZProfileDisambiguation.md) |
| [`SszItem9Unterbestimmung.lean`](../eigen/ssz/Mathverify/SszItem9Unterbestimmung.lean) | `a28a7010ad28` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__Mathverify__SszItem9Unterbestimmung.md) |
| [`SszItem9Unterbestimmung.lean`](../projekte/mathverify/archiv/abweichend/Mathverify/SszItem9Unterbestimmung.lean) | `d0b3c3611237` | bytegleich vorhanden | [Mathverify](MATHVERIFY.md) |
| [`SszP0Isotropic.lean`](../eigen/ssz/Mathverify/SszP0Isotropic.lean) | `06f3a7597d70` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__Mathverify__SszP0Isotropic.md) |
| [`SszP0Metrics.lean`](../eigen/ssz/Mathverify/SszP0Metrics.lean) | `caaa11910d6b` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__Mathverify__SszP0Metrics.md) |

## Audit-Consumer und Kontrollen; keine zusätzlichen Physikbeweise

| Fassung | SHA-256 (Anfang) | Archivstatus | Einzelnachweise |
|---|---|---|---|
| [`ConstraintElim.lean`](../eigen/ssz/ergaenzungen/pruefquellen/190ef21b069a/ConstraintElim.lean) | `190ef21b069a` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__190ef21b069a__ConstraintElim.md) |
| [`ConstraintElim.lean`](../eigen/ssz/ergaenzungen/pruefquellen/d827c8921387/ConstraintElim.lean) | `d827c8921387` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__d827c8921387__ConstraintElim.md) |
| [`E067A2Kinetic.lean`](../eigen/ssz/ergaenzungen/pruefquellen/2a83f22469cd/E067A2Kinetic.lean) | `2a83f22469cd` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__2a83f22469cd__E067A2Kinetic.md) |
| [`E067A2Kinetic.lean`](../eigen/ssz/ergaenzungen/pruefquellen/f8bb1baefd88/E067A2Kinetic.lean) | `f8bb1baefd88` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__f8bb1baefd88__E067A2Kinetic.md) |
| [`E067_LEAN_A_Cone.lean`](../eigen/ssz/ergaenzungen/pruefquellen/074f75565a3f/E067_LEAN_A_Cone.lean) | `074f75565a3f` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__074f75565a3f__E067_LEAN_A_Cone.md) |
| [`E067_LEAN_A_Cone.lean`](../eigen/ssz/ergaenzungen/pruefquellen/7a2d7b337b18/E067_LEAN_A_Cone.lean) | `7a2d7b337b18` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__7a2d7b337b18__E067_LEAN_A_Cone.md) |
| [`EnergyConservation.lean`](../eigen/ssz/ergaenzungen/pruefquellen/6ea1506103f3/EnergyConservation.lean) | `6ea1506103f3` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__6ea1506103f3__EnergyConservation.md) |
| [`EnergyConservation.lean`](../eigen/ssz/ergaenzungen/pruefquellen/81126719cd10/EnergyConservation.lean) | `81126719cd10` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__81126719cd10__EnergyConservation.md) |
| [`KernelIndependenceFixture.lean`](../eigen/ssz/ergaenzungen/pruefquellen/6eb6796203e3/KernelIndependenceFixture.lean) | `6eb6796203e3` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__6eb6796203e3__KernelIndependenceFixture.md) |
| [`LyapunovEntriesHminus.lean`](../eigen/ssz/ergaenzungen/pruefquellen/571117dfe413/LyapunovEntriesHminus.lean) | `571117dfe413` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__571117dfe413__LyapunovEntriesHminus.md) |
| [`LyapunovEntriesHminus.lean`](../eigen/ssz/ergaenzungen/pruefquellen/e39d8bf785ff/LyapunovEntriesHminus.lean) | `e39d8bf785ff` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__e39d8bf785ff__LyapunovEntriesHminus.md) |
| [`MasonResolvent.lean`](../eigen/ssz/ergaenzungen/pruefquellen/88940bcdfcfe/MasonResolvent.lean) | `88940bcdfcfe` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__88940bcdfcfe__MasonResolvent.md) |
| [`MasonResolvent.lean`](../eigen/ssz/ergaenzungen/pruefquellen/c5fe03d56711/MasonResolvent.lean) | `c5fe03d56711` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__c5fe03d56711__MasonResolvent.md) |
| [`NamedAxiomReadback.lean`](../eigen/ssz/ergaenzungen/pruefquellen/4f71cf045688/NamedAxiomReadback.lean) | `4f71cf045688` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__4f71cf045688__NamedAxiomReadback.md) |
| [`OperatorEquiv.lean`](../eigen/ssz/ergaenzungen/pruefquellen/0f6764c78318/OperatorEquiv.lean) | `0f6764c78318` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__0f6764c78318__OperatorEquiv.md) |
| [`OperatorEquiv.lean`](../eigen/ssz/ergaenzungen/pruefquellen/7a41979af709/OperatorEquiv.lean) | `7a41979af709` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__7a41979af709__OperatorEquiv.md) |
| [`SSZKineticPos.lean`](../eigen/ssz/ergaenzungen/pruefquellen/5f0d2b977204/SSZKineticPos.lean) | `5f0d2b977204` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__5f0d2b977204__SSZKineticPos.md) |
| [`SSZKineticPos.lean`](../eigen/ssz/ergaenzungen/pruefquellen/ea0d669bf91c/SSZKineticPos.lean) | `ea0d669bf91c` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__ea0d669bf91c__SSZKineticPos.md) |
| [`SagnacFormal.lean`](../eigen/ssz/ergaenzungen/pruefquellen/2a2d577ceab8/SagnacFormal.lean) | `2a2d577ceab8` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__2a2d577ceab8__SagnacFormal.md) |
| [`SagnacFormal.lean`](../eigen/ssz/ergaenzungen/pruefquellen/888725dd8d67/SagnacFormal.lean) | `888725dd8d67` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__888725dd8d67__SagnacFormal.md) |
| [`SszFinal.lean`](../eigen/ssz/ergaenzungen/pruefquellen/128518df8d39/SszFinal.lean) | `128518df8d39` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__128518df8d39__SszFinal.md) |
| [`SszFinal.lean`](../eigen/ssz/ergaenzungen/pruefquellen/4f995d1ad7f5/SszFinal.lean) | `4f995d1ad7f5` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__4f995d1ad7f5__SszFinal.md) |
| [`SszFinal2.lean`](../eigen/ssz/ergaenzungen/pruefquellen/6382bb154b91/SszFinal2.lean) | `6382bb154b91` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__6382bb154b91__SszFinal2.md) |
| [`SszFinal2.lean`](../eigen/ssz/ergaenzungen/pruefquellen/fc99370ca07c/SszFinal2.lean) | `fc99370ca07c` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__fc99370ca07c__SszFinal2.md) |
| [`SszItem9Unterbestimmung.lean`](../eigen/ssz/ergaenzungen/pruefquellen/0f3a27ce5f38/SszItem9Unterbestimmung.lean) | `0f3a27ce5f38` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__0f3a27ce5f38__SszItem9Unterbestimmung.md) |
| [`SszItem9Unterbestimmung.lean`](../eigen/ssz/ergaenzungen/pruefquellen/bdeab0cbf02a/SszItem9Unterbestimmung.lean) | `bdeab0cbf02a` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__bdeab0cbf02a__SszItem9Unterbestimmung.md) |
| [`SszP0Isotropic.lean`](../eigen/ssz/ergaenzungen/pruefquellen/09fbfd5b63f9/SszP0Isotropic.lean) | `09fbfd5b63f9` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__09fbfd5b63f9__SszP0Isotropic.md) |
| [`SszP0Isotropic.lean`](../eigen/ssz/ergaenzungen/pruefquellen/276b86ca6f86/SszP0Isotropic.lean) | `276b86ca6f86` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__276b86ca6f86__SszP0Isotropic.md) |
| [`SszP0Metrics.lean`](../eigen/ssz/ergaenzungen/pruefquellen/4eb08160462d/SszP0Metrics.lean) | `4eb08160462d` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__4eb08160462d__SszP0Metrics.md) |
| [`SszP0Metrics.lean`](../eigen/ssz/ergaenzungen/pruefquellen/57bab3d373c9/SszP0Metrics.lean) | `57bab3d373c9` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__57bab3d373c9__SszP0Metrics.md) |
| [`Sylvester3x3.lean`](../eigen/ssz/ergaenzungen/pruefquellen/4225ba7dcb8e/Sylvester3x3.lean) | `4225ba7dcb8e` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__4225ba7dcb8e__Sylvester3x3.md) |
| [`Sylvester3x3.lean`](../eigen/ssz/ergaenzungen/pruefquellen/90ce5e5fff51/Sylvester3x3.lean) | `90ce5e5fff51` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__90ce5e5fff51__Sylvester3x3.md) |
| [`probe_api_20261025.lean`](../eigen/ssz/ergaenzungen/pruefquellen/1667deca6f50/probe_api_20261025.lean) | `1667deca6f50` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__pruefquellen__1667deca6f50__probe_api_20261025.md) |

## Transport, PPN und Sagnac

| Fassung | SHA-256 (Anfang) | Archivstatus | Einzelnachweise |
|---|---|---|---|
| [`CheckSagnac.lean`](../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/CheckSagnac.lean) | `7d2b99535266` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__nachtraege__NACHTRAG_SAGNAC_E067_20261124__sagnac__CheckSagnac.md) |
| [`SagnacFormal.lean`](../eigen/ssz/ergaenzungen/transport/2b102047e8f6/SagnacFormal.lean) | `2b102047e8f6` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__transport__2b102047e8f6__SagnacFormal.md) |
| [`SagnacFormal.lean`](../eigen/ssz/Mathverify/SagnacFormal.lean) | `d3037c3d86f1` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__Mathverify__SagnacFormal.md) |
| [`Sagnac_Emitter_Receiver_Kinematics.lean`](../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/Sagnac_Emitter_Receiver_Kinematics.lean) | `e2d82f62210a` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__nachtraege__NACHTRAG_SAGNAC_E067_20261124__sagnac__Sagnac_Emitter_Receiver_Kinematics.md) |
| [`a0_s5_b_nicht_kovariant.lean`](../eigen/ssz/ergaenzungen/transport/4f6f28b13a2a/a0_s5_b_nicht_kovariant.lean) | `4f6f28b13a2a` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__transport__4f6f28b13a2a__a0_s5_b_nicht_kovariant.md) |
| [`kink_nullmode.lean`](../eigen/ssz/ergaenzungen/transport/8ef5005a0f04/kink_nullmode.lean) | `8ef5005a0f04` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__transport__8ef5005a0f04__kink_nullmode.md) |
| [`ppn_beta_extraction.lean`](../eigen/ssz/ergaenzungen/transport/0a0572adce7c/ppn_beta_extraction.lean) | `0a0572adce7c` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__transport__0a0572adce7c__ppn_beta_extraction.md) |
| [`t14_underdetermination.lean`](../eigen/ssz/ergaenzungen/transport/b82cbbe03478/t14_underdetermination.lean) | `b82cbbe03478` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__transport__b82cbbe03478__t14_underdetermination.md) |

## Traversal, Referenzwalk und Segmentmaß

| Fassung | SHA-256 (Anfang) | Archivstatus | Einzelnachweise |
|---|---|---|---|
| [`CheckReferenceWalk.lean`](../eigen/ssz/ergaenzungen/traversal-segmente/7d3a3c79199b/CheckReferenceWalk.lean) | `7d3a3c79199b` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__traversal-segmente__7d3a3c79199b__CheckReferenceWalk.md) |
| [`DiscreteLaplacianExact.lean`](../eigen/ssz/ergaenzungen/traversal-segmente/0db6382a76b1/DiscreteLaplacianExact.lean) | `0db6382a76b1` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__traversal-segmente__0db6382a76b1__DiscreteLaplacianExact.md) |
| [`DynamicTraversal.lean`](../eigen/ssz/ergaenzungen/traversal-segmente/532480f6788c/DynamicTraversal.lean) | `532480f6788c` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__traversal-segmente__532480f6788c__DynamicTraversal.md) |
| [`DynamicTraversal.lean`](../eigen/ssz/traversal/traversal_kernel_v1_20261106/lean/DynamicTraversal.lean) | `96cb427d3c3f` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__traversal__traversal_kernel_v1_20261106__lean__DynamicTraversal.md) |
| [`NegativeControl.lean`](../eigen/ssz/traversal/traversal_kernel_v1_20261106/lean/NegativeControl.lean) | `9fc9c4b1ecc2` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__traversal__traversal_kernel_v1_20261106__lean__NegativeControl.md) |
| [`NegativeControl.lean`](../eigen/ssz/traversal/traversal_kernel_20261106/lean/NegativeControl.lean) | `b66b4dbc16be` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__traversal__traversal_kernel_20261106__lean__NegativeControl.md) |
| [`ReferenceQuantumWalk.lean`](../eigen/ssz/ergaenzungen/traversal-segmente/df9043f7f249/ReferenceQuantumWalk.lean) | `df9043f7f249` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__traversal-segmente__df9043f7f249__ReferenceQuantumWalk.md) |
| [`SSZSegmentationMeasure.lean`](../eigen/ssz/ergaenzungen/traversal-segmente/44e590c36567/SSZSegmentationMeasure.lean) | `44e590c36567` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__traversal-segmente__44e590c36567__SSZSegmentationMeasure.md) |
| [`SegmentationControls.lean`](../eigen/ssz/ergaenzungen/traversal-segmente/d78129b673a9/SegmentationControls.lean) | `d78129b673a9` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__traversal-segmente__d78129b673a9__SegmentationControls.md) |
| [`TraversalKernel.lean`](../eigen/ssz/traversal/traversal_kernel_20261106/lean/TraversalKernel.lean) | `f21cb00fc224` | bytegleich vorhanden | [Modulseite](../docs/module/ssz__traversal__traversal_kernel_20261106__lean__TraversalKernel.md) |
| [`TraversalKernelV1.lean`](../eigen/ssz/ergaenzungen/traversal-segmente/643f7519fabc/TraversalKernelV1.lean) | `643f7519fabc` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__traversal-segmente__643f7519fabc__TraversalKernelV1.md) |
| [`TraversalRecurrenceScope.lean`](../eigen/ssz/ergaenzungen/traversal-segmente/a06ffca716ac/TraversalRecurrenceScope.lean) | `a06ffca716ac` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__traversal-segmente__a06ffca716ac__TraversalRecurrenceScope.md) |
| [`negative_control_v1.lean`](../eigen/ssz/ergaenzungen/traversal-segmente/985f2cfd8f34/negative_control_v1.lean) | `985f2cfd8f34` | neu aufgenommen | [Modulseite](../docs/module/ssz__ergaenzungen__traversal-segmente__985f2cfd8f34__negative_control_v1.md) |
