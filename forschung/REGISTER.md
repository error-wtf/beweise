# Register der Forschungsmodule

Generiert aus der Replay-Quittung [belege/quittung.json](belege/quittung.json) und der Modulliste [module.json](module.json) durch `tools/build_research_register.py`; `--check` läuft im Release-Tor (`tools/check_release.py`). Keine handgeschriebene Zeile. Fachliche Einordnung, Grenzen und Korrekturen: [PRUEFSTAND.md](PRUEFSTAND.md) und [belege/kontrollen.txt](belege/kontrollen.txt).

Stand des Laufs: **ABGESCHLOSSEN**, 2026-12-10T04:37:15Z, Lean 4.35.0-rc4. Jedes Modul wurde mit `-DwarningAsError=true` frisch kompiliert, jedes im Modul deklarierte Theorem mit elaboriertem Typ und Axiombasis eingelesen (1903 Theoreme, davon 950 direkt im Quelltext deklariert, der Rest automatisch erzeugte Hilfssätze; 1880 öffentliche zusätzlich mit Nanoda nachgerechnet) und die `#print axioms`-Zeilen der Quellen vom Kernel aufgelöst (576 Abfragen eigener Sätze). Erlaubte Axiome: nur `propext`, `Classical.choice`, `Quot.sound`; deklarierte Axiome und `sorry` sind ausgeschlossen. Negativkontrollen des Laufs: {'axiom_sichtbar': True, 'sorry_rot': True, 'nanoda_lehnt_ab': True}. Rohbelege: [belege/replay-20261210](belege/replay-20261210).

**14 Gruppen, 108 gezählte Module, 3 Basisabhängigkeiten, 1 offenes Tor.** Ein Modulbuild ist kein Beweis der physikalischen Zielaussage; die Tore bleiben rot, bis die ursprünglichen Zieltypen bewiesen sind. Korrekturen gegenüber der Vorlage sind je Modul aufgeführt: **Aussage** (ein Typ wurde geändert oder eine falsche Aussage entfernt), **Deklaration** (Binder, Schlüsselwort, Sonde – der Typ ist gleich oder nur alpha-äquivalent), **Beweis** (nur Taktiken und Hilfssätze im Beweis).

## Mathverify – Mathverify: Riemann-Hilbert-Ableitung, Lyapunov-, Schur- und PPN-Bausteine (Projektschnappschuss mit Korrektur-Overlay)

| Rolle | Modul | Quelle | Theoreme (davon im Quelltext) | Nanoda | Abfragen | SHA-256 der Quelle |
|---|---|---|---:|---:|---:|---|
| Forschung | `Mathverify.Basic` | `projekte/mathverify/Mathverify/Basic.lean` | 0 (0) | 0 | 0 | `a88fef4d3efa63c9f9f5c948dd5ba1de3ea09d828ce8388ee83fa3d039e734a4` |
| Forschung | `Mathverify.ConstraintElim` | `projekte/mathverify/Mathverify/ConstraintElim.lean` | 3 (3) | 3 | 0 | `0735abbe7b5b2ed16adc34935bb1619f384f8aca6580087d07501c56316da969` |
| Forschung | `Mathverify.E067A2Kinetic` | `projekte/mathverify/Mathverify/E067A2Kinetic.lean` | 5 (3) | 5 | 2 | `1f40195756999a7ffcb3548bcc98462e7fa3e677c29fc3697e13b16e3737177c` |
| Forschung | `Mathverify.E067B2A3Derivative` | `forschung/mathverify-korrektur/Mathverify/E067B2A3Derivative.lean` | 55 (16) | 55 | 7 | `7d005c8948c1d7ace968862b60d2a80481004121db257f4c82dfaacb8a1771ca` |
| Forschung | `Mathverify.E067RH_Volterra` | `forschung/mathverify-korrektur/Mathverify/E067RH_Volterra.lean` | 5 (3) | 5 | 3 | `707a314a4274ffb30e63c423d02a1fe169e3c1bdf5ed5f3f3f74bf0fa2e57174` |
| Forschung | `Mathverify.E067_LEAN_A_Cone` | `projekte/mathverify/Mathverify/E067_LEAN_A_Cone.lean` | 4 (4) | 4 | 4 | `9f1c95614785090eb54ee33ae26b0723d40e53709a4056fcfe73de374c444631` |
| Forschung | `Mathverify.E067_LEAN_B_Reduction` | `forschung/mathverify-korrektur/Mathverify/E067_LEAN_B_Reduction.lean` | 4 (2) | 4 | 2 | `6d7a536e63a2733ec9cbb9590f7b40debfb3de908f2ebb98363e801576416a82` |
| Forschung | `Mathverify.EndpointBounds` | `projekte/mathverify/Mathverify/EndpointBounds.lean` | 2 (2) | 2 | 2 | `132b188d2643eacb21e025ed2cb0b453256f4257fc6483398126cf0e4c33a430` |
| Forschung | `Mathverify.EnergyConservation` | `projekte/mathverify/Mathverify/EnergyConservation.lean` | 8 (1) | 8 | 0 | `d3698f91c1e6f5b182fdd010a416631a71d43ce6d6159e8f6ce33aacb19ebaba` |
| Forschung | `Mathverify.EnergyReduction` | `projekte/mathverify/Mathverify/EnergyReduction.lean` | 2 (2) | 2 | 2 | `eda102a09c30872785cfb20bf5484b6c8aee7e8f573d0276a31a4f62057a9333` |
| Forschung | `Mathverify.GbetaMonotone` | `projekte/mathverify/Mathverify/GbetaMonotone.lean` | 2 (2) | 2 | 2 | `10a1fd1bd862b4d71fbb8d5a8fa4227d3e1733af8bdc72cd26372fcc8e16bdb7` |
| Forschung | `Mathverify.HminusFull` | `projekte/mathverify/Mathverify/HminusFull.lean` | 10 (2) | 10 | 2 | `94a176217a8ab4e889d00960bc136623b4fa6abb192fda22e95cd2cca218ca5d` |
| Forschung | `Mathverify.HplusFull` | `projekte/mathverify/Mathverify/HplusFull.lean` | 11 (3) | 11 | 3 | `8d3872d6eef1d8dc0914a82c197ed8f2169638ac800c134d38b8f73f95852b81` |
| Forschung | `Mathverify.LyapunovEntries` | `forschung/mathverify-korrektur/Mathverify/LyapunovEntries.lean` | 10 (3) | 10 | 3 | `b080b9b453cb07db205d29594a44516bbb818374132bc5d5928745f1e4e3323a` |
| Forschung | `Mathverify.LyapunovEntriesHminus` | `projekte/mathverify/Mathverify/LyapunovEntriesHminus.lean` | 2 (2) | 2 | 2 | `1e522e9087730e3661740a7c271f56e9d4aa68b51a2d3a62853a020b15639472` |
| Forschung | `Mathverify.MasonResolvent` | `projekte/mathverify/Mathverify/MasonResolvent.lean` | 6 (5) | 6 | 5 | `66c02642a251e92c4a10ff232a7f348a97814a883d5aeb4e8ace3ff88dba1f75` |
| Forschung | `Mathverify.OperatorEquiv` | `projekte/mathverify/Mathverify/OperatorEquiv.lean` | 21 (11) | 21 | 0 | `5b2a57184cb3c7c0783725dd59236fc2f2650b2ece1fca4f56ab97034da2d2ba` |
| Forschung | `Mathverify.P0NoGo` | `projekte/mathverify/Mathverify/P0NoGo.lean` | 3 (1) | 3 | 1 | `fa2b1cfd94d1070f5b1ab4f19c324e5dee64d35516367ef07eeae066ffc61751` |
| Forschung | `Mathverify.Probe` | `forschung/mathverify-korrektur/Mathverify/Probe.lean` | 0 (0) | 0 | 0 | `71d89415efe69e40bad26dbcf400f755656f857626916d679d1a47bfbc80a83c` |
| Forschung | `Mathverify.Proof` | `projekte/mathverify/Mathverify/Proof.lean` | 4 (4) | 4 | 0 | `798df8cbfbf4853e30e7a17a59bd5e2d578110509c966f09053a1e899797a27c` |
| Forschung | `Mathverify.RhReduction` | `projekte/mathverify/Mathverify/RhReduction.lean` | 6 (2) | 6 | 2 | `4e177fc123605486cc3c951d671ecaa0325d362d08410d7f392c0196a7af952d` |
| Forschung | `Mathverify.SSZKineticPos` | `projekte/mathverify/Mathverify/SSZKineticPos.lean` | 2 (2) | 2 | 0 | `c36c6eca0ccb30a952df682c338017a4bb4d29dc9c6fdd004bc028994e1ee95f` |
| Forschung | `Mathverify.SagnacFormal` | `projekte/mathverify/Mathverify/SagnacFormal.lean` | 12 (4) | 12 | 0 | `d3037c3d86f18356d7a7fc8091555fc27857d66e7324c942f29a349ddc40f980` |
| Forschung | `Mathverify.SchurHminus` | `projekte/mathverify/Mathverify/SchurHminus.lean` | 8 (1) | 8 | 1 | `849ad429bcd29e877bac988add05644e8b7a074a68f18bcdc92c24121bf96407` |
| Forschung | `Mathverify.SchurMinusFull` | `projekte/mathverify/Mathverify/SchurMinusFull.lean` | 10 (3) | 10 | 3 | `692074b482f0e4ba5044f7bc5ea9508bd71062aeb9b5f40d27ca730620208733` |
| Forschung | `Mathverify.SpectralDiagnostics` | `forschung/mathverify-korrektur/Mathverify/SpectralDiagnostics.lean` | 6 (6) | 6 | 0 | `32b6b7c76741ccd4cf1bcccf901db463f308def413f59e5f92c28d6eba65dd51` |
| Forschung | `Mathverify.SszFinal` | `projekte/mathverify/Mathverify/SszFinal.lean` | 30 (9) | 30 | 9 | `fc3b5b9c9c53395441762a3102357958f788b3fc254a529c1c4471630b21caec` |
| Forschung | `Mathverify.SszFinal2` | `projekte/mathverify/Mathverify/SszFinal2.lean` | 6 (6) | 6 | 5 | `26336c4d93909015119e1e6e1dab2848460983ff5c1bd6a08fc4c0a6bc0e7dd5` |
| Forschung | `Mathverify.SszItem9Unterbestimmung` | `forschung/mathverify-korrektur/Mathverify/SszItem9Unterbestimmung.lean` | 21 (10) | 21 | 5 | `343f473ad9c1441c8a668018f759bcd31418e5796051a026e3f7d13af98869e2` |
| Forschung | `Mathverify.SszP0Isotropic` | `projekte/mathverify/Mathverify/SszP0Isotropic.lean` | 13 (13) | 13 | 13 | `06f3a7597d70f8b255f1aaadf1d958f64c2e9b582dc2733571fc3b5a48a22c94` |
| Forschung | `Mathverify.SszP0Metrics` | `projekte/mathverify/Mathverify/SszP0Metrics.lean` | 13 (13) | 13 | 12 | `caaa11910d6bacdaa7f8c39dcea47ff614539e0fe53f0f852622a5cc30e9b4a8` |
| Forschung | `Mathverify.Sylvester3x3` | `forschung/mathverify-korrektur/Mathverify/Sylvester3x3.lean` | 14 (4) | 14 | 0 | `6b4092c640cf45c0d3ac88fc779016fb1d20130793d861ef5a5b91ff45b3f155` |
| Forschung | `Mathverify.VolterraCore` | `projekte/mathverify/Mathverify/VolterraCore.lean` | 4 (2) | 4 | 2 | `0d46fc464dace585a0fb9cecf738acc0f24a91edeb537e025772d90ce5980fa8` |
| Basis (Abhängigkeit) | `Main` | `projekte/mathverify/Main.lean` | 0 (0) | – | 0 | `e06b5777dbbb8238be5470326f73812ae70ee02b61df38a68bd18daf4c6c9ffe` |
| Basis (Abhängigkeit) | `Mathverify` | `projekte/mathverify/Mathverify.lean` | 0 (0) | – | 0 | `92f4a20b1d9dce098d3c8221ff2ec57ed3f5b3327136055c4dde940b30246222` |
| ausgenommen (mit Begründung) | `Mathverify.GoalTest` | `projekte/mathverify/Mathverify/GoalTest.lean` | – | – | 0 | `126570b6297ca55593a83749ed8bc143b3836ee919eb4ddc64df2fa172ee41dc` |

Korrekturen und Ausnahmen:
- **Beweis** `Mathverify.E067B2A3Derivative`: Nur Beweisinternes: überzählige `ring`- und `simp only []`-Schritte, eine `rw`-Richtung (`rw [← h1]` in `deriv_forms_consistent`), Zwischenschritte für die Ableitung der negativen Terme.
- **Deklaration** `Mathverify.E067RH_Volterra`: `uMinus` und `uPlus`: der Binder `θ` heißt jetzt `_θ`, weil das Argument im Rumpf nicht verwendet wird (Linter `unusedVariables`); die Typen sind alpha-äquivalent. Im Beweis von `volterra_ode_minus` und `volterra_ode_plus` wird die ℂ-Ableitung `hPhase` per `HasDerivAt.comp_ofReal` auf ℝ eingeschränkt.
- **Beweis** `Mathverify.E067_LEAN_B_Reduction`: Nur Beweisinternes: Nenner-Beweis in `P22_vanishes` (entfaltet `b1`, nutzt `hf`), `Matrix.nonsing_inv_mul` mit `isUnit_iff_ne_zero.mpr hK`.
- **Beweis** `Mathverify.LyapunovEntries`: Referenz `have _hJ := hJ` auf die im Beweis unbenutzte Hypothese.
- **Sonde** `Mathverify.Probe`: `#check (Complex.conj)` gibt es in dieser Mathlib-Fassung nicht mehr; die Sonde prüft jetzt `star` bei `open scoped ComplexConjugate` (die Notation `conj` ist `star`).
- **Deklaration** `Mathverify.SpectralDiagnostics`: `neff_two_mode_bound`: der Binder `_hr` heißt `hr` (alpha-äquivalent). In `ipr_lower_bound` stehen Referenzen auf die Hypothesen `ha`, `hb`, `hr`.
- **Aussage** `Mathverify.SszItem9Unterbestimmung`: Der Entwurf behauptete `sol_p3_satisfies` (Gleichung mit `M`); die Aussage ist falsch und ihr "Beweis" war ein `sorry`. `sol_p3` trug den Exponenten `^ (1/2)` ohne Typangabe, also Natürliche-Division `1 / 2 = 0`. Jetzt: Exponent `^ ((1 : ℝ) / 2)`; die Kandidatenfunktion löst die Gleichung mit der Viertel-Masse (`sol_p3_satisfies_quarter_mass`), und die ursprüngliche Behauptung ist widerlegt (`sol_p3_original_claim_is_false`, Gegenbeispiel `M = 1`, `C = -5`, `r = 1`). Die Sätze (1)–(3) und `sol_p3_initial` sind unverändert.
- **Beweis** `Mathverify.Sylvester3x3`: `push_neg` → `push Not`.
- **ausgenommen** `Mathverify.GoalTest`: `GoalTest.lean` enthält mit `huir_sorry_test : 1 = 2 := by sorry` eine beabsichtigte Lücke: die Negativkontrolle des Projekts, von keinem Modul importiert. Ein absichtlich unvollständiges Prüfziel zählt nicht als Beweis; unter `-DwarningAsError=true` ist die Datei rot und wird nicht kompiliert.

## RH – RIEMANN: Positive Primzahlinversion und kritischer Verlust

| Rolle | Modul | Quelle | Theoreme (davon im Quelltext) | Nanoda | Abfragen | SHA-256 der Quelle |
|---|---|---|---:|---:|---:|---|
| Forschung | `EulerTransfer` | `forschung/riemann/prim-inversion/EulerTransfer.lean` | 2 (2) | 2 | 2 | `9d82fb844eeb9a96739cf067763a11e3bfe2d3585743a8658e045cb95158d4ea` |
| Forschung | `Exclusion` | `forschung/riemann/prim-inversion/Exclusion.lean` | 5 (4) | 5 | 4 | `bf67d8baa2b0f5b4f24db731efa1c8e9cb3302f4655f651ad9e33337fac877af` |
| Forschung | `GcdRearrange` | `forschung/riemann/prim-inversion/GcdRearrange.lean` | 14 (10) | 12 | 7 | `60dd45d0ef4aab5471b643b2882290c6494a50b887cfee880fc7835bcd57da17` |
| Forschung | `GcdSplit` | `forschung/riemann/prim-inversion/GcdSplit.lean` | 4 (4) | 4 | 4 | `734dcfdd7fad702ae614e3561120fd4ebc9debbcb063932477fabcd2f6aae56a` |
| Forschung | `MuMuCoefficients` | `forschung/riemann/prim-inversion/MuMuCoefficients.lean` | 7 (7) | 7 | 7 | `d3a99d407470b1e4adf4cc21721ef96987fb17da747357d226acac7c876a78b7` |
| Forschung | `Multilinear` | `forschung/riemann/prim-inversion/Multilinear.lean` | 2 (2) | 2 | 2 | `a6c9681af55079f4ca4383393b8921c4bcd770e70752392d72c759ffc79dbca6` |
| Forschung | `ParityIndicator` | `forschung/riemann/prim-inversion/ParityIndicator.lean` | 7 (5) | 7 | 5 | `3ca95745b44f2264a874f53b3ec88f524a665982fbf4644d58df218c1d3b4e32` |
| Forschung | `PrimeCoefficient` | `forschung/riemann/prim-inversion/PrimeCoefficient.lean` | 10 (4) | 4 | 2 | `9c06df861254b27ea3e1263205a8fbbf78c0f129d99da4fde9f5da347bf29e1a` |
| Forschung | `Rectangle` | `forschung/riemann/prim-inversion/Rectangle.lean` | 5 (3) | 2 | 2 | `4683c452c503c371f656ef8e0fea828dd27059e186d9b7a289cf8ef9af6c739d` |
| Forschung | `ResidualFactor` | `forschung/riemann/prim-inversion/ResidualFactor.lean` | 51 (17) | 51 | 10 | `ace3206db37e2ee3387d5a59c9e789b684071ea98544bac1ab6564a8a438ac45` |
| Forschung | `SquarefreeSupport` | `forschung/riemann/prim-inversion/SquarefreeSupport.lean` | 15 (5) | 15 | 5 | `46cc27361f0d3d597cf2baa7518f47007d62a2fca1df771ae92f7a58d3e4487b` |
| Forschung | `Transport` | `forschung/riemann/prim-inversion/Transport.lean` | 2 (1) | 2 | 1 | `fec91aad5bc3edbd8bd5a487538522164f5a52e9efca2231637dc3f565dee7dd` |
| Forschung | `VaughanIdentity` | `forschung/riemann/prim-inversion/VaughanIdentity.lean` | 5 (5) | 5 | 5 | `c985e9af29f486caf1d0eb74cd2048742d649215c7513e623be58f4464e240d9` |

Korrekturen und Ausnahmen:
- **Beweis** `Exclusion`: Nur Beweisinternes: aktuelle Lemma-Syntax (`if_pos`/`if_neg` → `ite_eq_left`/`ite_eq_right`, `push_neg` → `push Not`), Referenzen auf unbenutzte Hypothesen, überzählige `simp`-Argumente.
- **Beweis** `GcdRearrange`: Nur Beweisinternes: aktuelle Lemma-Syntax (`if_pos`/`if_neg` → `ite_eq_left`/`ite_eq_right`, `push_neg` → `push Not`), Referenzen auf unbenutzte Hypothesen, überzählige `simp`-Argumente.
- **Beweis** `ParityIndicator`: Nur Beweisinternes: aktuelle Lemma-Syntax (`if_pos`/`if_neg` → `ite_eq_left`/`ite_eq_right`, `push_neg` → `push Not`), Referenzen auf unbenutzte Hypothesen, überzählige `simp`-Argumente.
- **Beweis** `PrimeCoefficient`: Nur Beweisinternes: aktuelle Lemma-Syntax (`if_pos`/`if_neg` → `ite_eq_left`/`ite_eq_right`, `push_neg` → `push Not`), Referenzen auf unbenutzte Hypothesen, überzählige `simp`-Argumente.
- **Beweis** `ResidualFactor`: Nur Beweisinternes: aktuelle Lemma-Syntax (`if_pos`/`if_neg` → `ite_eq_left`/`ite_eq_right`, `push_neg` → `push Not`), Referenzen auf unbenutzte Hypothesen, überzählige `simp`-Argumente.
- **Beweis** `SquarefreeSupport`: Nur Beweisinternes: aktuelle Lemma-Syntax (`if_pos`/`if_neg` → `ite_eq_left`/`ite_eq_right`, `push_neg` → `push Not`), Referenzen auf unbenutzte Hypothesen, überzählige `simp`-Argumente.
- **Deklaration** `VaughanIdentity`: `moebius_mul_moebius_mul_zeta`: der überzählige Instanz-Binder `[CommRing R]` ist entfernt; die Ringinstanz kommt jetzt allein aus dem Abschnitt (`variable {R : Type*} [CommRing R]`). Name, Voraussetzung und Behauptung sind unverändert, der Typ hat einen Binder weniger.

## SSZ-Core – SSZ: Carmen Core 0.4 (zeitlich-phasenbezogener Kern)

| Rolle | Modul | Quelle | Theoreme (davon im Quelltext) | Nanoda | Abfragen | SHA-256 der Quelle |
|---|---|---|---:|---:|---:|---|
| Forschung | `Audit` | `forschung/ssz/carmen-core/Audit.lean` | 0 (0) | 0 | 0 (213 fremd) | `5e58afa733291071a183e7459135a4e64db6a18c652ab3d0b81fe01509244363` |
| Forschung | `CarmenCore` | `forschung/ssz/carmen-core/CarmenCore.lean` | 0 (0) | 0 | 0 | `bde820e3f199598952c94696529534e5bb78fbb8993f745c50008029dc60248d` |
| Forschung | `CarmenCore.Clock` | `forschung/ssz/carmen-core/CarmenCore/Clock.lean` | 35 (16) | 35 | 0 | `e575fda41eb7fb33bb215e016c9c5f4e349f07b9452a9ab73dc1ed970d6e20d9` |
| Forschung | `CarmenCore.Factorization` | `forschung/ssz/carmen-core/CarmenCore/Factorization.lean` | 8 (7) | 8 | 0 | `fe62dc81590f7e213a315f57281a81f4e0a5689d4f54b2b696bcdc03aa140b19` |
| Forschung | `CarmenCore.Frequency` | `forschung/ssz/carmen-core/CarmenCore/Frequency.lean` | 35 (14) | 35 | 0 | `bac9caf33104ee8bab0d69870a505f0020367ef72895fc3aa520708242d8bea3` |
| Forschung | `CarmenCore.MomentTransport` | `forschung/ssz/carmen-core/CarmenCore/MomentTransport.lean` | 45 (26) | 45 | 0 | `a282e71d5451a84bfc6846085ef1411a89e80882caee1829e56acb50666cdd2f` |
| Forschung | `CarmenCore.Phase` | `forschung/ssz/carmen-core/CarmenCore/Phase.lean` | 27 (20) | 27 | 0 | `9ef4741ed14dbed84e0a47bfae582708a46fd8b96ed32cd4a85d3310a9269dfb` |
| Forschung | `CarmenCore.PhaseGeometry` | `forschung/ssz/carmen-core/CarmenCore/PhaseGeometry.lean` | 25 (18) | 25 | 0 | `83eed8a0d67150d822d4b3db595ff949dc506d04b9e1f7d82c6976d3dc6bfe15` |
| Forschung | `CarmenCore.PhysicalLimits` | `forschung/ssz/carmen-core/CarmenCore/PhysicalLimits.lean` | 30 (14) | 30 | 0 | `4dc70d75ec203715726a3280d180b92691550cbfb2e92b1e597e098a799fc592` |
| Forschung | `CarmenCore.RapidityChart` | `forschung/ssz/carmen-core/CarmenCore/RapidityChart.lean` | 82 (32) | 82 | 0 | `9e90deba52989b1236bf8491032ccb9d8324858032c47301dcbcf518ed65a11a` |
| Forschung | `CarmenCore.RelativePhase` | `forschung/ssz/carmen-core/CarmenCore/RelativePhase.lean` | 48 (30) | 48 | 0 | `349a35b3c51af2341af7226fa90349b7f68f04b440760cf992960d148797aa9c` |
| Forschung | `CarmenCore.Sagnac` | `forschung/ssz/carmen-core/CarmenCore/Sagnac.lean` | 50 (8) | 50 | 0 | `9f5757eec95cbeea304edb5ea8adb972b4b8d3aeb60fdcefa8a8fe8eed1ab5f8` |
| Forschung | `CarmenCore.SpiralRelativity` | `forschung/ssz/carmen-core/CarmenCore/SpiralRelativity.lean` | 32 (15) | 32 | 0 | `e36f92bcb289f2017d38d66bdf57f8759dc5c8ec9cac69801277f451fe90c271` |
| Forschung | `CarmenCore.Traversal` | `forschung/ssz/carmen-core/CarmenCore/Traversal.lean` | 50 (13) | 50 | 0 | `614d69bfd4465ea2ed22d7c659eabbdb40478d777d6897e114ca1e00ed265a16` |

Korrekturen und Ausnahmen:
- **Beweis** `CarmenCore.Clock`: Nur Beweisinternes: nicht erreichbare `<;> ring`-Schritte, `<;>`-Ketten als Sequenzen, Referenzen auf unbenutzte Hypothesen, veraltete Lemma-Namen (`push_neg` → `push Not`, `if_neg` → `ite_eq_right`, `div_div_eq_div_mul` → `div_div`), zwei neu geführte Beweise (`chart_ratio_composition`, `chart_eta_derivative`), korrigierte Skalierung in `linear_combination` (`sagnac_proper_sum`).
- **Beweis** `CarmenCore.Factorization`: Nur Beweisinternes: nicht erreichbare `<;> ring`-Schritte, `<;>`-Ketten als Sequenzen, Referenzen auf unbenutzte Hypothesen, veraltete Lemma-Namen (`push_neg` → `push Not`, `if_neg` → `ite_eq_right`, `div_div_eq_div_mul` → `div_div`), zwei neu geführte Beweise (`chart_ratio_composition`, `chart_eta_derivative`), korrigierte Skalierung in `linear_combination` (`sagnac_proper_sum`).
- **Beweis** `CarmenCore.Frequency`: Nur Beweisinternes: nicht erreichbare `<;> ring`-Schritte, `<;>`-Ketten als Sequenzen, Referenzen auf unbenutzte Hypothesen, veraltete Lemma-Namen (`push_neg` → `push Not`, `if_neg` → `ite_eq_right`, `div_div_eq_div_mul` → `div_div`), zwei neu geführte Beweise (`chart_ratio_composition`, `chart_eta_derivative`), korrigierte Skalierung in `linear_combination` (`sagnac_proper_sum`).
- **Beweis** `CarmenCore.MomentTransport`: Nur Beweisinternes: nicht erreichbare `<;> ring`-Schritte, `<;>`-Ketten als Sequenzen, Referenzen auf unbenutzte Hypothesen, veraltete Lemma-Namen (`push_neg` → `push Not`, `if_neg` → `ite_eq_right`, `div_div_eq_div_mul` → `div_div`), zwei neu geführte Beweise (`chart_ratio_composition`, `chart_eta_derivative`), korrigierte Skalierung in `linear_combination` (`sagnac_proper_sum`).
- **Beweis** `CarmenCore.Phase`: Nur Beweisinternes: nicht erreichbare `<;> ring`-Schritte, `<;>`-Ketten als Sequenzen, Referenzen auf unbenutzte Hypothesen, veraltete Lemma-Namen (`push_neg` → `push Not`, `if_neg` → `ite_eq_right`, `div_div_eq_div_mul` → `div_div`), zwei neu geführte Beweise (`chart_ratio_composition`, `chart_eta_derivative`), korrigierte Skalierung in `linear_combination` (`sagnac_proper_sum`).
- **Beweis** `CarmenCore.PhaseGeometry`: Nur Beweisinternes: nicht erreichbare `<;> ring`-Schritte, `<;>`-Ketten als Sequenzen, Referenzen auf unbenutzte Hypothesen, veraltete Lemma-Namen (`push_neg` → `push Not`, `if_neg` → `ite_eq_right`, `div_div_eq_div_mul` → `div_div`), zwei neu geführte Beweise (`chart_ratio_composition`, `chart_eta_derivative`), korrigierte Skalierung in `linear_combination` (`sagnac_proper_sum`).
- **Beweis** `CarmenCore.PhysicalLimits`: Nur Beweisinternes: nicht erreichbare `<;> ring`-Schritte, `<;>`-Ketten als Sequenzen, Referenzen auf unbenutzte Hypothesen, veraltete Lemma-Namen (`push_neg` → `push Not`, `if_neg` → `ite_eq_right`, `div_div_eq_div_mul` → `div_div`), zwei neu geführte Beweise (`chart_ratio_composition`, `chart_eta_derivative`), korrigierte Skalierung in `linear_combination` (`sagnac_proper_sum`).
- **Deklaration** `CarmenCore.RapidityChart`: `chart_measured_inverse` und `chart_reconstruct_common_scale`: aus `(hm : 0<m)` wird `(hm : 0 < m)`. Ohne Leerzeichen liest der Lexer `<m` als ein Token (Notation für strikte Minoren von Matroiden), die Zeilen parsten nicht. Die Aussage ist inhaltlich unverändert.
- **Beweis** `CarmenCore.RapidityChart`: Nur Beweisinternes: nicht erreichbare `<;> ring`-Schritte, `<;>`-Ketten als Sequenzen, Referenzen auf unbenutzte Hypothesen, veraltete Lemma-Namen (`push_neg` → `push Not`, `if_neg` → `ite_eq_right`, `div_div_eq_div_mul` → `div_div`), zwei neu geführte Beweise (`chart_ratio_composition`, `chart_eta_derivative`), korrigierte Skalierung in `linear_combination` (`sagnac_proper_sum`).
- **Beweis** `CarmenCore.RelativePhase`: Nur Beweisinternes: nicht erreichbare `<;> ring`-Schritte, `<;>`-Ketten als Sequenzen, Referenzen auf unbenutzte Hypothesen, veraltete Lemma-Namen (`push_neg` → `push Not`, `if_neg` → `ite_eq_right`, `div_div_eq_div_mul` → `div_div`), zwei neu geführte Beweise (`chart_ratio_composition`, `chart_eta_derivative`), korrigierte Skalierung in `linear_combination` (`sagnac_proper_sum`).
- **Beweis** `CarmenCore.Sagnac`: Nur Beweisinternes: nicht erreichbare `<;> ring`-Schritte, `<;>`-Ketten als Sequenzen, Referenzen auf unbenutzte Hypothesen, veraltete Lemma-Namen (`push_neg` → `push Not`, `if_neg` → `ite_eq_right`, `div_div_eq_div_mul` → `div_div`), zwei neu geführte Beweise (`chart_ratio_composition`, `chart_eta_derivative`), korrigierte Skalierung in `linear_combination` (`sagnac_proper_sum`).
- **Beweis** `CarmenCore.SpiralRelativity`: Nur Beweisinternes: nicht erreichbare `<;> ring`-Schritte, `<;>`-Ketten als Sequenzen, Referenzen auf unbenutzte Hypothesen, veraltete Lemma-Namen (`push_neg` → `push Not`, `if_neg` → `ite_eq_right`, `div_div_eq_div_mul` → `div_div`), zwei neu geführte Beweise (`chart_ratio_composition`, `chart_eta_derivative`), korrigierte Skalierung in `linear_combination` (`sagnac_proper_sum`).
- **Beweis** `CarmenCore.Traversal`: Nur Beweisinternes: nicht erreichbare `<;> ring`-Schritte, `<;>`-Ketten als Sequenzen, Referenzen auf unbenutzte Hypothesen, veraltete Lemma-Namen (`push_neg` → `push Not`, `if_neg` → `ite_eq_right`, `div_div_eq_div_mul` → `div_div`), zwei neu geführte Beweise (`chart_ratio_composition`, `chart_eta_derivative`), korrigierte Skalierung in `linear_combination` (`sagnac_proper_sum`).

## SSZ-GM – SSZ: Gesamtmanuskript V1-V12 (algebraische und strukturelle Saetze)

| Rolle | Modul | Quelle | Theoreme (davon im Quelltext) | Nanoda | Abfragen | SHA-256 der Quelle |
|---|---|---|---:|---:|---:|---|
| Forschung | `SSZAnalyticTargets` | `forschung/ssz/gesamtmanuskript/SSZAnalyticTargets.lean` | 28 (0) | 28 | 0 | `be6627781317c1c363a60c2fdb6009e006fe7774e3798931028d0232456fecf5` |
| Forschung | `SSZAngularMoments` | `forschung/ssz/gesamtmanuskript/SSZAngularMoments.lean` | 19 (17) | 19 | 17 | `425660c323b8bd96fd048b1785fcbb6a22a42f2639aa9ae8a313d2a27d5c6d37` |
| Forschung | `SSZClosureLogic` | `forschung/ssz/gesamtmanuskript/SSZClosureLogic.lean` | 19 (10) | 19 | 10 | `ba9528f6421186b20a9cbe25ca4351fe03a38470bb89c42fc038e5f6414440e9` |
| Forschung | `SSZCriticalEndpoint` | `forschung/ssz/gesamtmanuskript/SSZCriticalEndpoint.lean` | 21 (13) | 21 | 13 | `fc0745c4c2f5e56bec5da961c9e11408f3eb25cf1df08c90062034570bdcfc81` |
| Forschung | `SSZDiamondFeedback` | `forschung/ssz/gesamtmanuskript/SSZDiamondFeedback.lean` | 20 (20) | 20 | 20 | `e450ba07f1c076f613dceb3c47e25a1e55a9cd4d56afb5017cb6a824c0b93f50` |
| Forschung | `SSZDirectedGeometry` | `forschung/ssz/gesamtmanuskript/SSZDirectedGeometry.lean` | 21 (11) | 21 | 11 | `e0bc00bc7e6cf0ce21a4d2d73845e52bdf425820c6116ce369972ff4560ddbd4` |
| Forschung | `SSZDiscreteNoGo` | `forschung/ssz/gesamtmanuskript/SSZDiscreteNoGo.lean` | 12 (8) | 12 | 8 | `55ae32d21dc92fc56c37d5c5269118814736ce322dfdbdfd847f8c2fdc256ad6` |
| Forschung | `SSZEnergyBridges` | `forschung/ssz/gesamtmanuskript/SSZEnergyBridges.lean` | 61 (40) | 61 | 40 | `567d82ddca3e24cca86575f071c50744773f270a05f33842038711dcedc90da9` |
| Forschung | `SSZFull` | `forschung/ssz/gesamtmanuskript/SSZFull.lean` | 0 (0) | 0 | 0 | `540dd7b1e606edd60d7a122f812f840c63dc8b7e9402cbee144968125bcda962` |
| Forschung | `SSZGravityIdentities` | `forschung/ssz/gesamtmanuskript/SSZGravityIdentities.lean` | 13 (13) | 13 | 13 | `32a1ac536557c7dd75c788e2914939c5b4b0b66494d271f20999c9780386d444` |
| Forschung | `SSZInverseSagnac` | `forschung/ssz/gesamtmanuskript/SSZInverseSagnac.lean` | 26 (12) | 26 | 12 | `7ff2f2787f6a9a195f36f2b56390a48c71c03be7e60d582331fd292ffccbb02e` |
| Forschung | `SSZMatterEnergy` | `forschung/ssz/gesamtmanuskript/SSZMatterEnergy.lean` | 27 (12) | 27 | 12 | `80468d108d4a93fe6124718d1b7310b091044d860d192ad9dd05f157d40b85d1` |
| Forschung | `SSZMetricReconstruction` | `forschung/ssz/gesamtmanuskript/SSZMetricReconstruction.lean` | 45 (29) | 45 | 29 | `051d3090668b998979f22228455ea2f582b68413781d684288bf4183ea1b4cb9` |
| Forschung | `SSZOrientationAverage` | `forschung/ssz/gesamtmanuskript/SSZOrientationAverage.lean` | 25 (21) | 25 | 21 | `a95e535fde0178e370d5f678f9ca7d4d77e0085cb8f00e4207a31e36730f6f21` |
| Forschung | `SSZPaperAll` | `forschung/ssz/gesamtmanuskript/SSZPaperAll.lean` | 0 (0) | 0 | 0 | `7fe663be64e631c6e9134fc897deea29a69b7ddf81a84249b5463e5de89e4bd3` |
| Forschung | `SSZPotential` | `forschung/ssz/gesamtmanuskript/SSZPotential.lean` | 12 (5) | 12 | 5 | `61dc9de941e718db3a4243360e68af6fe804cf82310fe347d1f99ff430072a4a` |
| Forschung | `SSZQuarticGlobal` | `forschung/ssz/gesamtmanuskript/SSZQuarticGlobal.lean` | 8 (6) | 8 | 6 | `b4bc2832a0f2f7db7d804ffa528a09ee0f00da9ea175815289ca4f4e95ae966f` |
| Forschung | `SSZQuarticPlateau` | `forschung/ssz/gesamtmanuskript/SSZQuarticPlateau.lean` | 23 (15) | 23 | 15 | `88baa4ab740f6c721b1fcc434c34a569bed2703e7dce7a059210665e7df61e8d` |
| Forschung | `SSZRegularization` | `forschung/ssz/gesamtmanuskript/SSZRegularization.lean` | 26 (12) | 26 | 12 | `96dd61140fc7a03f534cdb5e88c133cf0109a0b140eb62aa872cdb9bfe9f8a29` |
| Forschung | `SSZRotationDynamics` | `forschung/ssz/gesamtmanuskript/SSZRotationDynamics.lean` | 33 (21) | 33 | 21 | `646c5075ce082f866d43dd56c4d4901c33773a650d5d7987ba842cc551c3e5a9` |
| Forschung | `SSZSegmentationCore` | `forschung/ssz/gesamtmanuskript/SSZSegmentationCore.lean` | 23 (7) | 23 | 7 | `07eb12956b540ef70256eea7563b9caa3026d622c669b57a3cd83526f6cc9d89` |
| Forschung | `SSZTensorNewtonV12` | `forschung/ssz/gesamtmanuskript/SSZTensorNewtonV12.lean` | 37 (22) | 37 | 22 | `855e1e2e811142acb8eebb37770d9f8df5ec7991d401725dade9bbe989b99f03` |
| Forschung | `SSZTraversalDensity` | `forschung/ssz/gesamtmanuskript/SSZTraversalDensity.lean` | 52 (24) | 52 | 24 | `0ea3f83f9a587026cdfeb2334ee973fcadce351a51052f335a1cbb5b4aa8ad5b` |
| Forschung | `SSZVariationalLogic` | `forschung/ssz/gesamtmanuskript/SSZVariationalLogic.lean` | 10 (10) | 10 | 10 | `fdc116093f46a897437704a5a9622cef2c39a631e673591de76730c3ffd9a160` |
| Forschung | `SSZWalkDynamics` | `forschung/ssz/gesamtmanuskript/SSZWalkDynamics.lean` | 33 (12) | 33 | 12 | `05b15d9a3147e90eb94bf086da01b0993144235909d67a6174034b5d8d1d3693` |
| Tor (offen) | `SSZExactClosureGate` | `forschung/ssz/gesamtmanuskript/SSZExactClosureGate.lean` | – | – | 0 | `eeaac1ec78e174d3c46b6568bf2978ab8e614f5a7e22f3eaa2e636566ca1bb8a` |

Korrekturen und Ausnahmen:
- **Beweis** `SSZAnalyticTargets`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, fehlende Klammern um zweigliedrige Summen, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZClosureLogic`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, fehlende Klammern um zweigliedrige Summen, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZCriticalEndpoint`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, fehlende Klammern um zweigliedrige Summen, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZDirectedGeometry`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, fehlende Klammern um zweigliedrige Summen, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZEnergyBridges`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, fehlende Klammern um zweigliedrige Summen, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZInverseSagnac`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, fehlende Klammern um zweigliedrige Summen, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZMatterEnergy`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, fehlende Klammern um zweigliedrige Summen, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZMetricReconstruction`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, fehlende Klammern um zweigliedrige Summen, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZOrientationAverage`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, fehlende Klammern um zweigliedrige Summen, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZPotential`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, fehlende Klammern um zweigliedrige Summen, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZQuarticGlobal`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, fehlende Klammern um zweigliedrige Summen, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZQuarticPlateau`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, fehlende Klammern um zweigliedrige Summen, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZRegularization`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, fehlende Klammern um zweigliedrige Summen, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZRotationDynamics`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, fehlende Klammern um zweigliedrige Summen, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZSegmentationCore`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, fehlende Klammern um zweigliedrige Summen, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZTensorNewtonV12`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, fehlende Klammern um zweigliedrige Summen, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZTraversalDensity`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, fehlende Klammern um zweigliedrige Summen, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZVariationalLogic`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, fehlende Klammern um zweigliedrige Summen, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZWalkDynamics`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, fehlende Klammern um zweigliedrige Summen, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Tor** `SSZExactClosureGate`: Das Tor fordert mit `#check` acht Konstanten `*_closed` mit den acht ursprünglichen analytischen Zieltypen aus `SSZAnalyticTargets.lean` (flacher Schwellwert, flache Kompaktheit, Gravitationskollaps, Deckel-Existenz, Deckel-Kompaktheit, quartisches positives Infimum, quartische kleine Ladung, quartische Kompaktheit) ohne zusätzliche Prämissen. Diese Zertifikate existieren nicht: Die Ziele sind im Dossier begründet, aber nicht formalisiert. Das Modul ist bewusst rot; der Replay erwartet sein Scheitern und bricht ab, wenn es grün wird.

## SSZ-Uhr – SSZ: Traversal-Uhr und innere Segmentierung

| Rolle | Modul | Quelle | Theoreme (davon im Quelltext) | Nanoda | Abfragen | SHA-256 der Quelle |
|---|---|---|---:|---:|---:|---|
| Forschung | `BandLimit` | `forschung/ssz/traversal-uhr/BandLimit.lean` | 9 (2) | 8 | 1 | `816418faf5c44486af7baeeb7168446761dea4e60b8dad9e8d539085e2534af0` |
| Forschung | `ComovingPhaseAndSymmetry` | `forschung/ssz/traversal-uhr/ComovingPhaseAndSymmetry.lean` | 44 (17) | 37 | 10 | `64ae47a1010a9e070e694d025576dff5fc82e9989f95167aa7b7f8656c01848c` |
| Forschung | `FiniteTraversalClock` | `forschung/ssz/traversal-uhr/FiniteTraversalClock.lean` | 72 (25) | 70 | 15 | `87adf9d805bb7529398b7885d859267190e393447cb2a925dd037d98e0bae20d` |
| Forschung | `FirstOrderCone` | `forschung/ssz/traversal-uhr/FirstOrderCone.lean` | 10 (9) | 10 | 9 | `9ea13a67e13a41360c65f11005e0c0211e27a6d97a98f297ea4e74a32f18ae6f` |
| Forschung | `FourierCoin` | `forschung/ssz/traversal-uhr/FourierCoin.lean` | 6 (3) | 6 | 3 | `a4d712bbe5bb74424ed54e20227c40dd948f3014c9b3b92740e0378b3095579b` |
| Forschung | `InnerOuterSegmentation` | `forschung/ssz/traversal-uhr/InnerOuterSegmentation.lean` | 28 (7) | 28 | 7 | `fb4825bc7ccc92117e6ce0e30d4ec6f44903aa5ac8dac2442af7735e3ec730c7` |
| Forschung | `MixedStateClock` | `forschung/ssz/traversal-uhr/MixedStateClock.lean` | 15 (7) | 14 | 6 | `5ddec1570919be89fee2f01249887a95d4c38498d9a79b52c773cbd88af89361` |
| Forschung | `MovingSource` | `forschung/ssz/traversal-uhr/MovingSource.lean` | 2 (2) | 2 | 2 | `2d5705ef1b7589ca41cdf07a952976fee2aeaa47dca647e3744e53f7f6a00957` |
| Forschung | `SagnacFactorization` | `forschung/ssz/traversal-uhr/SagnacFactorization.lean` | 56 (13) | 55 | 8 | `94a46ae320a4749f86134c8e1cf12c6a872f3cd9f473e98a5a572c0adf1f6931` |
| Forschung | `SecondOrderCone` | `forschung/ssz/traversal-uhr/SecondOrderCone.lean` | 14 (7) | 14 | 7 | `02e97584fb3bb817b3e6d61ac1ebda293dcb145da24ccea4694f47b68f62c6fa` |
| Forschung | `SegmentationInertia` | `forschung/ssz/traversal-uhr/SegmentationInertia.lean` | 40 (9) | 40 | 9 | `f3df1cbcd201c2d024867b88b66c199103273568a250da2bda082029e43dd7cf` |
| Forschung | `TraversalClock` | `forschung/ssz/traversal-uhr/TraversalClock.lean` | 4 (4) | 4 | 4 | `4902194f4c352436af6eb789778b151877abe1b52e5f1c38fa334ab124f20606` |
| Forschung | `TwoComponentTransfer` | `forschung/ssz/traversal-uhr/TwoComponentTransfer.lean` | 7 (7) | 7 | 7 | `57c063b9ab50383bdd2a4423f8c3ae9ab6e60a037a1d7814ef3febe965b9ad3f` |
| Basis (Abhängigkeit) | `ReferenceQuantumWalk` | `eigen/ssz/ergaenzungen/traversal-segmente/df9043f7f249/ReferenceQuantumWalk.lean` | 14 (6) | – | 0 | `df9043f7f249dc6ef42caffa436cb990be73a8be86a0821c3ae3d0ee60149284` |

Korrekturen und Ausnahmen:
- **Beweis** `BandLimit`: Nur Beweisinternes: in `BandLimit.dispersion` ein überzähliges `simp`-Argument entfernt; in `TraversalClock.clockDerivative` `convert … using 1 <;> simp [Pi.mul_def]` durch `convert … using 1; simp` ersetzt. Aussagen unverändert.
- **Beweis** `TraversalClock`: Nur Beweisinternes: in `BandLimit.dispersion` ein überzähliges `simp`-Argument entfernt; in `TraversalClock.clockDerivative` `convert … using 1 <;> simp [Pi.mul_def]` durch `convert … using 1; simp` ersetzt. Aussagen unverändert.

## SSZ-V16 – SSZ: Phasenmodell V16 - Geometry through Correlation

| Rolle | Modul | Quelle | Theoreme (davon im Quelltext) | Nanoda | Abfragen | SHA-256 der Quelle |
|---|---|---|---:|---:|---:|---|
| Forschung | `Audit` | `forschung/ssz/phasemodelle/v16/Audit.lean` | 0 (0) | 0 | 0 (13 fremd) | `d9afdfe01342c80de1dbe4f5047c3b02eb639e5bbb099517afea888895be5003` |
| Forschung | `Correlation` | `forschung/ssz/phasemodelle/v16/Correlation.lean` | 21 (13) | 21 | 0 | `283b703701d0cbf03fa45d1fb794fceb917e084ca3c9481ad8d894aa18df3de9` |

Korrekturen und Ausnahmen:
- **Beweis** `Correlation`: Nur Beweisinternes: überzählige Taktiken, `<;>`-Ketten, Linter-Hinweise. Aussagen unverändert.

## SSZ-V17 – SSZ: Phasenmodell V17 - Geometry from Phase Relations

| Rolle | Modul | Quelle | Theoreme (davon im Quelltext) | Nanoda | Abfragen | SHA-256 der Quelle |
|---|---|---|---:|---:|---:|---|
| Forschung | `PhaseRelations` | `forschung/ssz/phasemodelle/v17/PhaseRelations.lean` | 8 (8) | 8 | 0 | `d91fc4fd7872b14017426e62b1594c8861e2258693a5b942ac45ba95684e5359` |

## SSZ-V18 – SSZ: Phasenmodell V18 - The Hidden Alternating Mode

| Rolle | Modul | Quelle | Theoreme (davon im Quelltext) | Nanoda | Abfragen | SHA-256 der Quelle |
|---|---|---|---:|---:|---:|---|
| Forschung | `AlternatingMode` | `forschung/ssz/phasemodelle/v18/AlternatingMode.lean` | 8 (8) | 8 | 0 | `1504b39f661d0984e96bbf7f8843ec54e5e14db3a0b1ca917e63a547ad82f09c` |

## SSZ-V19 – SSZ: Phasenmodell V19 - Phase Correlations and Stress-Energy

| Rolle | Modul | Quelle | Theoreme (davon im Quelltext) | Nanoda | Abfragen | SHA-256 der Quelle |
|---|---|---|---:|---:|---:|---|
| Forschung | `PhaseStress` | `forschung/ssz/phasemodelle/v19/PhaseStress.lean` | 10 (10) | 10 | 0 | `dbe77f8355832ff1a6d642ad7f6673d3b28d6886dcd132409690e365e50e91d4` |

## SSZ-V20 – SSZ: Phasenmodell V20 - Causal Phase Geometry and Conservation

| Rolle | Modul | Quelle | Theoreme (davon im Quelltext) | Nanoda | Abfragen | SHA-256 der Quelle |
|---|---|---|---:|---:|---:|---|
| Forschung | `CausalPhase` | `forschung/ssz/phasemodelle/v20/CausalPhase.lean` | 7 (7) | 7 | 0 | `7475681948a217a3fc862f72942cb8a8a290884562e110c3631becd1cf09817c` |

## SSZ-V21 – SSZ: Phasenmodell V21 - Phase Mass

| Rolle | Modul | Quelle | Theoreme (davon im Quelltext) | Nanoda | Abfragen | SHA-256 der Quelle |
|---|---|---|---:|---:|---:|---|
| Forschung | `PhaseMass` | `forschung/ssz/phasemodelle/v21/PhaseMass.lean` | 9 (7) | 9 | 0 | `6cdd8684ffc78663515cfb2704ab14195cafb32a5ec3e5279dd40fae955a05f6` |

Korrekturen und Ausnahmen:
- **Deklaration** `PhaseMass`: `massSq`: Schlüsselwort `noncomputable` ergänzt; Name, Binder und Rumpf unverändert.

## SSZ-V22 – SSZ: Phasenmodell V22 - Phase Binding

| Rolle | Modul | Quelle | Theoreme (davon im Quelltext) | Nanoda | Abfragen | SHA-256 der Quelle |
|---|---|---|---:|---:|---:|---|
| Forschung | `PhaseBinding` | `forschung/ssz/phasemodelle/v22/PhaseBinding.lean` | 13 (6) | 13 | 0 | `e42fc7afbea007e25589a1bf66696a288eec999fe5050cd441469ebab722a234` |

Korrekturen und Ausnahmen:
- **Beweis** `PhaseBinding`: Nur Beweisinternes: überzählige Taktiken, `<;>`-Ketten, Linter-Hinweise. Aussagen unverändert.

## SSZ-V23 – SSZ: Phasenmodell V23 - Intrinsic Phase Binding

| Rolle | Modul | Quelle | Theoreme (davon im Quelltext) | Nanoda | Abfragen | SHA-256 der Quelle |
|---|---|---|---:|---:|---:|---|
| Forschung | `IntrinsicPhaseBinding` | `forschung/ssz/phasemodelle/v23/IntrinsicPhaseBinding.lean` | 14 (7) | 14 | 0 | `1d32f3d336d952eb9cf4f975e5f31a6f38c7c6216ca3bf1891c677dfcfa5b063` |

Korrekturen und Ausnahmen:
- **Beweis** `IntrinsicPhaseBinding`: Nur Beweisinternes: überzählige Taktiken, `<;>`-Ketten, Linter-Hinweise. Aussagen unverändert.

## SSZ-V24 – SSZ: Phasenmodell V24 - Discrete Phase Resonance

| Rolle | Modul | Quelle | Theoreme (davon im Quelltext) | Nanoda | Abfragen | SHA-256 der Quelle |
|---|---|---|---:|---:|---:|---|
| Forschung | `DiscretePhaseResonance` | `forschung/ssz/phasemodelle/v24/DiscretePhaseResonance.lean` | 14 (6) | 14 | 0 | `7c6139f231725488ad241091d8b4242b65f5d127cdce7c2cae25c4511726080c` |

Korrekturen und Ausnahmen:
- **Beweis** `DiscretePhaseResonance`: Nur Beweisinternes: überzählige Taktiken, `<;>`-Ketten, Linter-Hinweise. Aussagen unverändert.
