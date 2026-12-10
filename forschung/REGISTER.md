# Register der Forschungsmodule

Generiert aus der Replay-Quittung [belege/quittung.json](belege/quittung.json) und der Modulliste [module.json](module.json) durch `tools/build_research_register.py`; `--check` läuft im Release-Tor (`tools/check_release.py`). Keine handgeschriebene Zeile. Fachliche Einordnung, Grenzen und Korrekturen: [PRUEFSTAND.md](PRUEFSTAND.md) und [belege/kontrollen.txt](belege/kontrollen.txt).

Stand des Laufs: **ABGESCHLOSSEN**, 2026-12-10T13:27:09Z, Lean 4.35.0-rc4. Jedes Modul wurde mit `-DwarningAsError=true` frisch kompiliert, jedes im Modul deklarierte Theorem mit elaboriertem Typ und Axiombasis eingelesen (2586 Theoreme, davon 1258 direkt im Quelltext deklariert, der Rest automatisch erzeugte Hilfssätze; 2444 öffentliche zusätzlich mit Nanoda nachgerechnet) und die `#print axioms`-Zeilen der Quellen vom Kernel aufgelöst (772 Abfragen eigener Sätze). Erlaubte Axiome: nur `propext`, `Classical.choice`, `Quot.sound`; deklarierte Axiome und `sorry` sind ausgeschlossen. Negativkontrollen des Laufs: {'axiom_sichtbar': True, 'sorry_rot': True, 'nanoda_lehnt_ab': True}. Rohbelege: [belege/replay-20261210](belege/replay-20261210).

**18 Gruppen, 185 gezählte Module, 4 Basisabhängigkeiten, 4 offene Tore.** Ein Modulbuild ist kein Beweis der physikalischen Zielaussage; die Tore bleiben rot, bis die ursprünglichen Zieltypen bewiesen sind. Korrekturen gegenüber der Vorlage sind je Modul aufgeführt: **Aussage** (ein Typ wurde geändert oder eine falsche Aussage entfernt), **Deklaration** (Binder, Schlüsselwort, Sonde – der Typ ist gleich oder nur alpha-äquivalent), **Beweis** (nur Taktiken und Hilfssätze im Beweis).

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
| Forschung | `Mathverify.SszItem9Unterbestimmung` | `forschung/mathverify-korrektur/Mathverify/SszItem9Unterbestimmung.lean` | 21 (10) | 21 | 5 | `9d2e1a13b060df2c0adabe8cbef3716ea4e63bb6b15e9f7968dd79d6b65a964d` |
| Forschung | `Mathverify.SszP0Isotropic` | `projekte/mathverify/Mathverify/SszP0Isotropic.lean` | 13 (13) | 13 | 13 | `06f3a7597d70f8b255f1aaadf1d958f64c2e9b582dc2733571fc3b5a48a22c94` |
| Forschung | `Mathverify.SszP0Metrics` | `projekte/mathverify/Mathverify/SszP0Metrics.lean` | 13 (13) | 13 | 12 | `caaa11910d6bacdaa7f8c39dcea47ff614539e0fe53f0f852622a5cc30e9b4a8` |
| Forschung | `Mathverify.Sylvester3x3` | `forschung/mathverify-korrektur/Mathverify/Sylvester3x3.lean` | 14 (4) | 14 | 0 | `6b4092c640cf45c0d3ac88fc779016fb1d20130793d861ef5a5b91ff45b3f155` |
| Forschung | `Mathverify.VolterraCore` | `projekte/mathverify/Mathverify/VolterraCore.lean` | 4 (2) | 4 | 2 | `0d46fc464dace585a0fb9cecf738acc0f24a91edeb537e025772d90ce5980fa8` |
| Basis (Abhängigkeit oder Kontrolle) | `Main` | `projekte/mathverify/Main.lean` | 0 (0) | – | 0 | `e06b5777dbbb8238be5470326f73812ae70ee02b61df38a68bd18daf4c6c9ffe` |
| Basis (Abhängigkeit oder Kontrolle) | `Mathverify` | `projekte/mathverify/Mathverify.lean` | 0 (0) | – | 0 | `92f4a20b1d9dce098d3c8221ff2ec57ed3f5b3327136055c4dde940b30246222` |
| ausgenommen (mit Begründung) | `Mathverify.GoalTest` | `projekte/mathverify/Mathverify/GoalTest.lean` | – | – | 0 | `126570b6297ca55593a83749ed8bc143b3836ee919eb4ddc64df2fa172ee41dc` |

Korrekturen und Ausnahmen:
- **Beweis** `Mathverify.E067B2A3Derivative`: Nur Beweisinternes: überzählige `ring`- und `simp only []`-Schritte, eine `rw`-Richtung (`rw [← h1]` in `deriv_forms_consistent`), Zwischenschritte für die Ableitung der negativen Terme.
- **Deklaration** `Mathverify.E067RH_Volterra`: `uMinus` und `uPlus`: der Binder `θ` heißt jetzt `_θ`, weil das Argument im Rumpf nicht verwendet wird (Linter `unusedVariables`); die Typen sind alpha-äquivalent. Im Beweis von `volterra_ode_minus` und `volterra_ode_plus` wird die ℂ-Ableitung `hPhase` per `HasDerivAt.comp_ofReal` auf ℝ eingeschränkt.
- **Beweis** `Mathverify.E067_LEAN_B_Reduction`: Nur Beweisinternes: Nenner-Beweis in `P22_vanishes` (entfaltet `b1`, nutzt `hf`), `Matrix.nonsing_inv_mul` mit `isUnit_iff_ne_zero.mpr hK`.
- **Beweis** `Mathverify.LyapunovEntries`: Referenz `have _hJ := hJ` auf die im Beweis unbenutzte Hypothese.
- **Sonde** `Mathverify.Probe`: `#check (Complex.conj)` gibt es in dieser Mathlib-Fassung nicht mehr; die Sonde prüft jetzt `star` bei `open scoped ComplexConjugate` (die Notation `conj` ist `star`).
- **Deklaration** `Mathverify.SpectralDiagnostics`: `neff_two_mode_bound`: der Binder `_hr` heißt `hr` (alpha-äquivalent). In `ipr_lower_bound` stehen Referenzen auf die Hypothesen `ha`, `hb`, `hr`.
- **Aussage** `Mathverify.SszItem9Unterbestimmung`: Der Entwurf behauptete `sol_p3_satisfies` (Gleichung mit `M`); die Aussage ist falsch und ihr "Beweis" war ein `sorry`. `sol_p3` trug den Exponenten `^ (1/2)` ohne Typangabe, also Natürliche-Division `1 / 2 = 0`. Jetzt: Exponent `^ ((1 : ℝ) / 2)`; die Kandidatenfunktion löst die Gleichung mit der Viertel-Masse (`sol_p3_satisfies_quarter_mass`), und die ursprüngliche Behauptung ist widerlegt (`sol_p3_original_claim_is_false`, Gegenbeispiel `M = 1`, `C = -5`, `r = 1`). Die drei Kernsätze (1)–(3) sind unverändert. `sol_p3_initial` trägt denselben Exponenten und bezieht sich jetzt auf die korrigierte Funktion.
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

## RH-Eigen – RIEMANN: eigener Replay-Quellsatz (Theta-, Xi-, Mellin- und Volterra-Resultate, arithmetische Bausteine)

| Rolle | Modul | Quelle | Theoreme (davon im Quelltext) | Nanoda | Abfragen | SHA-256 der Quelle |
|---|---|---|---:|---:|---:|---|
| Forschung | `ArithmeticFrequencyCore` | `eigen/riemann/replay/src/ArithmeticFrequencyCore.lean` | 2 (2) | 2 | 2 | `294dbd4f7a20b5b1e094713c94e8450bcd249c918e0dc8a5d96b61392bd641f0` |
| Forschung | `CausalVolterra` | `eigen/riemann/replay/src/CausalVolterra.lean` | 26 (13) | 9 | 5 | `fd32a0e3e233b0b4cf3892c8b0585030d08866a67d38bed9a3ee69aca7888528` |
| Forschung | `ConditionalConsumer` | `eigen/riemann/replay/src/ConditionalConsumer.lean` | 12 (3) | 12 | 3 | `712cca85bad06728bd127bd51b37d2cefa91c5226fd3059546a2936ce7b1103d` |
| Forschung | `Envelope` | `eigen/riemann/replay/src/Envelope.lean` | 7 (3) | 7 | 3 | `5a3bf4d97196d94af98e6a16952edb5a3ba32a52837e04ee555ca6e547844248` |
| Forschung | `FactorialEnergy` | `eigen/riemann/replay/src/FactorialEnergy.lean` | 8 (8) | 5 | 5 | `c00cde4efb673c18f8af0a6ebd72b10da5faab686d7dc95c34db0de0844ae3c1` |
| Forschung | `FactorialKernel` | `eigen/riemann/replay/src/FactorialKernel.lean` | 10 (8) | 8 | 5 | `b12994e60db8d0b2246514ebf76700597b91fe1e8cf53b2219793547ec499323` |
| Forschung | `FactorialReciprocal` | `eigen/riemann/replay/src/FactorialReciprocal.lean` | 19 (8) | 18 | 8 | `c9195042ee4f5c0c2b2684ced329c95aff9c676e369698785f5e3eb38ebf21e3` |
| Forschung | `FourierLaguerreCutoff` | `eigen/riemann/replay/src/FourierLaguerreCutoff.lean` | 3 (2) | 3 | 2 | `5fe516f8d3447fdbc4562bc5f7bba690d5d7ffe397c7c596494ce9c94fe9a641` |
| Forschung | `FourierLaguerreEnergy` | `eigen/riemann/replay/src/FourierLaguerreEnergy.lean` | 19 (7) | 17 | 5 | `9b6f39101f0a1203e292a72150e9ca2220bd1c5a8011631d22662dceaa7fb791` |
| Forschung | `FrequencySelective` | `eigen/riemann/replay/src/FrequencySelective.lean` | 25 (12) | 19 | 10 | `1de89c0b23ae3ca77e957818e8d2c0d2041bb6a4d49910be68540294c937ed86` |
| Forschung | `GreenOrientation` | `eigen/riemann/replay/src/GreenOrientation.lean` | 6 (6) | 6 | 6 | `cf8bc73fe8b69837b0aa009607c8d393e8df643420bcc200533b61c18fec5b4a` |
| Forschung | `JumpDecay` | `eigen/riemann/replay/src/JumpDecay.lean` | 15 (4) | 15 | 4 | `ecd0e2b30c6ca83726f91f46b81af585760cb703c194915adcafea3e8c73e878` |
| Forschung | `JumpLog` | `eigen/riemann/replay/src/JumpLog.lean` | 1 (1) | 1 | 1 | `0da58301e64871ff9ced7eba8479383dd6830d03ea7a20d4a6072cdba45401da` |
| Forschung | `JumpMoment` | `eigen/riemann/replay/src/JumpMoment.lean` | 1 (1) | 1 | 1 | `14f3bef30b5f96c306262e49e3e1bad3ca9c17cc82ba339dede7f58c34ba57a5` |
| Forschung | `JumpPrimes` | `eigen/riemann/replay/src/JumpPrimes.lean` | 4 (2) | 4 | 2 | `e87d9cc45246b00ffd3bea550543e23c8dd12997cf1808325d4898876dd1cd31` |
| Forschung | `JumpTransport` | `eigen/riemann/replay/src/JumpTransport.lean` | 14 (4) | 14 | 4 | `f2ebe23e907ca4cf5aae9fd50fef5d8c67f797b0e06e787e2d417796b66df999` |
| Forschung | `LaguerrePringsheimBridge` | `eigen/riemann/replay/src/LaguerrePringsheimBridge.lean` | 17 (11) | 16 | 10 | `c36714f2ec3875720d54aca5adac1968330a332fa8a71e6f3f1d013f799182ac` |
| Forschung | `LocalArithmetic` | `eigen/riemann/replay/src/LocalArithmetic.lean` | 19 (5) | 19 | 5 | `0be48e002d980e824cb627ca59d0d9d3fb066f20e96931c2f4aa63cd697e614e` |
| Forschung | `LocalDeclarationAudit` | `eigen/riemann/replay/src/LocalDeclarationAudit.lean` | 0 (0) | 0 | 0 | `be95fbf7eaa528467471b506ec34e08d4b7a80bd4614faaad2052a00e533853f` |
| Forschung | `LocalHyperbola` | `eigen/riemann/replay/src/LocalHyperbola.lean` | 13 (2) | 13 | 2 | `21e3d6873a177411d0e3ecc3bfd96ff1530e9ee4ae2fd87f8936ac3d275fc750` |
| Forschung | `LocalVolterra` | `eigen/riemann/replay/src/LocalVolterra.lean` | 3 (3) | 3 | 3 | `43a89ba27ab46e15a4ec6b8d45265e48ebb86468cfea47e0ace8d06275b93cb6` |
| Forschung | `LogPole` | `eigen/riemann/replay/src/LogPole.lean` | 11 (2) | 11 | 2 | `c7129eb2b1735a2d319c34f8c55f1e71e6b7986bbbd695b1c554f93c0f1bfe05` |
| Forschung | `MellinFull` | `eigen/riemann/replay/src/MellinFull.lean` | 13 (5) | 3 | 3 | `b0eecdc3b8ae56657c28f7505d8aa991109427c22680ef6c6b560be2f00decb1` |
| Forschung | `MellinPrime` | `eigen/riemann/replay/src/MellinPrime.lean` | 9 (5) | 9 | 4 | `660373f6bca9f12d5aa7d55392b4c54e0d6d76001d8934cec61f3371a808a020` |
| Forschung | `MellinRamp` | `eigen/riemann/replay/src/MellinRamp.lean` | 8 (1) | 8 | 1 | `eae0b350c0eef38250c42ebc92f342b7224be8f5329abd051d8208c361ced0f5` |
| Forschung | `MoebiusBlockEnergy` | `eigen/riemann/replay/src/MoebiusBlockEnergy.lean` | 4 (2) | 4 | 2 | `98b05ed2afee3d52fbeab2a053b05d7b43bed682a6fe25c56db6b1b37dc5164b` |
| Forschung | `MoebiusHaar` | `eigen/riemann/replay/src/MoebiusHaar.lean` | 48 (12) | 46 | 7 | `9c768ad39bd460eeac12871be9efa4845f5a7ecbe3c5ace85dfdb3b5e28da270` |
| Forschung | `PrimeCompensator` | `eigen/riemann/replay/src/PrimeCompensator.lean` | 30 (9) | 30 | 6 | `c8ede0008b9304ee9add90d308c3a0020714c7d8ee937ad370c877edf0a59148` |
| Forschung | `PrimePowerRenewal` | `eigen/riemann/replay/src/PrimePowerRenewal.lean` | 4 (2) | 4 | 2 | `2dc103e86e1f00386010b9f11371dab30316dcac921217c3b19821c707bf03a2` |
| Forschung | `RHContradictionCore` | `eigen/riemann/replay/src/RHContradictionCore.lean` | 2 (2) | 2 | 2 | `0749b678a4691d764ab98df99d211d5ac56a15fdf9ea43f9763e833eb5bcce73` |
| Forschung | `RHHalfLineGluing` | `eigen/riemann/replay/src/RHHalfLineGluing.lean` | 6 (4) | 6 | 0 | `eac5a1bafbd9c2e47249dbdb8e115563c2b78fa8ad04aed7274cebafd6774c8e` |
| Forschung | `RHXiSeam` | `eigen/riemann/replay/src/RHXiSeam.lean` | 3 (2) | 3 | 2 | `db2f43b616a0171ad7507bb2f41eb1d0fec34cb1839ff712d70b43174c948863` |
| Forschung | `RiemannChallenge` | `eigen/riemann/replay/src/RiemannChallenge.lean` | 3 (0) | 3 | 0 | `511879a65bf1def202373611b949dec273a0c41569e18a607cd82fa5e9f08ef4` |
| Forschung | `RiemannChallengeAdapter` | `eigen/riemann/replay/src/RiemannChallengeAdapter.lean` | 3 (2) | 3 | 0 | `96d669f6b2ae8df90946059811d9381bb2fd4d0e819053146c0ef0c87fc51644` |
| Forschung | `RiemannReduction` | `eigen/riemann/replay/src/RiemannReduction.lean` | 2 (2) | 1 | 0 | `b80d09c21cb980940e6a47e602c76006a1f853d057fe5b2af57645f5cc772883` |
| Forschung | `RiemannXiKernel` | `eigen/riemann/replay/src/RiemannXiKernel.lean` | 9 (7) | 8 | 6 | `250fee58bf13c11edd7607580b94f16d01d1b04de5e98a896f1862b8349d6661` |
| Forschung | `ThetaEndpoints` | `eigen/riemann/replay/src/ThetaEndpoints.lean` | 9 (7) | 4 | 0 | `7d6d80b8ee281c68f2c2b320747e16a75a1ff75af9c845c22c0fc656248cb1fd` |
| Forschung | `ThetaJacobiInversion` | `eigen/riemann/replay/src/ThetaJacobiInversion.lean` | 9 (5) | 7 | 5 | `d47b50e5ead48e2f906eb64da11558f9822661ecc02a8d265938c9ed521c08eb` |
| Forschung | `ThetaMellinBand` | `eigen/riemann/replay/src/ThetaMellinBand.lean` | 2 (2) | 2 | 0 | `38efc1ed8c1732bfbe35fbf9bccd6c039be2c1b33afa25b72eb9965c973cf07e` |
| Forschung | `ThetaMellinConvergence` | `eigen/riemann/replay/src/ThetaMellinConvergence.lean` | 5 (5) | 4 | 0 | `bb9129722dbf1efd947e7ff57b188abcfd6835ce54ccd562988b531f26c9df81` |
| Forschung | `ThetaMellinExchange` | `eigen/riemann/replay/src/ThetaMellinExchange.lean` | 12 (5) | 10 | 4 | `db8e274caab7ac3f9e8862836c864a1435770152d2804da19d2eac0fc151d17a` |
| Forschung | `ThetaMellinExplicitBand` | `eigen/riemann/replay/src/ThetaMellinExplicitBand.lean` | 21 (12) | 5 | 0 | `a01e1270b80e86430f23f391209e5b44b03175282eda559542077fce81243a48` |
| Forschung | `ThetaMellinHeight` | `eigen/riemann/replay/src/ThetaMellinHeight.lean` | 4 (4) | 4 | 0 | `745bf2206659ae9572619c531151d1c064c7df282bf5d0c8e0ceb54a34eb9a20` |
| Forschung | `ThetaMellinRealAxis` | `eigen/riemann/replay/src/ThetaMellinRealAxis.lean` | 5 (5) | 3 | 0 | `cfc76260fd0f4a503debeefcf386fb0321130e1925bd9243c89e58f047981fe9` |
| Forschung | `ThetaMellinReduction` | `eigen/riemann/replay/src/ThetaMellinReduction.lean` | 2 (2) | 2 | 0 | `4b9f50418a65d7ba859f4c24196f88964046cf6a869871eb86617d6ab9d3b179` |
| Forschung | `ThetaMellinXi` | `eigen/riemann/replay/src/ThetaMellinXi.lean` | 3 (3) | 3 | 0 | `384f9ec43b0a08895e20a6c79a43f670391eda8df9e80684f84ca1b5e6f58592` |
| Forschung | `ThetaModeMellin` | `eigen/riemann/replay/src/ThetaModeMellin.lean` | 22 (4) | 5 | 0 | `1e3bd39eebbe4f74c2c6209339b5a838ced65fdb67fe1f8a1be8c20d8dd3d063` |
| Forschung | `ThetaSeriesDifferentiation` | `eigen/riemann/replay/src/ThetaSeriesDifferentiation.lean` | 27 (17) | 7 | 4 | `f65d0adbb8fe243db10b42871e47db03f9a440f15f9cf14f792b393ff61c45f5` |
| Forschung | `ThetaSeriesMellin` | `eigen/riemann/replay/src/ThetaSeriesMellin.lean` | 5 (2) | 5 | 2 | `7a2e22130ab97bfb9e105ef2ebba9fc11613807ab24f700fe76051189f21547f` |
| Forschung | `ThetaXiContinuation` | `eigen/riemann/replay/src/ThetaXiContinuation.lean` | 12 (8) | 12 | 6 | `0b557d7a2042bc4e2782d8ca7dc470e706eb07c9201ea647dbca15c638242b7c` |
| Forschung | `ThetaZetaMellin` | `eigen/riemann/replay/src/ThetaZetaMellin.lean` | 5 (5) | 5 | 4 | `8168f2b213a5253bf0881ff3efa42f74d97001cf31387ced50c13ddd27179f04` |
| Forschung | `TraceCriterion` | `eigen/riemann/replay/src/TraceCriterion.lean` | 2 (1) | 2 | 1 | `255d6d3bddc0ad3a7de955efe77e3d8b928702600730834a2a11f99c6beedc6b` |
| Forschung | `VolterraCore` | `eigen/riemann/replay/src/VolterraCore.lean` | 4 (2) | 4 | 2 | `0d46fc464dace585a0fb9cecf738acc0f24a91edeb537e025772d90ce5980fa8` |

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

## SSZ-Fassungen – SSZ: Sammeldateien der älteren Fassungen (Importlisten über den Modulen des Gesamtmanuskripts, ohne eigene Sätze)

| Rolle | Modul | Quelle | Theoreme (davon im Quelltext) | Nanoda | Abfragen | SHA-256 der Quelle |
|---|---|---|---:|---:|---:|---|
| Forschung | `SSZ_Lean_Formalisierung.SSZPaperAll` | `quellen/ssz-vorlagen/fassungen-v1-bis-v11/SSZ_Lean_Formalisierung/SSZPaperAll.lean` | 0 (0) | 0 | 0 | `a611730b7534fbc995c12a6c5ecb05e2da6a97bddc43f47d21ea2b4538352482` |
| Forschung | `SSZ_Lean_Formalisierung_v10.SSZPaperAll` | `quellen/ssz-vorlagen/fassungen-v1-bis-v11/SSZ_Lean_Formalisierung_v10/SSZPaperAll.lean` | 0 (0) | 0 | 0 | `1115fcf543112c9cc3a8a866705641907fb8d51e12118960e0942f628c405f31` |
| Forschung | `SSZ_Lean_Formalisierung_v11.SSZPaperAll` | `quellen/ssz-vorlagen/fassungen-v1-bis-v11/SSZ_Lean_Formalisierung_v11/SSZPaperAll.lean` | 0 (0) | 0 | 0 | `357749e9003e4a73a9d283ffd1c40c43e3eb0113815085d6fad5b7d49df8b4dd` |
| Forschung | `SSZ_Lean_Formalisierung_v4.SSZPaperAll` | `quellen/ssz-vorlagen/fassungen-v1-bis-v11/SSZ_Lean_Formalisierung_v4/SSZPaperAll.lean` | 0 (0) | 0 | 0 | `ccb3a47e2e689ff0232f2943bd24237e8617558e11ba05d0cfaf4a0003abc95c` |
| Forschung | `SSZ_Lean_Formalisierung_v5.SSZPaperAll` | `quellen/ssz-vorlagen/fassungen-v1-bis-v11/SSZ_Lean_Formalisierung_v5/SSZPaperAll.lean` | 0 (0) | 0 | 0 | `6b94d7a3c1fa1fcac9b8a2cae65b76be297f792c4bb97ed6c8fa67ec48249f45` |
| Forschung | `SSZ_Lean_Formalisierung_v6.SSZPaperAll` | `quellen/ssz-vorlagen/fassungen-v1-bis-v11/SSZ_Lean_Formalisierung_v6/SSZPaperAll.lean` | 0 (0) | 0 | 0 | `e453d0c84660d8d65b23faa23e2295bc23bbdd1d5db2d015433869450150aa5b` |
| Forschung | `SSZ_Lean_Formalisierung_v7.SSZPaperAll` | `quellen/ssz-vorlagen/fassungen-v1-bis-v11/SSZ_Lean_Formalisierung_v7/SSZPaperAll.lean` | 0 (0) | 0 | 0 | `8d4dc79ff6b75532deaed7a51cfbaebd621c2b45f3f80804b6cd798ab15a3d40` |
| Forschung | `SSZ_Lean_Formalisierung_v8.SSZPaperAll` | `quellen/ssz-vorlagen/fassungen-v1-bis-v11/SSZ_Lean_Formalisierung_v8/SSZPaperAll.lean` | 0 (0) | 0 | 0 | `5fa38a4f7af8d6a3208b0f8e72bc49758b0bd6b5cb68ed1722efab648e260d80` |
| Forschung | `SSZ_Lean_Formalisierung_v9.SSZPaperAll` | `quellen/ssz-vorlagen/fassungen-v1-bis-v11/SSZ_Lean_Formalisierung_v9/SSZPaperAll.lean` | 0 (0) | 0 | 0 | `ff64c25fde1455bb1f09e9e39567215047caba1cb01bdc65223e13eaf824cb84` |
| Forschung | `lean.SSZPaperAll` | `quellen/ssz-vorlagen/fassungen-v1-bis-v11/lean/SSZPaperAll.lean` | 0 (0) | 0 | 0 | `2c9aaca19c30fd3abec7b81cca140601713ee4270db16c87a4ab18abb476f9d3` |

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
| Tor (offen) | `SSZPlateauGate` | `forschung/ssz/gesamtmanuskript/SSZPlateauGate.lean` | – | – | 0 | `890cfebbd5a15467d03a923c59f36da93defa5004ad7bbaf2d14b5571f9b448c` |

Korrekturen und Ausnahmen:
- **Deklaration** `SSZAnalyticTargets`: Zwei Definitionen trugen zweigliedrige Summen ohne Klammern: `matterGradientSq` und `matterDistanceSq`. In Lean reicht der Summenbinder `∑ i : Fin 3,` ohne Klammern nur über das erste Glied; das zweite hätte ein ungebundenes `i` enthalten, die Definitionen parsten nicht. Jetzt stehen Klammern um beide Glieder. Das ist die offenkundig gemeinte Bedeutung; die Ausdrücke sind trotzdem anders als in der Vorlage, und die Sätze über diese Definitionen beziehen sich auf die korrigierten Begriffe.
- **Beweis** `SSZAnalyticTargets`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZClosureLogic`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZCriticalEndpoint`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZDirectedGeometry`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZEnergyBridges`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZInverseSagnac`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZMatterEnergy`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZMetricReconstruction`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZOrientationAverage`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZPotential`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZQuarticGlobal`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZQuarticPlateau`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZRegularization`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZRotationDynamics`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZSegmentationCore`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZTensorNewtonV12`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZTraversalDensity`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZVariationalLogic`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Beweis** `SSZWalkDynamics`: Nur Beweisinternes: überzählige und unerreichbare Taktiken, `rw`-Muster bei Integralen mit mehr als zwei Summanden, `positivity` ohne Zugriff auf die Hypothesen, ein fehlender Existenzzeuge, Linter-Hinweise. Alle Deklarationen gegen die Archivfassung abgeglichen: Namen und Aussagen unverändert.
- **Tor** `SSZExactClosureGate`: Das Tor fordert mit `#check` acht Konstanten `*_closed` mit den acht ursprünglichen analytischen Zieltypen aus `SSZAnalyticTargets.lean` (flacher Schwellwert, flache Kompaktheit, Gravitationskollaps, Deckel-Existenz, Deckel-Kompaktheit, quartisches positives Infimum, quartische kleine Ladung, quartische Kompaktheit) ohne zusätzliche Prämissen. Diese Zertifikate existieren nicht: Die Ziele sind im Dossier begründet, aber nicht formalisiert. Das Modul ist bewusst rot; der Replay erwartet sein Scheitern und bricht ab, wenn es grün wird.
- **Tor** `SSZPlateauGate`: Zusatztor der Prüfung vom 10.12.2026, nicht Teil des ursprünglichen Entwurfs. Es fordert mit `#check` die Konstante `finite_plateau_closed` mit dem Zieltyp `∀ p : Parameters, FinitePlateauTarget p` aus `SSZQuarticPlateau.lean`, ohne zusätzliche Prämissen. Das Gesamtmanuskript führt diese Zielproposition seit V5 als neuntes Ziel neben den acht ursprünglichen; ein Beweisdossier gibt es dafür nicht, und das Zertifikat existiert nicht. Das Modul ist bewusst rot; der Replay erwartet sein Scheitern und bricht ab, wenn es grün wird.

## SSZ-Portal – SSZ: kanonisches Profil und C²-Regularitaet (Portal V2)

| Rolle | Modul | Quelle | Theoreme (davon im Quelltext) | Nanoda | Abfragen | SHA-256 der Quelle |
|---|---|---|---:|---:|---:|---|
| Forschung | `CanonicalJets` | `eigen/ssz/ergaenzungen/portal-v2/CanonicalJets.lean` | 30 (9) | 30 | 4 | `0dfba5a172a511bfbdff346252c207681ad60f036a6782951100418c6ea80fc4` |
| Forschung | `CanonicalRegistryBinding` | `eigen/ssz/ergaenzungen/portal-v2/CanonicalRegistryBinding.lean` | 4 (3) | 4 | 3 | `061d928f1ca6ea06e7308f2ffcef254f8c1265c631b786bbc1238807ddf158e6` |
| Forschung | `Check` | `eigen/ssz/ergaenzungen/portal-v2/Check.lean` | 0 (0) | 0 | 0 (5 fremd) | `62b0820a18e69091fe5a2fbbcfe2008fdb3b61d16d19bd1b156b0dc7a9f818c7` |
| Forschung | `CheckAllSeamScales` | `eigen/ssz/ergaenzungen/portal-v2/CheckAllSeamScales.lean` | 3 (3) | 2 | 2 | `ae1bdb83d7255e32fa197fbd6fe2f893d9af15f83e965f46cc528bf5ba07ceb9` |
| Forschung | `CheckScopeAndSeams` | `eigen/ssz/ergaenzungen/portal-v2/CheckScopeAndSeams.lean` | 4 (4) | 4 | 4 | `d6430cda2a0fb4d4362d1f7ad16ae2c969ac31c4fbb14b22c642e2aa76fe15fb` |
| Forschung | `HermiteBridgeExact` | `eigen/ssz/ergaenzungen/portal-v2/HermiteBridgeExact.lean` | 22 (5) | 21 | 4 | `e1fa6f625e62191eae90ae9e54238d685c748678f34f767674fbeb577104708c` |
| Forschung | `RegularityGlue` | `eigen/ssz/ergaenzungen/portal-v2/RegularityGlue.lean` | 7 (2) | 7 | 2 | `0ea6fc1a5d16656cae1d5ee2aaef92adf11c5b89dd95af4533a2e6a1cdec22b1` |
| Forschung | `ResearchClaimRegistry` | `eigen/ssz/ergaenzungen/portal-v2/ResearchClaimRegistry.lean` | 22 (3) | 22 | 3 | `b8066dc1f6b094ee74fff7d404075339d794500996b172ed43a8a5c220bd4202` |
| Forschung | `SSZCanonicalModel` | `eigen/ssz/ergaenzungen/portal-v2/SSZCanonicalModel.lean` | 14 (5) | 14 | 5 | `117ae9cd8523689747d029fa7b9d3ef0930b8f21ba2eb748eba1725a6a9d703b` |
| Forschung | `SSZCanonicalRegularity` | `eigen/ssz/ergaenzungen/portal-v2/SSZCanonicalRegularity.lean` | 9 (6) | 5 | 3 | `57c81533b69afb813a5e50db1f55fb1798d601c530949793fb9d866fb771de4d` |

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
| Basis (Abhängigkeit oder Kontrolle) | `ReferenceQuantumWalk` | `eigen/ssz/ergaenzungen/traversal-segmente/df9043f7f249/ReferenceQuantumWalk.lean` | 14 (6) | – | 0 | `df9043f7f249dc6ef42caffa436cb990be73a8be86a0821c3ae3d0ee60149284` |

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

## SSZ-Verwandt – SSZ-verwandt: Frequenzketten, Rindler-Vergleich, radiale Transformation, FLRW-Lapse

| Rolle | Modul | Quelle | Theoreme (davon im Quelltext) | Nanoda | Abfragen | SHA-256 der Quelle |
|---|---|---|---:|---:|---:|---|
| Forschung | `FLRWLapseEquivalence` | `eigen/ssz-verwandt/kosmologie/f9429adea477/FLRWLapseEquivalence.lean` | 27 (6) | 27 | 6 | `f9429adea4779db650c8e4fce39d8e179d012ce89a0b958c9451c053ae562871` |
| Forschung | `FrequencyLoopNoGo` | `eigen/ssz-verwandt/uhren-frequenz/2bc6f84b97c2/FrequencyLoopNoGo.lean` | 4 (3) | 4 | 3 | `2bc6f84b97c2ce9eccd4a9f8cb072e86a6f1cdafb54304272a5b1a4007009c28` |
| Forschung | `RadialSchrodingerTransform` | `eigen/ssz-verwandt/radiale-transformation/7fa3bd7b5730/RadialSchrodingerTransform.lean` | 7 (6) | 5 | 4 | `7fa3bd7b5730f4678c96ccbc86a6b16da13400c2af1ec89fddd7da6e1fa43f89` |
| Forschung | `RindlerFrequencyCounterexample` | `eigen/ssz-verwandt/uhren-frequenz/d1f4a3907a7b/RindlerFrequencyCounterexample.lean` | 2 (2) | 2 | 2 | `d1f4a3907a7b131169482a4cf25e9c22756b8e47f610df5e30ef17ea5ac81300` |

## Tor-Kontrollen – Kontrollen der Torform: ein Zertifikat mit Zusatzprämisse und ein abgeschwächtes Zertifikat müssen an der Anforderung des Tors scheitern; ein gültiges Spielzeugziel besteht dieselbe Anforderung (Positivkontrolle, nicht gezählt; ersetzt keines der neun analytischen Ziele)

| Rolle | Modul | Quelle | Theoreme (davon im Quelltext) | Nanoda | Abfragen | SHA-256 der Quelle |
|---|---|---|---:|---:|---:|---|
| Tor (offen) | `TorKontrolle_Falsch_Geschwaecht` | `forschung/abdeckung/tor-kontrollen/TorKontrolle_Falsch_Geschwaecht.lean` | – | – | 0 | `bb5bdc0f436333ea54dead1964ad403213ff671b8fb7788e55bb90ee3c7e4ac0` |
| Tor (offen) | `TorKontrolle_Falsch_Praemisse` | `forschung/abdeckung/tor-kontrollen/TorKontrolle_Falsch_Praemisse.lean` | – | – | 0 | `6280264829bb37509981ba7acc84d829908d00e4d3a32debc080c276ef6da0b0` |
| Basis (Abhängigkeit oder Kontrolle) | `TorKontrolle_Gueltig_Spielzeug` | `forschung/abdeckung/tor-kontrollen/TorKontrolle_Gueltig_Spielzeug.lean` | 1 (1) | – | 1 | `6e014eb17102b72f08644103fd0edbc5f5cdfd681586deb13ded0ddddc8e0da4` |

Korrekturen und Ausnahmen:
- **Tor** `TorKontrolle_Falsch_Geschwaecht`: Negativkontrolle der Torform vom 10.12.2026. Die Datei deklariert `flat_threshold_closed` als Disjunktion mit `True` (trivial beweisbar); die Anforderung `#check (flat_threshold_closed : ∀ p : Parameters, FlatThresholdTarget p)` muss daran scheitern. Eine abgeschwächte Aussage ist kein Zertifikat. Das Modul muss rot sein; der Replay erwartet sein Scheitern und bricht ab, wenn es grün wird.
- **Tor** `TorKontrolle_Falsch_Praemisse`: Negativkontrolle der Torform vom 10.12.2026. Die Datei deklariert `flat_threshold_closed` und `finite_plateau_closed` mit der Zusatzprämisse `(h : False)`; die Anforderung `#check (… : ∀ p : Parameters, …)` muss daran scheitern (type mismatch). Ein Zertifikat mit Zusatzprämisse ist kein Zertifikat. Das Modul muss rot sein; der Replay erwartet sein Scheitern und bricht ab, wenn es grün wird.

## Beweisversuche der Einzeldossiers (nicht im Replay)

54 Dateien unter `forschung/abdeckung/dossiers/beweisversuche/` – Arbeitsstand der Einzeldossiers zu den neun analytischen Zielen (`forschung/abdeckung/dossiers/`). Sie sind **nicht Teil des strikten Replays**: kein Nanoda-Lauf, keine Typdiagnose, kein Beleg in der Quittung. Jede Datei wurde einzeln gegen die Bauausgaben eines abgeschlossenen Replays mit `-DwarningAsError=true` kompiliert; das Protokoll liegt neben der Datei. 41 Dateien übersetzt, 13 gescheitert. Axiomprüfung der übersetzten Dateien: 132 Sätze in 41 Dateien, jeder mit Axiomzeile und nur den erlaubten Axiomen (Classical.choice, Quot.sound, propext). Ein übersetzter Versuch ist vom Lean-Kernel geprüft, aber noch kein Replay-Beleg; was die Sätze leisten, steht im jeweiligen Dossier. Sie zählen nicht zu den Theoremen des Replays. Dateien mit dem Namen `Kontrolle` sind Umgebungskontrollen (Positiv- und Negativprobe der Bauumgebung), keine Beweisversuche.

| Datei | SHA-256 der Datei | SHA-256 des Protokolls | Ende | Sätze mit Axiomprüfung |
|---|---|---|---:|---:|
| `forschung/abdeckung/dossiers/beweisversuche/T01/Kontrolle.lean` | `15c5f78ccc76d31fa51af7c7e811cb57deb39b41d6c75eee6a02399e05396ee2` | `1567f13f59522e86d6142558088d09d82f041e523bd448756e3bda2962ebd672` | 1 | – |
| `forschung/abdeckung/dossiers/beweisversuche/T01/MinimiererBruecke.lean` | `f5d02d48addef2cc98f530d8080ccbacbbc8b374c2d7b393856d25efa920401a` | `0f3dbf1b40096d6282e025083bd9f6ebbf47ae1d3a1a2dcb2c225d7e4cd098fa` | 0 | 2 |
| `forschung/abdeckung/dossiers/beweisversuche/T01/QSkalierung.lean` | `1402e05836c71234eb1f5bf6728325e57c134cf5ac503e241456907df50f182d` | `a5f0313889cd9e874a4d2cec3ca09132359cac884e40b5098d767173cc10c289` | 0 | 2 |
| `forschung/abdeckung/dossiers/beweisversuche/T01/SchwellenStruktur.lean` | `63338f74543b01d777861979e3641aa21c4329d59a2a61463a594f79bbc7f79b` | `a0c6837016c6360222cbb0858772050fd2841072abb3093eb6a0326cf47f8898` | 0 | 2 |
| `forschung/abdeckung/dossiers/beweisversuche/T01/UntereSchranke.lean` | `1c187de62a7785d10f9695044b5f8ab3e148841153c278b955a8ca871bda907a` | `8e85252112211607f4183f0fc021b1ffa8e5f6e250be89a0143169f9cb567137` | 0 | 4 |
| `forschung/abdeckung/dossiers/beweisversuche/T01/Vorzeichen.lean` | `2944403053b9847282dea2f6e8fddf73b5ade21a199337d6b3f786d1c179bfad` | `2f39f541983d09a270a94a7315e7c1f998837f3f515a3cdb09c1d46be12c6b0b` | 0 | 4 |
| `forschung/abdeckung/dossiers/beweisversuche/T02/Kontrolle.lean` | `4df435a87671cd9e17338b0272316c57673884ff0495720ef9530c1614813788` | `b838e5091ca3d8d00c4a7f1528c72fe52a3dd0ec737b99a21d0da8f827a9e2da` | 0 | 0 |
| `forschung/abdeckung/dossiers/beweisversuche/T02/T02A_Positivity.lean` | `6f5d5c5b17bbaa6513b57d8916c65f31acf153ad7560838d651a9beac84abb98` | `a52995fb3f1acbaffb8177cff027f9741a62cbbd2298b5bb8550de46d3e98d93` | 0 | 2 |
| `forschung/abdeckung/dossiers/beweisversuche/T02/T02B_KeinMinimierer.lean` | `108dd5166f0f4f113262643d5cedcdfc2c74f8f65f0c7b3c592df72bb1c20c71` | `f15f9b26daf2b4141d463f69d136e0bc54d26bdcf4ebc114b448dea9d56370b1` | 0 | 1 |
| `forschung/abdeckung/dossiers/beweisversuche/T02/T02C_GewichtetesV.lean` | `6b144ee54df7bedac6f9736e1d626cf75dab046445a61de0a235b8fa38cdb0fc` | `efefb9863f7c418359cf06f5d9cb898c37422646c624e48c1513dcab7c35ea88` | 0 | 3 |
| `forschung/abdeckung/dossiers/beweisversuche/T02/T02D_Schalensaetze.lean` | `8707b57dcc5ba203725ee71ee523e0c6bd23fc077a22849e7644ad5c22024236` | `0829937901af0ef4c9968f860f76a437551665329bb6cb32a1ff65f8a31b6d49` | 0 | 3 |
| `forschung/abdeckung/dossiers/beweisversuche/T03/Bruecken.lean` | `379740c884770805891e730dcf0400cb68e1ad851b811633c4e1b86291cd9f86` | `7aeae57d388bd2efde42a432ccef7c5cd60d7fa0023af6428b342272fbe23a0a` | 0 | 4 |
| `forschung/abdeckung/dossiers/beweisversuche/T03/Nichtleerheit.lean` | `88c775971cfc794a71cb7bb00dff2350cc6299e461dbff3459beed52c22deead` | `20609bd43ce6f135b3cba46876bc41619e292a6f593bae8e8a5ae1bd3e7987e7` | 1 | – |
| `forschung/abdeckung/dossiers/beweisversuche/T03/Real1D.lean` | `2ba3c6bcdfba738fd93cab2b43f43e2029e918b2c947c6b199c36d0034dab4a9` | `ac31a22d376a0a0551a9f0801b7a082aed816293e80f2db294f2d9da62d349f7` | 1 | – |
| `forschung/abdeckung/dossiers/beweisversuche/T03/ReproUntereSchranke.lean` | `92d1b50cdfe395060c38827a74ac8ddbf3daaf505b740bc0630a89c03ed65bc7` | `57070fb82fe75a0c3dd029f416c97f91db99221fadc15d205d3c263af0c512cf` | 0 | 3 |
| `forschung/abdeckung/dossiers/beweisversuche/T04/Kontrolle.lean` | `25b8139146d3f71f26ab2b70ce7ca7336c7779410af00f711b637a6e4a285e2a` | `f91321a3f17dde4f762275285406c45cb88cbbac7e5d623048942d7db465b203` | 1 | – |
| `forschung/abdeckung/dossiers/beweisversuche/T04/Sonde.lean` | `b0ab4e114a7a2e2ea4a2700f72cbde877d30136719b6cf48b3ca1dac610c1577` | `77ee739c5420a26e34199df487c1c7e08bca4694f4d1916da4095df403822f38` | 0 | 0 |
| `forschung/abdeckung/dossiers/beweisversuche/T04/T04Boundedness.lean` | `39ca77533f59e62e3097160221aa749478dfba2a9b05bf04eedee55702f7d3f4` | `1b3c37a2f9081188d66408450bc2d21ac2563cc01f0b180bee5f829708aadce6` | 0 | 4 |
| `forschung/abdeckung/dossiers/beweisversuche/T04/T04Distance.lean` | `9bc994876d7b3f76e219b61b955799bb208741f947e38d249e4057ff6ff31475` | `e58f1ca69921d4ea8c0bd8a7754de8893d6c6f9f931e1115a10eea2be34a223b` | 0 | 3 |
| `forschung/abdeckung/dossiers/beweisversuche/T04/T04Invariance.lean` | `2a7e2e97d73939af911aa8f9639eedea15c82dc50c50edfbf7e640254b718af3` | `cabcc6372d3bfe7de7b07aa8a356730c706f85b241177c74c2223a01514a8df6` | 0 | 4 |
| `forschung/abdeckung/dossiers/beweisversuche/T05/NamenProbe.lean` | `af1f0330cd9a75caf51dac010b16c03433d6d323f27805429cc543d421250970` | `dcf0d3183a26f2db413f00682dd4a56b55a099155528cc01db726d0164aee068` | 1 | – |
| `forschung/abdeckung/dossiers/beweisversuche/T05/NamenProbe2.lean` | `8e8a9530ff78abad0db40cf91e6e9341214ac0a5539e7ebc26a734c765d46fbd` | `25191a22887c195cc35c7853baf6fd111a969f6718af0f6bff8b2aa9cab4e268` | 1 | – |
| `forschung/abdeckung/dossiers/beweisversuche/T05/NamenProbe3.lean` | `6b58da672922026e2e143dce801859d28985a3291764bbbee8d8fb2f4548a414` | `c0f11046d79bb3bd770e5fda8d34177de753501a21f31d13b4075793371ce230` | 1 | – |
| `forschung/abdeckung/dossiers/beweisversuche/T05/T05Basis.lean` | `ff7e5642571f98dea720e4e5357a136c0bcd2e7bc9a0e2e9b248faa2c7dee6ed` | `5334dffc90149fbdd8cdcd369524e405f918aa1d429c298c493e519a2322f6de` | 0 | 6 |
| `forschung/abdeckung/dossiers/beweisversuche/T05/T05Reduktion.lean` | `27060eabfd15367b45dbf00e2cd58a251ae9dc4adc5eb90d2a348093ebd5fb02` | `584c5ef0756e8fed58c0a727d3397c19a61d4518dfd2403cd279d4c94fd5666c` | 0 | 2 |
| `forschung/abdeckung/dossiers/beweisversuche/T05/T05Verschiebung.lean` | `bea05455324790e2b0acadc323087932f1342c43bbc1191d62d8d7a6f78c4dc2` | `c3e79d10a336ab88f4005cb8774093835ed16ef4e8b1be7eff4afbcc693ce394` | 0 | 11 |
| `forschung/abdeckung/dossiers/beweisversuche/T06/A01_reproduktion_reduktion.lean` | `e79223d4161aba8e86b1ecdbaf8cf332bf7d91f67aa86bcce73040e54c896ff6` | `2bf05a6067f2f240c30ed812122d1d5b9ff828c3621de038e4daa69c0f8249a1` | 0 | 2 |
| `forschung/abdeckung/dossiers/beweisversuche/T06/A02_strikte_positivitaet.lean` | `0ab0714f06a111463018750ac3dc6bcaf261a2825c96eda43169d097414da3a0` | `0342b745ffe4349f7cd0127fc61a48bdd277f4e23aa3f320d44c99a0c0e49779` | 0 | 2 |
| `forschung/abdeckung/dossiers/beweisversuche/T06/A03_quartische_lapse_schranke.lean` | `b185c21986c815e99a5361e9afd95677013b7a5dafba950484476d03c68df408` | `ebc23d45077f33301b72855aa645344760dcf45e145bc84b76ff00006c7e2e6c` | 0 | 2 |
| `forschung/abdeckung/dossiers/beweisversuche/T06/A04_morrey_balance.lean` | `0865765065c1a67da20aa1d46be02f60db38f6770aa9ddc4b13cc5692a278d14` | `a9cf1795d89a2a573e121fa3649308dc7fe8ffc10aee7cc10c836887e846ed35` | 1 | – |
| `forschung/abdeckung/dossiers/beweisversuche/T06/Kontrolle.lean` | `408951fbbd47cb195d40b1836124cc587acc3f5648885ff89ba0fe3391746669` | `88c0033d5244b22959dbf336cec717db3ba3b1c8672fe8850b665a0f93dd519c` | 0 | 0 |
| `forschung/abdeckung/dossiers/beweisversuche/T07/T07a_erste_konjunkte.lean` | `a8809faeb189de556acf1c4352d6a3f2d9d6386f107126cf5185130a923fb38f` | `f0d9cf95d2abd9533f139c8f525aa6a36f2e70a5024a1586db21f77e3ecb7a37` | 0 | 1 |
| `forschung/abdeckung/dossiers/beweisversuche/T07/T07b_schwaechere_premisse.lean` | `5859291f14f50af6b6a0d1f6a0f80e675630344e6f16040677daf25c4ce7e65c` | `e77c57d7dcf36317ec181d93f9ce4e4682d6e7ea19b3aa7073d8633d9d7218e6` | 0 | 1 |
| `forschung/abdeckung/dossiers/beweisversuche/T07/T07c_nichtleere.lean` | `df0f52a5c76e4c81f28db1d1d6d387d93c059cac8978e12f830b23d5f5594307` | `9aafbb9694946b86709c8b87625c9cf913173cc3490906fdfa90db769b91327c` | 0 | 2 |
| `forschung/abdeckung/dossiers/beweisversuche/T07/T07d_strikte_trennung.lean` | `7cfe75a73918d747d5d3f217d9e49e7ff1f8e5c829fcfd1682b6789e5f72e855` | `25c8788bcbbc8ffd9ab3527591e90dff028717fb3d61355ed2d736b823bcc857` | 0 | 1 |
| `forschung/abdeckung/dossiers/beweisversuche/T07/T07e_kette_morrey.lean` | `0a906f0bf4fc3d28a1ee9da6f0e4e413afc02abfbd8f24c7fb198b44888826b3` | `5f2ded584f298bd975e11f0082ee7998d36d1db481ea875a49bc989a62431c99` | 0 | 1 |
| `forschung/abdeckung/dossiers/beweisversuche/T07/T07f_konkavitaet.lean` | `675a37e4d39764a6d53a56399bec2ca3516f94962fc5864b2caeda6e3f64c3bf` | `747e358aeefa94e46e16f21a03401b46b2b27a0d715f3b91f68518111d28bade` | 0 | 1 |
| `forschung/abdeckung/dossiers/beweisversuche/T07/T07g_profilversuch.lean` | `da97da81cb6b7a448da019231495547076ac29735db5943a23d408e48760d811` | `df423f1a42e42c321c5270c529a8c013e2bca8c51cf46748a254febb90233187` | 1 | – |
| `forschung/abdeckung/dossiers/beweisversuche/T07/T07h_bump_hilfsresultate.lean` | `9ac4d5b3a20097799d770f58501e408e2cf5bd10217e6bd538152c1e67dc01b7` | `7077bbd761ae256022211388c76ba33c0feef2a93b3a8b83a74f3bf67449654f` | 1 | – |
| `forschung/abdeckung/dossiers/beweisversuche/T08/Kontrolle.lean` | `7134fb531cb5636fb947cb85b70148a3069d47edbf3367fb2d427c90236d3523` | `29024744b1ab92308a013c106d110fc83c1987561e95d2d5b36ae139923c3f0d` | 1 | – |
| `forschung/abdeckung/dossiers/beweisversuche/T08/V01_Grundlagen.lean` | `6bfb51ae8e548a70b153501b1df0ef473f2369bdf5f815e76acf260bef473119` | `81cbafc9c5090c39ae02b2e148ad26d63b5436c60a450138bbbd1fc35f117e32` | 0 | 9 |
| `forschung/abdeckung/dossiers/beweisversuche/T08/V02_Summenzerlegung.lean` | `529f6253ad5a9ead2f9c59a2643b8e7159d2f394f4ed406379aea4aabc7b7cef` | `ab1b0d5bf73d157490bc30b736635b26039351c84bd12ac8ebf98c6e27b6d0c6` | 0 | 6 |
| `forschung/abdeckung/dossiers/beweisversuche/T08/V03_Energiegrenzwert.lean` | `650748d9387aca03753c1d8bbcd5d58d132421b48bc0d9f06edba62168b96e64` | `b652cfbfdcf6885e7fedda228f8d39cd888b96e027634176fbad1a6331950387` | 0 | 3 |
| `forschung/abdeckung/dossiers/beweisversuche/T08/V04_Feldkonvergenz.lean` | `e02b4d7afeea7071b5abbe11c80c9512d44a767ad3b56a7858b857ac8aed2598` | `bbccf97bef1ddc16657a5ccdf74c61c13a1b8a4cd3b79e6cfee5f75c5d3cf5e8` | 0 | 4 |
| `forschung/abdeckung/dossiers/beweisversuche/T08/V05_Verschiebung.lean` | `08e429dd09e985c26105be661c900882d75d316f2de99b41b6bb70ea68605760` | `aa6accee8937953df20ea409781009ae96d942372517d3ddfa9a4b959ce2010c` | 0 | 9 |
| `forschung/abdeckung/dossiers/beweisversuche/T08/V06_MemLpShift.lean` | `7144275391dbef938c6b6ece6ff1db64bc9b2821aa528de197206a23f7287e63` | `5638551503337e0c4701d959f166ac5150d4d53bc8c6e272152288e18ad451ee` | 0 | 7 |
| `forschung/abdeckung/dossiers/beweisversuche/T09/Kontrolle.lean` | `3a3e4fe2d22b8aa74dceb338c511d521a48511e2b2366e3bd4076890789f1d96` | `5e66ced18fb32146f3f17baf190a7faa74634d845c35e81eca80da6c5fab5152` | 0 | 0 |
| `forschung/abdeckung/dossiers/beweisversuche/T09/V01_Zeugfunktion.lean` | `4b92d26b8f308783b0a0555ec9d940f1b0ef3625a44168a5581cd961c2ec0cc4` | `b0f08cf2b2abfaf6770979ae70ee7b6056ff0a27075e7b8655e51acdd44a9156` | 0 | 3 |
| `forschung/abdeckung/dossiers/beweisversuche/T09/V02_Struktur.lean` | `81992cf3b44177ed5fe9e3ff31e3b3d8d71f9238845340247eb248c0cc01bccf` | `12264a021fdb57f9ed360d47ef5422d10d65b09b1f44eb5676351da86b298ffd` | 0 | 6 |
| `forschung/abdeckung/dossiers/beweisversuche/T09/V03_Monotonie_Konkavitaet.lean` | `1de4c8c14c2273934f70c6d42add59d5c5fb6eae32d259a71cb5e15af091839a` | `3cc444aacc2571e5af884c04d6d65a0d67f38f3743a8e34f4fe599f68e79220f` | 0 | 3 |
| `forschung/abdeckung/dossiers/beweisversuche/T09/V04_AbstrakteReproduktion.lean` | `5a94cb3e22a0af355e7984c5f2ec2fd789e1e30e1cb2d14d9e0e55f92c05983a` | `8d17c8638d0a7b3ffbedd6859040ce88622b1ccb06d7944d2a6ca413bf9bc1c2` | 0 | 6 |
| `forschung/abdeckung/dossiers/beweisversuche/T09/V05_KonkreteReproduktion.lean` | `042f5bdf9b2ebbcae4a837b9a53ffbf7cba59b418a9e9f3a7b503792483ee9f9` | `e64c761baceb4ae48513a1e16909990ee71798a3fcdbd24bfc2585a2c8ff1dc0` | 0 | 3 |
| `forschung/abdeckung/dossiers/beweisversuche/T09/V06_Torprobe.lean` | `4408f4a768035e17bd58b4af6e1e41ccad164c91671badc8cda6a300a4356351` | `58d6d85d00696ef9c8d2e31a7ada7ffd75928cfa61b96861f57b078f9ddcd5bd` | 1 | – |
| `forschung/abdeckung/dossiers/beweisversuche/T09/V07_BedingteErzeugung.lean` | `8ef124c169cf66e179c8f20b7b1c44295d2ede1c03f3af76d8d93d142e591d93` | `8d68790a2e38487b55666775785ea625678f032eb7402f87e7a3155a25e99b5c` | 1 | – |
