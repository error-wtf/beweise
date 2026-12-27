# Revision 11 — B4: Exakte `p`-adische Theta-Koeffizienten & Jets (Eigenständiger Teil)

Eigenständige Mathlib-only Lean-4-Formalisierung (`v4.35.0-rc4`, ohne Abhängigkeit von `GreenV5..V10`, `RH_A11` oder `grh-lean`) von §§3–6 aus **Revision 11 — B4** sowie Quellenaudit (`CM_THETA_UNIT_AND_MULTIDIM_AUDIT.md`) zur Einheitenbedingung von `V`, den mehrdimensionalen Frobenius-Paarungen und der `PrimeError`-Schnittstelle am Referenz-Commit `72fead102f663d5c7a407964a13dc0cf9d977207`.

*(Der getrennte `v4.35.0`-Hybrid-Build von `grh-compact@72fead1` für `New.Main` (`9839` Jobs, `EXIT=0`) und der kompilierte, transitiv auditierte Adapter liegen unter `hybrid/` (`hybrid/README.md`, `hybrid/HybridAdapter18480.lean`, `hybrid/hybrid_lean.txt`).)*

## Modul & Theoremumfang

| Modul | Öffentliche Theoreme | Inhalt |
| --- | ---: | --- |
| `ThetaJetCoefficients.lean` (`GreenV11.B4.ThetaJets`) | 20 | `val_natCast_eq_padicValNat`, strikte ultrametrische Dominanz (`val_sum_eq_of_unique_min`), Exponentialbewertung `a_k = -k + s_p(k)/(p-1)` (`val_kappa_pow_div_factorial`, `expCoeffVal_step`), strikte Monotonie für ungerades `p > 2` (`expCoeffVal_strictAnti`) samt Schärfe-Gegenbeispiel `p = 2` (`not_strictAnti_expCoeffVal_two`), formale Exponentialreihe (`expSeries_add`, `expSeries_integral_of_kappa_pi`), Einheiten-Faktorisierung (`order_unit_mul_one_const`), exakter unendlicher Koeffizientensatz für `n = j + k(p+1)` (`theta_coeff_val_eq`, `theta_full_factor_coeff_val_eq`), exakte Jet-Identität (`theta_jet_val_eq`, `theta_jet_val_eq_zero`) und Reskalierung `Θ(X) = θ(ϖX)` (`theta_unscaled_jet_val_eq`). |

- **Axiome:** `20/20` öffentliche Theoreme (`#print axioms`) und `72/72` `GreenV11.B4`-Konstanten (`Lean.collectAxioms`) ausschließlich auf `[propext, Classical.choice, Quot.sound]`; `AXIOM_BAD=0`, `DEP_BAD=0`.
- **Kernel-Replay:** `leanchecker` `1/1` (nur Replay; `nanoda` nicht verfügbar).
- **Verifikation:** `VERIFY_B4_OK (kernel_axioms=20/20_bad=0, leanchecker=1/1_replay_only, numeric_gates=pass)`.
- **Exaktzertifikat (`certificate_b4.json`, Regressionsprüfung, kein Beweis):** `CERT_B4_OK sha256=9d4e287c2a223894baa016d5f67f5ede82bfb4d921938c4b68ace08f2f6fe619` (`560` Schrittprüfungen für `p ∈ {3, 5, 13, 19, 23, 29, 31}`, `p = 2`-Schärfe, exakte Potenzreihen über `ℚ(√3)` für `j = 0` und `j = 2`, Reskalierung `ϖ = √3`, Negativkontrolle `V_bad = 3 + 3X` mit Shift `+1`, inertes Beispiel `p = 19, k = 10, n = 200` mit `-85/9` und `5/9`, Parameterprüfung `Q = 18480, d = 9239`).

Dokumentierte Summe öffentlicher Theoreme **V6–V9 + B1 + B2 + B3 + B4**: `489 + 89 + 30 + 26 + 20 = 654` (ohne das uninventarisierte V5 und ohne das geparkte V10).

## Ehrliche Abgrenzung (weiterhin streng offen)

- Die Einheitenbedingung `v(coeff j V) = 0` wird in `ThetaJetCoefficients.lean` **ausdrücklich als Hypothese** geführt. Im Referenzquelltext `FormalParameter.lean:139` wird für `V` zunächst nur Integralität bewiesen; erst `DepthPairs.lean:132-133` folgert die Einheitenbedingung bei `j = 0` aus `constantCoeff Θ = 1` und `Ψ(0) = 0`.
- Weiterhin **streng offen** (eigenständig): Einheiten-/Nichtverschwindensbeweis für unnormierte konkrete CM-Theta-Faktoren, mehrdimensionale `IsFrobPacking`-Paarungen, `exists_null_coupling_frames`, `IsGlued`, Hecke-Transfer, `AuxPair.IsTestForm`, `HeightLe (6 B₀ - dirCost)`, `heightLe_liftVolume_ratio` sowie **`RiemannHypothesis`**.
