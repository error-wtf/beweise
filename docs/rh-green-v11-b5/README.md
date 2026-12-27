# Revision 11 — B5: Mehrdimensionale Frobenius-Packungen, logarithmischer Differentialoperator & Jet-Spaltung

Eigenständige Mathlib-only Lean-4-Formalisierung (`v4.35.0-rc4`, ohne Abhängigkeit von `GreenV5..V10`, `RH_A11` oder `grh-lean`) des lokalen algebraisch-kombinatorischen Kerns aus **Revision 11 — B5** (`DepthPairs.lean:14-60, 97-147` der Referenz `grh-compact@72fead1`) sowie zeilenreferenziertes E3-Quellenaudit (`E3_PACKING_TO_HECKE_AUDIT.md`).

*(Hinweis zur strikten Trennung: Der **Hybridabschluss** gegen `grh-compact@72fead1` (`New.Main`, `9839` Jobs, `EXIT=0`) und `HybridAdapter18480.lean` (`visited=207729`, `extra=[]`, `forbiddenHits=[]`, `BAD=0`) ist bereits abgeschlossen und unter Commit `55e7c15` auf `research/rh-green-v11-b4-theta-jets` gesichert. B5 selbst ist vollständig eigenständig und importiert nichts aus `grh-compact`.)*

## Module & Theoremumfang

| Modul | Öffentliche Theoreme | Inhalt |
| --- | ---: | --- |
| `FrobPackingLargePrime.lean` (`GreenV11.B5.Packing`) | 9 | `IsFrobPacking`, `depthLossRoot` (`A_c(n) = (n - c + 1).ascFactorial c`), `depthLossInt = A_c(n)^2`, `depthLossRoot_eq_prod`, `depthLossRoot_pos`, `factorial_dvd_depthLossRoot`, `factorial_dvd_mul_depthLossRoot`, Legendre-Rekursion `padicValNat_factorial_eq_div_add`, Verlustschranke `padicValNat_factorial_le_div_add_depthLoss`, deterministische Großprimzahl-Packung `i = 1`, `y_σ = min(⌊(n_σ - c)/p⌋, n_{π(σ)})` (`largePrime_isFrobPacking`), Einzelstellen-Schranke (`largePrime_val_sub_y_le`) und Gesamtsumme gegen inertes Budget (`largePrime_sum_le_inertBudget`). |
| `FrobDiffOperator.lean` (`GreenV11.B5.DiffOp`) | 28 | Bewertungsunterring `valRing`, `IsIntegralMV`, `val_natCast_nonneg`, `mv_inv_eq_of_mul_eq_one`, `val_sum_ge_of_forall_ge`, `val_natCast_eq_padicValNat`, Integralitätsabschlüsse (`one`, `add`, `mul`, `smul`, `pderiv`), `liftToValRing` & `map_subtype_liftToValRing`, Einheiten-Inversenintegralität (`inv_integral_of_const_eq_one` aus `V(0) = 1`), logarithmischer Differentialoperator `logDerivOp` (`pderiv_mul_eq_kappa_smul`, `logDerivOp_integral`, `redMV_logDerivOp`), Kommutativität (`pderiv_comm_mv`), iterierte Ableitung `iterDeriv` (`coeff_foldr_pderiv`, `coeff_iterDeriv`, `exists_integral_Q_iterDeriv`), gewichtete Monomordnung `weightOf` & `IsLowestTerm` (`.one`, `.mul`, `.pow`, `.prod`), eindeutiger führender Frobenius-Term aus `IsFrobPacking` (`isLowestTerm_pderiv_of_packing`), Einheitenkoeffizient `v(coeff α Q_τ) = 0` ohne angenommene Auslöschungsfreiheit (`val_coeff_Q_eq_zero_of_packing`), exakte mehrdimensionale Koeffizientenspaltung für `F` (`exists_coeff_split_F`) und unskaliertes `Θ` mit `ϖ`-Reskalierung (`exists_coeff_split_unscaled`). |
| **Summe B5** | **37** | **Mathlib-only, `0` `sorry`, `0` Zusatzaxiome, `0` Warnungen.** |

## Verifikation

- **Axiome:** `37/37` öffentliche Theoreme (`#print axioms`) und `87/87` `GreenV11.B5`-Konstanten (`Lean.collectAxioms`) ausschließlich auf `[propext, Classical.choice, Quot.sound]`; `AXIOM_BAD=0`, `DEP_BAD=0`.
- **Kernel-Replay:** `leanchecker` `2/2` (nur Replay; `nanoda` nicht verfügbar).
- **Harness:** `VERIFY_B5_OK (kernel_axioms=37/37_bad=0, leanchecker=2/2_replay_only, exact_gates=pass)`.
- **Exaktzertifikat (`certificate_b5.json`, Regressionsprüfung, kein Beweis):** `CERT_B5_OK sha256=9327ee374dc90c7ed4d9dd540ec0c0f02f2e0d87248efde6cdfebe5609063d97`:
  - Großprimzahl-`IsFrobPacking` auf `ℤ/8ℤ`, `p = 3`, `π(σ) = (-3σ) mod 8`, `c = 5`, aktives positives Inert-Budget `11/3` bei `σ = 1`, `∑(v_3(n_σ!) - y_σ) = 23 ≤ 11/3 + 36`.
  - Exakte 2-Variablen-Reihe über `ℚ(√3)` (`p = 3`, `κ = √3/3`, `v_3(κ) = -1/2`, `v_3(κ⁻¹) = +1/2`, `ϖ = √3`, `ρ_3 = 1/2`, nichttriviales `V` mit `V(0) = 1`, nichttriviales `π R = 3 X_0 X_1`): `red(Q_{(1,1)}) = 2 X_0^3 X_1^3`, `v_3([X^{(3,3)}] Q_{(1,1)}) = 0`, scharfes Split-Paar `β = (3,3), γ = (0,0)` mit `v_3 = -1 ≤ -1` (`F`) bzw. `-5 ≤ -5` (`Θ`).
  - Negativkontrollen: Kollision in `𝔽_3[X_1, X_2]` (`1·1 + 2·1 ≡ 0 mod 3`) löscht den Kreuzterm aus; `V(0) = 3` zerstört die Integralität von `V⁻¹`.

Dokumentierte Summe öffentlicher Theoreme **V6–V9 + B1 + B2 + B3 + B4 + B5** (eigenständig, ohne das uninventarisierte V5 und ohne das geparkte V10): `489 + 89 + 30 + 26 + 20 + 37 = 691`.

## Ehrliche Abgrenzung (weiterhin streng offen für eigenständige RH)

Siehe `E3_PACKING_TO_HECKE_AUDIT.md` für die vollständige Tabelle. Insbesondere bleiben für einen **eigenständigen** RH-Beweis weiterhin **streng offen**:
- Parameterableitung von `(n_σ - c)/p ≤ c` und `n_σ - c ≤ w_σ` aus `D.le_of_hasLogBound`.
- Der **Kleinprimzahl-Fall** (`p ≤ k`, `DepthPairs.lean:60-92`) mit höheren ungeraden Frobenius-Ordnungen und der Drei-Term-Bedingung `D.three_term`.
- Die konkrete CM-Theta-Normalform `thetaProducts_normal_form` inkl. `IsIntegralOnNullCone`.
- Globale `IsCarriedBy`-Konstruktion (`1` Kopie `Θ`, `5` Kopien `Θ⁻¹` via `ℤ_[p]`-Vier-Quadrate-Satz), `HasLargeSplit N 12 a` und Tight-Frame-Abstieg `Data.depth_indicator_jet`.
- Hecke-Transfer (`exists_hecke_transfer`, `mem_raises`), Vergleichsformen (`AuxPair.IsTestForm`, `IsGlued`), `heightLe_inv_ratio` (`HeightLe (6 B₀ - dirCost)`), `heightLe_inv_heckeValueProd_div`, `heightLe_liftVolume_ratio` sowie **`RiemannHypothesis`**.
