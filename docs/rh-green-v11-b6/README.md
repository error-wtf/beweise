# Revision 11 — B6: Vollständige Frobenius-Packung, Fünf-Kopien-Inversion & Suite-Operatorbrücke

Eigenständige Mathlib-only Lean-4-Formalisierung (`v4.35.0-rc4`, ohne Abhängigkeit von `GreenV5..V10`, `RH_A11` oder `grh-lean`) von (1) dem komplementären **Kleinprimzahl-Fall** der Frobenius-Packung inkl. Drei-Term-Matching, geometrischer Überlappungszerlegung, verzweigtem Primzahlfall und Parameterskalen-Abschluss, (2) der **`p`-adischen Vier-Quadrate-Inversion** in `ℤ_[p]`, der algebraischen **Fünf-Kopien-CM-Logarithmus-Inversion** sowie der multiplikativen **`HasLargeSplit`/`IsCarriedBy`-Faltung** (`1 + 5 = 6`, `6 + 6 = 12`) und (3) der exakten **Operator- und Siebbrücke** zur ursprünglichen `Riemann-Zeta-Zero-Finding-Suite` (`2ec72af`) inkl. dokumentierter Orientierungskorrektur (`B6_COMPLETE_PACKING_CARRY_AND_SUITE_BRIDGE_AUDIT.md`).

*(Hinweis zur strikten Trennung & Provenienz: Der formale **Hybridabschluss** unter Commit `55e7c15` (`docs/rh-green-v11-b4/hybrid/HybridAdapter18480.lean`, `grh-compact@72fead1`, `New.Main`, `9839` Jobs, `visited=207729`, `extra=[]`, `forbiddenHits=[]`, `BAD=0`) verwendet ausdrücklich `New.eventually_primeError_le_rpow` **und** den externen analytischen Satz `New.entireL_ne_zero_of_primeError_le` zusammen mit der Funktionalgleichung von `ζ` — **nicht** unseren früheren A11-Consumer. B6 selbst ist vollständig eigenständig und importiert nichts aus `grh-compact`.)*

## Module & Theoremumfang

| Modul | Öffentliche Theoreme | Inhalt |
| --- | ---: | --- |
| `FrobPackingSmallPrime.lean` (`GreenV11.B6.SmallPrime`) | 22 | Zweiergruppen-Argument `odd_pow_eq_one_imp_eq_one`, `neg_nat_ne_one_zmod_two_pow`, `phi_pow_odd_ne_one`; Matching aus `IsThreeTerm` (`frobEdge_no_odd_self_loop`, `frobEdge_no_two_out`, `frobEdge_no_two_in`, `frobEdge_no_consecutive`); deterministische Kleinprimzahl-Packung `y_σ = ⌊n_σ / p^{i_σ}⌋` (`smallPrimeI_spec`, `smallPrimeY_ne_zero_imp_edge`, `smallPrime_isFrobPacking`); exakte Überlappungs- & Reihenidentitäten (`sub_posPart_eq_min`, `inert_alpha_eq_tsum`, `ramified_alpha_eq_tsum`, `tail_geom_le`, `ramified_neg_pow_ne_one_mod`, `overlap_decomp_eq`); Einzelstellen- und Gesamtsummenschranken `(B6.1)` / `(B6.2)` (`smallPrime_place_bound`, `div_le_padicValNat_ascFactorial`, `error_le_padicValNat_depthLossInt`, `smallPrime_sum_le_budget`) sowie Skalenableitungen für beide Primzahlbereiche (`smallPrime_budget_of_scales`, `largePrime_conditions_of_scales`). |
| `ThetaFiveCopyCarry.lean` (`GreenV11.B6.Carry`) | 16 | `p`-adische Vier-Quadrate-Lösung `exists_four_squares_eq_neg_two_padicInt` (`∃ a : Fin 4 → ℤ_[p], ∑ a_j^2 = -2`, inkl. `p = 2`); Integralitäts- & Inversenhilfssätze (`mv_inv_eq_of_mul_eq_one`, `inv_integral_of_const_eq_one_mv`, `isIntegralSeries_prod`); algebraische Fünf-Kopien-Inversion (`five_copy_theta_inversion`, `five_copy_theta_product_inversion`); multiplikative Tragfaltung (`HasLargeSplit.mono`, `HasLargeSplit.mul`, `IsCarriedBy.mul`, `five_copy_isCarriedBy`, `six_plus_six_split` für `1 + 5 = 6`, `6 + 6 = 12`); Operator- & Siebbrücke (`shiftEnergy_eq_norm_sq`, `transitionCount_eq_half_energy`, `addChar_norm_eq_one`, `arithmeticEnergy_spectral_diag` via `AddChar (Additive G) ℂ`, `sieve_integral_eq_sum`). |
| **Summe B6** | **38** | **Mathlib-only, `0` `sorry`, `0` Zusatzaxiome, `0` Warnungen.** |

## Verifikation

- **Axiome:** `38/38` öffentliche Theoreme (`#print axioms`) und `116/116` `GreenV11.B6`-Konstanten (`Lean.collectAxioms`) ausschließlich auf `[propext, Classical.choice, Quot.sound]`; `AXIOM_BAD=0`, `DEP_BAD=0`.
- **Kernel-Replay:** `leanchecker` `2/2` (nur Replay; `nanoda` nicht verfügbar).
- **Harness:** `VERIFY_B6_OK (kernel_axioms=38/38_bad=0, leanchecker=2/2_replay_only, exact_gates=pass)`.
- **Exaktzertifikat (`certificate_b6.json`, Regressionsprüfung, kein Beweis):** `CERT_B6_OK sha256=c11853445ead9f1cba50f31103fb6a360b57f01b086f35cfc846f88f0a3202ac`:
  - `(3T)`-Matching auf `(ℤ/65536ℤ)ˣ` (`s = 16`, `p = 3`, `g = 65533`, `ord(g) = 16384 > 2·324·16 = 10368`), eindeutige Kante `(1, 1, 65533)`, `α_p = 3/8`, Schwanz `10/14348907 ≤ 5/8192`, verzweigt `Q = 18480, d = 9239` (`1 ≤ e ≤ 20`), Negativkontrolle Länge-2-Pfad (`true`).
  - Konkrete Skalenprüfung (`x = 10`, `s = 37`, `k = 300000`, `p_small = 19`, `p_large = 300001`): `2k ≤ c`, Budgetmarge, Absorption und Großprimzahl-Schranken erfüllt.
  - Vier Quadrate `∑ a_j² ≡ -2 (mod p^r)` für `p ∈ {2, 3, 5, 19}`, exakte Fünf-Kopien-Inversion mod `(X^6, 3^4)` und Faltung `1+5=6, 6+6=12`.
  - Exakte Spektraldiagonalisierung auf `ℤ/4ℤ` (`energy_lhs = 15 = spectral_rhs`, Eigenwerte `[0, 30, 20, 30]`), exaktes Siebintegral `1259/660`, Orientierungskontrolle `orientationCorrected = true`, `oldSumInvalid = true`.

## Suite-Orientierungskorrektur (`2ec72af`)

In `Riemann-Zeta-Zero-Finding-Suite` (`2ec72af`, `docs/RH_PROOF_CANDIDATE_COMPLETE.md`, §§5–6) lautet die korrekte nach außen gerichtete Bilanz **`M_-(0) - M_+(0) = E_+ - E_-`** (nicht `E_- + E_+`), sodass der frühere globale RH-Abschluss ungültig ist; die symmetrische Energie unterscheidet zudem nicht zwischen `g` und `g⁻¹`. Die Suite liegt in dieser Umgebung nicht als lokaler Klon vor und wurde daher nicht upstream verändert; die Korrektur ist hier transparent dokumentiert.

Dokumentierte Summe öffentlicher Theoreme **V6–V9 + B1 + B2 + B3 + B4 + B5 + B6** (eigenständig, ohne das uninventarisierte V5, ohne das geparkte V10 und ohne Hybrid `55e7c15`): `489 + 89 + 30 + 26 + 20 + 37 + 38 = 729`.

## Ehrliche Abgrenzung (weiterhin streng offen für eigenständige RH)

Siehe `B6_COMPLETE_PACKING_CARRY_AND_SUITE_BRIDGE_AUDIT.md` für die vollständige Tabelle. Insbesondere bleiben für einen **eigenständigen** RH-Beweis weiterhin **streng offen**:
- `CMLattice.exists_log_theta` in **`𝒪[[φ]]`** (tatsächliche Integralität von `E_a = exp(a²L) θ(aX)` im CM-Formalparameter-Ring).
- Die konkrete CM-Theta-Normalform `thetaProducts_normal_form` inkl. `IsIntegralOnNullCone`.
- Konkreter Nachweis von `IsCarriedBy` auf CM-Theta-Produkten (`1` Kopie `Θ`, `5` Kopien `Θ⁻¹`) sowie der zweite Sechserblock, Katz-Divisibilität, Tight-Frame-Abstieg und gemeinsamer Nenner `t` in `Data.depth_indicator_jet`.
- Ableitung der konkreten Schwellen `x₀` aus `Data.scale` für festes `Q, d` und `N₁ = O_Q(x^{11} log x)`.
- `AuxPair.IsTestForm`, `IsGlued`, `exists_hecke_transfer`, `heightLe_inv_ratio`, `heightLe_inv_heckeValueProd_div`, `heightLe_liftVolume_ratio` sowie **`RiemannHypothesis`**.
