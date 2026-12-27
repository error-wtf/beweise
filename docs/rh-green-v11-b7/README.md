# Revision 11 — B7: Finale algebraisch-analytische Syntheseprüfung & Fehlerkorrekturen

Eigenständige Mathlib-only Lean-4-Formalisierung (`v4.35.0-rc4`, ohne Abhängigkeit von `GreenV5..V10`, `RH_A11` oder `grh-lean`) zur exakten Prüfung und Korrektur der vorgelegten Gesamtsynthese gegen `grh-compact@72fead1` und den abgeschlossenen Hybridbeweis (`55e7c15`). Details siehe `FINAL_AUDIT_AND_ERRORS_CAUGHT.md`.

## Strikte Trennung: Hybrid vs. Eigenständig

- **Hybridabschluss (`55e7c15`, fertig kompiliert):** `HybridB4.hybrid_riemannHypothesis : RiemannHypothesis` ([HybridAdapter18480.lean](../rh-green-v11-b4/hybrid/HybridAdapter18480.lean), `grh-compact@72fead1`, Lean `v4.35.0`, `9.839` Jobs, `visited=207729`, `extra=[]`, `forbiddenHits=[]`, `BAD=0`). Nutzt `eventually_primeError_le_rpow` + `entireL_ne_zero_of_primeError_le` + Funktionalgleichung von `ζ` (nicht `New.grh`). `leanchecker` auf `grh-compact` ist `NOT RUN`; `MODEL_REVIEW = NOT_REVIEWED`.
- **Eigenständige Reihe `V6–V9 + B1–B7`:** `489 + 89 + 30 + 26 + 20 + 37 + 38 + 16 = 745` öffentliche Theoreme (ohne uninventarisiertes V5, ohne geparktes V10, ohne Hybrid `55e7c15`).
- **Eigenständige `RiemannHypothesis` (zero-`grh-compact`):** weiterhin **streng offen**.

## Modul & Theoremumfang

| Modul | Öffentliche Theoreme | Inhalt |
| --- | ---: | --- |
| `FinalSynthesis.lean` (`GreenV11.B7`) | 16 | `parameters18480_arith` (`φ(18480) = 3840`, `9239² ≡ 1`, `9239 ≡ 7 mod 8`, `18480 ∣ 2·9240`, `18480 ∤ 9240`, Koprimität); `mellin_cpow_Ioi_eq`, `mellin_kernel_eq`, `mellin_tail_eq` (stellt `Y^{β-s}` in `(4)` wieder her), `mellin_tail_sub_pole_entire` (via `dslope`), `landau_residue_neg`; `exists_factorisation_le`, `exists_factorisation_three_le` (inkl. `t · C₀`), `exists_fourier_coeff_ge` (auch für `p ∣ |G|`); `test_form_ineq_A` (`r = Cψ / C₀`, `≥` statt `=`), `rank_one_projection_height_step` (`N⁴/N = N³`), `hecke_height_combine_6B0`; `integral_forms_long_cancel`, `star_inequality_exact` (ohne `h_main ≥ 0`), `star_inequality_conditional_7E` und Gegenbeispiel `star_inequality_7E_counterexample` (`D=2, n=1, h_main=-10, E=1, δ=0, m=1, r=10, c=-19` ⇒ `mr = 10 > 7`). |

## Verifikation

- **Axiome:** `16/16` öffentliche Theoreme (`#print axioms`) und `54/54` `GreenV11.B7`-Konstanten (`Lean.collectAxioms`) ausschließlich auf `[propext, Classical.choice, Quot.sound]`; `AXIOM_BAD=0`, `DEP_BAD=0`.
- **Kernel-Replay:** `leanchecker` `1/1` (nur Replay; `nanoda` nicht verfügbar).
- **Harness:** `VERIFY_B7_OK (kernel_axioms=16/16_bad=0, leanchecker=1/1_replay_only, exact_gates=pass)`.
- **Exaktzertifikat (`certificate_b7.json`, Regressionsprüfung, kein Beweis):** `CERT_B7_OK sha256=b9a33bbb427d50a23030c6fee12095f4e58af057d2f9b4ad93fc97d150969824`.
- **`MODEL_REVIEW`:** `NOT_REVIEWED`.

## Weiterhin streng offen für eigenständige `RiemannHypothesis`

`CMLattice.exists_log_theta` in `𝒪[[φ]]`, `thetaProducts_normal_form` inkl. `IsIntegralOnNullCone`, `katz_divisibility_limit`, konkretes `IsCarriedBy` auf CM-Theta-Produkten & Tight-Frame-Abstieg (`Data.depth_indicator_jet`), `exists_test_form_inner_kernelForm`, `exists_isFitFamily`, `heightLe_liftVolume_ratio`, `exists_entireL_quadTwist_ne_zero`, konkreter `x₀`-Schwellenbeweis aus `Data.scale`, eigenständige `RiemannHypothesis`.
