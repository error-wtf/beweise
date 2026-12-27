# Revision 11 — B8: Direkte Katz-Divisibilität & korrigierte Determinantenschranke

Eigenständige Mathlib-only Lean-4-Formalisierung (`v4.35.0-rc4`, ohne Abhängigkeit von `GreenV5..V10`, `RH_A11` oder `grh-lean`) der direkten, summierbarkeits- und trunkierungsfreien Herleitung der scharfen **Katz-Untergrenze** (`katz_divisibility_limit_core`) sowie der korrigierten Determinantenungleichung (`star_inequality_corrected_div`).

## Modul & Theoremumfang

| Modul | Öffentliche Theoreme | Inhalt |
| --- | ---: | --- |
| `KatzDivisibilityCore.lean` (`GreenV11.B8`) | 15 | `star_inequality_corrected_div` (`mr ≤ (4 x⁹⁹ + (3 + n/D) E + 2 δ/D) / (n/D)` ohne `h_main ≥ 0`, für `b > 2`, `0 ≤ x⁹⁹`, `-h_main ≤ b² x⁹⁹`); Bewertungsring & Restklassencharakteristik `charP_valRing_quot_maxIdeal`; Frobenius-Identität `coeff_pow_p_pow_of_char`, `frob_eq_coeff_pow_eq_one`, `frob_param_coeff_norm_eq_one` (`‖S.coeff (p^{ej})‖ = 1` für `e ≥ 1`); Legendre-Identität `padicValNat_factorial_prime_pow` (`(p - 1) v_p((p^k)!) = p^k - 1`), `norm_natCast_eq_rpow_neg_padicValNat`, `norm_frob_param_jet_eq`; exakte maximale Jet-Norm `maxJetNorm` (`maxJetNorm_nonneg`, `maxJetNorm_zero_eq_one`, `exists_maximizer_maxJetNorm`, `norm_jet_le_maxJetNorm`), Submultiplikativität aus dem integralen Formale-Gruppen-Gesetz `maxJetNorm_add_le_mul`; euklidischer Widerspruch `submult_ge_one_of_unif_pos_lb` und Hauptsatz `katz_divisibility_limit_core` (`∀ n, ∃ g, IsIntPS g ∧ p^{(ρ - 1/(p-1)) n} ≤ ‖n! [X^n] g(φ)‖`, explizit bezeugt durch ein Monom `g = X^j`, `j ≤ n`). |

*(Präzisierung zu §1: `star_inequality_corrected_div` beweist exakt die Form mit `-h_main ≤ b² x⁹⁹`; die Variante in `Main.lean:128` verwendet `-(h_main - m·rem + L) ≤ b² x⁹⁹` und wurde bereits in B7 als `star_inequality_exact` formalisiert.)*

## Verifikation

- **Axiome:** `15/15` öffentliche Theoreme (`#print axioms`) und `69/69` `GreenV11.B8`-Konstanten (`Lean.collectAxioms`) ausschließlich auf `[propext, Classical.choice, Quot.sound]`; `AXIOM_BAD=0`, `DEP_BAD=0`.
- **Kernel-Replay:** `leanchecker` `1/1` (nur Replay; `nanoda` nicht verfügbar).
- **Harness:** `VERIFY_B8_OK (kernel_axioms=15/15_bad=0, leanchecker=1/1_replay_only, exact_gates=pass)`.
- **Exaktzertifikat (`certificate_b8.json`, Regressionsprüfung, kein Beweis):** `CERT_B8_OK sha256=6136554a6971575c1da92bfbaa08626ae26ad9c3b7ae69ab155f44e72f181d07`.
- **`MODEL_REVIEW`:** `NOT_REVIEWED`.

Dokumentierte Summe öffentlicher Theoreme **V6–V9 + B1–B8** (eigenständig, ohne V5, ohne geparktes V10, ohne Hybrid `55e7c15`): `489 + 89 + 30 + 26 + 20 + 37 + 38 + 16 + 15 = 760`.

## Abgrenzung (weiterhin streng offen für eigenständige `RiemannHypothesis`)

- **Neu in B8 geschlossen (unter Formalgruppen- & Frobenius-Parameter-Voraussetzung):** `katz_divisibility_limit_core` (bisher komplett offen, jetzt ohne `summable_of_sum_range_le` und Polynomtrunkierung in Mathlib-only Lean 4 bewiesen).
- **Weiterhin streng offen (zero-`grh-compact`):** Konstruktion der konkreten CM-Formalgruppe (`CMLattice.exists_formal_parameter` und `CMLattice.exists_log_theta` in `𝒪[[φ]]`), `thetaProducts_normal_form` inkl. `IsIntegralOnNullCone`, konkretes `IsCarriedBy` auf CM-Theta-Produkten & Tight-Frame-Abstieg (`Data.depth_indicator_jet`), `exists_test_form_inner_kernelForm`, `exists_isFitFamily`, `heightLe_liftVolume_ratio`, `exists_entireL_quadTwist_ne_zero`, konkrete `x₀`-Schwellen aus `Data.scale` sowie eigenständige `RiemannHypothesis`.
- **Hybridabschluss (unverändert fertig):** `HybridB4.hybrid_riemannHypothesis : RiemannHypothesis` (`55e7c15`, `grh-compact@72fead1`).
