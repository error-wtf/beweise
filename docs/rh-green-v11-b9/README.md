# Revision 11 — B9: Lubin–Tate-Frobenius-Parameter & explizites PTATG-B-Spline-Fenster

Eigenständige Mathlib-only Lean-4-Formalisierung (`v4.35.0-rc4`, ohne Abhängigkeit von `GreenV5..V10`, `RH_A11` oder `grh-lean`) zweier neuer Bausteine:

1. **Lubin–Tate-Frobenius-Parameter (`LubinTateFrobenius.lean`):** Herleitung der Integralität und Charakteristik-`p`-Frobenius-Kette `S̄ + c S̄^q = X` direkt aus der klassischen Endomorphismus-Reduktion `[π](T) ≡ u T^q (mod π)` und dem reskalierten Logarithmus `L(X) = ℓ(ϖ X)/ϖ`, inkl. Einheiten-Normalisierung `S̃ - S̃^q = X` und Bewertungsring-Lift `‖S.coeff (p^{ej})‖ = 1` (direkte Anschlussstelle an `GreenV11.B8.norm_frob_param_jet_eq`).
2. **Explizites PTATG-B-Spline-Fenster & Landau-Bausteine (`PTATGWindowLandau.lean`):** Neue Identitäten des direkten PTATG-Möbius-Fensterwegs (ohne Duplikation von `forschung/riemann/ptatg/` oder `RH_A11/`): Trennung von gerichtetem Quadrat `M_2(t)^2` und ungerichtetem Betragsquadrat `|M_2(t)|^2`, explizites 4-fach-Box-Ableitungsfenster `Ŵ(z) = -z ((e^{az} - 1)/z)^4`, Nullstellenfreiheit für `Re z ≠ 0`, hebbarer Grenzwert `k̂(0) = -a^4`, exakte Mellin-Substitution `v = n / X`, ganze Restdifferenz via `dslope`, direktes reelles `η > 0 ⇒ ζ < 0` auf `(0, 1)` (ohne Twists) sowie exakte Zweiskalen-Fensteralgebra.

Autorenschaft, Zeitlinie und sachlicher Vergleich mit `openai/math`: siehe [PROVENANCE_AND_AUTHORSHIP.md](PROVENANCE_AND_AUTHORSHIP.md).

## Module & Theoremumfang

| Modul | Öffentliche Theoreme | Inhalt |
| --- | ---: | --- |
| `LubinTateFrobenius.lean` (`GreenV11.B9.LubinTate`) | 7 | `lubinTate_B_integral_and_red` (`B_0 = 0, B_1 = 1, ‖B_j‖ ≤ 1, ‖B_q‖ = 1`, `‖B_j‖ < 1` sonst); `rescaled_log_integral_and_red` (`‖l_N‖ ≤ 1` und `‖l_N - B_N‖ < 1` per starker Induktion); `frob_inv_coeff_eq` (`[X^{p^{ej}}] S̄ = (-c)^{(p^{ej}-1)/(q-1)}`); `frob_inv_coeff_isUnit`; `frob_inv_rescale_normalize_unit` (`S̃ - S̃^q = X` für `μ λ = 1, c λ^{q-1} = -1`, ohne unbenutzte Hypothese `1 ≤ e`); `lubinTate_frob_norm_eq_one` (`‖S.coeff (p^{ej})‖ = 1`); `lubinTate_three_scales` (arithmetische Exponenten `1/(p-1)`, `1/(p^2-1)`, `1/(2(p-1))`). |
| `PTATGWindowLandau.lean` (`GreenV11.B9.PTATG`) | 10 | `directed_vs_undirected_counterexample` (`H = 2`: `M_2 = 1 - i/2`, `M_2^2 = 3/4 - i`, `‖M_2‖^2 = 5/4`, `M_2^2 ≠ ‖M_2‖^2`); `ptatg_box_integral_eq`; `ptatg_W_hat_ne_zero`; `ptatg_k_hat_zero_limit` (`lim_{z→0} (1/z) Ŵ(z) = -a^4`); `ptatg_mellin_sub_eq`; `ptatg_tail_sub_pole_entire` (via `dslope`); `dirichlet_eta_term_pos`; `one_sub_two_rpow_neg`; `zeta_neg_of_eta_pos`; `window_two_scale_algebra` (`R_{d,Q}(x) ≤ 3840 (log b)^6 / √x + x^{-10^6}`). |

## Verifikation

- **Axiome:** `17/17` öffentliche Theoreme (`#print axioms`) und `67/67` `GreenV11.B9`-Konstanten (`Lean.collectAxioms`) ausschließlich auf `[propext, Classical.choice, Quot.sound]`; `AXIOM_BAD=0`, `DEP_BAD=0`.
- **Kernel-Replay:** `leanchecker` `2/2` (nur Replay; `nanoda` nicht verfügbar).
- **Harness:** `VERIFY_B9_OK (kernel_axioms=17/17_bad=0, leanchecker=2/2_replay_only, exact_gates=pass)`.
- **Exaktzertifikat (`certificate_b9.json`, Regressionsprüfung, kein Beweis):** `CERT_B9_OK sha256=89217a5d355a8d689d6952af3adc978491618c99a71aa2506f52b5d9fac4669e`.
- **`MODEL_REVIEW`:** `NOT_REVIEWED`.

Dokumentierte Summe öffentlicher Theoreme **V6–V9 + B1–B9** (eigenständig, ohne V5, ohne geparktes V10, ohne Hybrid `55e7c15`):
`489 + 89 + 30 + 26 + 20 + 37 + 38 + 16 + 15 + 17 = 777`.
*(Hinweis: Eine frühere Übersicht mit `745` spiegelte den Stand vor B8 `35a8cab` wider; mit B8 waren es `760`, mit B9 nun `777`.)*

## Abgrenzung (Hybridabschluss vs. streng offene eigenständige RH-Wege)

- **Gültiger formaler Hybridabschluss (fertig kompiliert, strikt getrennt):** `HybridB4.hybrid_riemannHypothesis : RiemannHypothesis` unter Commit `55e7c15` (`grh-compact@72fead1`, Lean `v4.35.0`, `9.839` Tasks, `207.729` transitive Konstanten, `BAD=0`; nutzt `eventually_primeError_le_rpow` + `entireL_ne_zero_of_primeError_le` + Funktionalgleichung von `ζ`, nicht `New.grh` und nicht A11).
- **Eigenständiger PTATG-Weg — streng offen:** Hauptverpflichtung `(PT)`:
  `Re ∫_ℝ k̂(t) e^{-it log X} M_{⌊√(RX)⌋}(t)^2 dt ≤ 2π C_ε X^{-1/2+ε}` (sowie die vollständige analytische Kette für `k̂(t) = ζ(1 - it) Ŵ(-it)` und die Konvergenzabszisse von `∫_Y^∞ (X^{β-1} - R_1(X)) X^{-z} dX`).
- **Eigenständiger CM-Theta-Weg — streng offen:** Konkrete CM-Realisierung (`CMLattice.exists_formal_parameter` und `CMLattice.exists_log_theta` in `𝒪[[φ]]`), `thetaProducts_normal_form` inkl. `IsIntegralOnNullCone`, `Data.depth_indicator_jet`, `exists_test_form_inner_kernelForm`, `exists_isFitFamily`, `heightLe_liftVolume_ratio`, `exists_entireL_quadTwist_ne_zero` sowie eigenständige `RiemannHypothesis`.
- **Hinweis zur Suite:** Das Repository `Riemann-Zeta-Zero-Finding-Suite` ist in dieser Umgebung nicht lokal geklont und wird durch diesen Commit nicht verändert.
