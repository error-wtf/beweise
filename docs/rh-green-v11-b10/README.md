# Revision 11 — B10: Quantitative Primzahltensorgeometrie & Provenienz-Dokumentation

Eigenständige Mathlib-only Lean-4-Formalisierung (`v4.35.0-rc4`, ohne Abhängigkeit von `GreenV5..V10`, `RH_A11` oder `grh-lean`) der quantitativen Primzahltensor-Momente, Haar-Orthogonalität, gerichteten Verschwindungsidentität, Markov-Konzentration, gleichmäßigen Skalen-Ableitungsschranke und des Ausnahme-Phasen-Gegenbeispiels `z_p* = -p^{iτ}`.

## Modul & Theoremumfang

| Modul | Öffentliche Theoreme | Inhalt |
| --- | ---: | --- |
| `QuantitativePrimeTorus.lean` (`GreenV11.B10`) | 15 | `circleAvg_exp_int`, `torusAvg_primeChar_orthogonality` (exakte Haar-Orthogonalität auf `P`-glatten positiven Zahlen); `exact_quadratic_tensor_energy` (`(B10.1)`: `∫ \|F_X(z)\|² dz = ∑ (μ(n)²/n²) W(n/X)²`); `squarefree_indicator_eq_sum` (`μ(n)² = ∑_{d² ∣ n} μ(d)`), `squarefree_count_error_bound` (`\|Q(x) - x ∑_{d≤√x} μ(d)/d²\| ≤ √x`); `directed_vanishing_pow` (`(B10.3)`: `∫ F_X(z)^j dz = 0` für `j ≥ 1`, `n ≥ 2`), `re_im_sq_split`; `higher_moment_eq_sum_conv_sq` (`(B10.4)`), `cauchy_schwarz_conv_bound`, `higher_moment_energy_bound` (`(B10.5)`-Kern: `≤ D_max (∑ \|c_n\|²)^k`); `markov_concentration_exponent` (`(B10.6)`: `k = ⌈A/ε⌉₊`, `δ = kε ⇒ X^{k-2kε} X^{-k+δ} ≤ X^{-A}`); `deriv_FX_uniform_bound` (`‖∂_X F_X(z)‖ ≤ card · M / X²`); `counterexample_mu_char_star` (`μ(n) χ_{z*}(n) = μ(n)² n^{iτ}`), `counterexample_W_hat_i_ne_zero` (`Ŵ(i) ≠ 0` für `a = log(5/4)/4`), `counterexample_onesided_rotation` (`Re(X_k^i c) = -r < 0`). |

## Verifikation

- **Axiome:** `15/15` öffentliche Theoreme (`#print axioms`) und `70/70` `GreenV11.B10`-Konstanten (`Lean.collectAxioms`) ausschließlich auf `[propext, Classical.choice, Quot.sound]`; `AXIOM_BAD=0`, `DEP_BAD=0`.
- **Kernel-Replay:** `leanchecker` `1/1` (nur Replay; `nanoda` nicht verfügbar).
- **Harness:** `VERIFY_B10_OK (kernel_axioms=15/15_bad=0, leanchecker=1/1_replay_only, exact_gates=pass)`.
- **Exaktzertifikat (`certificate_b10.json`, Regressionsprüfung, kein Beweis):** `CERT_B10_OK sha256=ca9723f80969c813dff5ac9f6cf01167cdbfa6cb80661fdd53a163a57a2838d7`.
- **`MODEL_REVIEW`:** `NOT_REVIEWED`.

Dokumentierte Summe öffentlicher Theoreme **V6–V9 + B1–B10** (eigenständig, ohne V5, ohne geparktes V10, ohne Hybrid `55e7c15`):
`489 + 89 + 30 + 26 + 20 + 37 + 38 + 16 + 15 + 17 + 15 = 792`.

## Provenienz & Urheberschaft

- [PROVENANCE_GALLERY.md](PROVENANCE_GALLERY.md) — deduplizierte ChatGPT-Gesprächsauszüge (SHA-256, Datenschutz-/Schwärzungsvermerk, Beweisgrenze)
- Root-Dokumente: [AUTHORS.md](../../AUTHORS.md), [CITATION.cff](../../CITATION.cff), [PROVENANCE_AND_AUTHORSHIP.md](../../PROVENANCE_AND_AUTHORSHIP.md), [RESEARCH_CHRONOLOGY.md](../../RESEARCH_CHRONOLOGY.md), [PRIORITY_AND_ORIGINALITY.md](../../PRIORITY_AND_ORIGINALITY.md), [OPENAI_MATH_COMPARISON.md](../../OPENAI_MATH_COMPARISON.md), [EVIDENCE_SHA256SUMS](../../EVIDENCE_SHA256SUMS)

## Abgrenzung (weiterhin streng offen)

- **Noch nicht in Lean formalisiert (aus B10-Manuskript):** partielle Summation `C_W X^{-1} + O_W(X^{-3/2})`, Teilerfunktionsschranke `d_k(m) ≪ m^δ`, Borel–Cantelli-Fast-überall-Satz `(B10.7)` sowie `lim |F_X(z*)| = |Ŵ(i)|/ζ(2) > 0`.
- **Streng offen für eigenständige `RiemannHypothesis`:** die punktweise einseitige Schranke am arithmetischen Ursprung **`z = 1` (`(PT)`)**: `T_W(X) ≥ -C_ε X^{-1/2+ε}` (bzw. `Re ∫_ℝ k̂(t) e^{-it log X} M_{⌊√(RX)⌋}(t)^2 dt ≤ 2π C_ε X^{-1/2+ε}`). Das Gegenbeispiel `z_p* = -p^{iτ}` belegt, dass eine gleichmäßige Schranke über dem gesamten Torus **falsch** ist.
- **Hybridabschluss (fertig kompiliert, strikt getrennt):** `HybridB4.hybrid_riemannHypothesis : RiemannHypothesis` unter `55e7c15` (`grh-compact@72fead1`).
