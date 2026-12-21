# A11: `LandauLaplace` — Nichtnegativer Tonelli–Taylor-Kern des Landau-Satzes

- **Lean-Datei:** [`beweisversuche/RH_A11/LandauLaplace.lean`](../../abdeckung/dossiers/beweisversuche/RH_A11/LandauLaplace.lean)
- **Axiom-/Compile-Protokoll:** [`LandauLaplace.compile.log`](../../abdeckung/dossiers/beweisversuche/RH_A11/LandauLaplace.compile.log)
- **Prüfstand:** **5/5 Sätze** mit Lean 4 `v4.35.0-rc4`, `-DwarningAsError=true`, **0 `sorry`**, `#print axioms`: ausschließlich Standardaxiome (`propext`, `Classical.choice`, `Quot.sound`). *(Außerhalb des zentralen Voll-Replays.)*

## Bewiesene Sätze

1. **`ennreal_exp_eq_tsum`:** Für $x \ge 0$ gilt in $[0, \infty]$ exakt $\operatorname{ofReal}(e^x) = \sum_{k=0}^\infty \operatorname{ofReal}(x^k / k!)$.
2. **`laplace_lintegral_eq_tsum_moments` (Tonelli–Taylor-Identität):** Für jedes messbare $g : \mathbb{R} \to [0, \infty]$ und $\sigma \le \sigma_0$ gilt **unbedingt**:
   $$\int_{(0,\infty)} g(u) e^{-\sigma u}\,du = \sum_{k=0}^\infty \frac{(\sigma_0 - \sigma)^k}{k!} \int_{(0,\infty)} g(u) u^k e^{-\sigma_0 u}\,du.$$
3. **`laplace_lintegral_lt_top_of_tsum_lt_top`:** Endlichkeit der Momentreihe erzwingt Endlichkeit des Laplace-Integrals bei $\sigma$.
4. **`laplace_integrableOn_halfplane_of_tsum_lt_top`:** Für nichtnegatives reelles $g$ folgt aus der Konvergenz der Momentreihe bei $\sigma_1 \le \sigma_0$ die **absolute Konvergenz** des komplexen Laplace-Integrals $\int_0^\infty g(u) e^{-su}\,du$ auf der gesamten Halbebene $\operatorname{Re}(s) \ge \sigma_1$.
5. **`mellin_lintegral_eq_laplace`:** Die Substitution $X = e^u$ überführt das nichtnegative Mellin-Integral auf $(1, \infty)$ exakt in das Laplace-Integral auf $(0, \infty)$.

## Ehrliche Abgrenzung (weiterhin offen)
- Die Verknüpfung dieses Tonelli–Taylor-Kerns mit $1/\zeta(1+s)$, die Poisson–Fourier-Inversion der Nullfortsetzung, der **unbedingte arithmetische Producer** ($\mathcal{R}(X, Y(X)) \le C_\varepsilon X^{-1/2+\varepsilon}$) und damit **`RiemannHypothesis`** bleiben ausdrücklich **offen**.
