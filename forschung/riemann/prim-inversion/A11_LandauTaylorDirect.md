# A11-DIRECT: `LandauTaylorDirect` — Dominierte Taylor-Entwicklung ohne wiederholte Differentiation

- **Lean-Datei:** [`beweisversuche/RH_A11/LandauTaylorDirect.lean`](../../abdeckung/dossiers/beweisversuche/RH_A11/LandauTaylorDirect.lean)
- **Axiom-/Compile-Protokoll:** [`LandauTaylorDirect.compile.log`](../../abdeckung/dossiers/beweisversuche/RH_A11/LandauTaylorDirect.compile.log)
- **Prüfstand:** **3/3 Sätze** mit Lean 4 `v4.35.0-rc4`, `-DwarningAsError=true`, **0 `sorry`**, `#print axioms`: ausschließlich `[propext, Classical.choice, Quot.sound]`. *(Außerhalb des zentralen Voll-Replays.)*

## Bewiesene Sätze

1. **`pow_div_factorial_le_exp_div_pow`:** Für $u \ge 0$, $\delta > 0$, $n \in \mathbb{N}$ gilt
   $$\frac{u^n}{n!} \le \frac{e^{\delta u}}{\delta^n}.$$
2. **`moment_integrableOn_of_laplace_shift`:** Konvergiert $\int_0^\infty g(u) e^{-(b-\delta)u}\,du$ für nichtnegatives $g$ ($\delta > 0$), so ist **jedes** Moment $u \mapsto u^n g(u) e^{-bu}$ auf $(0, \infty)$ integrierbar.
3. **`laplace_hasSum_taylor_moments`:** Für jedes $z \in \mathbb{C}$ mit $\|z\| < \delta$ gilt exakt
   $$\int_{(0,\infty)} g(u) e^{-(b+z)u}\,du = \sum_{n=0}^\infty \frac{(-z)^n}{n!} \int_{(0,\infty)} u^n g(u) e^{-bu}\,du.$$
   Der Reihen-Integral-Austausch wird direkt über `MeasureTheory.integral_tsum` mit der Majorante $g(u) e^{-(b-\delta)u}$ gerechtfertigt — **ohne** wiederholte Differentiation unter dem Integral.

## Ehrliche Abgrenzung (weiterhin offen)
- Anbindung an $1/\zeta(1+s)$, Konvergenzabszissen-Widerspruch, Poisson–Fourier-Inversion (separat entkoppelt), unbedingter arithmetischer Producer ($\mathcal{R}(X, Y(X)) \le C_\varepsilon X^{-1/2+\varepsilon}$) und **`RiemannHypothesis`** bleiben ausdrücklich **offen**.
