# A11 — Fourier-Regularitäts-No-Go und einseitige Glättung für `elemK`

**Lean-Modul:** [`ElemFourierRegularization.lean`](../../abdeckung/dossiers/beweisversuche/RH_A11/ElemFourierRegularization.lean)  
**Compile-Log:** [`ElemFourierRegularization.compile.log`](../../abdeckung/dossiers/beweisversuche/RH_A11/ElemFourierRegularization.compile.log)  
**Status:** `12/12` `#print axioms` streng geprüft (`-DwarningAsError=true`, `0 sorry`, ausschließlich `propext`, `Classical.choice`, `Quot.sound`).

## Mathematisches Ergebnis

1. **Exakte Sprungstelle (`elemK_eq_neg_one_of_mem_Ico` & `elemKLog_not_continuousAt_log_eC`):**
   Für $y \in [3/2, 15/8)$ gilt exakt $K_*(y) = -1$, während $K_*(y) = 0$ für $y \ge 15/8$.
   Damit springt $k_*(v) = e^{-v/2} K_*(e^v)$ bei $v_0 = \log(15/8)$ von $-\sqrt{8/15}$ auf $0$.
2. **Regularitäts-No-Go (`elemKLog_not_eq_inv_fourier_L1`):**
   Keine Funktion $g \in L^1(\mathbb{R})$ kann $k_*(v) = \int_{\mathbb{R}} g(t) e^{itv}\,dt$ punktweise für alle $v \in \mathbb{R}$ erfüllen, weil jedes solche Integral stetig in $v$ ist.
3. **Überall rechtsstetig (`elemW_rightContinuous`, `elemK_rightContinuous_of_pos`, `elemKLog_rightContinuous`):**
   Durch die halboffenen Intervalle $[A, B)$ und $[B, C)$ ist $k_*$ überall auf $\mathbb{R}$ rechtsstetig (lokal endliche Summe auf $[y, \infty)$).
4. **Einseitige Regularisierung** für nichtnegatives integrierbares $\varphi$ auf $(0, 1)$ mit $\int_0^1 \varphi(r)\,dr = 1$:
   $$k_\delta(v) = \int_0^1 \varphi(r)\,k_*(v + \delta r)\,dr.$$
   - **`elemKReg_tendsto`**: $\lim_{\delta \downarrow 0} k_\delta(v) = k_*(v)$ für jedes $v \in \mathbb{R}$.
   - **`elemKReg_integrable`**: $k_\delta \in L^1(\mathbb{R})$ für jedes $\delta > 0$ (Tonelli + Translationsinvarianz).
   - **`elemKReg_fourier_factor`**: Exakte Fourier-Faltungsidentität in der Konvention $\hat f(t) = \int_{\mathbb{R}} f(v) e^{-itv}\,dv$:
     $$\widehat{k_\delta}(t) = \widehat{k_*}(t)\int_0^1 \varphi(r)\,e^{+it\delta r}\,dr = \widehat{k_*}(t)\,\widehat\varphi(-\delta t).$$

## Ehrlicher Status

Die Regularisierung repariert die Fourier-Darstellung des elementaren Vaughan-Kerns. Der schnelle Frequenzabfall für $\varphi \in C_c^\infty((0,1))$, die punktweise Fourier-Inversion bei festem $\delta > 0$, der Grenzübergang $\delta \downarrow 0$ in den endlichen Vaughan-Summen, der unbedingte arithmetische Producer $T_*(X) \ge -C_\varepsilon X^{-1/2+\varepsilon}$ und `RiemannHypothesis` bleiben weiterhin **offen**.
