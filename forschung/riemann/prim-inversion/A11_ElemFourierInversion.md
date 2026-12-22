# A11 — Punktweise Fourier-Inversion, Vaughan-Reduktion & `M_H²`-Darstellung

**Lean-Modul:** [`ElemFourierInversion.lean`](../../abdeckung/dossiers/beweisversuche/RH_A11/ElemFourierInversion.lean)  
**Compile-Log:** [`ElemFourierInversion.compile.log`](../../abdeckung/dossiers/beweisversuche/RH_A11/ElemFourierInversion.compile.log)  
**Status:** `11/11` `#print axioms` streng geprüft (`-DwarningAsError=true`, `0 sorry`, ausschließlich `propext`, `Classical.choice`, `Quot.sound`).

## Mathematisches Ergebnis

1. **Stetigkeit der einseitigen Glättung (`betaBumpExt_continuous`, `abs_betaBumpExt_le`, `elemKReg_betaBump_continuous`):**
   Wegen $\varphi(0) = \varphi(1) = 0$ ist die Nullfortsetzung `betaBumpExt` von $\varphi(r) = 140\,r^3(1-r)^3$ überall stetig und durch $140$ beschränkt. Die Substitution $u = v + \delta r$ und dominierte Konvergenz mit $|k_*| \in L^1(\mathbb{R})$ liefern die globale Stetigkeit von $k_\delta$ für jedes $\delta > 0$.
2. **Konventionsbrücke & punktweise Fourier-Inversion (`real_fourier_eq_fourierElem`, `real_fourier_elemKReg_integrable`, `elemKReg_betaBump_fourier_inversion`):**
   Über $\mathcal{F}f(w) = \widehat f(2\pi w)$ und Mathlibs `Continuous.fourierInv_fourier_eq` gilt für jedes $\delta > 0$ und jedes $v \in \mathbb{R}$ exakt:
   $$k_\delta(v) = \frac{1}{2\pi}\int_{\mathbb{R}} \widehat{k_\delta}(t)\,e^{itv}\,dt.$$
3. **Exakte endliche Möbius–Vaughan-Reduktion (`moebius_vaughan_decomp`, `elemT_eq_vaughan_sum`):**
   Für jedes $1 \le n < (H+1)^2$ folgt aus $(\mu - \mu_{\le H})^2 * \zeta = 0$ exakt $\mu(n) = 2\mu_{\le H}(n) - \sum_{a,b \le H,\,ab \mid n} \mu(a)\mu(b)$. Für jedes $X \ge 2$ und $H = \lfloor\sqrt{e_C X}\rfloor$ verschwindet der Term $2\mu_{\le H}$ wegen $H < e_A X$ identisch, sodass **ohne asymptotisches Restglied** gilt:
   $$T_*(X) = -\frac{1}{\sqrt{X}}\sum_{a,b=1}^{H}\frac{\mu(a)\mu(b)}{\sqrt{ab}}\,k_*\!\left(\log\frac{ab}{X}\right).$$
4. **Regularisierte Vaughan–Fourier-Faktorisierung (`elemTReg_eq_fourier_moebiusSq`, `norm_elemTReg_le_fourier_moebiusSq`):**
   Mit $M_H(t) = \sum_{a=1}^{H} \mu(a)\,a^{-1/2+it}$ gilt für jedes $\delta > 0$ und $X \ge 2$:
   $$T_\delta(X) = -\frac{1}{2\pi\sqrt{X}}\int_{\mathbb{R}} \widehat{k_\delta}(t)\,e^{-it\log X}\,M_H(t)^2\,dt,$$
   und damit
   $$|T_\delta(X)| \le \frac{1}{2\pi\sqrt{X}}\int_{\mathbb{R}} |\widehat{k_\delta}(t)|\,|M_H(t)|^2\,dt.$$
5. **Gültiger Grenzübergang bei festem $X$ (`elemTReg_tendsto_elemT`):**
   Für jedes **feste** $X \ge 2$ gilt $\lim_{\delta \downarrow 0} T_\delta(X) = T_*(X)$.

## Ehrlicher Status

Damit ist der regularisierte Poisson–Fourier–Vaughan-Zweig für den elementaren Kern $W_*$ vollständig geschlossen. Der Grenzübergang $\delta \downarrow 0$ wird ausdrücklich bei **festem** $X \ge 2$ geführt und **nicht** mit $X \to \infty$ bzw. $H \to \infty$ vertauscht. Eine gleichmäßige arithmetische Schranke $\int_{\mathbb{R}} |\widehat{k_\delta}(t)|\,|M_H(t)|^2\,dt \ll_\varepsilon X^\varepsilon$, der unbedingte arithmetische Producer $T_*(X) \ge -C_\varepsilon X^{-1/2+\varepsilon}$ und `RiemannHypothesis` bleiben weiterhin **offen**.
