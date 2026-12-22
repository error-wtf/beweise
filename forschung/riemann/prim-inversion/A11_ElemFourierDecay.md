# A11 — Konkrete `C²`-Glättung `140 r³(1-r)³` und `L¹`-Abfall von `k̂_δ`

**Lean-Modul:** [`ElemFourierDecay.lean`](../../abdeckung/dossiers/beweisversuche/RH_A11/ElemFourierDecay.lean)  
**Compile-Log:** [`ElemFourierDecay.compile.log`](../../abdeckung/dossiers/beweisversuche/RH_A11/ElemFourierDecay.compile.log)  
**Status:** `11/11` `#print axioms` streng geprüft (`-DwarningAsError=true`, `0 sorry`, ausschließlich `propext`, `Classical.choice`, `Quot.sound`).

## Mathematisches Ergebnis

1. **Gleichmäßige Schranke und Stetigkeit von $\widehat{k_*}$:**
   - **`elemKLog_fourier_norm_le`**: $|\widehat{k_*}(t)| \le \int_{\mathbb{R}} |k_*(v)|\,dv$ für alle $t \in \mathbb{R}$.
   - **`elemKLog_fourier_continuous`**: $t \mapsto \widehat{k_*}(t)$ ist stetig (dominierte Konvergenz mit $|k_*| \in L^1(\mathbb{R})$).
2. **Zweifache partielle Integration (`O(1/ξ²)`-Abfall):**
   - **`mollifier_fourier_ibp1`** & **`mollifier_fourier_ibp2`**: Für jedes $C^2$-Profil $\varphi$ auf $[0, 1]$ mit $\varphi(0) = \varphi(1) = \varphi'(0) = \varphi'(1) = 0$ und jedes $\xi \ne 0$ gilt
     $$\left|\int_0^1 \varphi(r) e^{i\xi r}\,dr\right| \le \frac{\int_0^1 |\varphi''(r)|\,dr}{\xi^2}.$$
3. **Allgemeine `L¹(ℝ)`-Integrabilität von $\widehat{k_\delta}$ (`elemKReg_fourier_integrable`):**
   Mit $K_0 = \int_{\mathbb{R}} |k_*|$, $A_0 = \int_0^1 |\varphi|$ und $A_2 = \int_0^1 |\varphi''|$ ergibt die Fallunterscheidung $|t| \le 1$ bzw. $|t| > 1$ die globale Schranke
   $$|\widehat{k_\delta}(t)| \le K_0\left(2 A_0 + \frac{2 A_2}{\delta^2}\right)\frac{1}{1 + t^2} \in L^1(\mathbb{R}).$$
4. **Konkrete polynomielle `C²`-Glättung (`betaBump`):**
   $$\varphi(r) = 140\,r^3(1-r)^3.$$
   - **`betaBump_nonneg`**: $\varphi(r) \ge 0$ für $r \in (0, 1)$.
   - **`betaBump_hasDerivAt`**, **`betaBumpDeriv_hasDerivAt`**, **`betaBump_boundary_zero`**: $\varphi, \varphi' \in C^1([0,1])$ mit $\varphi(0) = \varphi(1) = \varphi'(0) = \varphi'(1) = 0$.
   - **`betaBump_integral_one`**: $\int_0^1 140\,r^3(1-r)^3\,dr = 1$ (exakt via Stammfunktion $35r^4 - 84r^5 + 70r^6 - 20r^7$).
   - **`elemKReg_betaBump_fourier_integrable`**: Hypothesenfreie `L¹(ℝ)`-Integrabilität von $\widehat{k_\delta}$ für jedes $\delta > 0$.

## Ehrlicher Status

Damit ist sowohl $k_\delta \in L^1(\mathbb{R})$ (`ElemFourierRegularization.lean`) als auch $\widehat{k_\delta} \in L^1(\mathbb{R})$ (`ElemFourierDecay.lean`) für jedes $\delta > 0$ vollständig bewiesen. Die punktweise Fourier-Inversion bei festem $\delta > 0$, der Grenzübergang $\delta \downarrow 0$ in den endlichen Vaughan-Summen, der unbedingte arithmetische Producer $T_*(X) \ge -C_\varepsilon X^{-1/2+\varepsilon}$ und `RiemannHypothesis` bleiben weiterhin **offen**.
