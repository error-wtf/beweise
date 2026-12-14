# Casu–Casu–Bingsi: RH Master Proof Architecture (Teilbeweis & Reduktionskette, Phase II)

> **Status:** Teilbeweis (`OPEN` für die unbedingte globale RH-Schließung). Sämtliche formalisierten Brücken sind mit Lean 4.35.0-rc4 + Nanoda (`[propext, Classical.choice, Quot.sound]`) geprüft; die verbleibende offene Verpflichtung ist ausdrücklich markiert.

## 1. Formalisierte analytisch-arithmetische Äquivalenzen (`LEAN_VERIFIED`)
1. **Volterra-Zustandsmatching (`TraceCriterion.lean`, `RHXiSeam.lean`):**
   $$\mathrm{RH} \iff \forall \alpha,\ 0 < \operatorname{Im}\alpha < \frac{1}{2} \implies D(\alpha) = u_-^\alpha(0) - u_+^\alpha(0) \neq 0.$$
2. **Lokale untere Schranke (`ConditionalConsumer.lean`):**
   `rightLocalFloor_iff_RH` — eine lokal endliche untere Schranke für $\operatorname{Re}(J'/J)$ neben möglichen Nullstellen ist äquivalent zu RH.
3. **Komplexe Volterra-Zerlegung (`DirectedCorrelationAndTorus.lean`):**
   Für $\alpha = \eta + i\beta$ und reellen geraden Kern $K_\Xi$:
   $$D(\eta + i\beta) = \int_0^\infty K_\Xi(x)\cos(\eta x)\cosh(\beta x)\,dx - i\int_0^\infty K_\Xi(x)\sin(\eta x)\sinh(\beta x)\,dx.$$
   Eine Off-Axis-Nullstelle erfordert das simultane Verschwinden beider reeller Integrale.
4. **Mod-9-Mertens-Äquivalenz (`ModularPhaseMod9.lean`):**
   Für $M(X) = \sum_{n \le X} \mu(n)$ und $A(X) = \sum_{n \le X,\, 3 \nmid n} \mu(n)$ gilt exakt $M(X) = A(X) - A(X/3)$ und $M(X) = O(X^\alpha) \iff A(X) = O(X^\alpha)$ für jedes $\alpha > 0$.
5. **Torus–Möbius–Fourier-Brücke (`TorusMoebiusMellin.lean`):**
   Für $K(y) = \sqrt{y}\,k(\log y)$ mit Fourier-Umkehr $k(v) = \frac{1}{2\pi}\int_{\mathbb{R}}\widehat{k}(t)e^{itv}\,dt$ und $S(X) := \sum_{a,b \le H}\frac{\mu(a)\mu(b)}{ab}K\!\left(\frac{ab}{X}\right)$, $B(X) := -S(X)$ gilt exakt ($-B(X) = S(X) = I(X)$, Gegenprobe $H=X=1, K(1)\neq 0$):
   $$-B(X) = S(X) = \sum_{a,b \le H}\frac{\mu(a)\mu(b)}{ab}K\!\left(\frac{ab}{X}\right) = \frac{1}{2\pi\sqrt{X}}\int_{\mathbb{R}} \widehat{k}(t)e^{-it\log X} M_H(t)^2\,dt =: I(X).$$
   Analog für den primorial-gesiebten Rechteckterm $F_1(Y; A, B)$ mit $\gcd(a,b) \mid P$.
6. **Gerichtete vs. ungerichtete Korrelation & Torus-Mittel (`DirectedCorrelationAndTorus.lean`):**
   - $M_H(t)M_H(-t) = \|M_H(t)\|^2$ (Quotientenfrequenzen $a/b$) vs. $M_H(t)^2 = \sum_{n \le H^2} \frac{c_H(n)}{\sqrt{n}}e^{it\log n}$ (Produktfrequenzen $ab$).
   - Polarisation: $\|M_H(t)\|^2 - \operatorname{Re}(M_H(t)^2) = 2(\operatorname{Im} M_H(t))^2 \ge 0$.
   - Auf dem vollen Primzahlphasentorus $\mathbb{T}^d$: $\int_{\mathbb{T}^d} P_H(\theta)^2\,d\theta = 1$, während $\int_{\mathbb{T}^d} |P_H(\theta)|^2\,d\theta = \sum_{n \le H} \frac{\mu(n)^2}{n}$.
7. **Off-Axis-Energiedetektor (`LandauMellinBridge.lean`, `DirectedCorrelationAndTorus.lean`):**
   Für $F_{\delta,\gamma}(u) = 4\cosh(\delta u)\cos(\gamma u)$ gilt auf der kritischen Geraden ($\delta = 0$) exakt $E_{0,\gamma}(U) = 8U + \frac{4\sin(2\gamma U)}{\gamma}$, dagegen für jedes $\delta > 0, \gamma > 0, U \ge 0$ exponentielles Wachstum:
   $$E_{\delta,\gamma}(U) \ge \left(\frac{1}{\delta} - \frac{1}{\sqrt{\delta^2+\gamma^2}}\right)e^{2\delta U} - \left(\frac{1}{\delta} + \frac{\delta}{\delta^2+\gamma^2}\right).$$

## 2. Verbleibender Engpass (`OPEN`)
Siehe [`RH_OPEN_OBLIGATIONS.md`](RH_OPEN_OBLIGATIONS.md): Unbedingter Beweis einer einseitigen oder zweiseitigen kritischen Schranke $X^{-1/2+\varepsilon}$ (z. B. $\operatorname{Re}\int \widehat{k}(t)e^{-it\log X}M_H(t)^2\,dt \le C_\varepsilon X^\varepsilon$ mit Consumer-Anschluss, oder $A(X) = O_\varepsilon(X^{1/2+\varepsilon})$, oder simultane Nichtverschwindung der beiden Volterra-Komponenten).
