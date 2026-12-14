# Minimaler tragfähiger Beweiskern (Phase II)

Die kürzeste derzeit formal gesicherte Reduktionskette besteht aus **vier Bausteinen**:

1. **Geometrisch-analytisches Kriterium (`TraceCriterion.lean`):**  
   $\mathrm{RH} \iff \forall \alpha,\ 0 < \operatorname{Im}\alpha < \frac{1}{2} \implies D(\alpha) \neq 0$.
2. **Arithmetisch-analytische Fourier-Brücke (`TorusMoebiusMellin.lean`, `DirectedCorrelationAndTorus.lean`):**  
   $-B(X) = \frac{1}{2\pi\sqrt{X}} \int_{\mathbb{R}} \widehat{k}(t) e^{-it\log X} M_H(t)^2\,dt$ mit $M_H(t)^2 = \sum_{n=1}^{H^2} \frac{c_H(n)}{\sqrt{n}}e^{it\log n}$, wobei $c_H(n) = (\mu*\mu)(n)$ für $n \le H$ und $p^3 \mid n \implies c_H(n) = 0$.
3. **Mod-9-Mertens-Reduktion (`ModularPhaseMod9.lean`):**  
   $M(X) = A(X) - A(X/3)$ und $M(X) = O_\varepsilon(X^{1/2+\varepsilon}) \iff A(X) = O_\varepsilon(X^{1/2+\varepsilon})$.
4. **Off-Axis-Energiedetektor (`LandauMellinBridge.lean`, `DirectedCorrelationAndTorus.lean`):**  
   Exponentielle Trennung von $\delta > 0$ gegenüber linearem $8U + O(1/\gamma)$ bei $\delta = 0$.

**Offener Kern:** Ein unabhängiger arithmetischer Beweis für die kritische $X^\varepsilon$-Kontrolle des Integrals in (2) oder der Summe $A(X)$ in (3) — oder der direkte Ausschluss von $D(\eta+i\beta)=0$ für $0 < \beta < 1/2$ in (1).
