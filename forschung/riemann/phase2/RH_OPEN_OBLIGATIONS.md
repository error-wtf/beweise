# Offene mathematische Verpflichtungen (Phase II)

## Zentraler gemeinsamer Engpass
Alle neun getrennt formulierten offenen Probleme der Vorgängerzyklen (Möbius-Grobskalenbudget, signierte Blockmittel, Haar-Brückenbudget, Primzahlkompensator, niederfrequente Korrelationen, Laguerre-Wachstumsbudget, Hankel-Chebyshev-Fenster, radiale spektrale Stabilität und komplexe Volterra-Separation) reduzieren auf **einen einzigen Typ von unbewiesener Aussage**:

> **Zentrale offene Verpflichtung (`UNCONDITIONAL_ONE_SIDED_ARITHMETIC_PRODUCER`):**  
> Beweise ohne Annahme von RH oder GRH eine subexponentielle / Potenz-Einsparung auf kritischer Skala $X^{1/2+\varepsilon}$ für die tatsächliche signierte Primzahl-/Möbius-Arithmetik — äquivalent in einer der folgenden Formen:
> 1. **Torus–Fourier-Form:** $\operatorname{Re} \int_{\mathbb{R}} \widehat{k}(t) e^{-it\log X} M_H(t)^2\,dt \le C_\varepsilon X^\varepsilon$ (mit Anschluss an den Row-$a=1$-/Mellin-Consumer, nicht nur als einseitige Boxschranke ohne Transfer).
> 2. **Mod-9-Mertens-Form:** $A(X) = \sum_{n \le X,\, 3 \nmid n} \mu(n) = O_\varepsilon(X^{1/2+\varepsilon})$ (via `ModularPhaseMod9.mertens_O_iff_principal_O` formal äquivalent zu $M(X) = O_\varepsilon(X^{1/2+\varepsilon})$).
> 3. **Volterra-Separation:** Für alle $\alpha = \eta + i\beta$ mit $0 < \beta < 1/2$ verschwinden $\int_0^\infty K_\Xi(x)\cos(\eta x)\cosh(\beta x)\,dx$ und $\int_0^\infty K_\Xi(x)\sin(\eta x)\sinh(\beta x)\,dx$ nicht gleichzeitig.
> 4. **Laguerre-/Hankel-Form:** Subexponentielle einseitige Schranke für `LAGUERRE-ONE-SIDED` / `FREQ-PRODUCER` oder ein vollständiger arithmetischer Off-Axis-Ausschluss ohne Annahme einer maximal rechts liegenden Nullstelle.

## Weitere offene technische Brücken (sekundär gegenüber dem Hauptengpass)
- **Mellin-Poltransfer in Lean:** Formalisierung des meromorphen Poltransfers über $\operatorname{Re}(s) = 1$ hinaus (der Euler-Bereich $\operatorname{Re}(s) > 1$ ist in `MellinFull.lean` und `LandauMellinBridge.lean` formalisiert).
- **Transfer von 1D-Torus-Bahn zu Torus-Haar-Mittel:** Quantitative Kontrolle der Nahfrequenzen $\log(n+1) - \log n \sim 1/n$ entlang $t \mapsto (e^{it\log p})_{p \le H}$ (in `DirectedCorrelationAndTorus.lean` ist gezeigt, dass das volle Torus-Haar-Mittel $\int_{\mathbb{T}^d} P_H(\theta)^2\,d\theta = 1$ beträgt, was wegen der 1D-Bahn-Korrelationen nicht automatisch für das gewichtete $t$-Integral gilt).
