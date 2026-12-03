# Mellin-zu-Volterra-Brücke, unabhängig hergeleitet

Status: klassische Formel, hier unabhängig hergeleitet und gegen Rubinstein §II.1 (II.1) abgeglichen. `LEAN/MellinRamp.lean` beweist das Einzelintegral. `LEAN/MellinPrime.lean` beweist die absolute Summierbarkeit der L¹-Normen, die Vertauschung und die Identifikation des Primzahlteils mit `JumpLog` (mit Re(s)>1 und J(s)≠0). `LEAN/MellinFull.lean` schließt mit beiden Korrekturtermen und nachgeprüften Axiomen die volle korrigierte Integralidentität auf Re(s)>1. Der meromorphe Poltransfer bleibt analytisch. Kein RH-Beweis.

## Definitionen und Konvergenz

Für x≥1 setze R_n(x)=(x/n−1)_+, S(x)=Σ_{n≥1} Λ(n)R_n(x) und P(x)=S(x)−x log x+(1+γ)x. Die Summe bei festem x ist endlich (der Term n=x ist null). Alle komplexen Potenzen positiver x benutzen den reellen Logarithmus. Sei σ=Re s>1.

Einsetzen auf (n,∞) und Integration beider Potenzen (sie sind einzeln absolut integrierbar) ergibt

    ∫₁^∞ R_n(x)x^(−s−1) dx
      = n^(−s)[1/(s−1)−1/s] = n^(−s)/[s(s−1)].

Für die Summe der Absolutintegrale verwendet man Λ(n)≥0 und |x^(−s−1)|=x^(−σ−1). Tonelli liefert den totalen Wert Σ Λ(n)n^(−σ)/[σ(σ−1)]<∞: Λ(n)≤log n und Σ log(n)n^(−σ) konvergiert. Damit sind S·x^(−s−1) absolut integrierbar und Fubini/termweise Integration zulässig. Keine Grenzübertragung in den kritischen Streifen.

Mit x=e^u sind die beiden Korrekturwerte ∫₀^∞ u e^(-(s−1)u)du=1/(s−1)² und ∫₀^∞ e^(-(s−1)u)du=1/(s−1). Die Randterme verschwinden für σ>1; den ersten integriert man partiell. Damit folgt mit der absolut konvergenten von-Mangoldt-Reihe −ζ′/ζ:

    M_P(s) := ∫₁^∞ P(x)x^(−s−1)dx
      = −ζ′(s)/[s(s−1)ζ(s)] − 1/(s−1)² + (1+γ)/(s−1).

Definiere A(s)=1/s+1/(s−1)−log(π)/2+ψ(s/2)/2. `JumpLog.expanded` gibt dort J′/J=A−Σ Λ(n)n^(−s), mit explizitem J≠0. Zusammensetzen liefert

    M_P(s) = [A(s)−J′(s)/J(s)]/[s(s−1)] − 1/(s−1)² + (1+γ)/(s−1).

Die rechte Seite definiert die meromorphe Fortsetzung, nicht notwendigerweise ein Integral mit ursprünglicher Konvergenz im Streifen. Bei s=1 ist sie hebbar: −ζ′/ζ=1/(s−1)−γ+O(s−1), und Division durch s(s−1) ergibt 1/(s−1)²−(1+γ)/(s−1)+O(1). Hat J bei ρ im offenen kritischen Streifen eine Nullstelle der Ordnung m>0, ist A dort holomorph, ρ(ρ−1)≠0 und M_P hat einen einfachen Pol mit Residuum −m/[ρ(ρ−1)]≠0. Keine Aussage über die Lage solcher Pole wird vorausgesetzt.

## Producer / Consumer

Rubinsteins Arbeitsentwurf V2, II.1: für festes 0<θ<1 und beliebig große Y muss P(x)≤x^θ für *jedes reelle x* in [Y,Y^(3/2)] gelten. Dann keine ζ-Nullstelle mit Re s>θ. Äquivalente Zielform für das Einschließen: für jedes 0<ε<1/2 existiert C_ε und eine unbeschränkte Familie solcher Y mit P(x)≤C_ε x^(1/2+ε) auf jedem ganzen Fenster; für einen hypothetischen Pol rechts der Achse wählt man θ strikt zwischen 1/2+ε und seiner Realteilkoordinate und absorbiert C_ε für große Y. Keine gleichzeitigen Fenster für alle ε gefordert.

Mechanismus in II.1: x=e^u, normierte Ableitungen gewichten mit u^j exp(−σu)/j! und die Chebyshev-Grobschranke mit u^j exp(−(σ−2)u)/j!. Für j≈(5/4)(σ−2)log Y liegt deren Maximum fensterzentriert. Der Schwanzverlust ist exponentiell in j; der einseitige Mittelwert kontrolliert |A_j(σ+it)|+A_j(σ) via |g|+g=2g_+. Ein geeignetes komplexes Zentrum hat einen eindeutigen nächsten Pol näher als jeder Pol am reellen Zentrum; dessen nicht verschwindendes Residuum widerspricht für unbeschränkt große j der obigen Kontrolle. Belegte Lesung der Literaturroute, keine erneute formale Abnahme des ganzen Kriteriums. Der offene unabhängige Producer ist die einseitige Fensterabschätzung, nicht die logische Weitergabe an RH.

Quellen: `/home/error/beweise/Master-V1.L18crv8C/paper.txt:1612–1687` (II.1), `:1938–1978` ((M), zitiert/bedingt); `JumpLog.lean:9–10` und `JumpPrimes.lean:19–26` der in `PROOF_GRAPH.json` dokumentierten Quellstände. Eine eigenständig hergeleitete Variante mit Gamma-Gewichtung und einer schwächeren Fensterannahme steht in `MATHEMATICAL_METHODS/GAMMA_WINDOW.md`.
