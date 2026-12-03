# Xi-Momente und relative Normalisierung: analytische Teilabnahme

## C: alle Ordnungen, auf dem tatsächlichen Kern

Die Quellidentität in `RiemannXiKernel.xi_fourier_kernel` verwendet t=e^x und `kernel x = exp(x/2) • thetaSeries (exp x)`. Damit liefert J(s)=D((s−1/2)/i) das Gewicht exp((s−1/2)x), ohne zusätzlichen Faktor. `ThetaMellinConvergence.thetaSeries_mellinConvergent` gibt absolute Integrabilität für jedes komplexe s; nach t=e^x also auch für jeden reellen Tilt. Für jede kompakte Menge s, |Re(s−1/2)|≤A, gilt für jedes feste n≥0 und jedes δ>0:

    |x|^n |exp((s−1/2)x) K(x)| ≤ C_(n,δ) (exp((A+δ)x)+exp(−(A+δ)x)) |K(x)|.

Dies folgt aus |x|^n≤n! δ^(−n) exp(δ|x|). Die rechte Seite ist wegen der zwei reellen Tilt-Integrale integrierbar. Dieselbe Konstruktion mit n+1 und leicht vergrößertem A beherrscht Differenzenquotienten auf einer Umgebung. Induktion über n und dominierte Konvergenz ergeben sämtliche Ableitungen mit dem Faktor x^n unter dem Integral, lokal gleichmäßig, und damit die ganze Fortsetzung. Substitution x↦−x liefert J^(n)(1−s)=(−1)^n J^(n)(s); insbesondere verschwinden ungerade zentrale Momente. Das ist eine analytische Herleitung; `JumpMoment.derivative` ist für n=1 erneut kernelgeprüft, die höhere Induktion nicht in Lean.

Für reelles σ ist J(σ)>0 aus der strikten reellen Positivität von K. Normiertes Maß: dμ_σ=e^((σ−1/2)x)K(x)dx/J(σ). Dessen charakteristische Funktion ist J(σ+it)/J(σ), nicht das Euler-vertikale R. Strikte Hankel-Positivität folgt durch Integration eines nichtnullen Polynoms im Quadrat gegen μ_σ; sie gilt zugleich für G1 und X1. Keine Nullstellenfolgerung daraus. Ein formal nachgewiesener Xi-spezifischer allordentlicher Verschärfungssatz fehlt.

## E: welche Information die Normalisierung tatsächlich liefert

Für 1/2<σ<1 und feste σ₀>1 setze s=σ+it und s₀=σ₀+it. Mit `JumpPrimes.arch` ist

    J(s)/J(s₀) = [arch(s)/arch(s₀)] [ζ(s)/ζ(s₀)].

Der Nenner ist nicht null; die Identität für den Zähler verwendet `mellinExtension_eq_zeta` bei Re(s)>0, s≠1 (kein Eulerprodukt für den Zähler). Die Gammafaktoren haben keine Nullstellen, und s(s−1), s₀(s₀−1) sind auf diesen Geraden nicht null. Das Entfernen des expliziten archimedischen Terms behält jedes relevante Nullstellenproblem exakt und teilt hier nicht durch ζ(s). Aus der vertikalen Stirling-Asymptotik ergibt sich für |t|→∞, bei σ in einer kompakten Teilmenge des Halbstreifens, |arch(s)/arch(s₀)| ∼ (|t|/2)^((σ−σ₀)/2) π^((σ₀−σ)/2); der gemeinsame exponentielle Abfall fällt weg. Die Phase bleibt im komplexen Quotienten erhalten, daraus folgt keine untere Schranke. Das Gegenmodell X1 behält eine nullstellenfreie Euler-Referenzgerade und hat trotzdem kritische Off-Axis-Nullstellen.

## F: Ausschluss einer Universal-Konstruktion

Eine Selbstadjungiertheits-/Spektralidentifikation, die alle komplexen Transformationsnullstellen erfasst und nur die gemeinsamen Prämissen aus G1 bzw. X1 benötigt, ist unmöglich: die jeweiligen gespeicherten Off-Axis-Nullstellen würden ein nichtreelles Spektrum erzwingen. Das trifft nicht jede Xi-spezifische Konstruktion; dafür wäre ein zusätzlicher Input nötig. Keine spektrale Identifikation beansprucht.
