# Haar–Möbius: Zwischenbericht zum arithmetischen Producer

Stand dieses Zyklus: RH OPEN. Die endliche Haar-Zerlegung ist bewiesen, die groben Haar-Energien nicht. Die Arbeit verwendet keine Fits, keine RH- oder Zufallsmodell-Annahme und keine Glättung als Ersatz für den arithmetischen Beweis.

## H1 — Dreiecksform und vollständiges Parseval

Setze S(m)=Σ_{1≤n≤m} μ(n)/n und τ_(a,h)(u)=max(0,min(u−a,a+2h−u)). Im Block [a,a+2h) ist D der Summenunterschied der beiden Hälften, geteilt durch √(2h). Schreibe S(a+i)=S(a)+Σ_{r=1}^i μ(a+r)/(a+r). Die Konstante S(a) verschwindet. Für 1≤r≤h kommt der Zuwachs h−r-mal links und h-mal rechts vor, für h<r<2h dagegen nur 2h−r-mal rechts. Somit D=−T/√(2h), wobei

    T(a,h) = Σ_{a<n<a+2h} τ_(a,h)(n) μ(n)/n.

Das Lean-Modul beweist dieselbe Formel unabhängig über endliche Summation durch Teile: die diskrete Ableitung der bei beiden Enden null werdenden Dreiecksfunktion ist +1 links, −1 rechts. `moebiusPrefix` ist dort die konkrete Möbiussumme, mit n=i+1 im `Finset.range`. Für X=2^k bilden die konstant normierte Funktion und die Haar-Funktionen über alle inneren Knoten des binären Blockbaums eine Basis. Disjunkte Träger sind orthogonal, in einem echt enthaltenen Block ist die größere Haar-Funktion konstant und die kleinere hat Summe null. Die Identität lautet

    E(X)=X·S̄_X² + Σ_{h=1,2,4,…,X/2} Σ_{a=X,X+2h,…,2X−2h} D(a,h)².

Lean `parseval` beweist den gesamten binären Baum (einschließlich des leeren Detailterms bei X=1), indem es pro Knoten die beiden normierten Konstanten in gemeinsame Konstante und Differenz zerlegt. Es wird keine unendliche Haar-Basis vorausgesetzt. Für L=2^floor(k/2) sind genau die Details mit 2h≤L die Varianz innerhalb der disjunkten Blöcke der Länge L. `MOEBIUS_SQUAREFREE_FLUCTUATION.md` §SBF-02 liefert für ihre gesamte Energie limsup ≤1/(12ζ(2)); der CRT-Periodenparameter bleibt im ersten Grenzübergang fest. Das betrifft weder den DC-Anteil noch die groben Skalen.

## H2 — Benachbarte Schalen: zwei gleich lange Haar-Differenzen, nicht eine

Schreibe A, B, C für die Mittel der drei X-langen Abschnitte [X,2X), [2X,3X), [3X,4X). Dann S̄_X=A und S̄_(2X)=(B+C)/2. Also exakt

    S̄_X−S̄_(2X) = (A−B)+(B−C)/2
                 = sqrt(2/X)·(D(X,X)+D(2X,X)/2).

Der erste Haar-Träger ist [X,3X), der zweite [2X,4X); sie überlappen. Zwischen den beiden Summanden dieser Formel wird keine Orthogonalität behauptet. Ein einziger balancierter Koeffizient wäre falsch. Ein Sprung nur im dritten Abschnitt liefert A=B=0, C=1, also −1/2 statt null. Der Faktor bzw. die fehlende zweite Differenz wird auch bei echten Möbius-Daten getestet. Die Normierung und die endliche Teleskopsumme sind in Lean bewiesen.

Die Landau-Form des klassischen Primzahlsatzes liefert S(x)→0.[1] Folglich S̄_(2^jX)→0: alle Summanden des jeweiligen Mittels liegen in demselben gegen null konvergierenden Schwanz. Die endliche Teleskopsumme S̄_X−S̄_(2^NX) hat damit den behaupteten Grenzwert. Das beweist zunächst keine absolute Konvergenz. Als bedingter Consumer: Falls für jedes δ>0 und alle dyadischen X beide Brückenkoeffizienten |D(X,X)|+|D(2X,X)|≪_δ X^δ sind, dann ist für 0<δ<1/2 die Reihe der Differenzen geometrisch absolut summierbar und X S̄_X²≪_δ X^(2δ). Falls zusätzlich jede grobe Stufe gemeinsam ≪_η X^η beschränkt ist, mit von h unabhängigem Konstantenfaktor, summieren sich O(log X) Stufen zu ≪_ε X^ε durch Wahl von η<ε und 2δ≤ε. Das Feinskalenbudget oben ist O(1). Dieser Schluss benutzt den bestehenden `DYADIC-ENERGY-CONSUMER`; er liefert keine seiner arithmetischen Eingaben. Der Grenzübergang und die asymptotische bedingte Komposition sind hier analytisch, nicht als Lean-Sätze formalisiert.

## H3 — Die Diagonale kostet über ALLE inneren Skalen O(1)

Beim Quadrat eines einzelnen D entstehen Paare von Zuwächsen im selben Haar-Block. Orthogonalität eliminiert keine dieser inneren Kreuzprodukte. Die Diagonale jedoch lässt sich insgesamt abtrennen. Für eine Stufe mit halber Blocklänge h gibt es X/(2h) Blöcke; in allen ist n≥X. Weil μ²≤1 und Σ_{r=1}^{2h−1} τ² = (2h³+h)/3, hat die Diagonale dieser Stufe die obere Schranke

    [X/(2h)]·[(2h³+h)/(6h X²)] = (2h+1/h)/(12X) ≤ h/(4X).

Über die dyadischen h<X ist ihre Summe <1/4. Auch die Diagonale der zwei einzelnen Brückentente ist O(1), da a≥X und h=X. Damit genügt für die grobe Stufe eine obere Schranke für den **vorzeichenbehafteten** Off-Diagonalterm, nicht die quadratische Norm irgendeines unsignierten Modells. Die PSD-Eigenschaft der vollständigen Energie rechtfertigt nicht, den Off-Diagonalterm zu streichen. Sein Vorzeichen kann selbst bei echten Möbius-Daten wechseln. Der skalengemittelte Korrelationskern wird durch ganze Perioden (oder die üblichen ungewichteten Verschiebungskorrelationen) nicht ersetzt: er enthält die exakte Blockgrenze und das Produkt zweier Dreiecksgewichte.

Explizit ist der Off-Diagonalterm der Stufe, nach Verschiebung ℓ gruppiert,

    (1/h) Σ_a Σ_{ℓ=1}^{2h−2} Σ_{r=1}^{2h−1−ℓ}
      τ_(a,h)(a+r) τ_(a,h)(a+r+ℓ) μ(a+r) μ(a+r+ℓ)/[(a+r)(a+r+ℓ)].

Der Faktor 1/h ist das Paargewicht für r<s nach der Normierung 1/(2h). Die GPU misst den gesamten Ausdruck indirekt als Energie minus Diagonale; ihre zusätzlich ausgegebenen ungewichteten Lag-Summen sind nicht dessen Ersatz.

## H4 — Unbedingte Auslöschung in einem wachsenden echten Primfaktor-Sektor

Dies ist eine Abschätzung eines konkret angegebenen Teilsektors des groben Summenterms, keine neue RH-Äquivalenz. Fixiere 0<α<1/2, Y=floor(X^α), X≤a<a+2h≤4X. Schneide aus T genau die ganzen n=dp mit p prim und 1≤d≤Y aus. Weil p=n/d≥X/Y>Y, ist p der größte Primfaktor, p∤d, die Zerlegung eindeutig und μ(dp)=−μ(d), auch wenn d nicht quadratfrei ist. Das formale Modul prüft Vorzeichen und Eindeutigkeit. Die verbleibenden Zahlen sind genau diejenigen mit n/P⁺(n)>Y, nicht pauschal alle Komposita. Für diesen Sektor ist unbedingterweise

    T_small(a,h;Y) = + ∫_a^(a+2h) τ_(a,h)(u) / [u log²u] du
                     + O_α(h²/(X log³X) + h log(2X) exp(−c_α sqrt(log X))).

Der Hauptterm ist positiv, obwohl die Primzahlen allein einen negativen Term der größeren Ordnung h²/(X log X) liefern. Der Übergang funktioniert wie folgt.

1. Gruppiere exakt nach d; das innere Gewicht in der Primvariablen v ist W_d(v)=τ(dv)/(dv). Es verschwindet an beiden Enden und steigt bis (a+h)/d monoton, fällt danach monoton. Seine gesamte Variation ist 2h/(a+h)≤2h/X. Der klassische Primzahlsatz mit Fehler π(v)−Li(v)=O(v exp(−c√log v)) ist uniform anwendbar, weil X/d≤v≤4X/d und d≤Y.[2] Stieltjes-Integration durch Teile ersetzt in jeder dieser inneren Summen dπ(v) durch dv/log v mit Fehler O((h/d) exp(−c_α√log X)). Nach u=dv, unter Beibehaltung der Möbiusvorzeichen, ist der resultierende Hauptausdruck −∫(τ(u)/u) K_Y(u)du, wobei K_Y(u)=Σ_{d≤Y} μ(d)/[d log(u/d)]. Der gesamte Fehler kostet höchstens einen harmonischen Faktor 1+log Y.
2. Diskrete Abel-Summation, einschließlich des oberen Randterms, gibt K_Y(u)=S(Y)/log(u/Y)−∫_1^Y S(v)/[v log²(u/v)]dv. Die Ableitung des Gewichts ist positiv. Aus dem klassischen unbedingten Mertens-Bound M(t)=O_A(t/log^A t)[3] folgt mittels partieller Summation und S(∞)=0 die Abschätzung S(v)=O_B(log^(-B)(2v)) für jedes feste B. Insbesondere sind ∫ |S(v)|dv/v und das mit zusätzlichem log v gewichtete Integral endlich.
3. Der genaue Moment ∫_1^∞ S(v)dv/v=1 folgt ohne RH: für η>0 ist durch absolut zulässiges Integrieren ∫_1^∞ S(v)v^(−1−η)dv=1/[ηζ(1+η)]. Dominierte Konvergenz und das Residuum 1 bei s=1 geben den Wert. Alternativer Kontrolleinsatz für das Vorzeichen: K ist Randwert **minus** dieses Moments geteilt durch log²u; die äußere Multiplikativitätsformel trägt noch ein Minus. Da log v≤α log u, verursacht das Ersetzen von 1/log²(u/v) durch 1/log²u höchstens O_α(log v/log³u); der integrable Moment und die schnell fallenden Tails ergeben K_Y(u)=−1/log²u+O_α(log^(-3)X) gleichmäßig für u∈[X,4X]. Integration mit ∫τ(u)du=h² liefert die Aussage.

Unabhängige Kontrolle der Konstante 1 ohne ζ-Residuum: Die Teileridentität ergibt exakt Σ_(d≤x) μ(d) H_floor(x/d)/d=1, weil der Koeffizient von 1/n gleich Σ_(d|n) μ(d) ist. Schreibe H_floor(v)=log v+γ+e(v), e(v)=O(1/v). Der Log-Term ist ∫₁ˣ S(v)dv/v, der konstante Term γ S(x)→0. Der e-Term über d≤εx ist O(ε). Über εx<d≤x ist er x⁻¹ Σ μ(d)·e(1/(d/x))/(d/x). Auf [ε,1] ist die Gewichtsfunktion von beschränkter Variation (endlich viele Sprünge, dazwischen glatt). Partielle Summation und M(t)=o(t) machen diesen Teil o_ε(1). Erst x→∞, dann ε↓0: Der Moment ist 1. Diese zweite Rechnung ersetzt nicht den quantitativen Mertens-Bound, der für den Fehler in Schritt 3 weiterhin benutzt wird.

Für feste η₀>0 und h≥η₀X ist dies eine Asymptotik: T_small ist positiv in Ordnung h²/(X log²X). Der Primzahlanteil alleine ist negativ in Ordnung h²/(X log X), wie die d=1-Formel belegt. Und T_full=O_B(h/log^B X), direkt durch den Summenunterschied der zwei Hälften und den unbedingten S-Bound. Somit hat der **ergänzende** Sektor n/P⁺(n)>Y auf diesen Makroblöcken den entgegengesetzten Hauptterm −∫ τ(u)/(u log²u)du mit Fehler O_α,η₀(h²/(X log³X)). Die zwei Sektoren einzeln können also nicht auf die RH-Zielgröße geschätzt werden: ihr normalisierter Hauptterm auf Makroblöcken wächst wie √X/log²X. Das widerlegt eine getrennte Abschätzung auf RH-Skala und motiviert eine kompensierte gemeinsame Form. Der quantitative Rest nach Kompensation und die mittleren Skalen bleiben offen. Die analytische Fehlerasymptotik ist nicht im Lean-Modul formalisiert. Ausgewählte endliche Kontrollen bestätigen die exakte Gruppierung, nicht die Asymptotik.

Setzt man I=∫τ(u)/(u log²u)du, lässt sich die Konsequenz auf diesen Makroblöcken direkt im Quadrat beziffern: T_small²+T_rest²=2I²+O_α,η₀(I²/log X), während 2T_small T_rest=−2I²+O_α,η₀(I²/log X). Nach Division durch 2h sind diese entgegengesetzten Beiträge jeweils von der Ordnung X/log⁴X. Das Vorzeichen gilt für hinreichend große Makroblöcke, nicht für alle Stufen. Das gemeinsame, für den Producer entscheidende Residuum auf subpolynomialer Energieskala ist damit nicht abgeschätzt.

## H5 — Wiederaufnahme und Grenzen

Die bisherige Vorgehensweise „Diagonale plus separate absolute Schranken der Primfaktor-Sektoren“ ist für die groben Makroblöcke unzureichend. Nächster Angriff: exakt kompensierte Sektoren (den ausgewiesenen gemeinsamen log⁻²-Hauptterm **vor** Betragsbildung subtrahieren), dann die tatsächlich vorzeichenbehafteten inneren Kreuzprodukte gemeinsam auf der physischen Fensterlänge kontrollieren. Für die zwei Brückentente denselben Kompensator und die korrekten verschobenen Träger prüfen. Kein Transfer eines vollständigen Periodenmittels, kein behauptetes neues RH-äquivalentes Resultat, keine Prioritätsbehauptung in der Fachliteratur. Der vorhandene Prime-Compensator-Track bleibt separat offen.

## Sources

[1] Terence Tao (2010), A remark on partial sums involving the Möbius function, (1.1). https://doi.org/10.1017/S0004972709000884
[2] D. A. Goldston, Notes on Pair Correlation of Zeros and Prime Numbers, (2.6)–(2.8). https://arxiv.org/html/math/0412313v1
[3] Ethan Simpson Lee and Nicol Leong, New explicit bounds for Mertens function and the reciprocal of the Riemann zeta-function, Introduction (1), Theorem 1.1. https://arxiv.org/pdf/2208.06141v4
