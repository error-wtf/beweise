# B11–B12 · Primfaktorsektoren und der signierte Rest

Forschungsprogramm von Carmen Casu und Lino Casu. Der Ansatz verbindet Carmens Arbeit zu Euler und Richtungsabhängigkeit mit der gemeinsamen Untersuchung der Primzahlphasen. Diese Zuordnung folgt der [Provenienzdokumentation](../../PROVENANCE_AND_AUTHORSHIP.md). Eine Priorität gegenüber der gesamten Literatur ist damit nicht belegt.

**Ergebnis.** Die beiden Sektoren haben entgegengesetzte Hauptterme. Ein gemeinsamer, expliziter Integralterm approximiert ihre signierte Momentenentwicklung bis zur Ordnung ⌊log(X)/2⌋ mit Fehler O(X⁻¹ᐟ²). Der Übergang von diesem Integral zu den arithmetischen Sektoren bleibt offen. Insbesondere gibt es hier keinen eigenständigen RH-Beweis.

Die Abschnitte 1–5 und 7 sind analytische Herleitungen. Der genaue, kleinere Lean-Umfang steht in §6.

## 1 · Exakter Schnitt

Setze R=5/4, a=log(R)/4, φ als Faltung von vier Kopien von 1_[0,a], W(v)=φ′(log v). W ist C¹ mit Träger in [1,R]. Für X>0 sei

    T(X) = Σ μ(n) W(n/X)/n,   D_p f(X) = f(X/p),   E_p = I − D_p/p.

Sei G_y dieselbe Summe eingeschränkt auf Zahlen ohne Primteiler ≤y. Jede quadratfreie Zahl zerfällt eindeutig in einen Teiler des Produkts der Primzahlen ≤y und einen dazu teilerfremden Rest ohne solche Primteiler. Expansion nach Teilmengen liefert T=(∏_{p≤y} E_p)G_y. Die Operatoren kommutieren. Für f(X)=X^λ ist der Eigenwert des Produkts ∏(1−p^(−1−λ)).

Der kleine Sektor S_y entsteht durch dasselbe Produkt auf W(1/X), einschließlich n=1. Daher gilt S_p−S_{p⁻}=−S_{p⁻}(X/p)/p. Für y=√(RX) hat jedes n≤RX mit Primteiler p>y genau einen solchen Faktor, mit Vielfachheit eins. Sein Kofaktor m ist kleiner als y. Somit

    T = S_y + L_y,    L_y = −Σ_{y<p≤RX} T(X/p)/p.

Eine Verschiebung des Schnitts nach rechts über k Primzahlen ändert jeden Sektor um höchstens k‖T‖∞/y, mit exakt entgegengesetzten Vorzeichen. T ist beschränkt, denn die Summe der 1/n über [X,RX] ist gleichmäßig beschränkt. Für k≤X^ε erreicht diese lokale Änderung die Potenzskala. Der Ausgangswert des Sektors wird dadurch nicht kontrolliert.

## 2 · Klassische Eingaben und Vorzeichen

Wir verwenden den bewiesenen [Primzahlsatz mit Fehlerglied](https://arxiv.org/abs/2204.01980) und die [unbedingte Mertens-Schranke](https://arxiv.org/abs/2208.06141). Partielle Summation gegen W(u/X)/u mit Ableitung O_W(X⁻²) liefert T(X)≪exp(−c√log X) für X≥2, mit c>0. Außerdem ist XT′(X) gleichmäßig beschränkt, unmittelbar aus der endlichen Summe.

Schreibe ℓ=log X, d=log R, b=(ℓ−d)/2, U(t)=T(exp t). Für große X gilt

    L_y = −I + E,   I = ∫_{−d}^b U(t)/(ℓ−t) dt,
    E = I − Σ_{y<p≤RX} T(X/p)/p = O(exp(−c₂√ℓ)).

Denn die Ableitung von T(X/u)/u ist O(u⁻²). Integration gegen d(π−li) kostet neben den Endpunkten höchstens eine Konstante mal ∫_y^{RX} exp(−c√log u) du/u. Der Faktor O(ℓ) wird durch Verkleinerung von c absorbiert. Im Hauptintegral setzt man t=log(X/u).

## 3 · Zwei verschiedene Momentenschranken

Seien J_j=∫_{−d}^∞ U(t)t^j dt und A_j das Integral des Betrags. Für t≥0 gilt |U(t)|≤C exp(−c√t). Die Substitution u=c√t und das kompakte Intervall ergeben

    A_j ≤ d ‖U‖∞ d^j + 2C(2j+1)!/c^(2j+2) ≤ C₀ B^j (2j+1)!.

Für Re z>0 erlaubt absolute Konvergenz Integration gliedweise. Mit v=n/X und partieller Integration im Fenster erhält man

    M(z)=∫ U(t)e^(−zt)dt = −z V(z)^4/ζ(1+z),   V(z)=∫₀ᵃ e^(zu)du.

Alle Ableitungen am Ursprung folgen durch Grenzübergang von rechts mit Majorante A_j (auf dem kompakten negativen Stück zusätzlich e^d). Das Integral wird nicht für negative Realteile vorausgesetzt. Aus 1/ζ(1+z)=z−γz²+O(z³) folgen

    J_j=(−1)^j M^(j)(0),    J₀=J₁=0,    J₂=−2a⁴,    J₃=−6a⁴(γ−2a).

**Expliziter Radius.** Die [Trapezformel aus V5](../rh-green-v5/ArithmeticThetaSeparation.lean) für N=1 gibt h(z)=zζ(1+z)=1+z/2+zE₁. Für |z|≤r=4/5 gilt |E₁|≤(1+r)(2+r)/(8(2−r))=21/40, also |h|≥9/50, mit h(0)=1. Damit ist M=−z²V⁴/h in einer Umgebung der abgeschlossenen Scheibe holomorph. Cauchy liefert

    |J_j| ≤ K j! r^(−j),    K=(50/9)r² a⁴ exp(4ar).

Das sind obere Schranken, keine Behauptung über die tatsächliche Wachstumsordnung.

## 4 · Mitwachsende Ordnung

Definiere P_n=Σ_{0≤j<n} J_j/ℓ^(j+1). Im Fenster ist der exakte geometrische Rest tⁿ/(ℓⁿ(ℓ−t)). Außerhalb gilt t≥ℓ/3 sobald ℓ≥3d. Jeder Summand des Polynoms ist dann höchstens 3^(n−j)tⁿ/ℓ^(n+1). Also

    |L_y+P_n| ≤ |E| + [2 + 3(3ⁿ−1)/2] A_n/ℓ^(n+1).

Dies entspricht n=N+1 im Auftrag. Für n=4 folgt L_y=2a⁴/ℓ³+6a⁴(γ−2a)/ℓ⁴+O(ℓ⁻⁵), S_y hat die umgekehrten Vorzeichen. Für die Majorante (3B)^n(2n+1)!/ℓ^(n+1) beträgt der Quotient aufeinanderfolgender Terme 3B(2n+3)(2n+2)/ℓ. Das Minimum liegt bei n=√(ℓ/(12B))+O(1). Bis zur halben optimalen Ordnung ist der Quotient für große ℓ kleiner als 1/2. Dies beweist die Skala exp(−c₃√ℓ) ohne Anpassung an Messwerte.

## 5 · Signierter Vergleich bis zur Potenzskala

Setze H=∫₀¹ exp(−ℓs) M(−s) ds mit analytischer Fortsetzung. Auf (0,1) ist ζ(1−s)<0 nach der alternierenden Eta-Reihe, am rechten Ende ζ(0)=−1/2. Somit ist M(−s) auf [0,1] beschränkt. Für n=⌊ℓ/2⌋ gilt

    H = P_n + O(X^(−3/5)).

Beweis. Teile bei q=3/5. Auf [0,q] beträgt der Taylorrest höchstens K(s/r)^n/(1−q/r). Sein Integral ist höchstens 4K n!/(rⁿℓ^(n+1)). Mit Stirling ist der exponentielle Abfall (1+log(8/5))/2 > 3/5. Das Integral von M auf [q,1] kostet O(exp(−qℓ)/ℓ). Für die fehlenden Polynomanteile auf [q,∞) gilt s^j≤q^j exp(j(s−q)/q). Wegen j<n ist ℓ−j/q≥ℓ/6. Summieren mit |J_j|/j!≤K/r^j kostet höchstens 24K exp(−qℓ)/ℓ. Die vollständigen Monomintegrale liefern genau P_n.

**Wo die Information fehlt.** Definiere F_b(s)=∫_{−d}^b U(t)e^(st)dt. Die Identität 1/v=∫₀¹e^(−sv)ds+e^(−v)/v für v>0 gibt

    L_y + P_n = E + ∫₀¹ e^(−ℓs)[M(−s)−F_b(s)] ds + O(X^(−1/2)/ℓ).

Denn der ausgelassene Term ist höchstens ‖U‖∞ exp(b−ℓ)/(ℓ−b). F_b ist ein endliches Integral. Die Differenz in eckigen Klammern darf für s>0 nicht durch einen unbewiesenen konvergenten Schwanz ersetzt werden. Der signierte Vergleich hat einen kleinen Fehler, während der Primzahlfehler E und diese Differenz zusammen mit S_y−P_n weiter zu kontrollieren sind. Die Summe (S_y−P_n)+(L_y+P_n) ist für jedes n exakt T. Eine bloße Ordnungswahl verbessert sie nicht. Die benötigte einseitige Schranke T≥−C_ε X^(−1/2+ε) bleibt offen. Eine quadratische Schranke wie in coupled_lower wäre sogar stärker als der einseitige Bedarf.

## 6 · Prüfumfang

- [Euler](PrimeDilationOperators.lean) und [Schnitt](LargestPrimeFactorSplit.lean) beweisen die Operator-, Teilmengen- und Teleskopidentitäten sowie das Kofaktorargument. Das separate [B11-Modul](../rh-green-v11-b11/README.md) beweist inzwischen die endliche Möbius-Zerlegung selbst. Der Übergang zum Fenster mit kompaktem Träger steht in §1.
- [Momente](SignedLogarithmicMoments.lean), [Gamma](AbsoluteMomentGrowth.lean) und [Cauchy](SignedMomentGrowth.lean) prüfen die Polynomrechnung, das Majorantenintegral, den Fakultätsquotienten, die Normabschätzung und die Cauchy-Anwendung mit expliziten Voraussetzungen.
- [Rest](QuantitativeSectorRemainder.lean), [Sektoren](PTATGProducerClosure.lean) und [Zusammenführung](PTATGMain.lean) prüfen beide punktweisen Restschranken, endliche Änderungen und bedingte Implikationen. Die Modulnamen bezeichnen Arbeitsziele. Kein Satz liefert die globale Potenzschranke. Die analytische Identifikation der Momente, Primzahlsummation und §5 sind nicht in Lean abgeschlossen.

Mit Lean 4.35.0-rc4 und Mathlib 2da3ab0a20dc0c66f56a557e37df39f7d36cb953 im LEAN_PATH hier `bash verify.sh` ausführen. [Typen und Axiome](lean.txt) · [Prüfbericht](REVIEW.md) · [Eingaben](INPUTS.sha256).

## 7 · Gegenprobe mit wachsender Anzahl festgelegter Primzahlphasen

Die folgende Erweiterung von B10 ist analytisch. Für eine beliebige Teilmenge P der Primzahlen ≤Y (Y≥2) setze z_p=1 auf P und sonst z_p=−p^i. Dann ist μ(n)χ_z(n)=n^i b(n) mit b(n)=μ(n)²∏_{p|n,p∈P}(−p^(−i)). Schreibe b=μ²*g (Dirichlet-Faltung). Die lokalen Faktoren von g sind 1 außerhalb P und auf P

    (1−p^(−i)u)/(1+u) = 1 + (−p^(−i)−1) Σ_{j≥1}(−1)^(j−1)u^j.

Damit gilt gleichmäßig in P

    G = Σ |g(d)|/√d ≤ ∏_{p∈P}(1+2/(√p−1)) ≤ exp(14√Y).

Denn 2/(√p−1)≤7/√p und Σ_{2≤n≤Y} n^(−1/2)≤2√Y. Durch Summation von μ²(n)=Σ_{k²|n}μ(k) erhält man x/ζ(2)+O(√x) für die quadratfreie Zählfunktion. Faltung liefert Σ_{n≤x}b(n)=Cx+O(G√x), da der abgeschnittene Hauptterm höchstens G√x verliert. Hier gilt

    |C| = |∏_{p∈P} (1−p^(−1−i))/(1+1/p)| / ζ(2)
        ≥ 2/(ζ(2)⌊Y⌋(⌊Y⌋+1)).

Die letzte Schranke folgt durch Teleskopieren über alle ganzen Zahlen von 2 bis ⌊Y⌋. Partielle Summation gegen u^(i−1)W(u/X) mit Ableitung O_W(X⁻²) ergibt

    F_X(z) = C X^i Ŵ(i) + O_W(G/√X),   Ŵ(i)=−i V(i)^4 ≠ 0.

Wähle Y=(log X/56)². Dann ist der Fehler höchstens O_W(X⁻¹ᐟ⁴), während der Betrag des Hauptterms mindestens eine positive Konstante mal (log X)⁻⁴ beträgt. Für eine negative reelle Projektion fixiere für jedes ganzzahlige m≥2 alle Primzahlen ≤m und wähle log X in [56√m,56√m+2π] mit X^i C Ŵ(i) negativ reell. Auch hier gilt G≤X^¼ und m wächst wie (log X/56)². Die so gewählten Punkte konvergieren koordinatenweise zum arithmetischen Ursprung, doch ihre Werte unterschreiten entlang dieser Folge jede feste negative Potenzschranke −C₀X^(−1/2+ε) mit 0<ε<1/2. Das betrifft mit X wechselnde Phasenpunkte. Es sagt nichts Negatives über die Schranke am Punkt mit sämtlichen z_p=1 aus.
