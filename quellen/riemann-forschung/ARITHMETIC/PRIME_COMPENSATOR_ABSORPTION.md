# Primzahlpotenz-Absorption und signierter Primzahlkompensator

Forschungsstand: RH OPEN. Die klassische unbedingte Zeta-/Primzahlanalyse wird ausdrücklich nur an den angegebenen Stellen benutzt. Die neue kritische Absorption und die Sprungenergie sind Teilresultate, kein Beweis des gemeinsamen signierten Budgets. Keine Prioritätsbehauptung.

## PA-01 — Exakte Quelle und subkritisches Absorbieren

S(x)=Σ_{1≤n≤x} μ(n)/n, mit S(x)=0 für x<1. `PrimePowerRenewal.lean` beweist μ(n)log n=−(Λ*μ)(n) aus der Teileridentität und der endlichen Dirichlet-Inversion. Das Modul enthält außerdem die separate Polabstands-Ungleichung für Verdopplung; es enthält weder eine Bochner-Norm noch ein RH-Resultat.

Division durch n und Summation für reelles x≥1 ergeben links Σ_{n≤x} μ(n)log(n)/n, rechts −Σ_{d≤x} Λ(d)S(x/d)/d. Da log(x/n)=∫ₙˣ du/u, folgt durch Vertauschung der endlichen Summe mit dem Integral:

    (log x)S(x) = R(x) − W(x),
    R(e^t) = C(t) = ∫₀ᵗ S(e^u)du − Σ_{p≤e^t} (log p)/p · S(e^t/p),
    W(x) = Σ_{p^k≤x, k≥2} (log p)/p^k · S(x/p^k).

Mit α=1/2−ε, 0<ε<1/2, gε(t)=e^(αt)S(e^t) (kausal null für t<0), gilt t gε=e^(αt)C−Kεgε. Die Verschiebung d=k log p erhält Gewicht (log p)p^(−k(1/2+ε)). Bei jedem festen ε>0 ist die Summe Bε der Gewichte endlich: nach geometrischer Summation ist der Nenner 1−p^(−1/2−ε) gleichmäßig von null weg, und der Zähler wird durch die Reihe Σ_{n≥2} (log n)n^(−1−2ε) dominiert. Bei ε=0 haben Exponenten k≥3 endliche absolute Masse (Majorante Σ_n log(n)n^(−3/2)), Quadrate dagegen nicht (Mertens Σ_{p≤y} log p/p=log y+O(1) aus PP-02). Die einfachen Primzahlen divergieren als absolutes Gewichtsbudget für jedes hier erlaubte ε, schon vom Vergleich mit der Quadratmasse bei kritischem ε=0: p^(−1/2−ε)≥p^−1.

Auf [0,T] ist jede kausale Verschiebung eine Kontraktion, weil ihr Normquadrat das Integral auf [0,max(0,T−d)] ist. Minkowski auf der endlichen Menge p^k≤e^T liefert ‖Kεg‖₂≤Bε‖g‖₂. Der Wert am einzelnen Punkt t=d ändert kein Normintegral; die ursprüngliche punktweise Erneuerung bleibt inklusive Endpunkt gültig. Für t₀>2Bε und T>t₀, auf [t₀,T] durch t teilen und die Norm auf [0,t₀] addieren. Das liefert zunächst G≤A+‖e^(α·)C‖/t₀+(Bε/t₀)G und damit G≤2A+2‖e^(α·)C‖/t₀, alle Normen endlich. Erst jetzt T→∞ per monotoner Konvergenz. Die formalen Bausteine für Translation, endliche Operatornorm und skalare Absorption stehen separat in `LEAN/PrimeCompensator.lean`; die unendliche Primzahlreihe und diese Zusammensetzung sind hier analytisch.

## PA-02 — Zentrierung, Live-Budget und eine spektrale Grenze

Definiere B(v)=v−Σ_{p≤e^v} log p/p, v≥0. Beide Terme in C(t) sind endliche Umordnungen: das Integral hat pro n den Koeffizienten (t−log n) und die endliche Primzahlsumme pro n den inneren cutoff p≤e^t/n. Daher

    C(t)=Σ_{n≤e^t} μ(n)/n · B(t−log n),
    D_b(t)=C(t)−bS(e^t),
    (t−b)gε(t)=e^(αt)D_b(t)−Kεgε(t).

Die endliche Summenumordnung mit echten Möbius-/Primgewichten ist `centered_finite_convolution`; die Identität floor(x/p)=floor(floor(x)/p) bindet den reellen Cutoff an den natürlichen N im Satz. Für −b kein asymptotischer Schritt erforderlich: Im endlichen Beweis t₀ durch den unteren Nenner L=t₀−b>2Bε ersetzen und t₀>0 verlangen.

Die natürliche Zentrierung b=lim B(v) existiert nach der Abel-Formel PP-05 und der klassischen PNT-Fehlerabschätzung dort. Sie ist exakt b=γ+Σ_{p,k≥2}(log p)p^(−k). Beweis: Für reelles z>0 ist z∫₀^∞ e^(−zv) B(v)dv=1/z−P(1+z), P(s)=Σ_p(log p)p^−s; links folgt b durch v=y/z und dominierte Konvergenz, rechts folgt der Wert aus −ζ′/ζ=P+Q und ζ(1+z)=1/z+γ+O(z), mit Q(s)=Σ_{p,k≥2}(log p)p^−ks. Nicht die gesamte Primzahlkorrelation ist damit determiniert.

Abgleich mit `PRIME-COMPENSATOR-BUDGET`: Im Projekt ist der ganze signierte Term R(x)/log x aus PP-01 und PP-07 gemeint, nicht die ungewichtete Primzahldiskrepanz und nicht der Rest eines einzelnen Bands. Für jedes ε ist die vorgeschlagene e^(αt)C-Norm äquivalent zur Endlichkeit von ∫₁^∞ x^(−2ε)|R(x)|² dx (dt=dx/x). Endlichkeit für jedes ε>0 liefert sofort die subpolynomialen Schalennormen von R/log. Umgekehrt addiert man die dyadischen Beiträge X^(−2ε)(log(2X))²‖R/log‖²_X und setzt eine Schalennorm mit Exponent η<ε ein. Das ist eine Äquivalenz der Familien aller positiven Exponenten, keine Gleichsetzung beim einzelnen Exponenten und kein neuer Nachweis der fehlenden Auslöschung. Dieselbe Art von Energietransfer gilt für S; der vorhandene Volterra-Laplace-Consumer nimmt genau dieses Ergebnis entgegen.

Unabhängige Kontrolle am Laplace-Kern: Für Re z>0 liefert absolute Summierbarkeit

    ∫₀^∞ e^(−zt)D_b(t)dt = [1/z−P(1+z)−b] / [z·ζ(1+z)].

Das zusätzliche 1/z stammt aus dem Integral einer Stufenfunktion. In Re(1+z)>1/2 ist Q(1+z) holomorph durch lokal absolut konvergente Reihe. Bei einer hypothetischen ζ-Null ρ mit Re ρ>1/2 und Multiplizität m liegt z₀=ρ−1≠0; der Klammerterm hat dort den nicht wegzentrierbaren Hauptterm m/(z−z₀), und der Faktor 1/ζ(1+z) einen Pol der Ordnung m. Der Gesamtpol der Ordnung m+1 bleibt für jede feste Konstante b. Eine wirklich bewiesene e^(αt)D_b-Norm würde über Cauchy–Schwarz Holomorphie für Re z>−α erzwingen. Das Argument sperrt die vermeintliche Abkürzung „Zentrierung beseitigt das Nullstellenproblem“; es nimmt keine Existenz einer Null abseits der Linie an. Die exakten Identitäten erkennen die Obstruktion, sie lösen sie nicht.

## PA-03 — Neuer kritischer Satz: gemeinsame Absorption trotz divergenter Quadratmasse

Hier ε=0, g(t)=e^(t/2)S(e^t). Definiere die positive diskrete Maßsumme ν=Σ_{p,k≥2} (log p)p^(−k/2) δ_(k log p) und A(v)=ν([0,v])=v/2+O(1) für v≥0. Die Konstante ist gleichmäßig: Primzahlquadrate tragen Mertens bei, k≥3 eine beschränkte Masse. Der rohe ungewichtete Operator K₀ wird nicht durch endliche Gesamtmasse kontrolliert.

Es gibt dennoch eine strikte kritische Absorption, wenn man den Divisor t und das logarithmische Normgewicht mitführt. Fixiere 0<L<T, lasse nur die Historie u≥L zu, und schreibe h(u)=u^(−1/2)g(u). Der konjugierte positive Operator für K₀/t lautet auf gewöhnlichem L²([L,T],dt)

    U h(t)=t^(−3/2)∫_{0<d≤t−L} (t−d)^(1/2)h(t−d)dν(d).

Schur-Test mit w(t)=t^(−1/2) (das Maß in d bleibt diskret und hat bei d=0 kein Atom, da alle Verzögerungen ≥log 4 sind):

    (U w)(t)/w(t)=A(t−L)/t ≤ 1/2+O(1/L).
    (U* w)(u)/w(u)=u∫_{0<d≤T−u}(u+d)^−2 dν(d)
                     ≤ 2u∫₀^∞ A(v)(u+v)^−3 dv = 1/2+O(1/L).

Für die zweite Zeile sind t=u+d die exakt erhaltene Translation im dt-Integral und Stieltjes-Integration zulässig: A(0)=0, A(v)/(u+v)²→0. Der Hauptterm ist u∫₀^∞ v/(u+v)³dv=1/2. Der Fehler ist O(1/u). Der Schur-Schluss gilt auch für atomare Verzögerungen: weighted Cauchy–Schwarz bei festem t gegen ν, dann Tonelli und Substitution t=u+d; der Normbound ist die Wurzel des Produkts der beiden Schranken. Keine Annahme über g auf [0,∞). Für t−b steht zusätzlich der beschränkte Faktor t/(t−b)=1+O_b(1/L) auf [L,∞); die Kontraktion bleibt für hinreichend großes L strikt.

Schärfe und Negativkontrolle: Für h=w auf [L,T] ist Uh=w A(t−L)/t. Das Quotientenquadrat der Normen ist das Mittel von (A(t−L)/t)² mit Maß dt/t; es geht für festes L und T→∞ gegen 1/4 (der integrierte Abweichungsterm ist für festes L beschränkt). Die führende Halbkonstante ist folglich optimal als T-uniforme Aussage bei L→∞. Ohne das Normgewicht t^−1/2 der Konjugation ist für K₀/t auf gewöhnlichem L²([L,T],dt) dagegen keine T-uniforme strikte Kontraktion möglich: teste f(t)=t^−1/2 und behalte für ein festes δ∈(0,1) nur 0<d≤(1−δ)t, zulässig sobald δt≥L. Das punktweise Verhältnis zu f(t) ist mindestens ∫_[0,1−δ](1−v)^−1/2 d[A(tv)/t]. Aus A(tv)/t→v/2 mit gleichmäßigem O(1/t) und partieller Summation auf diesem kompakten Intervall folgt der Grenzwert 1−√δ. Erneut dt/t mitteln und T→∞, danach δ↓0: Das Supremum der ungewichteten Normen ist mindestens 1. Dieser Test behauptet keine solche Übertragung zwischen unterschiedlichen Schalennormen.

Die vor L liegende Historie ist eine eigene Quelle, nicht weggelassen: Für das konkrete Signal g ist M_L=sup_[0,L]|g| endlich (endliche Präfixsumme mit stetigem Exponentialfaktor). Der absolute Historienbeitrag zu K₀g auf t≥L ist höchstens M_L·ν((t−L,t])=O(M_L(L+1)) gleichmäßig. Nach Division durch t−b und Konjugation ist er O_L,b(t^−3/2), also auf [L,∞) quadratisch integrierbar. Dies ist keine punktweise Schranke für beliebige Eingaben mit lediglich lokaler L²-Norm. Auf jedem endlichen Intervall lässt sich damit absorbieren; dann folgt monotoner Grenzübergang. Insbesondere wäre die kritische Eingabe ∫_L^∞ e^t |D_b(t)|²/t³ dt<∞ hinreichend für ∫_L^∞ e^t |S(e^t)|²/t dt<∞. Das impliziert jede subkritische Energie, ist aber keine schwächere Voraussetzung als alle subkritischen Eingaben zugleich. Die Halbkonstante ist eine lokale Operatoraussage, keine Möbius-Korrelationsschranke. Dieser Stieltjes-Schur-Beweis ist analytisch, nicht als Ganzes in Lean gebucht.

## PA-04 — Neues arithmetisches Teilresultat: Sprünge und quantifizierte Energie des Quadratdefekts

R(x) ist zwischen aufeinanderfolgenden ganzen Zahlen n,n+1 differenzierbar mit R′(x)=S(n)/x. Der positive oder negative Sprung am ganzzahligen n ist exakt

    J(n)=R(n)−R(n−) = −(1/n)Σ_{p|n}(log p) μ(n/p).

Die Integralquelle ist stetig. Ein Sprung kommt genau dann aus einer einfachen Primzahl p, wenn n/p ganz ist. Bei quadratfreiem n ist μ(n/p)=−μ(n); es folgt J(n)=μ(n)log n/n. Außerhalb dieser Menge überlebt der Term für p nur wenn n=p²m mit m quadratfrei und p∤m; dann ist p eindeutig und J(n)=μ(m)log p/n. Sonst J(n)=0 (einschließlich n=1). Daraus folgt punktweise

    J(n) = μ(n)log n/n + E₂(n),
    E₂(p²m) = μ(m)log p/(p²m) für (p,m)=1 und μ(m)²=1,
    E₂=0 sonst.

Die Träger dieser zwei Summanden sind disjunkt; im Quadrat der SPRÜNGE verschwindet daher genau dieser Kreuzterm. Für die kumulierten Werte folgt keine Disjunktheit. Höhere Potenzen canceln z.B. im Gesamtsprung W bei n=8: Ein Quadrat- und ein Kubikterm heben sich dort auf; das ist kein Argument für ein festes Kreuztermvorzeichen auf Schalen.

Zusätzlich gilt für die kumulierte Folge die exakte Identität W(x)=Σ_{n≤x}E₂(n). Ein zweiter, direkt multiplikativer Beweis setzt S_(p)(y)=Σ_{m≤y,p∤m} μ(m)/m. Weil S(y)=S_(p)(y)−p^−1 S_(p)(y/p), liefert endliche Iteration S_(p)(y)=Σ_{j≥0}p^−j S(y/p^j), nur mit y/p^j≥1. Daher Σ_{n≤x}E₂(n)=Σ_{p²≤x} (log p)/p²·S_(p)(x/p²)=W(x). Diese Identität koppelt die Exponenten k≥2, statt sie in absoluten Normen einzeln zu behandeln. Sie liefert keine neue Auslöschung in der verbleibenden quadratfreien Folge.

Unbedingt, gleichmäßig für reelles X≥2:

    X Σ_{X<n≤2X} E₂(n)² = (1/(2 ζ(2))) Σ_p (log p)²/[p(p+1)]
                                      + O(log³(2X)/√X).

Herleitung mit uniformer Fehlerkonstante: Für y≥1 setze N_p(y)=Σ_{m≤y,p∤m} μ(m)². Aus μ(m)²=Σ_{d²|m} μ(d) folgt durch Zählen der Zahlen k≤y/d² mit p∤k

    N_p(y)=ρ_p y + O(√y),     ρ_p=(1−1/p)∏_{q≠p}(1−q^−2)=1/[ζ(2)(1+1/p)].

Der Abrundungsfehler ist O(1) je d≤√y; der Schwanz der absolut konvergenten d^−2-Summe kostet O(√y). Beides ist uniform in p. Dieselbe Fehlerform gilt für y∈[1/2,1] durch beschränkte Werte. Bei y=X/p²≥1/2 für p≤√(2X) gibt partielle Summation über (y,2y] daher Σ_{y<m≤2y,p∤m} μ(m)²/m²=ρ_p/(2y)+O(y^−3/2). Die exakte Darstellung von E₂ multipliziert diesen Ausdruck mit X(log p)²/p⁴. Der Fehler summiert sich zu O(X^−1/2 Σ_{p≤√(2X)} log²(p)/p)=O(log³(2X)/√X) durch Vergleich mit natürlichen Zahlen; die Verlängerung des Hauptterms bis ∞ kostet O(log²(2X)/√X). Das ist eine unbedingte Abschätzung eines echten arithmetischen Teilterms, nicht des integrierten Kompensators.

Falsifikationskontrolle des möglichen Transfers: Ersetze E₂ überall durch |E₂|. Die quadrierte Sprungenergie und der Träger bleiben gleich. Schon die feste p=2-Familie liefert durch N₂(y)=ρ₂y+O(√y) eine positive, makroskopische Änderung proportional zum Logarithmus des Endpunktverhältnisses. Somit gibt es zwei Teilintervalle fester relativer Länge in [X,2X), deren Präfixwerte einen konstanten Abstand haben. Keine Abziehung einer Konstante kann die entsprechende L²-Norm unter die Ordnung √X drücken. Eine Sprungenergie-Schranke allein kann also kein subpolynomiales Budget für die Vorzeichensummen erzeugen. Das Gegenmodell ist nicht die echte Möbiusfunktion; es identifiziert gerade den nicht ersetzbaren Vorzeicheninput.

## PA-05 — Ungleiche Haar-Brücke und offene gemeinsame Mathematik

Für a=X, h=X hat der Nullmassen-Kontrast die Stufen +1/X auf [X,2X) und −1/(2X) auf [2X,4X), jeweils an ganzzahligen Punkten. Summation über das Präfix hebt alle Inkremente bis n=X auf. Das negative kumulierte Gewicht ist (n−X)/X für X<n≤2X und (4X−n)/(2X) für 2X<n<4X. Das Ende n=4X hat Gewicht null; n=2X trägt exakt 1. Der Multiplikator sqrt(2X/3) ergibt einen Einheitsvektor orthogonal zur Gleichkomponente, denn die Quadratsumme des unnormierten Kontrasts ist 1/X+1/(2X). In `PrimeCompensator.lean` stehen der gewichtete Satz für das echte Möbius-Präfix und die Normierung separat. Dies ist mit der alten Darstellung durch zwei überlappende balancierte Kontraste vereinbar.

Für echte lineare Fenster auf S liefert die lokale Erneuerung auf x>1 als gemeinsames Inputobjekt (R−W)/log x. Hebt man einen diskreten Kontrastvektor c zu c(x)=c_floor(x) an, sind Skalarprodukt und Norm unverändert, weil S auf jeder Einheitsschale konstant ist. Daher ist jeder gewöhnliche oder asymmetrische Haar-Kontrast exakt ∫ c(x)(R(x)−W(x))dx/log x. Für eine orthonormale Familie auf einer Schale gilt Bessel für den gemeinsamen signierten R/log-Term; für die einzelne Nachbarbrücke gilt dieselbe Abschätzung auf [X,4X), ohne Orthogonalität zwischen überlappenden Brücken zu unterstellen. Der W-Anteil lässt sich mit PP-02 kontrolliert in die Energiefolgerung zurückführen. Das ist eine gemeinsame bedingte Anwendung, keine neue Schranke für R.

Verbleibender Producer ist der signierte niederfrequente Anteil von R/log, nicht die Punktenergie seiner Sprünge, nicht eine Primzahlreihe ohne Möbiuszeichen und nicht eine zweite Äquivalenz ohne arithmetischen Input. Large Sieve für ungewichtete Lags oder komplette Perioden bindet die hier nötigen abgeschnittenen Quotientenkerne nicht. Ein konkreter nächster Angriff ist die bilineare Form der adaptiven Blockmittel aus PP-07 gegen die *zentrierten* Quotientenkerne auf der physischen Schale. Dazu müssen die gemischten Produkte zwischen verschiedenen Quotientenklassen in der quadratischen Form stehen bleiben; PA-04 widerlegt eine Abkürzung, die nur die Summandenquadrate nutzt. Eine gemeinsame nichtzirkuläre Schranke dafür fehlt; kein Transfer in Hankel-Chebyshev wird behauptet.

## Evidenz

Die numerischen Belege sind endlich: `EXPERIMENTS/prime_compensator_cuda.cu` und `CHECKPOINTS/prime-absorption-20261202/`. GPU-Faktorisierung und nach n gerechnete Sprünge werden gegen CPU-Teilersieb sowie die transponierte Primzahlpotenz-/Vielfachen-Auswertung abgeglichen, die asymmetrische Dreieckssumme gegen direkte Präfixmittel. Das beweist weder PA-03 noch den Grenzwert in PA-04. Für Mertens und die klassische PNT-Abel-Formel siehe die Herleitungen und verlinkten Quellen in `PRIME_POWER_PRODUCER_EXCISION.md` (PP-02/PP-05).
