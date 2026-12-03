# Xi-Shift im arithmetischen Raum: exakt invertierter Mellin-Rest

Zyklus 02, nur RH. Referenz: `DISCRETE_PRODUCERS.md`, Abschnitt B. Satz für jeden festen a>0, nicht nur für a=1 und 4. Das Ergebnis erklärt auf der Producer-Seite, wie der Shift eine von späten Fenstern nicht entfernbare künstliche Fehlermasse erzeugt. Es macht keine Aussage, dass der genuine Fehler P klein ist.

Setze q=e^a, b∈{1/4,3/4}, r=q^(b−1)∈(0,1), R=q^b>1. Die nach Driftkorrektur zusätzliche logarithmische Quelle a e^(−a(s−b))/(1+e^(−a(s−b))) besitzt die konvergente Entwicklung a Σ_{k≥1} (−1)^(k−1) q^(bk) q^(−ks) für Re s>b. Nach Division durch s(s−1) ist ihre inverse geglättete Gitterquelle

    B_b(x) = a Σ_{k≥1} (−1)^(k−1) q^(bk) (x/q^k−1)_+,  x≥1.

Die Summe ist für jedes x endlich. Die Rampenformel gilt auch für nichtganzzahlige Schwellen q^k≥1. Für Re s>1 erlaubt Σ q^(k(b−Re s))<∞ das Vertauschen von Integral und Summe der Absolutbeträge, mit expliziter Schranke |a|/[σ(σ−1)]·Σ q^(k(b−σ)).

Das reine lineare Stück kompensiert den Pol bei s=1. Für saubere Endpunktform subtrahiere außerdem die Konstante:

    W_b(x) = B_b(x) − a r x/(1+r) + a R/(1+R).

Mit N=floor(log_q x), u=x/q^N∈[1,q), folgt durch zwei endliche geometrische Summen

    W_b(x) = a (−1)^N q^(bN) [ R/(1+R) − u r/(1+r) ].

Boundary-Check: an x=q^N verschwindet der zuletzt aktivierte Rampenterm genau. Die Formel gilt auch für N=0; die beiden benachbarten Fensterformeln stimmen bei u=q bzw. u=1 überein, denn R=qr. Es ist keine Approximation und keine numerische Wahl der Skalen nötig.

Für W=W_(3/4)+W_(1/4) liefern die exakten Skalen x=q^(2j) und x=q^(2j+1) abwechselnd beide Vorzeichen. Bei geradem N gilt W(q^N)≥c_a (q^N)^(3/4) mit c_a=a[R/(1+R)−r/(1+r)]>0 für b=3/4; bei ungeradem N gilt die entsprechende negative Schranke. Jedes hinreichend späte volle Fenster [Y,Y^(3/2)] enthält beide Paritäten, weil seine log_q-Länge (log_q Y)/2 unbeschränkt wächst. W allein kann daher keine C-BOUND-artige obere Schranke mit Exponent θ<3/4 auf beliebig hohen vollständigen Fenstern erfüllen. Zusätzlich folgt |W_b(x)|≪_a x^b aus derselben Formel. Der Befund beschreibt genau das oszillatorische künstliche Glied, das die bisherige reine Frequenzdiagnose nicht in x sichtbar machte.

## Keine mögliche Auslöschung in P+W durch unbekannte genuine Nullstellen

Für Re s>1 hat W_b den Mellin-Transformierten

    [a e^(−a(s−b))/(1+e^(−a(s−b)))]/[s(s−1)]
      − [a r/(1+r)]/(s−1) + [a R/(1+R)]/s.

Die einfache Polstelle bei s=1 ist hebbar, und die reelle Achse in Re s>0 ist sonst frei von Polen. An ρ=b+i(2k+1)π/a ist das Residuum −1/[ρ(ρ−1)]: die Ableitung des geometrischen Nenners ist an ρ gleich +a, sein Zähler −a. Das andere b trägt dort keinen Pol. Die genuine Mellin-Transformierte von P hat dort entweder keinen Pol oder das Residuum −m/[ρ(ρ−1)] bei einer eventuell vorhandenen Xi-Nullstelle der Vielfachheit m. Der Koeffizient addiert sich also zu −(m+1)/[ρ(ρ−1)], nie zu null. Keine Annahme der RH oder der Nichtverschwindung bei einer hypothetischen höheren Shift-Nullstelle.

Für jeden θ∈(1/2,3/4) erfüllt die Summe P+W die grobe globale Wachstumsvoraussetzung des analytisch geprüften Fensterarguments; sie hat aber nichtreelle Pole bei Re ρ=3/4 und keine reellen Pole rechts von θ. Der Fenster-Consumer aus Zyklus 01 widerlegt daher die C-BOUND-artige Schranke für P+W, punktweise wie auch in der spezifischen gamma-gewichteten Positivteilform. Dieser zweite Schluss benutzt den Consumer nur für das künstliche Modell. Der eigenständig berechnete Producer ist das arithmetisch konkrete W; die gewünschte obere Abschätzung für P wird dadurch nicht erzeugt.

Verbindung zur offenen Route: Ein Trick, der den exakten Primzahl-Support gegen eine beliebige diskrete Log-Skala austauscht oder künstliche geometrische Glieder im Fehler zulässt, muss mindestens diese explizite x^(3/4)-Komponente ausschließen. Eine Störung an einzelnen Frequenzen beweist nicht, dass die genuine Summation genügend Cancellation besitzt. Keine formale Lean-Komposition dieses Satzes und kein Neuheitsclaim über endliche geometrische Summen.
