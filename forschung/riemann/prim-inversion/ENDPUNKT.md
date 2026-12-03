# Gemeinsame positive Inversion und der kritische logarithmische Verlust

Ziel ist die tatsächliche signierte Summe B, nicht die Summe der quadratfreien Stützen. Ein Zusatz zum bedingten Transfersatz: Die positive Inversion lässt sich für alle Primzahlen gleichzeitig ausführen. Am Endpunkt ε=0 hat ihre positive Norm auf nichtleeren Rechtecken genau die Größenordnung log H. Dies ist weder ein entsprechender unterer Betrag der Möbiussumme noch ein Beweis des Ausgangsbudgets.

## Exakte Koeffizienten vor der Glättung

Sei S={2,3}, P=6. Der Ausgangstest F₁ summiert μ(r)μ(s) mit gcd(r,s)|P. Für jede Primzahl außerhalb S sind die lokalen formalen Reihen des vollständigen Zweifaktorkoeffizienten und des Ausgangstests (1−x)(1−y) bzw. 1−x−y. Ihr Quotient ist

    1+xy/(1−x−y).

Bei p in S ist der Quotient 1. Für ein Paar (u,v) enthält der Quotient daher den Koeffizienten c(u,v)=0, falls die Primträger nicht identisch oder nicht zu P teilerfremd sind. Sonst ist c das Produkt der Binomialkoeffizienten binom(i+j−2,i−1) über die gemeinsamen Bewertungen i,j≥1 (leeres Produkt 1). Keine Konvergenzhypothese: für jeden ganzzahligen Koeffizienten in beiden Richtungen ist die Teilersumme endlich. Faltung, Multiplikation mit dem festen Produktkern und Summation ergeben exakt

    −B(X) = Σ_{u,v≤H} c(u,v)/(uv) · F₁(X/(uv); H/u,H/v),   H²=RX.

Damit ist die vom Quadrat erreichte Menge explizit gegeben, nicht nur durch die Hyperbel AB=RY eingeschränkt. Negative Werte des Kerns ändern die Koeffizientenidentität nicht. Die kleinen Primzahlen bleiben im Ausgangstest, einschließlich ihrer möglichen gemeinsamen positiven Beiträge. euler.py vergleicht jeden einzelnen Zweifaktorkoeffizienten mit dem vollständigen Möbiusprodukt; es vergleicht nicht nur eine Gesamtsumme mit möglicherweise kompensierenden Fehlern.

## Endpunkt des Transports (Papierbeweis)

Nehme ausschließlich auf diesen Punkten eine obere Schranke F₁(Y;A,B)≤C/√Y an. Auf dem Startquadrat kostet der positive Transfer höchstens C/√X mal

    D(H)=Σ_{u,v≤H} c(u,v)/√(uv).

Für H≥5 ist D nach oben durch das Produkt über 5≤p≤H der Faktoren 1+t²/(1−2t), t=1/√p, beschränkt. Multipliziert man jeden Faktor mit 1−1/p, bleibt 1+t³(2−t)/(1−2t). Der Logarithmus des Restprodukts ist beschränkt, da Σ p^(−3/2)<∞ und alle Nenner für p≥5 positiv sind. Das klassische Mertens-Produkt (Mertens, Ein Beitrag zur analytischen Zahlentheorie, 1874) liefert D(H)≪log H. Umgekehrt sind die Terme u=v=d für quadratfreies (d,6)=1 allein schon mindestens von Ordnung log H: ihre Gewichte sind 1/d. Die Zählfunktion dieser d ist κH+O(√H) mit κ=(1/3)∏_{p≥5}(1−p⁻²)>0 (Quadratteileridentität und periodisches Zählen der zu 6 teilerfremden Vielfachen); partielle Summation liefert κ log H+O(1). Somit D(H) ≍ log H. Der nichtnegative Test h=1_{A,B≥1}/√Y sättigt das Transportbudget am Quadrat; er ist KEIN arithmetisches Gegenbeispiel. Fazit: ein kritischer Ausgangstest ohne ε gäbe B≥−O(X^−1/2 log X). Die positive Umordnung allein kann den Logarithmus im allgemeinen Budget nicht beseitigen. Für ε>0 ist das entsprechende Eulerprodukt mit t=p^(−1/2−ε) absolut beschränkt, ohne separaten d^δ-Schritt. Keine der Aussagen liefert die benötigte Auslöschung in den großen ausgeglichenen Rechtecken.

Formalisierung: EulerTransfer.lean prüft die beiden lokalen algebraischen Identitäten. Die Eulerprodukt-Abschätzung und die globale Aussage oben sind nicht als Lean-Theoreme ausgegeben.
