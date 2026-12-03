# Zentrierter Gitterrest: unbedingter Nullstellenausschluss bis |t|=23/4

Rh-only, Nachtrag zu `DISCRETE_PRODUCERS.md` A. Das ist eine Verbesserung des projektinternen Budgets, kein Neuheitsanspruch und keine Aussage über beliebige Höhen. Sei s=σ+it und H(s)=(s−1)ζ(s), regulär gefüllt bei s=1. Für 1/2≤σ≤1 und |t|≤23/4 gilt

    |H(s)| > 1/100,       Re(J′(s)/J(s)) > −3204.

## Exakte Gitteridentität

Aus der Trapezidentität von A, H=(s+1)/2+(s−1)s(s+1)I(s), mit I(s)=∫₁∞ w(x)x^(−s−2)dx und w(x)=u(1−u)/2, u={x}. Das exakte Zellenmittel ist 1/12. Definiere die stetige periodische Stammfunktion des mittelwertfreien Rests durch W(x)=u²/4−u³/6−u/12. Auf jeder Zelle gilt W′=w−1/12, an beiden Enden W=0, und |W|≤1/120. Letzteres folgt aus |W|=(v−v³)/48 für v=|1−2u|∈[0,1] und max(v−v³)=2/(3√3); ein zweiter, rein polynomialer Beweis steht in Lean.

Partielle Integration auf [1,N] für ganzzahliges N, dann N→∞:

    H(s) = (s+1)/2 + s(s−1)/12 + E(s),
    E(s) = (s−1)s(s+1)(s+2)∫₁∞ W(x)x^(−s−3)dx.

Das Plusvorzeichen entsteht aus der Ableitung −(s+2)x^(−s−3); die Zellrandterme verschwinden. Beide Integrale sind absolut konvergent auf der hier benutzten Domäne. Keine gemessenen Nullstellen, kein Fit, keine aus RH importierte Abschätzung.

## Rationale Restabschätzung

Für 1≤|t|≤23/4 folgt mit y=σ(1−σ): |s(s−1)|²=t²(1+t²)+y(y−2t²)≤t²(1+t²). Ferner gilt für j=1,2 der Quotient |s+j|²/(σ+j)²=1+t²/(σ+j)²≤1+4t²/(2j+1)². Daher

    (|E|/|t|)² ≤ (1+t²)(1+4t²/9)(1+4t²/25)/120²
              ≤ 7747393/33177600 < (49/100)².

Der Imaginärteil des expliziten Terms ist t[1/2+(2σ−1)/12]. Sein Betrag ist mindestens |t|/2, also |H|>|t|/100. Für |t|≤1 bleibt die direkte Schranke |H|≥1/2 aus A gültig. Endpunkt-Gegenprobe zur Review: bei σ=1 und t=23/4 gibt die gleiche Rechnung mit den lokalen Quotienten 43500701/424673280, nicht das Vierfache davon. Der uniform verwendete Quotient ist konservativer. Bei t=6 scheitert die hier gewählte rationale Fehlerabschätzung; das ist keine Nullstellenaussage.

## Lokale logarithmische Untergrenze und Shift

Aus |I|≤1/12, |I′|≤1/18 und |s|, |s−1|, |s+1|≤7 erhält man |H′|≤1/2+148/12+343/18=287/9<32, folglich |H′/H|<3200. Die in A hergeleitete Formel J′/J=1/s−(log π)/2+ψ(s/2)/2+H′/H liefert mit Re(1/s)>0, log π<2 und Re ψ(s/2)>−5 die obige Schranke. Die Xi-Identität und die Reflexion transportieren die Nullstellenfreiheit auf die linke Seite des kritischen Streifens bis zur selben Höhe.

Für M_a(z)=cosh(a z)+cosh(a/4), a>0, mit z=s−1/2, liegt s=3/4+iπ/a bei a≥4π/23 im bewiesenen Rechteck. Die entvollständigte Shift-Funktion verschwindet dort und kann diese exakte Gitteridentität folglich nicht erfüllen. Für kleinere a liefert das Argument keinen Shift-Ausschluss. Die Fehler-Obergrenze wächst mit |t|; sie liefert weder C-BOUND noch irgendeinen Schluss auf unbeschränkte Höhen.

Lean prüft nur die beiden reellen Teilbudgets in `../CHECKPOINTS/CYCLE02/PeanoPrimitiveBudget.lean`; Konvergenz, Integration auf Zellen, Digamma-Schritt und voller Nullstellenausschluss sind analytisch hergeleitet.
