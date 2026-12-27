# T09 · Ein innerer Vergleich und ein äußerer Massenterm

**Analytischer Beweisentwurf für M1.** Dieser Text liefert ein Argument für beide Restprämissen des vorhandenen Satzes [finitePlateauTarget_iff](../../forschung/fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/korrektur/M1PlateauDeficit.lean). Es ist kein Lean-Zertifikat von FinitePlateauTarget und wurde nicht extern begutachtet. [V27Plateau.lean](V27Plateau.lean) prüft die skalaren Schritte und den Anschluss unter offengelegten Voraussetzungen.

Verwendet werden die [Definitionen aus V27](README.md), die üblichen Sobolev-, Morrey- und lokalen Rellich-Sätze in drei Dimensionen sowie Hardy–Littlewood und Pólya–Szegő in der [Darstellung von Burchard](https://www.math.utoronto.ca/almut/rearrange.pdf). Für homogene Räume werden positive Abschneidungen oberhalb eines Niveaus ε benutzt. Diese haben endliches Trägermaß nach L⁶-Kontrolle. Zusätzliche obere Abschneidung und Grenzübergang liefern die homogenen Versionen. Alle punktweisen Aussagen zu schwachen Feldern gelten für geeignete Vertreter oder fast überall.

## 1 · Vergleich mit einem singulären inneren Profil

Schreibe W=W₂+W₄, H=T+U+W, e(Q)=inf E₄ und E⋆=sup_{Q>0} e(Q). Die vorhandenen M1-Sätze liefern 0<E⋆<∞, Monotonie und Stetigkeit von e sowie e(Q)<mQ. Die beiden verbleibenden Aufgaben sind ein uniformes oberes Limit für 4J(E⋆−H) und die Existenz eines Minimums für e(Q)<E⋆.

Eine rein globale Forderung κr(E⋆−W)≤exp(2y) für alle Radien kann nicht stimmen. Schon y=0 mit E⋆>0 widerlegt sie im Unendlichen. Außerdem dürfen Punktwerte nicht beliebig für Äquivalenzklassen vorgeschrieben werden. Wir verwenden die radiale Abschätzung nur im Inneren.

Für beliebiges zulässiges y mit d=E⋆−W(y)>0 setze t=(−y)₊, bilde die symmetrisch fallende Umordnung t* und schreibe Y=−t*, Z=exp(Y/2). Die Abschneidung erhöht W nicht. Pólya–Szegő wird getrennt auf t für den quadratischen und auf 1−exp(−t/2) für den quartischen Term angewandt. Die letztere Funktion ist monoton in t, ihre Umordnung ist 1−Z. Damit ist W(Y)≤W(y), und Z wächst radial. Die Materie wird in diesem Schritt überhaupt nicht verändert.

Für r>0 ersetze Y im Ball durch Y(r)+log(s/r), s=|x|. Die Spuren stimmen an der Kugel überein. Das neue Feld ist in L⁶, sein Gradient im Inneren hat Betrag 1/s und ist in L². Der isolierte Punkt erzeugt keinen schwachen Randterm, da s²|log s|→0. Die exakten inneren Kosten sind

    W₂ innen = r/(2G),      W₄ innen = ℓ² Z(r)⁴/(2Gr).

Tatsächlich ist exp(2Y_neu)=Z(r)⁴(s/r)². Dieses neue Feld allein liefert eine obere Schranke für E⋆. Wähle für jedes feste Q einen nichttrivialen glatten Materiebuckel ψ(x/ε) mit Träger im Ring ε<|x|<2ε<r. Dann J ist eine positive Konstante mal ε⁻¹, T und U sind O(ε). Die Profile erfüllen alle Integrabilitätsforderungen einzeln. Nach ε→0 ist e(Q)≤W(Y_neu) für jedes Q. Erst jetzt wird das Supremum gebildet. Da die entfernte innere Energie nichtnegativ war, gilt

    2Gd ≤ r + ℓ² Z(r)⁴/r.

## 2 · Defizit ohne globale Hardy-Hülle

Für r≤Gd folgt Z(r)⁴≥Gdr/ℓ². Für r≥Gd liefert die Monotonie Z(r)⁴≥G²d²/ℓ². Damit gelten zwei verschiedene Schranken

    innen    d² Z⁻⁸ ≤ ℓ⁴/(G²r²),
    außen    d² Z⁻⁸ ≤ (ℓ²/G²) Z⁻⁴.

Setze B=ℓ²/G², A=ℓ⁴/G² und R_y=(d² exp(−4y)−B exp(−2y))₊. Aus dem Außenvergleich und Z≤1 folgt d²≤B. Deshalb verschwindet R_y für y≥0. Als Funktion von t ist der positive Teil monoton wachsend, weil (d²v²−Bv)₊ für v≥1 ab seinem positiven Ast wächst. Seine Umordnung ist daher (d²Z⁻⁸−BZ⁻⁴)₊≤A/r². Bei d²=B ist das Nullniveau weiterhin unschädlich. Man kann alle Vergleiche zunächst mit beschränkten Abschneidungen durchführen.

Nur dieser positive Überschuss wird umgeordnet. Insbesondere wäre es falsch, eine Abnahme des gewichteten Potentials bei gemeinsamer Umordnung vorauszusetzen. Hardy–Littlewood, die dreidimensionale Hardy-Ungleichung und Pólya–Szegő für |f| ergeben

    d²J ≤ B∫ exp(−2y)ρ + ∫ R_y ρ
        ≤ (B/m⋆²) U + A∫ (|f|*)²/r²
        ≤ (B/m⋆²) U + 4A T ≤ C(T+U),
    C = max{ℓ²/(G²m⋆²), 4ℓ⁴/G²}.

Hier gilt |∇|f||²≤|∇Re f|²+|∇Im f|². Die Hardy-Konstante 4 folgt auf glatten Testfunktionen durch Integration von div(x/r²)=1/r² und Cauchy–Schwarz, dann durch Dichte. Aus 4a(d−a)≤d² für a=T+U>0 folgt 4J(E⋆−H)≤C. Bei d≤0 ist die Aussage direkt klar. Somit e(Q)=E⋆ für Q≥√C. Dies gibt eine obere Schranke für die kritische Ladung, keinen exakten Wert.

## 3 · Gleichmäßige Feldgrenzen unterhalb des Plateaus

Fixiere e(Q)<E⋆ und eine minimierende Folge, nach Weglassen endlich vieler Terme mit E₄≤E⋆−δ für ein festes δ>0. Dann d≥δ, die L⁶-Norm von y ist nach Sobolev beschränkt. Mit z=exp(y/2) ist ∫|∇z|⁴ gleichmäßig beschränkt. Für die obere Schranke verwende zunächst min(z,N) mit N≥1. Der schwache Kettensatz gilt für diese Lipschitz-Abschneidung. Die Morrey-Oszillation auf Einheitsbällen ist unabhängig von N beschränkt. In jedem solchen Ball gibt es wegen der L⁶-Schranke einen Punkt mit |y| beschränkt. Daraus folgt eine gleichmäßige obere Schranke für z und für y.

Für die untere Schranke verwende erneut Z. Auf 0<r≤Gδ gilt Z(r)≥c r^(1/4) mit c=(Gδ/ℓ²)^(1/4). Andererseits ist ∫₀^∞ |Z′|⁴ r² dr gleichmäßig beschränkt. Für Z₀=Z(0+) und F=Z−Z₀ folgt

    ∫₀ᴸ F⁴/r² dr ≤ 4⁴ ∫₀ᴸ |Z′|⁴ r² dr.

Denn Hölder liefert F(r)⁴/r≤27∫₀ʳ |Z′|⁴s²ds→0. Partielle Integration mit −1/r, Weglassen des nichtpositiven oberen Randterms und Hölder liefern die Behauptung, zunächst auf [ε,L] mit verschwindendem unterem Randterm. Wäre Z₀ beliebig klein, so wäre F(r)≥c r^(1/4)/2 auf [(2Z₀/c)⁴,Gδ]. Dann divergierte die linke Seite mindestens logarithmisch. Somit ist Z₀ gleichmäßig positiv. Gleichverteilung überträgt dies auf die wesentliche untere Schranke des ursprünglichen z.

Jetzt sind y in L∞ und ∇y in L⁴ gleichmäßig beschränkt. Die Gewichte sind beidseitig beschränkt. Die Energiekontrolle und V≥m⋆²ρ liefern eine H¹-Schranke für f. J ist nach oben und wegen Q>0 auch weg von null beschränkt.

## 4 · Kompaktheit und strikte Ladungsteilung

Würde jede Einheitskugel verschwindende L²-Masse tragen, dann ginge f in Lᵖ für 2<p<6 gegen null. Konkret summiert man die lokale Schranke ∫|f|^(10/3)≤‖f‖₂^(4/3)‖f‖₆² über Einheitswürfel mit lokaler Sobolev-Abschätzung und interpoliert. Die Gewichtskorrekturen sind O(‖y‖₆‖f‖_(12/5)²), weil die Exponentialfunktionen auf dem beschränkten Wertebereich Lipschitz sind. Der Potentialfehler gegenüber m²ρ ist O(ρ²) nach der logarithmischen Formel. Damit wäre E₄≥mQ−o(1), im Widerspruch zur strikten Bindung.

Nach Translation und Teilfolgenwahl erhalten wir f≠0 schwach in H¹ und stark lokal in L², y lokal gleichmäßig durch Morrey und die Gradienten schwach in L² und L⁴. Der Grenzwert u ist zulässig durch schwache Unterhalbstetigkeit und die Feldschranken. Schreibe J_n→j, J(u)=j₀∈(0,j], q=Qj₀/j.

Zum Ausschluss von Restmasse wähle Radien R_n→∞ so langsam, dass die J-Masse in B_(2R_n) und B_(R_n) je gegen j₀ geht. Dies gelingt diagonal aus lokaler Konvergenz. Für den Außenanteil multipliziere beide Felder mit einer Abschneidung zwischen 0 und 1, null bis R_n, eins ab 2R_n, Ableitung O(1/R_n). Die Radien können so gewählt werden, dass zusätzlich die Ringintegrale von

    |f_n|² + |∇f_n|² + |y_n|⁶ + |∇y_n|² + |∇y_n|⁴

gegen null gehen. Wähle dazu im k-ten Schritt k disjunkte dyadische Ringe ab Radius k, verlange die lokale Konvergenz an allen endlich vielen Rändern bis auf 1/k und nimm den Ring mit kleinstem Integral. Der Abschneidefehler für ∇y in L² wird durch eine Konstante mal (∫_Ring |y|⁶)^(1/3) kontrolliert, in der vierten Potenz durch O(1/R_n) dank L∞. Die übrigen Ringkosten verschwinden direkt. Lokale Unterhalbstetigkeit auf jedem festen Ball, dann Ausschöpfung, liefert für den Außenanteil v_n

    J(v_n)→j−j₀,      liminf H(u_n) ≥ H(u)+liminf H(v_n).

Für j₀<j ist der Außenanteil schließlich zulässig. Da q²/(4j₀)+(Q−q)²/(4(j−j₀))=Q²/(4j), folgt e(Q)≥E_q(u)+e(Q−q). Für λ>1 ersetze f durch √λ f und die Ladung durch λq. Der Ladungsterm und T skalieren linear, W bleibt fest, und V(λρ)<λV(ρ) auf ρ>0 wegen des strikt konkaven Logarithmus. Also e(Q)<(Q/q)E_q(u) für das feste, nichttriviale u. Andererseits folgt durch Infimumbildung e(Q)≤Q e(Q−q)/(Q−q). Addition widerspricht der Zerlegung. Hier wird keine strikte Ungleichung unzulässig durch ein Infimum gezogen.

Somit j=j₀. Unterhalbstetigkeit liefert ein Minimum. Die verschwindende J-Restmasse und die untere Gewichtsschranke geben starke L²-Konvergenz von f. Die nichtnegativen, einzeln unterhalbstetigen Energieteile erreichen nun jeweils ihren Grenzwert. Normkonvergenz und schwache Konvergenz geben starke L²-Konvergenz beider Gradienten. Für den quartischen Anteil konvergiert exp(y_n/2)∇y_n schwach in L⁴ durch lokale Gleichmäßigkeit und Dichte, dann stark durch Normkonvergenz. Mit den uniformen inversen Gewichten folgt auch starke L⁴-Konvergenz der Feldgradienten. Für jede Zerlegung in zwei positive Ladungen unterhalb des Plateaus sind beide Teilminima erreicht. Die strikte Skalierung auf diesen Minimierern liefert strikte Subadditivität.

## 5 · Konsequenz und Grenze

Definiere Q⋆ als Infimum der positiven Ladungen mit e(Q)=E⋆. Stetigkeit, Monotonie, strikte Bindung und §2 ergeben E⋆/m<Q⋆≤√C. Oberhalb Q⋆ kann kein globales Minimum existieren, weil dasselbe Profil bei Q⋆ einen strikt kleineren Ladungsterm hätte. Am Endpunkt selbst stellt der Zieltyp keine Existenzforderung. Diese Argumentation betrifft ausschließlich M1. Offen bleiben die unabhängige Prüfung und die vollständige Lean-Übertragung insbesondere von Umordnung, innerem Ersatz, logarithmischer Schranke und Ringauswahl.
