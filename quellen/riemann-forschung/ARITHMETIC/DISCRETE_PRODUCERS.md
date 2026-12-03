# Arithmetische Producer: Gitterrest und Primzahlfrequenz

Zyklus 02, RH-only. Zwei getrennte, unbedingte Aussagen. Das erste Lemma schließt für ξ Nullstellen in einer expliziten beschränkten Region aus. Das zweite unterscheidet den wirklichen arithmetischen Logarithmus vom Shift, auch nach Entfernung seiner asymptotischen Konstante. Keines liefert C-BOUND auf späten Fenstern. Kein Neuheitsanspruch für Trapezregel, Euler–Maclaurin, oder Eindeutigkeit von Dirichletkoeffizienten.

## A. Quantitativer Nullstellenausschluss aus dem Ganzzahlgitter

Sei s=σ+it, H(s)=(s−1)ζ(s), mit H(1)=1 per holomorpher Fortsetzung. Für 1/2≤σ≤1 und |t|≤16/5 gilt |H(s)|>1/200. Damit ist J auf diesem Rechteck nullstellenfrei und durch J(s)=J(1−s) im gesamten offenen kritischen Streifen für |t|≤16/5. Dieser Satz ist auf den Originalkern gebunden: J(s)=s Γℝ(s) H(s)/4 für Re s>0, einschließlich s=1 durch regulären Grenzwert.

Herleitung. Definiere w(x)={x}(1−{x})/2. Zweimalige partielle Integration auf [n,n+1] ergibt (f(n)+f(n+1))/2−∫f=∫w f″. Für f(x)=x^(−s) ergibt die Summe zunächst bei σ>1

    H(s)=(s+1)/2+(s−1)s(s+1)∫₁∞ w(x)x^(−s−2)dx.

Alle Randterme am oberen Ende verschwinden; der Faktor (s−1) beseitigt die Polstelle. Weil 0≤w≤1/8, konvergiert das Integral lokal gleichmäßig und holomorph für σ>−1; auf Kompakta sind auch die Differenzenquotienten durch eine zusätzliche Logarithmusschranke integrierbar. Die Identität gilt dort nach dem Identitätssatz. Referenz: Euler–Maclaurin, DLMF §25.2(iii); die verwendete Trapezform entsteht unabhängig direkt aus der Gitteridentität.

Für |t|≤1 gilt |s|²≤2 und |s−1|²≤5/4, also |s(s−1)|≤2. Folglich

    |H(s)| ≥ |s+1|(1/2 − |s(s−1)|/[8(σ+1)]) ≥ 1/2.

Für 1≤|t|≤16/5 schreibe w=1/16+v mit |v|≤1/16. Da ∫₁∞ x^(−s−2)dx=1/(s+1), folgt

    H(s) = (s+1)/2 + s(s−1)/16 + E,
    |E| ≤ (|s(s−1)|/16) · |s+1|/(σ+1).

Mit y=σ(1−σ)∈[0,1/4] ist |s(s−1)|²=t²(1+t²)+y(y−2t²)≤t²(1+t²). Ferner |s+1|²/(σ+1)²≤1+4t²/9. Setze T=16/5. Aus (1+T²)(1+4T²/9)=350969/5625<(16·99/200)² folgt |E|<(99/200)|t|. Der Imaginärteil des expliziten Terms ist t[1/2+(2σ−1)/16], sein Betrag ≥|t|/2. Daher |H(s)|>|t|/200≥1/200. Das Argument kontrolliert eine kontinuierliche Region und braucht weder ausgewertete ζ-Nullstellen noch einen Fit oder Intervallgrid.

Für den Shift M_a(z)=cosh(a z)+cosh(a/4), a>0 und z=s−1/2, liegt der erste positive Faktornullpunkt rechts bei s=3/4+iπ/a. Für jedes a≥5π/16, insbesondere a=1 und a=4, liegt er in der ausgeschlossenen Region. Diese Shift-Kerne können daher die Gitterrest-Identität für die archimedisch entvollständigte Funktion nicht erfüllen: beim betreffenden s ist die Entvollständigung definiert und die linke Seite Null, im Widerspruch zur unteren Schranke. Dies ist ein konkreter, nicht zirkulärer Ausschluss. Das Restbudget wächst in der Höhe und dieses Argument trägt keinen Schluss für |t|>16/5.

Als quantitativer Anschluss an den Logarithmus folgt auf demselben Rechteck sogar Re(J′/J)>−2804. Setze I(s)=∫₁∞ w(x)x^(−s−2)dx. Durch lokale Dominanz darf nach s differenziert werden; |I|≤1/12 und |I′|≤1/18, letzteres aus ∫₁∞ (log x)x^(−σ−2)dx=1/(σ+1)². Es gilt H′=1/2+(3s²−1)I+(s−1)s(s+1)I′. Mit |s|, |s−1|, |s+1|≤5 ergibt das |H′|≤124/9<14. Die schon bewiesene Untergrenze |H|>1/200 liefert |H′/H|<2800.

Die archimedische Ergänzung ist in diesem Gebiet harmlos: J′/J=1/s−(log π)/2+ψ(s/2)/2+H′/H. Für Re z≥1/4 liefert DLMF (5.7.6) die absolut konvergente Darstellung ψ(z)=−γ−1/z+∑_{k≥1} z/[k(k+z)]. Jeder Summand hat nichtnegativen Realteil, da Re(z/(k+z))=(k Re z+|z|²)/|k+z|². Also Re ψ(z)≥−γ−4>−5, und Re(1/s)>0, log π<2. Die Logarithmusschranke gilt im ganzen angegebenen Rechteck; sie ist weder bloß postuliert noch aus RH rückwärts importiert. Für den Shift mit einem Pol im Inneren scheitert jede solche Schranke wegen der Approximation von links. Am rechten/oberen Rand des Rechtecks ist das Budget ebenfalls bewiesen; beim Shift mit erster Nullstelle genau auf der oberen Kante kann man horizontal innerhalb des Rechtecks von links nähern. Die analytische Trapez- und Digamma-Kette ist nicht als Ganzes in Lean formalisiert.

## B. Ein einzelner arithmetischer Frequenztest, auch nach Driftkorrektur

Sei A(s)=1/s+1/(s−1)−log(π)/2+ψ(s/2)/2 wie in JumpLog, σ>1 und R_J(s)=A(s)−J′(s)/J(s). Dann R_J(s)=Σ_{n≥2} Λ(n)n^(−s). Der Bohr-Koeffizient einer beschränkten Funktion f auf einer festen Vertikalen sei lim_{L→∞}(2L)⁻¹∫_{−L}^L f(t)e^{iat}dt, falls existent. Für R_J(σ+it) ist er Null, wenn e^a keine Primzahlpotenz ist. Beweis: absolute uniforme Konvergenz auf der Vertikalen und Mittelwert der einzelnen Exponentialfunktion. Die Division erfolgt nur in einer bereits nullstellenfreien Halbebene.

Bei J_a=J·M_a(s−1/2)/C_a und a>0, C_a>0, lautet die Faktorzerlegung

    M_a(s−1/2)=(1/2)e^{a(s−1/2)}(1+e^{−a(s−3/4)})(1+e^{−a(s−1/4)}).

Für σ>1 konvergieren die geometrischen Entwicklungen absolut. Für q_b=e^{−a(s−b)} gilt

    A−J_a′/J_a+a = R_J + a[q_(3/4)/(1+q_(3/4))+q_(1/4)/(1+q_(1/4))].

Damit ist der zusätzliche Bohr-Koeffizient bei Frequenz a genau a[e^{−a(σ−3/4)}+e^{−a(σ−1/4)}]>0. Eigene Resonanzkontrolle: selbst wenn e^a eine Primzahlpotenz ist, steigt der Koeffizient über den echten. Für a∈{1,4} ist er auf der echten Seite Null (2<e<3; 54<e⁴<55). Der naheliegende bloße Drift −a ist also nicht der eigentliche Informationsunterschied. Im strengen Sinn genügt hier ein einziger Koeffizient bei einer festen σ>1 zur Unterscheidung; keine Behauptung absoluter Minimalität über alle denkbaren Testeigenschaften.

Schärfer, für alle a>0: Der Primzahlpotenz-Support zusammen mit Nichtnegativität bei einer zweiten Frequenz genügt als Zieltest für Shifts des tatsächlichen Originals; zur Auswertung im Resonanzfall geht die Originalnormierung explizit ein. Falls q=e^a keine Primzahlpotenz ist, verletzt die erste Frequenz den Support. Falls q=p^m, m≥1, ist a=m log p. Bei 2a ist der vollständige Koeffizient des driftkorrigierten Shifts

    q^(−2σ) [ log p − a(q^(3/2)+q^(1/2)) ] < 0.

Hier stammt das Minuszeichen aus dem zweiten Glied q_b−q_b²+⋯; q² ist ebenfalls eine Potenz desselben p, der Originalkoeffizient also (log p) q^(−2σ). Jedes Eulerlogarithmus-Modell mit nichtnegativen Primzahlpotenzkoeffizienten — insbesondere die echte ζ-Funktion und ihre endlichen exakten Eulerprodukte — scheitert an mindestens einem dieser zwei Tests, wenn es mit diesem Shift identifiziert wird. Für das Resonanzglied liefert die tatsächliche von-Mangoldt-Normierung die negative Obergrenze; allein Nichtnegativität eines beliebig großen unbekannten genuine Koeffizienten reicht nicht für diese Herleitung. Der Test ist an diese Familie gebunden und wirkt in σ>1. Er schließt nicht aus, dass andere Funktionen mit nichtnegativen Primzahlpotenzkoeffizienten Nullstellen im Streifen besitzen.

Konsequenz für endliche Eulerapproximation. Bei N≥3 und σ>1 ist x↦(log x)x^(−σ) auf [N,∞) fallend. Aus 0≤Λ(n)≤log n folgt für den echten abgeschnittenen Logarithmus der uniform kontrollierte Rest

    ‖R_J(σ+i·)−Σ_{2≤n≤N} Λ(n)n^(−σ−i·)‖∞
      ≤ N^(1−σ)[ (log N)/(σ−1)+1/(σ−1)² ].

Für den driftkorrigierten Shift bleibt dagegen der Abstand zu jedem Polynom mit nur Primzahlpotenzfrequenzen bei a=1 oder 4 mindestens der positive Koeffizient oben, unabhängig von N. Die Aussage gilt ebenso für die tatsächlichen logarithmischen Ableitungen endlicher Eulerprodukte (exakte Primzahlfaktoren, sämtliche Potenzen der enthaltenen Primzahlen): auf σ>1 hat deren absolut konvergente Entwicklung ebenfalls keine Frequenz a. Dieser Detektor ist streng, aber seine Normkontrolle ist nur in σ>1 bewiesen; keine analytische Fortsetzung der Normschranke in den Streifen.

## C. Abgrenzung zum unbeschränkten Producer

A testet eine signierte, universell beschränkte Gitterdiskrepanz, nicht die positive Mangoldt-Fehlermasse aus C-BOUND. B testet Primzahlpotenz-Support und den zugehörigen uniformen Approximationsrest, aber nur in der Euler-Halbebene. Beide Punkte sind neue Bausteine im Arbeitsgraphen, keine vollständigen RH-Routen. Der nächste echte Bedarf: ein aus arithmetischen Quellen gezogenes, einseitiges und höhenrobustes Fehlerbudget; eine stärkere Norm außerhalb des Streifens genügt hierfür nicht. ALP-05 bleibt getrennt davon eine Route zur Produktion dieses Budgets.
