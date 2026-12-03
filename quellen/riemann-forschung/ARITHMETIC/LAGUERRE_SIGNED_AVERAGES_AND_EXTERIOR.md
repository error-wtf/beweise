# Bewegte arithmetische Mittel und äußere Laguerre-Moden

Ziel bleibt eine unabhängige einseitige subexponentielle Schranke für sämtliche echten Laguerre-Koeffizienten (oder bei einem festen Shift). Zwei neue analytische Anschlusslemmata; weder erfüllt die fehlende arithmetische Annahme. Keine Fits, kein externer RH-Apex. Numerische Kontrollen sind keine Beweise.

## 1. Kausales Box-Mittel: exakt arithmetische Zielgröße

Setze f(t)=e^(−t/2)P(e^t) für t≥0 und f=0 sonst; auf Re z>1/2 ist F(z)=Laplace(f)(z)=M(1/2+z), mit der korrigierten P-Rampe aus MellinFull. Für ein festes h>0 setze G_h(t)=∫_0^h f(t−u)du. Mit X=e^t, Y=max(1,e^(t−h)), gilt exakt G_h(t)=W(X)−W(Y), t≥0, mit

    W(X) = Σ_(n≤X) Λ(n)(2√X/n+2/√X−4/√n)
           −2√X log X+4(√X−1)+2(1+γ)(√X−1).

Denn in W(X)=∫_1^X P(x)x^(−3/2)dx hat jede Primrampe den unteren Endpunkt n, wo ihre integrierte Klammer null ist. Differentiation zwischen ganzen Zahlen reproduziert P(x)x^(−3/2), und Übergänge sind stetig. Dieselbe W wie der Abel-Primitive des vorherigen Tracks, jetzt als lokal nachprüfbare Differenz bei multiplikativ festen Randpunkten. Keine Positivteilbildung.

Für Re z>1/2 liefert die absolut integrierbare Fubini-Faltung

    Laplace(G_h)(z) = F(z) (1−exp(−hz))/z.

Die Umkehrung ist auf Re z=δ>0 eindeutig: |1−exp(−hz)|≥1−exp(−hδ)>0. Für jedes feste h ist der Kehrwert des Multiplikators durch C_h |z| max(1,δ^−1) beschränkt. Wenn |G_h(t)|≪(1+t)^B (B≥0) gilt, hat Laplace(G_h) auf Re z>0 eine holomorphe Integraldefinition und ist ≪max(1,δ^(−B−1)). Daher liefert Division tatsächliche Fortsetzung von F. Für |w|=r und z=(1+w)/(1−w) gilt δ≥(1−r)/(1+r), |z|≤(1+r)/(1−r); Cauchy bei r=k/(k+1) ergibt |a_k|≪(k+1)^(B+3). Dieselbe Fortsetzung gilt auch für die Laplace-Werte z±iτ (Konstanten können für festes τ von τ abhängen). Die Multiplikatornullen 2πim/h (m≠0) liegen nur auf der Randgeraden und können keinen Off-Axis-Pol verstecken.

Ein schwächer formulierter Input ohne punktweise Mittelwertkontrolle ist: Für ein festes h>0 und B≥0

    ∫_0^∞ |W(e^t)−W(max(1,e^(t−h)))|² exp(−δt) dt ≪ δ^(−B)  (0<δ≤1).

Dann liefert Cauchy–Schwarz mit zwei Faktoren exp(−δt/2) den Laplace-Betrag O(δ^(−(B+1)/2)); für δ≥1 dominiert der Wert bei 1. Auf kompakten Teilhalbebenen folgt analytische Dominanz einschließlich aller Ableitungen, indem man zuerst etwas Exponentialdämpfung abzweigt. Division und Cauchy liefern |a_k|≪(k+1)^((B+5)/2). Ziel: dieses Budget direkt mit gewichteter Primzahl-Arithmetik beweisen; es wird nicht postuliert. Weder die vorhandene (M)-Fensterabschätzung als bedingte Ein-Skalen-Aussage noch ein Periodenminor liefert dieses Budget. Die Stelle 1 im s-Koordinatensystem ist dagegen bereits für das echte M analytisch hebbar; der Anschluss an H erfolgt wie im Laguerre-Track, nicht über die Eulerreihe jenseits ihrer Konvergenz.

Im allgemeinen Signalraum ist der erste Mittelinput tatsächlich schwächer als eine punktweise polynomial-in-t Schranke auf einer der beiden Seiten: f(t)=(d/dt) sin(exp(at)), a>0, hat positive und negative exponentiell hohe Spitzen, aber |G_h|≤2 (für t<h die Differenz zur Anfangsphase). Diese Probe enthält keine Primzahlen. Speziell für echtes P ist auch die schwächere arithmetische Formulierung keine schwächere RH-Wahrheitsbedingung: sie impliziert RH wie oben; RH liefert umgekehrt |f|=O(1) durch die absolut gewichtete Nullstellenformel, also das Budget mit B=1. Kein Rückgriff auf RH in der Hinrichtung.

Gegenprobe signiertes Fenster: f(t)=e^(a t)cos(bt) für a>0,b≠0. Für t≥h ist G_h(t)=Re(e^((a+ib)t)(1−e^(−h(a+ib)))/(a+ib)). Der Faktor ist nicht null. Daher hält das Box-Budget nicht, obwohl das vorhandene signierte Gamma-Fenstergegenmodell (mit entsprechend verschobener z-Normierung) sein Gamma-Budget erfüllen kann. Man darf diese verschiedenen Mittel nicht miteinander austauschen.

**Direkter arithmetischer Versuch und Grenze.** Setze E(x)=Σ_(n≤x)Λ(n)−x und e(u)=E(exp u)/exp u. Partielle Summation vor jeder Glättung ergibt P(X)/X=1+γ+∫_1^X E(x)x^(−2)dx. Der Wert des vollen Integrals ist −1−γ: auf der reellen Euler-Geraden D(s)=−ζ′(s)/ζ(s)−1/(s−1)=1+s∫_1^∞ E(x)x^(−s−1)dx, und beim Grenzübergang s↓1 dominieren der klassische PNT-Fehler und die Laurent-Entwicklung. Damit hat die tatsächliche Box für t≥h die unabhängige Fehlerdarstellung

    G_h(t) = −2 ∫_(t−h)^t (exp(u/2)−exp((t−h)/2)) e(u) du
             −2 (exp(t/2)−exp((t−h)/2)) ∫_t^∞ e(u) du.

Dies folgt aus f(v)=−exp(v/2)∫_v^∞ e(u)du durch exaktes Aufteilen am Box-Ende t; das erste Gewicht ist nichtnegativ und die Koeffizienten der beiden Beiträge haben dasselbe Vorzeichen. Mit |e(u)|≪exp(−c√u) erhält man |G_h(t)|≪_h exp(t/2−c′√t), 0<c′<c. Das liefert eine echte, unbedingte L²-Schranke mit Dämpfung δ≥1, aber **keinen** Zugang zum kritischen Limit δ↓0. Insbesondere beseitigt das Box-Mittel im reinen Absolutbetrag die Exponentialbasis nicht. Eine Verbesserung muss eine arithmetische Auslöschung in diesen ausdrücklich gewichteten E-Integralen erzeugen und darf nicht nur stärkere Abschätzungen des PNT-Absolutfehlers ohne Potenzgewinn einsetzen.

## 2. Äußere Potenz für gleich starke Moden, kein Gram-Positivitätsersatz

Für festes τ und k≥0 betrachte b_k=a_(k+1) (unverschobenes Mellin) oder b_k=c_(k+1)(τ) (kosinusverschobener Logderiv). Die in FREQUENCY_SELECTIVE_SPECTRAL_STABILITY §3, §5 hergeleiteten Partialbruchkoeffizienten ergeben b_k=Σ_j d_j q_j^k, mit q_z=(z+1/2)/(z−3/2). Die konstanten Hadamardteile des Logderivs tragen für k+1≥1 nicht bei. Für a_(k+1) werden auch z=0 und z=−2m aus der exakten Mellin-Formel als Moden mitgenommen, nicht als weggelassener Fehler. Die Gewichte sind absolut summierbar: Logderiv-Moden bei festem τ haben d=O_τ((1+|Im ρ|)^−2); Mellin hat zusätzlich den Faktor 1/[ρ(ρ−1)]; die trivialen -2m tragen O(m^−4) bei. Moduli der Moden konvergieren gegen 1 außerhalb endlicher Mengen (Riemann–von Mangoldt plus z=−2m). Verschiedene Polstellen geben unterschiedliche q; zusammenfallende Logderiv-Pole werden vorab summiert (gleiches Vorzeichen der Vielfachheiten); bei Mellin ist jeder echte Residuenfaktor ungleich null.

Allgemeines Lemma: Seien q_j paarweise verschieden und beschränkt, Σ|d_j|<∞, d_j≠0; außerhalb jeder Scheibe Radius R>1 nur endlich viele q_j. Für H_{r,k}=(b_(k+i+j))_(0≤i,j<r) gilt

    det H_{r,k} = Σ_(|I|=r) (Π_(j∈I) d_j q_j^k) · Π_(i<j in I)(q_j−q_i)^2.

Endlich: H=V diag(d_j q_j^k) V^T mit V_ij=q_j^i; Cauchy–Binet und Vandermonde. Unendlich: absolut konvergente Einträge, Kontinuität der endlichen Determinante; die Minorensumme ist absolut konvergent durch beschränkte q und Σ_(|I|=r) Π|d_j|≤(Σ|d_j|)^r/r!. Es ist V^T, nicht V*: weder Positivität noch Fehlen von Auslöschung zwischen beliebigen komplexen Summanden ist zulässig.

Falls ein Modulus >1 existiert, ist das Maximum R_* erreicht; setze r zur Anzahl der Moden mit |q|=R_*. Alle anderen liegen unter einem R_2<R_* (wähle R_2≥1). Genau ein Indexsatz I_* enthält alle r äußersten Moden. Sein Vorfaktor C_*=(Π d_j)·Vandermonde² ist ungleich null; jeder andere Satz hat mindestens einen Faktor mit |q_j|≤R_2. Die genannte absolute Majorante liefert

    det H_{r,k} = C_* (Π_(j∈I_*)q_j)^k + O((R_*^(r−1) R_2)^k).

Insbesondere lim_(k→∞) |det H_{r,k}|^(1/k)=R_*^r, trotz gleich großer Moduli und wechselnder Phasen; aus der Leibniz-Abschätzung folgt max_(0≤j≤2r−2)|b_(k+j)|≥c R_*^k für alle hinreichend großen k. Ohne äußere Moden ist für jedes feste r die Determinante beschränkt. Ein einfacheres Gegenprüfverfahren: das Polynom ∏_(|q|>R)(T−q) im Vorwärtsshift annihiliert alle Moden oberhalb R>1, exakt, und der Rest ist O(R^k). Dieses Filterverfahren braucht Kenntnis der äußeren Moden und ist gerade deshalb kein Beweis, dass sie fehlen. Der Hankel-Detektor braucht diese Kenntnis zur Lemmavoraussetzung/Bestimmung von r, nicht zur Berechnung einzelner H aus der arithmetischen Reihe. Insbesondere wäre ein unabhängig bewiesenes subexponentielles Budget für alle festen r hinreichend, nicht eine numerische endliche Minorentabelle. Keine neue RH-Äquivalenz als Fortschrittsersatz; der Gewinn ist die phasenrobuste Blockabschätzung.

## 3. Abnahmegrenzen

GAUSS: positive Mischkernel mit bekannten Off-Axis-Nullstellen falsifizieren den Übergang von Kernel-Positivität zu Nullstellenausschluss. XI-SHIFT: die Off-Axis-Nullen aus der Shift-Mischung geben äußere Moden; die exakte von-Mangoldt-Identität hält dort nicht. Signiertes Fenster: vorhandenes Gamma-Gegenmodell plus obiger Box-Test. Dazu exakte endliche Moden mit konjugiertem dominanten Paar und Auslöschung ungerader Koeffizienten, Randmoden |q|=1 und eine ausdrücklich komplexe Gram-Gegenprobe. Siehe CHECKPOINTS/ALP_LAGUERRE/structure-controls-final.log. Kein Modell erzeugt tatsächliche Alpöge-Daten oder ersetzt echte Primzahlarithmetik.
