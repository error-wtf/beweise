# Positive Primzahlinversion: Transport und verbleibende Vorzeichenabschätzung

Für festes R>1 sei W das feste glatte Gevrey-Doppelmomentfenster der Vorgängerrechnung (W(u)=u²φ″(u), supp φ in (1,R)), K(y)=Σ W(my)/m. Alles punktweise für positive reelle Grenzen; die Summen laufen über positive ganze Zahlen ≤ der jeweiligen Grenze. Kein RH-Beweis. Die Argumente zur Primzahlinversion und zum Uhransatz wurden im Forschungsauftrag vorgeschlagen; keine Prioritätsbehauptung.

## Exakte Struktur

Schreibe B(X)=−Σ_{a,b≤H} μ(a)μ(b)K(ab/X)/(ab), H=√(RX). Dies ist die bilineare Darstellung des signierten Tests für X>R: bei der abgeschnittenen Vaughan-Identität verschwinden 2μ_{≤H} auf dem Fenster und der Term mit zwei Faktoren >H oberhalb RX. Für d=gcd(a,b), r=a/d, s=b/d gilt auf nichtverschwindenden Summanden (r,s)=(rs,d)=1; umgekehrt erzeugen diese Bedingungen alle Paare, Nullterme schaden nicht. Das Gewicht wird μ²(d)μ(r)μ(s)/(d²rs). Ist Q_d(Y;A,B) die Summe von μ(r)μ(s)K(rs/Y)/(rs) unter genau diesen beiden Teilerfremdheitsbedingungen und r≤A,s≤B, folgt

    −B(X)=Σ_{d≤H} μ²(d) Q_d(X/d²;H/d,H/d)/d².

Die Diagonale ist genau r=s=1. Für p prim, p∤d bleiben drei disjunkte Fälle: p fehlt, p|r, p|s. In den letzten beiden Fällen zieht man p genau einmal ab (bei höherer Vielfachheit war der Summand null). Der reduzierte Faktor ist wieder coprim zu p; das Vorzeichen kippt. Damit Q_d=(I−L−R_p)Q_dp mit Lf=p⁻¹f(Y/p,A/p,B), R_pf=p⁻¹f(Y/p,A,B/p). Die Operatoren erhalten die punktweise Ordnung; Q selbst ist nicht positiv. Sie kommutieren. Iteration erzeugt bei Ordnung j die Gewichte binom(j,i)/p^j und das Rechteck (Y/p^j,A/p^i,B/p^(j−i)). Für p^j>AB ist wenigstens eine Seite <1, für p^j>RY der Kern null. Teleskopieren ergibt die **exakte** inverse Summe, ohne Normannahme, auch für 2 und 3. Gleichheit am Rand wird einbezogen. Nie erst beide reellen Seiten abrunden und dann die Invariante benutzen: Summation mit ganzzahligen Indizes macht alle Abrundungen automatisch korrekt.

## Bedingter Transfer mit schwächerer Uniformität

Setze σ=1/2+ε, 0<ε<1/2. Nur AB=RY ist nötig: Start bei H/d,H/d, beide Shifts erhalten AB/Y. Noch weniger genügen die tatsächlich von den Startquadraten erreichten Punkte. Sei w(z)=(z^η+z^(−η))/2, z=A/B, 0≤η≤ε/2. Für den positiven Majoranten h=Y^(σ−1)w(A/B) gilt exakt

    (L+R_p)h = λ h,    λ=p^(−σ)(p^η+p^(−η)).

Bei η=0 ist dies der verlangte Faktor 2p^(−σ). Sonst λ≤2p^(−1/2−ε/2)<1 ab p=5. Ein einseitiges Q_d≤C h zieht Q_dp≤C h/(1−λ) nach sich, da jede Potenz positiv ist und die Reihe punktweise abbricht. Es genügt, das Budget für große Y zu beweisen: bei nichtleeren Rechtecken Y≥1/R und bei begrenztem Y sind A,B≤RY beschränkt, h ist unten positiv. Für quadratfreies d beginne mit gcd(d,6) und füge die restlichen Primteiler an. Für jedes δ>0 gilt (1−λ_p)^−1≤p^δ ab einer festen Primzahl, frühere Faktoren sind einmalig. Am Startquadrat w(1)=1. Deshalb −B(X)≤C X^(−1/2+ε) Σ d^(−1−2ε+δ) für δ<2ε. Das ist ein bedingter Transfer mit **erlaubtem Verlust bei schiefen Rechtecken**. Ein bloßes Quadratbudget genügt auf diesem Weg nicht. Man darf die geometrische Schranke nicht bei λ≥1 verwenden: Testfunktion h mit Abschneidung auf nichtleere Rechtecke sättigt aus hinreichend großen Startquadraten jede feste Anzahl voller Generationen. Das ist ein Gegenbeispiel zur normgeometrischen Abkürzung, nicht zur Möbiusschranke.

## Was die tatsächlichen Vorzeichen bereits unbedingt geben

Für e∈{1,2,3,6}, AB=RY und Y groß gilt uniform in der Form des Rechtecks sogar |Q_e| ≪ exp(−c√log Y) mit einem festen c>0. Dies ist ein Zwischensatz für die einzelnen Rechtecke, keine Quadratwurzelschranke. Nach Symmetrie A≥B≥1, also A≥√(RY). Fixiere s≤B mit (s,e)=1. Die innere Folge ist μ(r)1_{(r,es)=1}. Als exakte Dirichlet-Faltung ist sie μ * 1_{n: p|n ⇒ p|es}; lokal für p|es ist (1−z)/(1−z)=1. Setze D=es≤6A. Für jeden glatten Multiplikator n der Inversion beträgt der innere Beitrag n⁻¹ Σ_{k≤A/n} μ(k)K(nks/Y)/k (hier bedeutet „glatt“: alle Primteiler teilen D).

Für n≤√A gilt L=A/n≥√A und u=As/Y≤R. Die Summe S(L,u)=Σ_{k≤L} μ(k)K(uk/L)/k ist O(exp(−c₁√log L)) uniform für 0<u≤R. Beweis: k≤√L liefert wegen K(t)=O(t²) bereits O_R(1/L). Im Rest per Abel mit |M(t)|≤C t exp(−c₀√log t); beide Randterme und das Integral kosten höchstens C exp(−c₁√log L) mal eine feste Konstante, denn |K| ist beschränkt und ∫₀ᴿ (|K′(v)|+|K(v)|/v)dv ist endlich. Die Summe der n⁻¹ ist höchstens Π_{p|D}(1−1/p)^−1 ≪ 1+log(2D): für p≤log(2D) dominiert das teleskopierende Produkt über alle ganzen Zahlen ab 2; für größere p ist die Logsumme O(1), da ω(D)≤log D/log 2. Die äußere harmonische Summe kostet höchstens 1+log A.

Für n>√A ist Σ 1/n≤A^(−1/4) Π_{p|D}(1−p^(−1/2))^−1. Der Logarithmus dieses Produkts ist O(√log(2D)): trenne bei log(2D), summiere darunter über alle ganzen Zahlen und nutze darüber ω(D)≤log D/log 2. Die triviale innere harmonische Schranke und die s-Summe kosten zusammen O((1+log A)²). Der gesamte große-n-Term ist daher kleiner als die behauptete Schranke. Logfaktoren im ersten Term werden durch Verkleinern von c absorbiert. Diese Rechnung trennt **nicht** die zu großen Primsektoren nach Beträgen: die wesentliche Auslöschung in der langen Richtung steht vor der Abschätzung der kurzen Richtung. Als Literaturinput genügt die unbedingte klassische Mertens-Schranke, z.B. arXiv:2208.06141, Einleitung (1). Sie ist keine Potenzersparnis in Y. Ein zweiter kritischer Gewinn auf der kurzen Seite ist nicht erwiesen. Die positive Inversion transportiert, aber verbessert NICHT den Exponenten der Ausgangsfunktion. Auf ein generisches negatives Vorzeichen der kurzen Seite kann eine nur obere Schranke der langen Seite nicht angewendet werden. Vorhandene eindimensionale Primdepletion, Haar-/Large-Sieve-Energie und ALP-05 liefern diese fehlende signierte Zweifaktoraussage nicht durch die obigen Operationen.

## Die vier Ausgangstests können durch einen einzigen, schwächeren Test ersetzt werden

Sei S ein festes endliches Primzahlset, zunächst {2,3}, P sein Primorial (Produkt seiner Elemente). Definiere F_d wie Q_d, aber ersetze (r,s)=1 durch gcd(r,s)|P, für (d,P)=1. Das gestattet gemeinsame kleine Primfaktoren, nicht beliebige gemeinsame große. Wähle aus gcd(a,b) nur den zu P teilerfremden Anteil d heraus. Auf dem quadratfreien Träger ist dies eindeutig und μ(a)μ(b)=μ²(d)μ(r)μ(s), auch wenn r und s kleine Primfaktoren teilen. Somit gilt die ursprüngliche äußere Summe mit (d,P)=1 und F_d anstelle von Q_d. Für p außerhalb S und p∤d bleiben genau die drei disjunkten Fälle, und sämtliche positiven Inversionen gelten unverändert. **Es genügt ein einziger einseitiger Producer für F_1**. Er ist selbst eine konkrete arithmetische Summe; keine Verschärfung zu einer zweiseitigen Schranke. Äquivalent zerlegt F_1 sich nach dem kleinen ggT h|P als Summe der positiv gewichteten Q_h(Y/h²;A/h,B/h)/h². Gegenseitige Kompensation der vier Ausgangsgrößen darf somit im Producer bleiben. Dieser Satz behauptet nicht, diese Kompensation sei bereits quantitativ stark genug.

Eine weitere Abschwächung: für jedes feste 0<ε<1/2 wähle η=1/2−ε und nimm alle Primzahlen mit p^(−2ε)+1/p≥1 sowie 2 und 3 in S auf. Das Set ist endlich. Bei allen übrigen Primzahlen ist der Eigenwert genau p^(−2ε)+p^(−1)<1 und geht gegen null, somit gilt der gleiche d^δ-Transfer. Auf AB=RY ist der benötigte Majorant proportional zu A^(−1+2ε)+B^(−1+2ε). Man braucht also nur eine obere Schranke nach der **kürzeren** Seite, nicht die Quadratwurzel des Produkts auf jedem Rechteck. Die Konstante und S dürfen von ε abhängen, nicht von X. Bei beschränkter kurzer Seite ist diese Forderung trivial (|K(u)|≤C u und AB=RY). Für wachsendes X ist das keine Wahl eines wachsenden Sieblimits. Die zuvor bewiesene exp(−c√log Y)-Abschätzung gilt auch für dieses feste F_1 durch die endliche h-Zerlegung; für kleine h und große Y bleibt log(Y/h²) vergleichbar mit log Y. Sie deckt bereits Rechtecke mit min(A,B)≤exp(c'√log Y) für hinreichend kleines c' ab. Wirklich offen bleiben darunter insbesondere die großen annähernd quadratischen Boxen. Diese Reduktion gewinnt keine fehlende Quadratwurzel auf dem Quadrat selbst.

## Technischer Abschluss zur Stütze, getrennt vom Producer

Für U=Σ μ²(n)W(n/X)/n sei g(u)=W(u)/u auf der positiven Halbachse, sonst null. Benötigt: g ist Schwartz, flach bei 0 und ∫g=0. Das gilt für W=u²φ″ per Integration; für den früheren physischen Stütztest nimmt man **stattdessen** W=uJ(u), g=J mit ∫J=0. Gleiche Technik, nicht dieselbe Summe. Quadratteiler liefern exakt U=Σ μ(d)K(d²/X)/d²=X⁻¹Σ μ(d)f(d/Y), Y=√X, f(v)=K(v²)/v²=Σ_m g(mv²). Poisson gibt f(v)=v⁻²Σ_{k≠0} ĝ(k/v²). Nach j Ableitungen ist jeder Term ein konstanter Faktor mal v^(−2−j)(k/v²)^l ĝ^(l)(k/v²), 0≤l≤j. Für 0<v≤1 dominiert C v^(2N−2−j)Σ |k|^(−N) für beliebiges N>1 (Schwartz). Dies beweist die flache Fortsetzung bis zu jeder Ordnung; am oberen Rand verschwinden die Terme glatt. Partielle Summation über das ganze Intervall gibt ohne Randterm −(XY)⁻¹∫ M(t) f′(t/Y)dt. Bis √Y kosten |M(t)|≤t und beschränktes f′ nur O(1/X). Darüber ist log(2+t)≫log Y und ∫t|f′(t/Y)|dt=Y²∫v|f′(v)|dv. Also |U|≪ X^(−1/2)log^(−N)X für jedes feste N. Ohne Nullmoment entsteht ein Hauptterm; signed und sign-blind sind nicht austauschbar.

## Beweisumfang

Exclusion.lean: Möbiusprodukte, Primvorzeichen, allgemeines endliches Teleskop und einseitiges geometrisches Budget. exact.py: rationale Gleichheit sämtlicher Produktkoeffizienten in sechs Boxen, einschließlich leerer Seiten, Diagonalen und nichtganzer Grenzen. Die analytischen Sätze und die Bindung der abstrakten Operatoren an Q sind Papierbeweise, keine vollständige Lean-Formalisierung. RH bleibt offen.

## Formalisierte Stütze (SquarefreeSupport.lean, 04.12.2026)

Die algebraischen Schritte des Abschnitts "Technischer Abschluss zur Stütze" sind jetzt in Lean bewiesen (Nanoda-Replay, nur propext, Classical.choice, Quot.sound):

- `moebiusSq_sum`: μ(n)² = ∑_{d ∣ n, d² ∣ n} μ(d) für alle n. Quadratfreies n: nur d = 1. Sonst wähle ein Prim p mit p² ∣ n; auf den quadratfreien d mit d² ∣ n ist d ↦ p·d eine Paarung zwischen "p ∤ d" und "p ∣ d", und μ(p·d) = −μ(d); nichtquadratfreie Summanden sind null. Kein Zerlegungs- oder Multiplikativitätsargument nötig.
- `reindex`: exakte Umordnung mit Cutoff N: ∑_{1≤n≤N} μ(n)² g(n) = ∑_{1≤d≤N} μ(d) · ∑_{1≤m≤N, d²m≤N} g(d²m). Alle Rundungsgrenzen sind im Cutoff; Fubini über die endlichen Paare (d, m) mit d²m = n.
- `weightFactor`: für g(n) = w(n)/n tritt der Faktor 1/d² aus der inneren Summe heraus (d ≥ 1, auch m = 0).
- `abel`: diskrete partielle Summation ∑_{k≤D} a_k f_k = M(D+1)·f_D − ∑_{k<D} M(k+1)·(f_{k+1} − f_k) mit M(k) = ∑_{i<k} a_i, in jedem kommutativen Ring.
- `transferTrivial`: |f(k)| ≤ F und |f(k+1) − f(k)| ≤ L/Y (L ≥ 0, Y > 0) liefern |∑_{k≤D} μ(k) f(k)| ≤ F·(D+1) + L·D(D+1)/(2Y) — nur mit der trivialen Schranke |M(k)| ≤ k. Das ist der "untere Bereich" der Stützenabschätzung; der Logarithmusgewinn im oberen Bereich braucht die klassische Mertens-Schranke M(t) ≪_A t/log^A t und bleibt Papierbeweis (Literaturinput).

Nicht in Lean: die Poisson-Darstellung von f(v) = K(v²)/v², die flatte Fortsetzung am Ursprung und die Identifikation der Cutoff-Summen mit den kompakten Trägern. support_check.py prüft die Identitäten numerisch (μ²-Identität für n ≤ 20000 exakt; Cutoff-Umordnung und Abel auf 1e-14) und liefert eine Doppelkontrolle für U(X) = ∑ μ(n)² W(n/X)/n mit W = u²φ″, φ symbolisch differenziert: ein STEP-Fenster φ = a/(a+b) ohne Nullmoment erzeugt den Hauptterm (6/π²)·∫W(u)du/u = −6/π² (gemessen −0,5146, −0,6118, −0,6085, −0,6079 für X = 10³…6·10⁵; Differenz zu −6/π²: 9,3e−2, 3,8e−3, 5,4e−4, 4,0e−5); ein BUMP-Fenster φ = a·b mit Nullmoment zeigt keinen Hauptterm (U = −2,6e−3, −3,9e−4, +7,7e−5, −3,9e−5; √X·|U|·log X ≤ 0,6 an diesen vier Punkten). Das ist eine Plausibilitätskontrolle, kein Beweis der Abschätzung für jedes A.

## ggT-Zerlegung formalisiert (GcdSplit.lean, 04.12.2026)

Die Identität des Auftrags (a = dr, b = ds, d = ggT(a, b)) ist jetzt in Lean bewiesen (Nanoda-Replay, nur Standard-Axiome):

- `moebius_gcd_split`: für quadratfreie a, b gilt μ(a)μ(b) = μ(d)²μ(r)μ(s) mit d = ggT(a, b), r = a/d, s = b/d — Multiplikativität von μ unter teilerfremden Faktoren, kein Zerlegungsargument.
- `gcd_split_structure`: quadratfreie Paare liefern (r,s) = 1, (d,r) = 1, (d,s) = 1.
- `gcd_split_squarefree`: unter Teilerfremdheit ist d·r genau dann quadratfrei, wenn d und r quadratfrei sind (Indexmengen-Brücke).
- `gcd_split_reconstruct`: aus ggT(r,s) = 1 folgt ggT(dr, ds) = d.

Indexmengen: quadratfreie Paare (a,b) ↔ Tripel (d,r,s) mit d, r, s quadratfrei, (r,s) = 1, (rs,d) = 1. Tripel mit (r,s) = 1, aber (rs,d) ≠ 1, gehören nicht zur Q_d-Summe: dort ist μ(dr)μ(ds) = 0 (dr oder ds hat einen Quadratteiler), aber μ(d)²μ(r)μ(s) ≠ 0 (Beispiel d = 2, r = 2, s = 3: 0 gegen 1). Die Bedingung (rs,d) = 1 ist deshalb keine Formalität. Für die Identität T_W = −Σ_d μ(d)²/d² · Q_d ist (rs,d) = 1 nicht automatisch aus (r,s) = 1 (Gegenbeispiel a = 4, b = 6: d = 2, r = 2, s = 3, μ(4)μ(6) = 0, aber μ(d)²μ(r)μ(s) = 1); es folgt daraus, dass nur nichtverschwindende Beiträge betrachtet werden. Q_d muss die Bedingung (rs,d) = 1 deshalb selbst tragen, wie im Auftrag angelegt.

gcd_split_check.py (exakt, rationale Arithmetik): Identität für alle quadratfreien Paare a, b ≤ 400 ohne Abweichung; Indexbijektion 361 = 361, 403 = 403, 1369 = 1369; gewichtete Identität Σ_{a≤A,b≤B} μ(a)μ(b)/(ab)·h(ab) = Σ_{Tripel} μ(d)²μ(r)μ(s)/(d²rs)·h(d²rs) für A = B = 48 mit h(n) = 1/n² und h(n) = (−1)^Ω(n)/n rational exakt gleich. `GcdRearrange.lean` formalisiert Hin- und Rückabbildung und die gewichtete wie ungewichtete endliche Umordnung für beliebige Produktgewichte auf dem ganzzahligen Quadrat. Unabhängige Koeffizientenprüfung: `gcd_rearrange_check.py`. Der Satz beweist keine analytische Auslöschung.

## Diagonal/Rest-Faktorisierung auf Koeffizientenebene (ResidualFactor.lean, 04.12.2026)

C_p(x,y) = 1 + xy/(1−x−y) = (1−xy)⁻¹·R_p(x,y), R_p(x,y) = 1 + xy(x+y−xy)/(1−x−y). In Lean bewiesen: die Restkoeffizienten r(i,j) = c(i,j) − c(i−1,j−1) sind nichtnegativ (Pascal-Binärdifferenz), r(0,0) = 1, r(1,1) = 0, und jeder andere nichtverschwindende Term hat Gesamtgrad ≥ 3; die Diagonalfaltung c(i,j) = Σ_k r(i−k,j−k) ist exakt. Auf der kritischen Diagonalen x = y = p^{−1/2} ist R_p = 1 + t³(2−t)/(1−2t) ≤ 1 + 15·p^{−3/2} für p ≥ 5 (Zertifikat: (2−t)/(1−2t) ≤ 15 ⟺ 29t ≤ 13, und 1/√5 ≤ 13/29 wegen 841 ≤ 845), und der Überschuss Σ_{p≥5}(R_p−1) ist summierbar — also Π_{p≥5}R_p < ∞. Der logarithmische Endpunktverlust liegt vollständig im Diagonalfaktor (1−xy)⁻¹.

Kontrollen (residual_factor.py, exakt bzw. numerisch): globale Faltung c(u,v) = Σ_{d|ggT(u,v), (d,P)=1} r(u/d,v/d) für S = {2,3} und S = {2,3,5,7} ohne Abweichung; D(H) = Σ_{d≤H,(d,P)=1} R(H/d)/d stimmt für H = 100, 300, 1000, 1500 exakt mit der direkten Summe überein (2,4856; 3,3126; 4,2775; 4,5657) — die Aufspaltung Diagonal/Rest ist eine Identität, keine Abschätzung; Π_{p≤10⁶}R_p = 5,137 (Maximalverhältnis (R_p−1)/p^{−3/2} = 14,71 bei p = 5).

Restmoment (RH-02): Σ r(u,v)/(uv)^{1−σ} = Π_p R_p(p^{−(1−σ)}, p^{−(1−σ)}) ist endlich genau dann, wenn (i) die lokale Reihe am kleinsten Restprimzahl konvergiert, 2p₁^{−(1−σ)} < 1, und (ii) Σ_p p^{−3(1−σ)} < ∞, d. h. σ < 2/3. Mit S = {2,3,5,7} (p₁ = 11) ist (ii) die bindende Schranke: σ < 2/3; mit S = {2,3} (p₁ = 5) gilt (i) nur für σ < 1 − log2/log5 = 0,569 — die 5 muss in der Ausgangsklasse sein, sonst divergiert das Moment früher (numerisch: σ = 0,6 → lokal ∞ bei p = 5; mit p₁ = 11 konvergent). Daraus elementar Σ_{uv>L} r(u,v)/(uv) ≤ R_σ·L^{−σ} (Kontrolle auf der Box PASS). Die Diagonalsummation X^{−q}Σ_{d≤√(RX)}d^{2q−2} = O(X^{−1/2}) für q > 1/2 und die Rechteck-/Rundungsfragen sind Papierherleitung; nicht in Lean.

## Paritätszerlegung der kritischen bilinearen Möbius-Summe (VaughanIdentity.lean, bilinear_mu.py, 04.12.2026)

Signierter Ausgangsproducer T_W(X) = −Σ_{a,b} μ(a)μ(b)/(ab)·K(ab/X). Vaughan-Identität auf der Ebene arithmetischer Funktionen in Lean bewiesen (VaughanIdentity.lean, 5 Deklarationen): μ = 2a − a∗a∗ζ + (μ−a)∗(μ−a)∗ζ für JEDES a (also auch für die glatte Abschneidung a = μ·χ ohne jede Glattheitsannahme), dazu μ∗μ∗ζ = μ und die Paritätsbuchhaltung μ(a)μ(b) = (−1)^(ω(a)+ω(b)) auf quadratfreien a, b: die Diagonale a = b liegt vollständig in der geraden Klasse. Per Koeffizient bis n = 4000 exakt geprüft (0 Abweichungen).

Exakte Zerlegung auf dem quadratfreien Träger: Σ_gerade = (Σ_alle + T)/2, Σ_ungerade = (Σ_alle − T)/2 mit dem vorzeichenlosen Gewicht μ²(a)μ²(b)/(ab) in Σ_alle. Die Diagonale a = b ist Σ_m μ²(m)/m²·K(m²/X) = (3/π²)·X^{−1/2}·∫K(u)u^{−3/2}du + O(X^{−3/4}·log) (elementar über Σ_{m≤x}μ²(m) = (6/π²)x + O(√x)); für die Glocke K(u) = exp(−((u−1,5)/0,18)²) auf [1,2] ist der konstante Faktor 0,053516, numerisch 0,0549/0,0544/0,0533/0,0535/0,0534 für X = 10⁵…10⁹.

Numerik (CPU, bilinear_mu.py; ausgeglichene Box a, b ≤ 2√(2X)): historische Stichproben der Paritätsklassen (in √X-Einheiten 667/667 bei 10⁸, 2109/2109 bei 10⁹), signierte Differenz √X·T: +0,12, +0,41, +0,28, +0,006, −0,41; der nichtdiagonale Rest √X·(T − D): +0,066, +0,356, +0,228, −0,048, −0,468. Aus diesen Stichproben folgt weder eine exakte Größenordnung noch Schärfe der Box-Schranke. Was fehlt, ist der Beweis, dass die Paritätsklassen bis auf O(X^{−1/2}log^C) denselben asymptotischen Wert haben; klassische bilineare Möbius-Abschätzungen (Literaturinput, hier nicht verifiziert) liefern nur log^{−A}-Ersparnisse gegenüber O(1). Kein Fortschritt an der Schranke beansprucht; neu sind die exakte Zerlegung, der explizite Diagonalterm und die numerische Lokalisierung der wahren Größenordnung.

[Nachprüfung 04.12.2026 (box_vs_full.py): Die fünf Werte +0,12, +0,41, +0,28, +0,006, −0,41 stammen aus zwei verschiedenen Summationsgebieten. Der Standardsieb von bilinear_mu.py läuft mit fester Grenze B₀ = 2√(2·10⁷) ≈ 8946 für alle X; für X = 10⁵ und 10⁶ ist das Gebiet deshalb ein Rechteck {a ≤ 2√(2X), b ≤ 8946} (bei 10⁵ reicht b bis zum Zehnfachen der Box-Grenze 894), erst ab 10⁷ (und im 10⁸/10⁹-Lauf) die echte balancierte Box. Mit demselben Glockenkern gemessen: Rechteck +0,1209 / +0,4103 / +0,2811 (reproduziert), echte Box +0,1067 / +0,0993 / +0,2820. „Ohne Wachstum" war eine Inferenz aus fünf Punkten einer fluktuierenden Größe über knapp zwei Größenordnungen (0,006 … 0,41, nicht vier); die Messung im nächsten Abschnitt ersetzt sie.]

## Box gegen volle Summe: Koeffizienten und Grenzen (box_vs_full.py)

Nicht verwechseln: Für den Vaughan-Produktkern K_W(y) = Σ_c W(cy)/c (einfacher Pol Ŵ/ζ) gilt exakt B_{K_W}(X) = −T_W(X) für X > R (`vaughan_box_identity.py`, exakt in rationaler Arithmetik; [RH_GRENZEN.md §3e](RH_GRENZEN.md)); für den allgemeinen Glockenkern dieser Untersuchung (Doppelpol K̂/ζ²) gilt das nicht (Gegenprobe F_K + B_K ≠ 0).

Kernel-geprüft seit 04.12.2026 (`MuMuCoefficients.lean`, 7 Deklarationen): (μ∗μ)(n) ≠ 0 ⟹ n = a·b mit quadratfreien a, b (`mumu_ne_zero_split`) und p³ ∤ n für jede Primzahl p (`mumu_eq_zero_of_prime_cube_dvd`); (μ∗μ)(m) = μ(m)·τ(m) für quadratfreies m (`mumu_squarefree`), (μ∗μ)(d²) = 1 für quadratfreies d (`mumu_square`) und (μ∗μ)(d²·m) = μ(m)·τ(m) für quadratfreie, teilerfremde d, m (`mumu_coefficient`, Multiplikativität der Faltung). τ(m) ist dabei die Teileranzahl; τ = 2^ω auf quadratfreiem m ist eine Papiernotiz. Exakte Kontrolle `mumu_check.py` (Trial-Division, n ≤ 5000): Träger, Wert und p³-Verschwinden für alle n; Gegenproben 4 → +1, 8 → 0, 12 → −2, 36 → +1, 72 → 0. Das sind Koeffizientenaussagen; keine Aussage über Summen oder Schranken.

Schreibe n = d²m mit d,m quadratfrei und teilerfremd, falls n kubikfrei ist. Jeder Primfaktor von d muss einmal in jedes der beiden quadratfreien Faktoren eingehen; jeder Primfaktor von m muss genau einer Seite zugeteilt werden. Damit lauten die Koeffizienten der vollen Summe μ(m)·2^ω(m) und die der Box μ(m)·#{r | m : dr≤H, d(m/r)≤H}. Für nicht kubikfreies n sind beide null. Dies folgt auch aus den lokalen Faltungskoeffizienten (1−z)²=1−2z+z². Gegenprobe n=4: 2·2 trägt +1 bei; die frühere Beschränkung auf quadratfreie Produkte ist widerlegt. Bei n=8 ist der Koeffizient null. Für n mit d=1 bleibt die Lean-Vorzeichenidentität `moebius_split_sign` unverändert gültig. Die exakte endliche Gegenrechnung gegen die ursprüngliche Doppelsumme steht in `gcd_rearrange_check.py`.

Die beobachtete Korrelation gilt für ein endliches Gitter und ein konkretes abgeschnittenes Glockengewicht, nicht als einheitliche Vergleichsschranke. Die frühere Mittelwert-/Zufallszeichenerklärung und der daraus behauptete allgemeine Skalierungsfaktor sind zurückgezogen. Auch das frühere numerische Modell 0,157·log X verwendete eine falsche Potenz von ζ′(ρ). Für den isolierten log-X-Term der bis γ≤100 abgeschnittenen Summe ist der Koeffizient an einer einfachen Nullstelle K̂(ρ−1)/ζ′(ρ)². Das Programm berechnet den Langintervall-RMS des isolierten Koeffizientensignals (Mittel über log X), nicht den RMS der ganzen Summe auf dem Messgitter.

[HERGELEITET, Papier] Für ein glattes, kompakt in (1,2) getragenes K und eine feste Abschneidegrenze H ist die Box exakt das Mellin-Integral von K̂(s)X^sD_H(s)², wobei D_H(s)=Σ_{n≤H}μ(n)n^{−1−s}. Für dieses glatte K ist die Integrationslinie frei wählbar. RH und partielle Summation liefern |D_H(−1/2+it)|≪_ε(1+|t|)H^ε; das Polynomwachstum in t ist durch den schnellen Abfall von K̂ integrierbar. Damit folgt für H≍√X die Box-Schranke O_{K,ε}(X^(−1/2+ε)). Die Umkehrung ist nicht gezeigt. Anders als die volle Faltung hat das endliche Dirichlet-Polynom keine Zetapole. Die Stichprobe schließt keinen Logarithmusexponenten aus.

GPU-Zwilling (bilinear_mu.cu, hierarchische Summation) liegt bei; Kompilierung auf ERROR derzeit blockiert (nvcc 12.9 gegen glibc ≥ 2,41: cospi/sinpi/rsqrt-Deklarationskonflikt, gcc-16 von nvcc nicht unterstützt) — die großen Läufe liefen CPU (15 s für X = 10⁹).

## RH-Grenzen (RH_GRENZEN.md, rh_consistency.py, 04.12.2026)

Der unverwogene Anteil (a = 1) des signierten Producers ist über die Mellin-Darstellung äquivalent zu RH; unconditional liefert die klassische Mertens-Schranke nur T_W ≪ log X·exp(−c√log X). Numerischer Gegenbeispielversuch: Sieb validiert gegen OEIS A084237 (M(10⁴) = −23 … M(10⁸) = 1928), √X·S(X) = −0,166 … +0,005 für X = 10⁴…10⁸ — kein Wachstum, kein Gegenbeispiel, kein Beweis. Ein Gesamtbeweis des Producers wäre ein RH-Beweis; nicht beansprucht.

## ParityIndicator.lean (04.12.2026, 5 Deklarationen, kernel-geprüft)

`neg_one_pow_parity` ((−1)^n nach Parität aus pow_mul/pow_two/pow_succ), `parity_indicator` (auf quadratfreien a, b ist (1+μ(a)μ(b))/2 exakt der Indikator „Ω(a)+Ω(b) gerade"), `even_class_decomp` (endliche Summe über die gerade Klasse = Mittel aus vorzeichenloser und signierter Summe, a, b ≤ N). Dazu seit dem 04.12.2026 (zweiter Durchgang): `moebius_split_sign` (μ(d)μ(n/d) = μ(n) für quadratfreies n, d ∣ n — Coprime d (n/d) aus `Nat.squarefree_mul_iff`, Multiplikativität von μ) und `moebius_split_sign_pow` (= (−1)^Ω(n)); sie tragen den Mechanismus des Abschnitts „Box gegen volle Summe". Nur Standard-Axiome; Replay: siehe [Prüfstand](../../PRUEFSTAND.md). Der 10⁹-Lauf von rh_consistency.py war in 25 min nicht fertig (reiner Python-Sieb); Stand bleibt 10⁸.

## Multilinear.lean (04.12.2026, 2 Deklarationen, kernel-geprüft)

`multilinear_parity` (Π μ(aᵢ) = (−1)^{ΣΩ(aᵢ)} über Listen quadratfreier Zahlen), `multilinear_parity_two`. Multilineare Formen: Dirichlet-Reihe 1/ζ^k, k-fache Pole, Ordnung X^{−1/2}log^{k−1}X — keine Verbesserung gegenüber bilinear (RH_GRENZEN.md §3d). »Singleton-Primfaktoren« (in der Sitzung undefiniert) als gcd-Zerlegung gelesen: durch GcdSplit.lean abgedeckt.

## Modulare Phasengeometrie mod 9 (ModularPhaseMod9.lean, 14.12.2026, 17 `#print axioms`-Theoreme, 89 Replay-Theoreme, kernel- und Nanoda-geprüft)

Formalisiert die Gruppen-, Charakter-, L-Reihen-, Mertens-Brücken-, bilineare `μ∗μ`- und Gegenbeispielstruktur modulo 9 (nur `[propext, Classical.choice, Quot.sound]`):

- **P1 (Einheitengruppe `(ZMod 9)ˣ`):** `zmod9_units_card` (Ordnung `6`), `zmod9_generator_powers` (Erzeuger `2`, Potenzfolge `1, 2, 4, 8, 7, 5`, `2⁻¹ = 5`, `2³ = -1`), `zmod9UnitsEquivZMod2ProdZMod3` (`C₆ ≃* C₂ × C₃`), Unterscheidung von multiplikativer Inversion (`2 ↔ 5`, `4 ↔ 7`, `1, 8` fest) und Vorzeichenumkehr (`1 ↔ 8`, `2 ↔ 7`, `4 ↔ 5`).
- **P2 (Dirichlet-Charaktere & DFT mod 9):** `chi9_mul` (vollständige Multiplikativität), `chi9_periodic` (9-Periodizität), `chi9_eq_zero_of_three_dvd` (Verschwinden für `3 ∣ n`), `chi9ZMod_neg` (Parität `χ_k(-u) = (-1)^k χ_k(u)`), `chi9_orthogonality_row`, `chi9_orthogonality_col`, `mod9_dft_inversion_and_parseval` (exakte DFT-Umkehr und Parseval `∑ |M̂_k|² = 6 ∑ |M_u|²`).
- **P3 (Hauptcharakter-L-Reihe):** `principal_L_series_eq_zeta_factor` (`∑' n, χ₀(n) n⁻ˢ = (1 - 3⁻ˢ) ∑' n, n⁻ˢ` für `1 < Re(s)`), `mod9_residue_class_sum_split` (Zerlegung in die vier Inversionsblöcke `{1}`, `{8}`, `{2, 5}`, `{4, 7}`).
- **P4 (Exakte Mertens-Brücke):** `mertens_eq_principal_sub` (`M(X) = A(X) - A(X/3)` mit `A(X) = ∑_{n≤X, 3∤n} μ(n)`), `principal_eq_sum_mertens_div` (`A(X) = ∑_{j<K} M(X/3^j)`), `mertens_O_iff_principal_O` (`M(X) = O(X^α) ⟺ A(X) = O(X^α)` für alle `α > 0`, inkl. `α = 1/2 + ε`).
- **P5–P6 (`μ∗μ`-Faltung & Orthogonalitäts-No-Go):** `modular_mumu_convolution` (`(μχ_k) ∗ (μχ_k) = χ_k (μ∗μ)`), `modular_mumu_bilinear_sum` (`∑_{n≤X} χ_k(n)(μ∗μ)(n) = ∑_{ab≤X} (μχ_k)(a)(μχ_k)(b)`), `orthogonality_nogo_counterexample` (explizite Gegenfolge auf `n ≡ 1 (mod 9)`, deren `χ₀`-Summe linear wie `(N+8)/9` wächst — Charakterorthogonalität allein liefert keine RH-Schranke).

**Explizite Abgrenzung:** Bewiesen sind die endliche Gruppen- und DFT-Struktur, die `Re(s) > 1`-Identität, die exakte Rekursion `M(X) = A(X) - A(X/3)` samt `O(X^α)`-Äquivalenz und die bilineare `μ∗μ`-Identität. Eine unbedingte Schranke `A(X) = O_ε(X^{1/2+ε})` (und damit ein RH-Beweis) ist **nicht** gezeigt; die Wahl von Modul `9` ist eine untersuchte Modellstruktur ohne postulierte Sonderrolle gegenüber anderen ungeraden Primzahlpotenzen.

## Mellin-Landau-Brücke und Off-Axis-Energiedetektor (LandauMellinBridge.lean, 14.12.2026, 5 `#print axioms`-Theoreme, 23 Replay-Theoreme, kernel- und Nanoda-geprüft)

Formalisiert die beiden elementaren Vergleichsbausteine zwischen unserem Mellin-Ansatz und der Alpöge–Rubinstein-Reduktion (nur `[propext, Classical.choice, Quot.sound]`):

- `mellin_weight_integral`: $\int_{n}^{\infty} (\frac{1}{n} - \frac{1}{y}) y^{-s}\,dy = \frac{n^{-s}}{s(s-1)}$ für $n \ge 1,\ 1 < \operatorname{Re}(s)$, und `mellin_const_integral`: $\int_{1}^{\infty} c_0 y^{-s}\,dy = \frac{c_0}{s-1}$.
- `offAxisEnergy_on_axis`: für $F_{\delta,\gamma}(u) = 4\cosh(\delta u)\cos(\gamma u)$ gilt auf der kritischen Geraden ($\delta = 0, \gamma > 0$) exakt $E_{0,\gamma}(U) = 8U + \frac{4\sin(2\gamma U)}{\gamma}$ und $|E_{0,\gamma}(U) - 8U| \le \frac{4}{\gamma}$.
- `four_cosh_sq_ge_exp` & `offAxisEnergy_off_axis_lower`: für $U \ge 0$ gilt punktweise $4\cosh^2(\delta u) \ge e^{2\delta u}$ und $E_{\delta,\gamma}(U) \ge 2\int_0^U e^{2\delta u}(1+\cos(2\gamma u))\,du$.

**Abgrenzung:** Dies beweist die Mellin-Kernidentitäten und die Einzelmoden-Energieunterscheidung; das einseitige globale Landau-Prinzip und die spektrale Lokalisierung gegenüber dem vollständigen Primzahlspektrum bleiben offen.

## Primzahlphasen-Torus und bilineare Möbius-Fourier-Brücke ([TorusMoebiusMellin.lean](TorusMoebiusMellin.lean), 14.12.2026, 5 `#print axioms`-Theoreme, 33 Replay-Theoreme, kernel- und Nanoda-geprüft)

Formalisiert die exakte Fourier-Darstellung der bilinearen Möbius-Summe `B(X)` und des primorial-gesiebten Rechteckterms `F_1(Y; A, B)` mittels Carmens Primzahlphasen-Polynomen `M_H(t)` und `M_{A,d}(t)` (nur `[propext, Classical.choice, Quot.sound]`):

- `prime_phase_factorization`: für `n ≥ 1` gilt $e^{it\log n} = \prod_{p \in \mathrm{primeFactors}(n)} e^{it v_p(n) \log p}$.
- `bilinear_B_eq_fourier_M_sq`: für `K(y) = √y · k(log y)` mit Fourier-Umkehr $k(v) = \frac{1}{2\pi}\int_{\mathbb{R}} \widehat{k}(t)e^{itv}\,dt$ (`Integrable khat`) gilt exakt
  $$-\sum_{a,b \le H}\frac{\mu(a)\mu(b)}{ab} K\left(\frac{ab}{X}\right) = \frac{1}{2\pi\sqrt{X}}\int_{\mathbb{R}} \widehat{k}(t)e^{-it\log X} M_H(t)^2\,dt$$
  mit $M_H(t) = \sum_{n=1}^{H} \frac{\mu(n)}{\sqrt{n}} e^{it\log n}$.
- `coprime_primorial_indicator_eq_sum`: für quadratfreie $P$ und $a \in [1, A], b \in [1, B]$ (mit $a$ quadratfrei) ist $\mathbf{1}_{\gcd(a,b) \mid P} = \sum_{d \le \min(A,B),\, \gcd(d,P)=1,\, d \mid a,\, d \mid b} \mu(d)$.
- `F1_eq_fourier_M_div`: exakte Fourier-Darstellung der mit $\mathbf{1}_{\gcd(a,b)\mid P}$ gesiebten Rechtecksumme $F_1(Y; A, B)$ über $\sum_{d} \mu(d) M_{A,d}(t) M_{B,d}(t)$.
- `M_sq_ne_normSq_counterexample`: Gegenbeispiel $M_2(t)^2 \neq \|M_2(t)\|^2$ bei $t = \frac{\pi}{2\log 2}$ — belegt formal, dass die Phase in $M_H(t)^2$ bei einer Schrankenabschätzung nicht durch $|M_H(t)|^2$ ersetzt werden darf.

**Explizite Abgrenzung:** Bewiesen sind die exakten Fourier- und Primorial-Siebidentitäten sowie die Phasen-Nichtersetzbarkeit. Die einseitige globale Integralabschätzung $\operatorname{Re}\int \widehat{k}(t) e^{-it\log X} M_H(t)^2\,dt \le C_\varepsilon X^\varepsilon$ und damit ein unbedingter RH-Abschluss bleiben offen.

## Gerichtete Korrelation, Torus-Haar-Mittel & Off-Axis-Detektor ([DirectedCorrelationAndTorus.lean](DirectedCorrelationAndTorus.lean), 14.12.2026, 16 `#print axioms`-Theoreme, 63 Replay-Theoreme, kernel- und Nanoda-geprüft)

Formalisiert die Phase-II-Synthese (nur `[propext, Classical.choice, Quot.sound]`):

- **Richtungsumkehr & Polarisation:** `M_poly_neg_eq_star` ($\overline{M_H(t)} = M_H(-t)$), `M_poly_mul_neg_eq_normSq` / `M_poly_mul_neg_eq_quotient_sum` ($M_H(t)M_H(-t) = \|M_H(t)\|^2$ mit Quotientenfrequenzen $a/b$) vs. `M_poly_sq_eq_product_sum` (Produktfrequenzen $ab$), `normSq_sub_re_sq` ($\|M_H(t)\|^2 - \operatorname{Re}(M_H(t)^2) = 2(\operatorname{Im} M_H(t))^2$) sowie `M_poly_sq_even_part` / `M_poly_sq_odd_part`.
- **Abgeschnittene Koeffizienten $c_H(n)$:** `cH_eq_mumu_of_le` ($c_H(n) = (\mu*\mu)(n)$ für $1 \le n \le H$), `cH_eq_zero_of_prime_cube_dvd` ($p^3 \mid n \implies c_H(n) = 0$ für alle $H$) und `M_poly_sq_eq_sum_cH`.
- **Torus-Haar-Mittel:** `circle_phase_integral` ($\frac{1}{2\pi}\int_0^{2\pi} e^{ik\theta}\,d\theta = \mathbf{1}_{k=0}$), `torusAvg_sq_eq_one` ($\int_{\mathbb{T}^d} P_H(\theta)^2\,d\theta = 1$) und `torusAvg_normSq_eq` ($\int_{\mathbb{T}^d} |P_H(\theta)|^2\,d\theta = \sum_{n=1}^H \frac{\mu(n)^2}{n}$).
- **Komplexe Volterra-Zerlegung & exponentieller Off-Axis-Detektor:** `cos_complex_split`, `volterra_off_axis_re_im`, `offAxisEnergy_off_axis_closed` und `offAxisEnergy_exp_lower`.

Siehe auch die gebündelten Phase-II-Dokumente unter [`../phase2/RH_MASTER_PROOF.md`](../phase2/RH_MASTER_PROOF.md).

## Nahfrequenz-Abstände, gefensterte Quotientenzerlegung & Eulerprodukt-Rest ([NearFrequencyAndEulerGap.lean](NearFrequencyAndEulerGap.lean), 14.12.2026, 6 `#print axioms`-Theoreme, 29 Replay-Theoreme, kernel- und Nanoda-geprüft)

- `log_diff_bounds` & `near_freq_step_bounds`: exakte Abstände $\frac{n-m}{n} \le \log n - \log m \le \frac{n-m}{m}$ und $\frac{1}{n+1} \le \log(n+1)-\log n \le \frac{1}{n}$.
- `fourier_B_abs_le_normSq` & `windowed_normSq_decomp`: Dreiecksverlust-Schranke $\left\|\int \widehat{k}(t)e^{-it\log X}M_H(t)^2\,dt\right\| \le \int \|\widehat{k}(t)\|\|M_H(t)\|^2\,dt$ sowie exakte Diagonal-/Nichtdiagonal-Zerlegung gefensterter $\|M_H(t)\|^2$-Integrale.
- `eulerProd_eq_sum_divisors` & `eulerProd_sub_evalTorus_eq_smooth_tail`: die Differenz zwischen dem endlichen Eulerprodukt $\prod_{p \le H}(1 - e^{i\theta_p}/\sqrt{p})$ und $P_H(\theta)$ ist exakt der $H$-glatte quadratfreie Schwanz $n > H$ über Teiler von $\prod_{p \le H} p$.

## Parametrisierter signierter Nahfrequenz-Producer ([SignedNearFrequencyProducer.lean](SignedNearFrequencyProducer.lean), 14.12.2026, 10 `#print axioms`-Theoreme, 22 Replay-Theoreme, kernel- und Nanoda-geprüft)

- `c_H`, `c_H_eq_zero_of_gt_sq`, `c_H_one`, `c_H_prime_le`, `c_H_prime_gt`: abgeschnittene Möbius-Faltungskoeffizienten $c_H(n) = \sum_{1 \le a,b \le H,\, ab=n} \mu(a)\mu(b)$ mit exakten Randbedingungen ($c_H(p) = -2$ für $p \le H$ prim, $c_H(p) = 0$ für $p > H$ prim).
- `S_signed_eq_c_H_sum` & `neg_B_eq_S_eq_I`: korrigierte Vorzeichenkonvention $-B = S = I$.
- `directed_integrand_single_frequencies` & `single_freq_resonance_iff`: explizite Trennung der Einzelfrequenzen $\log(ab/X)$ von den Paar-Abständen $\log(a/b)$ des zweiten Moments samt Gegenbeispiel `M_poly_sq_ne_normSq_counterexample` ($H = 2$).
- `SignedPhaseIIIProducerTarget` & `signed_phaseIII_producer_implies_fourier_bound`: vollständig parametrisierter Phase-III-Zieltyp `(H, X, R, K, k, khat, ε)` und bedingte Fourier-Brücke.

## Exakte Chebyshev-Rampe und Ableitung des Primzahlrestes ([ChebyshevRamp.lean](ChebyshevRamp.lean), 14.12.2026, 3 `#print axioms`-Theoreme, 14 Replay-Theoreme, kernel- und Nanoda-geprüft)

- `A_ramp_eq_integral_psi`: für alle $1 \le X$ gilt exakt $A(X) = \sum_{1 \le n \le \lfloor X \rfloor} \Lambda(n)(1/n - 1/X) = \int_1^X \frac{\psi(t)}{t^2}\,dt$.
- `hasDerivAt_A_ramp_of_not_nat` & `hasDerivAt_R_cheb_of_not_nat`: außerhalb ganzzahliger Sprungstellen ($X > 1, X \notin \mathbb{N}$) gilt $A'(X) = \psi(X)/X^2$ und $R'(X) = (\psi(X)-X)/X^2$.

## Möbius–Mangoldt-Faltung und gemischte Torus-Brücke ([MoebiusMangoldt.lean](MoebiusMangoldt.lean), 14.12.2026, 4 `#print axioms`-Theoreme, 20 Replay-Theoreme, kernel- und Nanoda-geprüft)

- `sum_neg_moebius_mul_log_divisors` & `moebius_convolve_vonMangoldt`: für alle $n \in \mathbb{N}$ gilt exakt $(\mu * \Lambda)(n) = \sum_{d \mid n} \mu(d)\Lambda(n/d) = -\mu(n)\log n$.
- `moebius_mangoldt_weighted_sum`: gewichtete Korrelationsidentität für beliebige Fensterkerne $W$.
- `bilinear_mu_Lambda_eq_fourier`: Torus–Möbius–Mangoldt-Fourier-Darstellung $\sum_{a,b \le H} \frac{\mu(a)\Lambda(b)}{ab} K(\frac{ab}{X}) = \frac{1}{2\pi\sqrt{X}} \int_{\mathbb{R}} \widehat{k}(t)e^{-it\log X} M_H(t)\Lambda_H(t)\,dt$.

## Vaughan-Produktkern: Nullmoment & Mellin-Zeta-Faktorisierung ([VaughanKernelMellin.lean](VaughanKernelMellin.lean), 14.12.2026, 5 `#print axioms`-Theoreme, 13 Replay-Theoreme, kernel- und Nanoda-geprüft)

- `vaughanW_zero_moment`: für $W(y) = y^2\varphi''(y)$ und $\varphi \in C^2$ mit $\varphi(a)=\varphi(b)=\varphi'(a)=\varphi'(b)=0$ ($0 < a \le b$) verschwindet das Nullmoment $\int_a^b W(y)y^{-1}\,dy = 0$ (Aufhebung des Pols von $\zeta(1+s)$ bei $s = 0$).
- `mellin_scaled_term` & `mellin_vaughanK_eq_zeta_mul_mellin_W`: für $K(y) = \sum_{m \ge 1} W(my)/m$ gilt im Konvergenzbereich $\operatorname{Re}(s) > 0$ exakt $\widehat{K}_M(s) = \zeta(1+s)\widehat{W}_M(s)$.
- `fourier_k_log_eq_mellin` & `vaughan_bilinear_B_eq_zeta_fourier`: logarithmische Fourier–Mellin-Korrespondenz $\int_{\mathbb{R}} e^{-v/2} K(e^v)e^{-itv}\,dv = \widehat{K}_M(-1/2-it)$ und Einsetzen von $\widehat{k}(t) = \zeta(1/2-it)\widehat{W}_M(-1/2-it)$ in die Torus–Möbius–Mellin-Brücke.

**Abgrenzung:** Auch mit diesen exakten Brücken bleibt die universelle arithmetische Abschätzung (`UNCONDITIONAL_ONE_SIDED_ARITHMETIC_PRODUCER` bzw. $R(X) \le C_\varepsilon X^{-1/2+\varepsilon}$) sowie die analytische Fortsetzung von $\widehat{K}_M(s)$ auf $\operatorname{Re}(s) = -1/2$ offen.
