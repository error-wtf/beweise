# Arithmetische Lokalisierung des äußeren Hankel-Detektors

Status: analytische Herleitung mit exakten symbolischen Gegenproben, nicht in Lean formalisiert. Gilt für den unverschobenen korrigierten Mellin-Track; die arithmetische globale obere Schranke bleibt offen. Kein neuer RH-Test, keine Annahme von RH, kein Fit.

## 1. Vorzeichenbehaftete Chebyshev-Darstellung jedes Eintrags

Es gelten die Normalisierungen aus `MELLIN_BRIDGE.md` und `LAGUERRE_SIGNED_AVERAGES_AND_EXTERIOR.md`: ψ(X)=Σ_(n≤X)Λ(n), E(X)=ψ(X)−X, e(u)=E(exp u)/exp u, s(w)=3/2+2w/(1−w), a_n=[w^n]M(s(w)), b_k=a_(k+1). Die korrigierte Rampe und ihr Mellin-Integral sind

    P(X)=Σ_(n≤X) Λ(n)(X/n−1)−X log X+(1+γ)X,
    M(s)=∫_1^∞ P(X)X^(−s−1)dX  (Re s>1).

Abelsche Summation der endlichen Rampensumme ergibt P(X)/X=1+γ+∫_1^X E(x)x^(−2)dx. Auf der reellen Euler-Geraden gilt −ζ′(s)/ζ(s)−1/(s−1)=1+s∫_1^∞ E(x)x^(−s−1)dx. Die linke Seite tendiert bei s↓1 gegen −γ; der klassische PNT-Fehler |e(u)|≪exp(−c√u), c>0, dominiert den Grenzübergang. Also ist das volle E-Integral −1−γ und

    P(X)/X=−∫_(log X)^∞ e(u)du.

Definiere den **integrierten** Laguerre-Kern

    K_n(u) = ∫_0^u exp(−t/2) L_n^(−1)(2t) dt.

Für Re s>1 gilt M(s)=−∫_0^∞ e(u)∫_0^u exp(−(s−1)t) dt du: setze X=exp t im ursprünglichen Mellin-Integral ein und tausche die Integrale auf der absoluten Majorante ‖e‖₁/(Re s−1). Auf jedem |w|=r<1/3 ist Re s(w)>1 gleichmäßig. Cauchy-Koeffizientenbildung und Fubini auf dieser Euler-Kontur ergeben daher

    a_n = −∫_0^∞ e(u) K_n(u) du.

Der letzte Ausdruck ist für jedes feste n absolut integrierbar: die Integrale von exp(−t/2) mal einem festen Polynom sind absolut beschränkt, gleichmäßig in der oberen Grenze u. Das ist keine gleichmäßige Abschätzung in n. Der Vorzeichenwechsel in e wird in der Identität nicht entfernt.

Schreibe b_k=b_k^(≤T)+b_k^(>T) nach der Zerlegung in u≤T und u>T. Die zugehörigen Hankel-Determinanten heißen D_(r,k) bzw. D_(r,k)^(>T). Die Reihenentwicklung von det und Fubini ergeben **exakt**

    D_(r,k)^(>T) = (−1)^r ∫_(T,∞)^r det[K_(k+i+j+1)(u_i)]_(0≤i,j<r)
                              · ∏_(i=0)^(r−1) e(u_i) du_i.

Damit steht die offene Abschätzung als eine gemeinsame gewichtete Chebyshev-Fehlergröße da. Weder der Kern noch die Maßprodukte werden durch ihre Beträge ersetzt. Der Rang r ist fest, der Cutoff T darf mit k wandern.

## 2. Unbedingte obere Schranke für den niedrigen Log-Bereich

Für jedes feste u ist die erzeugende Funktion von K_n(u) auf |w|<1 genau ∫_0^u exp(−(s(w)−1)t)dt. Bei s=1 hat der Ausdruck einen hebbaren scheinbaren Pol (Wert u). Re s(w)>1/2 auf der ganzen Scheibe, also

    |K_n(u)| ≤ ∫_0^u exp(t/2)dt = 2(exp(u/2)−1)       (jedes n≥0),

indem man für feste u Cauchy auf r↑1 anwendet. Daher für T≥1, C,c₁>0 unabhängig von n,T,

    sup_k |b_k^(≤T)| ≤ 2∫_0^T |e(u)|(exp(u/2)−1)du
                       ≤ C exp(T/2−c₁√T).

Für die letzte Abschätzung teile bei T/2: links liefert die beschränkte Größe von e höchstens O(exp(T/4)); rechts gilt |e(u)|≪exp(−c√(T/2)), und das Exponentialgewicht integriert sich bis T zu O(exp(T/2)). Bei dieser Randabschätzung wird der Betrag von e benutzt, nicht im Fensterintegral. Insbesondere kann kein Cutoff T=o(k) eine exponentielle Hankel-Untergröße aus äußeren Moden tragen.

## 3. Abgleich mit der phasenrobusten unteren Schranke

**Bedingt nur zur Ortung eines hypothetischen Widerspruchs:** Vertreten sei b_k=Σ_j d_j q_j^k mit verschiedenen beschränkten q_j, d_j≠0, Σ_j|d_j|<∞ und nur endlich vielen Moden außerhalb jedes Kreises Radius >1. Für den echten korrigierten Mellin-Track gelten diese Voraussetzungen nach `LAGUERRE_SIGNED_AVERAGES_AND_EXTERIOR.md`, §2 und `FREQUENCY_SELECTIVE_SPECTRAL_STABILITY.md`, §3/§5: verschiedene Polstellen bleiben unter der Möbius-Abbildung verschieden; auch mehrfache ζ-Nullstellen erzeugen einfache Pole der logarithmischen Ableitung mit nichtverschwindendem Residuum. Die ζ-Nullstellenzählung und der zusätzliche Faktor 1/[ρ(ρ−1)] tragen die absolute Summierbarkeit.

Falls eine äußere Mode existiert, sei R>1 ihr maximaler Modulus, I_* die Menge der r verschiedenen äußersten Moden und R₂<R mit |q|≤R₂ für alle anderen. Cauchy–Binet liefert bei k→∞ und festem r

    D_(r,k) = C_* (∏_(j∈I_*)q_j)^k + O((R^(r−1)R₂)^k),
    C_* = (∏_(j∈I_*)d_j) ∏_(i<j in I_*)(q_j−q_i)^2 ≠ 0.

Nur der Indexsatz I_* enthält alle äußersten Moden; die restlichen Terme enthalten einen Faktor mit Modulus höchstens R₂, und die Beträge der zeitunabhängigen Minorengewichte sind summierbar. Damit ist |D_(r,k)|≥(|C_*|/2)R^(rk) für k hinreichend groß. Diese separat begründete Untergrenze ist für die Fensterübertragung nötig.

Für alle festen Hankel-Offsets liefert die absolut summierbare Modendarstellung b_(k+j)=O(R^k). Wähle T_k=2k log R. Das unbedingte Lemma aus §2 ergibt für jeden Eintrag der niedrigen Matrix O(R^k exp(−c₂√k)), c₂>0 (R fest). Jeder Eintrag des Tails ist daher O(R^k). In der Differenz der Determinanten hat jeder Term in der spaltenweisen Multilinearentwicklung mindestens eine niedrige Spalte; Leibniz liefert

    D_(r,k)^(>T_k) = C_* (∏_(j∈I_*)q_j)^k
                     + O(R^(rk) (exp(−c₂√k)+(R₂/R)^k)).

Der untere Cutoff ist eine theoretische Skalenlokalisierung und hängt von der hypothetischen Mode ab. Nach oben lässt sich der Tail **unbedingt** weiter begrenzen: Auf |w|=1/3 gilt Re s(w)≥1; also liefert Cauchy diesmal |K_n(u)|≤u·3^n. Da

    ∫_U^∞ u exp(−c√u)du ≤ exp(−c√U/2) ∫_0^∞ u exp(−c√u/2)du,

sind die Einträge von u>A k² bei U=A k² für (c/2)√A>log 3 sogar O(exp(−δk)) für ein δ>0 und alle relevanten festen Offsets. Eine zweite Anwendung der Spaltenentwicklung zeigt: Der gesamte führende Term bleibt im **gemeinsamen signierten Fenster** 2k log R<u≤A k² erhalten, mit dem oben angegebenen Fehler. Hier ist A nur vom PNT-Budget abhängig. Es gibt damit eine obere Schranke für die entfernten Randbeiträge, **keine** solche für das verbleibende Fenster.

## 4. Grenze der Übertragung von Gitterrang auf die arithmetischen Einträge

Die Vandermonde-Faktorisierung gilt für die **Polmoden**, nicht automatisch für den Kern in §1. Selbst ein einzelnes (künstliches) Atom bei u liefert im integrierten Kern eine nichttriviale 2×2-Hankel-Determinante. Mit I_j(u)=∫_0^u t^j exp(−t/2)dt ergeben die ersten Laguerre-Polynome

    K₁=−2I₁,  K₂=−2I₁+2I₂,  K₃=−2I₁+4I₂−(4/3)I₃,
    K₁K₃−K₂²=(8/3)I₁I₃−4I₂²=−u⁶/9+O(u⁷).

Hier ist I_j=u^(j+1)/(j+1)+O(u^(j+2)) bei u↓0. Ein einzelner arithmetischer Integrationsparameter erzeugt also nicht automatisch eine Rang-eins-Matrix. Das widerlegt diesen direkten Faktortransfer; es widerlegt nicht die mögliche Existenz einer anderen arithmetischen Faktorisierung oder einer echten Gitterinstanz. Die Paarung `perCol` und das Determinantenideal aus `../EXTERNAL_RECONSTRUCTIONS/ALP05.md` liefern Aussagen über lokale Bewertungen in festen Gittern. Der hier benötigte obere Betrag ist archimedisch. Ein Transfer müsste den signierten Minorenwert (oder einen quantitativ kontrollierten Ersatz) mit einer konkreten Paarung verknüpfen und ihre Norm- und Nennerverluste uniform in k abschätzen. Die p-adische Teilbarkeit eines abstrakten Minors ist dafür kein Ersatz.

## 5. Exaktes Gegenmodell für eine Schranke aus der PNT-Majorante allein

Nur als Modell, nicht als Primzahlfehler: e_mod(u)=−exp(−u/4)cos(u). Dieser Fehler wechselt das Vorzeichen und erfüllt jedes Budget O(exp(−c√u)) mit festem c>0. Mit λ_±=1/4±i liefert dieselbe doppelte Laplace-Integration exakt

    M_mod(s) = (1/2) Σ_(±) 1/[λ_± (s−1+λ_±)].

Die verschiedenen Pole s=1−λ_± haben nichtnullige Residuen und Re s=3/4. Sie geben das einzige dominante konjugierte Paar q_± mit |q_±|²=41/25>1. Für diesen exakten Zweimodenfall ist D_(2,k)=d_+d_−(q_+−q_−)²(q_+q_−)^k ohne Rest. Das widerlegt eine subexponentielle obere Hankel-Schranke aus PNT-Majorante, Vorzeichenwechsel und integrierter Kernstruktur allein. Es widerlegt **keine** Aussage unter der zusätzlichen Identität e(u)=E(exp u)/exp u der echten Primzahlen.

**Offene nächste Rechnung:** die Kreuzprodukte der echten Chebyshev-Fehler im verbleibenden Fenster gemeinsam nach oben abschätzen; eine Wiederholung derselben PNT-Majorante oder ein Rangtransfer ohne Paarungsidentität kann diese Rechnung nicht ersetzen. Reproduzierbare Kontrollen für Koeffizienten, Vorzeichen, Rang, die Euler-Kontur und das exakte Zweimoden-Gegenmodell: `EXPERIMENTS/hankel_chebyshev_controls.py`.
