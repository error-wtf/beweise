# Revision 4 · Doppelt exponentieller Abfall und eine arithmetische Trennung

26.12.2026 · [Revision 3](../rh-green-audit/RH_ABSCHLUSS.md) · [Lean-Quelltext](GreenV4.lean) · [Typen, Axiome und lokale Abhängigkeiten](lean.txt) · [Intervallprüfung](check.py) · [Zertifikate](certificate.json)

**Ergebnis.** Für jedes 0 < b < 1/2 gibt es ein positives, gerades, glattes Profil mit doppelt exponentiellem Abfall, das die lokalen Green-Bedingungen erfüllt und eine nichtreelle Fourier-Nullstelle nahe 20π+ib besitzt. Für den eigentlichen Riemann-Kern wird dieselbe Kreisscheibe durch eine separate arithmetische Abschätzung ausgeschlossen. Das ist eine lokale Trennung. RH und der unbedingte A11-Produzent bleiben offen.

Der analytische Ausgangsvorschlag verwendet die cosh-Störung und Rouché. Hier werden Radius, Störgröße und ein Vergleichsrechteck explizit festgelegt. Die Konvexität bezieht sich auf das negative Logarithmusprofil Φ. Eine positive gerade Funktion, die beidseitig gegen null geht, kann selbst nicht konvex sein.

## 1. Profil und lokale Matrizen

Setze c=exp(−1/40)/cosh(b/20), L=log(1+c cosh t) und für 0≤δ≤1/4

    θ(t) = exp(−10t²−δ cosh(2t)) (1+c cosh t)
    Φ = −log θ,    P = Φ″,    T = 2Φ′−Φ‴/P.

Positivität, Glattheit und Geradheit folgen aus den Faktoren. Für δ>0 gilt log θ=−δ exp(2|t|)/2−10t²+|t|+O(1). Die Gewichte c exp(−t)/2, 1, c exp(t)/2 auf −1,0,1 liefern nach Normierung L″=Var(X) und L⁽⁴⁾=E[(X−EX)⁴]−3Var(X)². Daher 0≤L″≤1 und |L⁽⁴⁾|≤4. Integration ab null liefert für t≥0 die Schranken L′≤t und |L‴|≤4t.

    Φ′ ≥ 19t + 2δ sinh(2t)
    P = 20 + 4δ cosh(2t) − L″ ≥ 19 + 4δ cosh(2t)
    Φ‴/P ≤ 2 tanh(2t) + 4t/19 ≤ 4t + 4t/19.

Somit T≥(34−4/19)t+4δ sinh(2t)>27t für t>0. Auf [0,1/2] ist P≤20+cosh(1)<22.

Für eine beliebige Höhe 0<β≤1/2 sei x=t/β, u=β², f=10x(1−x)² auf [0,1], k=uf und k=0 für t>β. Hier ist β später der Imaginärteil der gestörten Nullstelle. Er darf von b abweichen. Mit q=exp(2Φ−2βt) ist rechts H₊=q diag(2β,T/P). Links besitzt H₋/q die erste Diagonale 2β, die Nebeneinträge ±ik und die zweite Diagonale ((1+k)(T−4β)+k′)/P. Für das Schur-Komplement G/P gilt

    G/β ≥ H(x,u) = (1+uf)(27x−4)+f′−11uf².

Bei u=0 erhält man 30x²−13x+6>0. Bei u=1/4 lautet das Polynom

    −275x⁶ + 1100x⁵ − (3165/2)x⁴ + 955x³ − (315/2)x² − 23x + 6.

Auf Achtel j ist y=8x−j. Für Potenzkoeffizienten aᵢ in y ergeben sich Bₖ=Σᵢ≤ₖ aᵢ binom(k,i)/binom(6,i). Auswertung und Rückentwicklung ergeben folgende Minima in aufsteigender Reihenfolge.

| j | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| Minimum | 570285/262144 | 629/4096 | 2893/24576 | 441957/262144 | 363/64 | 2699669/262144 | 59085/4096 | 4774461/262144 |

Die Bernstein-Basis ist nichtnegativ und summiert sich zu eins. Lean prüft die acht Identitäten und Positivität direkt. Affinität in u schließt das ganze Rechteck. Für t>β gilt G=T−4β>0. Beide Matrizen sind auf t>0 positiv definit.

Die Volterra-Definitionen aus Revision 3 sind für alle komplexen Frequenzen absolut konvergent. Die Konvexität liefert |u±|≤θ/(Φ′±β) an den äußeren Enden. Für t≥1/2 ist Φ′≥19/2 und P≥19. Aus |F|≤θ+(Φ′+|α|)|u| ergibt sich für den Betrag beider Flüsse höchstens

    exp(−2βt) [(9−β)⁻² + (1+9/(9−β)+|α|/(9−β))²/19].

Also verschwinden beide. Bei einer Nullstelle der Fourier-Transformierten stimmen die Zustände überein. Die reflektierte Bilanz ist E₋=E₊>0.

## 2. Expliziter Rouché-Kreis

Fδ(α)=∫ θ(t) exp(iαt) dt ist ganz. Auf |Im α|≤B dominiert für jede Ableitung der Ordnung k die integrierbare Funktion 2|t|ᵏ exp(−10t²+(B+1)|t|). Aus 1−exp(−v)≤v für v≥0 folgt lokal gleichmäßig

    |Fδ−F₀| ≤ δ K_B,    K_B = ∫ θ₀(t) cosh(2t) exp(B|t|) dt.

Durch quadratische Ergänzung ist K_B≤4√(π/10) exp((B+3)²/40), insbesondere K_{1/2}<4. Die Gaußformel liefert

    F₀(α) = √(π/10) exp(−α²/40) [1+cos(α/20)/cosh(b/20)].

Die Nullstellen sind (2k+1)20π±ib mit ganzzahligem k. Bei α₀=20π+ib ist sin(α₀/20)=−i sinh(b/20)≠0. Wähle

    r = min(b/2, (1/2−b)/2, 1/1024),    w = α−α₀,
    m = 10⁻⁴⁴ r(2b−r)/12800,    0 < δ ≤ 10⁻⁵¹ r(2b−r).

Der Kreis liegt strikt im oberen Halbstreifen und enthält genau die eine einfache Nullstelle von F₀. Die Klammer faktorisiert als 2 sin(w/40) sin((w+2ib)/40)/cosh(b/20). Beide Argumente haben Betrag kleiner als 1/20. Dort folgt |sin z|≥|z|/2 aus der Reihe, denn die Summe der höheren Terme ist höchstens |z|³/(1−|z|²). Auf dem Rand gelten |w+2ib|≥2b−r, cosh(b/20)<2 und |exp(−α²/40)|≥exp(−(20π+r)²/40)>10⁻⁴⁴. Mit √(π/10)>1/2 folgt |F₀|≥m. Auf der ganzen Scheibe ist |Fδ−F₀|<4δ<m/4.

Rouché liefert **genau eine einfache Nullstelle** im Inneren, ohne ihre Position vorzugeben. Unabhängig davon beweist Lean den Existenzschritt aus den Schranken mittels Maximumprinzip für 1/Fδ. Dieser zweite Weg zählt keine Vielfachheiten. Die Nullstelle befindet sich im offenen Streifen. Die Aussage gilt für die explizite kleine δ-Spanne, nicht pauschal bis δ=1/4.

## 3. Arithmetische Trennung im selben Fenster

Für die Reihe aus Revision 3 erhält man bei s=1/2+iα und Re s>1 nach v=πn² exp(2t) und absolut konvergenter Summation

    F_R(α) = (s−1)s π^(−s/2) Γ(s/2) ζ(s)/4 = ξ(s)/2.

Dabei ergibt jedes n den Faktor n^(−s). Der Integralrest ist proportional zu 2Γ(1+s/2) (1+s/2)−3Γ(1+s/2)=(s−1)Γ(1+s/2). Die Geradheit aus Jacobi-Poisson erlaubt die Spiegelung s↦1−s. Analytische Fortsetzung erfolgt erst nach dem Summenaustausch im Eulergebiet.

**Endliche Schlussregel.** Setze σ=Re s>0, s≠1 und

    Z_N(s) = Σ_{n=1}^N n^(−s) + N^(−s) [N/(s−1)−1/2],
    D_N(s) = |s(s+1)| N^(−σ−1) / (8(σ+1)).

Dann |ζ−Z_N|≤D_N. Auf [n,n+1] ist die Trapezsumme minus Integral gleich dem Integral von (x−n)(n+1−x)f″(x)/2 für f=x^(−s). Der Kern ist höchstens 1/8. Summation ab N beweist die Formel zunächst für σ>1. Die Fehlerreihe konvergiert lokal gleichmäßig für σ>0, da |f″|=|s(s+1)|x^(−σ−2). So setzt sich die Identität fort. Jede nach unten von D_N getrennte reelle Projektion von Z_N schließt eine Nullstelle aus.

Für N=256, 1/2≤σ≤1 und |Im s−20π|≤1/1000 gilt |s|,|s+1|<64 und D_N<1/12. Das Programm check.py verwendet 100 geschlossene Teilintervalle der Breite 1/200 und 192-Bit-Arb-Bälle. Es prüft ohne Zeta-Funktionsaufruf in jeder Box Re Z_N>25/12. Daher gilt **Re ζ(s)>2** auf dem ganzen Rechteck. Das Ergebnis gilt durch Konjugation auch bei negativer Höhe. Für jeden α-Kreis aus §2 liegt 1/2−iα im negativen Rechteck. Dort sind die übrigen Faktoren regulär und ungleich null. F_R besitzt also in keiner dieser Scheiben eine Nullstelle. Beide Gegenmodellfamilien verletzen folglich die arithmetische Transformationsidentität. Schon der führende Term im Logarithmus unterscheidet sie vom echten Kern mit −π exp(2t)+(9/2)t+O(1).

## 4. Anschluss an die vorhandenen Module

Diese Verweise beschreiben die mathematischen Schnittstellen. GreenV4 importiert Mathlib, keine unbewiesene Archivannahme.

- [Jacobi](../../eigen/riemann/replay/src/ThetaJacobiInversion.lean) und [Mellin](../../eigen/riemann/replay/src/ThetaZetaMellin.lean) trennen Poisson-Parität und die ganzzahligen Moden. [Fortsetzung](../../eigen/riemann/replay/src/ThetaMellinXi.lean) behandelt den Übergang von der Reihe zur ganzen Transformation. Die Normierung oben bezieht sich auf die konkrete Reihe in Revision 3.
- [Eulerprodukt](../../eigen/riemann/replay/src/FrequencySelective.lean) und [Primzahlphasentorus](../../forschung/riemann/ptatg/PrimeTorusTensor.lean) motivieren die Phasen exp(−i Im(s) log n). Eindeutige Primfaktorzerlegung macht sie zu Produkten der Primphasen. Die PTATG-Norm allein ist phasenblind. Kein unendliches Eulerprodukt wird im Streifen eingesetzt.
- Für M=Σ_{d≤H} μ(d)d^(−s) liefert die gleiche Regel Re(M Z_N)>|M|D_N ⇒ ζ≠0. Im endlichen Produkt ist der Koeffizient bei k gleich Σ_{d|k, d≤H, k/d≤N} μ(d), also null für 1<k≤min(H,N). Das ist eine exakte Reduktion der benötigten Phasen auf Randterme und die explizite Integralkorrektur. H=1 liefert das oben geprüfte Fenster. [Möbius und Vaughan](../../forschung/riemann/prim-inversion/VaughanIdentity.lean) erlauben eine weitere Zerlegung μ=2a−a∗a∗1+(μ−a)∗(μ−a)∗1. Die Summationsgrenzen sind beizubehalten, siehe [Erratum](../../forschung/riemann/ptatg/MoebiusProducerReductionErratum.lean).
- [Gerichtete Korrelation](../../forschung/riemann/prim-inversion/DirectedCorrelationAndTorus.lean) und [Mellin-Torus](../../forschung/riemann/prim-inversion/TorusMoebiusMellin.lean) unterscheiden Frequenzen von Produkten und Quotienten. Das gerichtete M Z_N benutzt log(dn), nicht log(n/d). Ein Betragquadrat ersetzt es nicht. Der [Vaughan-Kern](../../forschung/riemann/prim-inversion/VaughanKernelMellin.lean) ist eine weitere Mellin-Schnittstelle, keine globale Fehlerkontrolle.
- [A11-DIRECT](../../forschung/abdeckung/dossiers/beweisversuche/RH_A11/A11DirectClosure.lean) verlangt für jedes 0<ε<1/2 ein C mit elemT(X)≥−C X^(−1/2+ε) für alle X≥1. Das endliche Fenster liefert diese uniforme Schranke nicht. Eine globale Anwendung der Projektionsregel würde neue Abschätzungen in der Höhe und nahe der kritischen Geraden erfordern.

## 5. Prüfgrenze

12 Theoreme und zwei Definitionen werden in einem gesonderten Modul geprüft. Die analytische Zuordnung der Fourier-Integrale, die Ableitungsabschätzungen aus dem Profil, die Rouché-Zählung und die Überführung der Arb-Bälle in Lean sind offen als Formalisierungsaufgaben. Das Modul ist kein Bestandteil des historischen Lean-Replay-Registers. [Prüfung und Befehle](REVIEW.md).
