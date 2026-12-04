# RH-Grenzen: Was der signierte Producer unconditional hergibt und wo RH exactly beginnt

Stand 04.12.2026. Papierargumente (Label [HERGELEITET, Papier]) mit numerischem Gegenstück (rh_consistency.py, Label [KONTROLLIERT]); nichts davon ist in Lean formalisiert.

Nachprüfung zu §§1, 3c–4 (maßgeblich gegenüber den historischen Zahlen unten): Setze H(s)=K̂(s)X^s, s₀=ρ−1. Bei einer einfachen Nullstelle lautet das Residuum H′(s₀)/ζ′(ρ)² − H(s₀)ζ″(ρ)/ζ′(ρ)³. Der frühere Faktor 2 vor dem zweiten Term ist falsch: Die Ableitung von ζ(ρ+t)/t bei null ist ζ″(ρ)/2. Gegenkontrolle h=1, f=t+t²: Res(1/f²) = −2, nicht −4. Nach Korrektur ergeben die 79 Residuen an den drei bisherigen X die gerundeten Werte −0,0464, −0,0008, +0,0550, wie die direkte Faltung. Die frühere 6-Prozent-Restinterpretation ist zurückgezogen. RH impliziert keine Einfachheit der Nullstellen; weder die summierte Restschranke noch eine globale Ordnung mit festem Logarithmusexponenten ist gezeigt. Dasselbe gilt für die Umkehrung in §1 mit festem logarithmischem Verlust.

Einseitiges Hindernis für die **volle**, nicht auf ausgeglichene Rechtecke beschnittene Summe (Papier): Für K glatt und kompakt getragen in (1,2) gilt ∫₀∞F(X)X^(−s−1)dX = K̂(s)/ζ(1+s)² zunächst bei Re s>0 (absolute Konvergenz, Substitution v=n/X). Sei ρ=1/2+iγ eine Nullstelle und K̂(ρ−1)≠0. Dann ist F(X) **nicht** o(X^(−1/2)log X). Denn unter der little-o-Annahme konvergiert das Integral holomorph für Re s>−1/2 und setzt den Quotienten dort fort. Bei s=ρ−1+ε gilt ε²·Integral → 0: der beschränkte X-Bereich verschwindet nach Multiplikation mit ε²; für X groß ist der Betrag durch eine beliebig kleine Konstante mal ε²∫₁∞log(X)X^(−1−ε)dX beschränkt, und letzterer Faktor ist 1. Der Quotient hat dagegen bei ρ−1 einen Pol von mindestens zweiter Ordnung. Die Voraussetzung an K ist erfüllbar: ein nichtnegativer, nichttrivialer glatter Bump auf einem Teilintervall mit |γ|log(b/a)<π hat nach Phasendrehung strikt positiven Realteil seiner Mellintransformierten an der Stelle. Das benötigt weder RH noch Einfachheit. Es gibt keine obere Schranke und keinen Transfer auf eine einzelne Box. Für das numerisch verwendete konkrete K wurde Nichtverschwinden hier nicht intervallzertifiziert.

## 1. Der unverwogene Anteil ist äquivalent zu RH [HERGELEITET, Papier]

Im signierten Producer T_W(X) = −Σ_{a,b} μ(a)μ(b)/(ab)·K(ab/X) betrachte man den Anteil a = 1:
S(X) = Σ_b μ(b)/b·K(b/X). Für K∈C_c^∞((1,2)) setze K̂(s)=∫₁² K(u)u^(s−1)du. Für Re s>0 erhält man durch absolute Summation und u=n/X:

    ∫₀∞ S(X) X^(−s−1)dX = K̂(s)/ζ(1+s).

Die Inversionsformel verwendet entsprechend K̂(s)X^s, nicht K̂(1−s)X^s. Die Familie der Schranken |S(X)|≪_{K,ε}X^(−1/2+ε) für jedes solche K und jedes ε>0 ist äquivalent zu RH. Hinrichtung: Die Abschätzung macht die linke Seite holomorph für Re s>−1/2. Gäbe es eine Nullstelle ρ rechts der kritischen Geraden, wähle ε kleiner als Re ρ−1/2 und einen nichtnegativen, nichttrivialen Bump in einem so kurzen Intervall, dass der phasengedrehte Integrand für K̂(ρ−1) positiven Realteil hat. Dann ist rechts bei ρ−1 ein nichthebbarer Pol; Widerspruch, ohne eine globale Residuenentwicklung. Rückrichtung: Die klassische RH-Folgerung M(x)=O_ε(x^(1/2+ε)) (Littlewood; siehe Soundararajan, [Einleitung, Gl. (1)](https://arxiv.org/pdf/0705.0723v1)) und partielle Summation des glatten Gewichts ergeben genau die ε-Schranke. Eine Schranke mit festem Logarithmusverlust oder eine Aussage für jedes einzelne vorgegebene Fenster verlangt zusätzliche Argumente. Aus der Schranke einer Summe über viele Zeilen folgt keine Schranke ihrer Zeile a=1.

## 2. Was unconditional beweisbar ist [HERGELEITET, Papier]

Klassische Mertens-Schranke M(x) = Σ_{n≤x} μ(n) ≪ x·exp(−c√log x) (eine klassische unbedingte Schranke; die stärkere Vinogradov–Korobov-Schranke wird hier nicht benötigt) und partielle Summation liefern für den inneren b-Summen jede Glöcke: Σ_{b∈[X/a,2X/a]} μ(b)/b·K(ab/X) ≪ exp(−c′√log X)·polylog, und damit für die ausgeglichene Box (a, b ≤ 2√(2X)):

    T_W(X) ≪ log X · exp(−c″√log X)   [unconditional].

Das ist schwächer als X^{−1/2}log^C = exp(−½log X + C log log X); die Lücke zwischen exp(−c√log X) und exp(−½log X) ist genau die Lücke zwischen der klassischen Mertens-Schranke und M(x) ≪ x^{1/2+ε} (RH-äquivalent). Die Paritätsauslöschung ist also keine unabhängige technische Hürde, sie misst dieselbe Nullstellenstruktur.

## 3. Numerischer Gegenbeispielversuch [KONTROLLIERT]

S(X) für die Glöcke K(u) = exp(−((u−1,5)/0,18)²) auf [1,2], Sieb bis 2·10⁸ (Sieb validiert: M(10⁴) = −23, M(10⁵) = −48, M(10⁶) = 212, M(10⁷) = 1037, M(10⁸) = 1928 — Übereinstimmung mit OEIS A084237; ein erster Sieblauf hatte einen Indexfehler und war durch die falschen M-Werte sofort entlarvt):

    √X·S(X) = −0,166, +0,049, +0,130, +0,126, +0,005   für X = 10⁴ … 10⁸   (triviale Schranke √X·log 2 ≈ 69 … 6931).

Kein Anzeichen von Wachstum — konsistent mit RH bis 10⁸, aber kein Beweis (eine Nullstelle mit Re ρ > 1/2 müsste sich erst bei viel größeren X als X^{θ−1/2}-Wachstum zeigen; |M(x)|/√x bleibt hier unter 0,33).

## 3b. Mellin-Synthese mit den ersten Nullstellen [KONTROLLIERT, mellin_zeros.py]

Mit dem C^∞-Bump K(u) = exp(−1/((u−1)(2−u))) auf [1,2] (Maximum 0,018 — deshalb kleine Werte) und 79 Nullstellen (γ ≤ 200, `mpmath.zetazero`, ζ′(ρ) analytisch) gilt für die gemessene Größe gegen die kritische-Linien-Summe 2·Re Σ K̂(ρ−1)/ζ′(ρ)·X^{iγ}:

    √X·S(X):  −0,0032 / +0,0007 / +0,0031 / +0,0025 / −0,0005   für X = 10⁴ … 10⁸   (gemessen)
    Nullstellen-Summe: identisch bis auf ≤ 0,1 % (Verhältnis 0,999–1,001), unverändert beim Übergang T = 100 → 200.

Die Oszillation von √X·S(X) wird also quantitativ von den Nullstellen AUF der kritischen Geraden erzeugt — das bestätigt die Mellin-Darstellung aus §1 als Werkzeug (die Terme X^{ρ−1} sind die komplette Signatur; der Konturrest und γ > 100 tragen < 10⁻⁴ bei). Das ist KEIN RH-Beweis und keine neue RH-Information (die ersten Nullstellen sind bekannterweise auf der Linie); es ist die validierte Grundlage für die Frage „welche Information kontrolliert die Paritätsdifferenz": genau diese Nullstellen-Summe.

## 3c. Signierte bilineare Mellin-Abschätzung — die volle bilineare Summe [KONTROLLIERT, mellin_bilinear.py]

[Nachprüfung 04.12.2026 — dieser Abschnitt ist historischer Stand: Die Residuenformel unten trägt den falschen Faktor 2 vor dem ζ″-Term, die „6 %"-Deutung ist zurückgezogen; maßgeblich ist der Nachprüfungsabsatz am Anfang dieser Datei. Numerischer Nachtest der korrigierten Formel (mellin_bilinear.py, mpmath dps 30, direkte Faltung bis 2·10⁶): √X·F(X) gemessen −0,0464 / −0,0008 / +0,0550; korrigierte Residuen über 29 Nullstellen (γ ≤ 100) −0,0464 / −0,0008 / +0,0550, Verhältnis 1,000 / 0,993 / 1,000; über 79 Nullstellen (γ ≤ 200) identische gerundete Werte, Verhältnis 1,000 / 1,000 / 1,000 (belege/kontrollen.txt).]

F(X) = Σ_{a,b} μ(a)μ(b)/(ab)·K(ab/X) = Σ_n (μ∗μ)(n)/n·K(n/X) (Dirichlet-Reihe 1/ζ(s)²; (μ∗μ) per Faltung O(X log X), gegen die direkte Doppelsumme geprüft: identisch). Mellin: F(X) = (1/2πi)∫ K̂(s)X^s/ζ(1+s)² ds — **Doppelpole** bei s = ρ−1 mit Residuum [K̂′(s₀)+K̂(s₀)log X]X^{s₀}/ζ′(ρ)² − 2K̂(s₀)X^{s₀}ζ″(ρ)/ζ′(ρ)³; der Faktor log X kommt vom Doppelpol. Unter RH also √X·F(X) ≈ 2Re Σ_γ Res·√X — Größe X^{−1/2}·log X·(beschränkte Nullstellensumme): die kritische Ordnung mit C = 1 ist für die volle Summe die WAHRE Ordnung.

    √X·F(X):  gemessen −0,0464 / −0,0008 / +0,0550   (X = 10⁴, 10⁵, 10⁶; Faltung, CPU)
    Vollstände Residuen (79 Nullstellen, γ ≤ 200): −0,0497 / −0,00003 / +0,0582   → Verhältnis 0,93 / (Nulldurchgang) / 0,95
    log-X-Term allein: −0,0413 / −0,0023 / +0,0499   (85–90 % des Signals)

Absolute Übereinstimmung ≈ 3·10⁻³ bei typischen Werten 0,05 (≈ 6 %; Rest = Nullstellen oberhalb 200, Konturrest). Die ausgeglichene Box (a, b ≤ 2√(2X), §3 der README) zeigt dagegen √X·T_W = O(1) ohne sichtbares log — das log X der vollen Summe sitzt offenbar in den unverwogenen Randbereichen (dort: einfache Pole). Kein Beweis, keine Schrankenverbesserung; wohl aber die quantitative Bestätigung, dass die bilineare signierte Summe ein Objekt der Ordnung X^{−1/2}log X ist — die für RH benötigte Größenordnung ist die natürliche.

## 3d. Multilineare Möbius-Arithmetik und »Singleton-Primfaktoren« [HERGELEITET; Multilinear.lean kernel-geprüft]

- `multilinear_parity`: für eine Liste quadratfreier Zahlen ist Π μ(aᵢ) = (−1)^{Σ Ω(aᵢ)} (Induktion, nur Standard-Axiome); k = 2 ist die in VaughanIdentity/ParityIndicator verwendete Buchhaltung. Jede k-lineare Form hat damit dieselbe ℤ/2-Paritätsstruktur (Σ Ω mod 2) — Multilinearität liefert KEINE neue Paritätsinformation.
- Mellin-Seite: Die Transformierte der vollen k-linearen Form ist K̂(s)/ζ(1+s)^k. An einer Nullstelle ρ der Vielfachheit m und bei K̂(ρ−1)≠0 beträgt die Polordnung km. Bei m=1 ist der höchste Logarithmusterm im lokalen Residuum K̂(ρ−1)X^(ρ−1)(log X)^(k−1)/[(k−1)!ζ′(ρ)^k]. Ein lokales Residuum ist keine globale asymptotische Formel und liefert keine obere Schranke für abgeschnittene Produkte.
- »Singleton-Primfaktoren«: in dieser Sitzung nur als Listenpunkt vorhanden, nirgends definiert (session_search). Natürliche Lesart — Primfaktoren, die in einem Paar (a, b) genau eine Komponente teilen — ist Gegenstand der gcd-Zerlegung (GcdSplit.lean: moebius_gcd_split, gcd_split_structure, gcd_split_squarefree, gcd_split_reconstruct; 361/361, 403/403, 1369/1369 exakt) und damit bereits kernel-geprüft abgedeckt [INTERPRETATION, keine neue Aussage].

## 3e. Exakte Box-Identität für den Vaughan-Produktkern; Mellin-Darstellung der beweglichen Box [HERGELEITET + KONTROLLIERT, vaughan_box_identity.py; Nachprüfung eines externen Reviews]

**Zwei Objekte trennen.** Die allgemeine bilineare Summe F_K(X) = Σ_{a,b} μ(a)μ(b)/(ab)·K(ab/X) hat die Mellin-Transformierte K̂(z)/ζ(1+z)² (Doppelpol, §3c). Der Vaughan-Produktkern K_W(y) = Σ_{c≥1} W(cy)/c hat Mellin(K_W)(z) = ζ(1+z)·Ŵ(z), also Mellin(F_{K_W})(z) = Ŵ(z)/ζ(1+z) — einfacher Pol. Die Boxwerte aus box_vs_full.py gehören zum allgemeinen Kern; auf sie passt die folgende Identität nicht.

**Exakte Identität (spezieller Kern).** Aus μ∗μ∗1 = μ folgt F_{K_W}(X) = Σ_n μ(n)/n·W(n/X) =: T_W(X) (§§1–2). W getragen in [1, β], R ≥ β, V = √(RX), X > R; B_{K_W}(X) = Σ_{a,b≤V} μ(a)μ(b)/(ab)·K_W(ab/X). Mit n = abc: Die Region a > V, b > V verlangt n > V² = RX ≥ βX (außerhalb des Trägers); die Region a > V, b ≤ V (und die symmetrische) hat Gewicht Σ_{a|n, a>V} μ(a)·Σ_{c|n/a} μ(n/(ac)) = μ(n)·[n > V], und für X > R liegt der Träger [X, βX] oberhalb V = √(RX) < X. Daher F = B + 2T_W, also

    B_{K_W}(X) = −T_W(X) = −F_{K_W}(X) für X > R, und F_{K_W} − B_{K_W} = 2T_W.

Kontrolle (exakt, rationale Arithmetik; W = (2−y)(y+1) auf [1,2], R = 2): X = 5/2, 3, 7/2, 4, 6, 10 liefern F_{K_W} = T_W = −0,586667, −0,844444, −0,148299, −0,227381, +0,121356, +0,027616 und B_{K_W} = −T_W in allen sechs Fällen. Gegenproben: X = 1 ≤ R: B = T_W = +2 (Identität verletzt, wie behauptet); allgemeiner Kern K(y) = W(y)/y² (ohne ζ(1+z)-Faktor), X = 6, gleiche Box: F_K + B_K = +1,846903 ≠ 0.

**Mellin-Darstellung der beweglichen Box (allgemeiner K).** B_K(X) = Σ_{a,b≤C√X} μ(a)μ(b)/(ab)·K(ab/X). Für Re z > 0 konvergiert Σ|μ(a)μ(b)/(ab)^{1+z}| absolut und die Integrale sind beschränkt; mit u = ab/X und der Bedingung X ≥ max(a,b)²/C², d. h. u ≤ C²·min(a/b, b/a):

    ∫_0^∞ B_K(X)·X^{−z−1} dX = Σ_{a,b} μ(a)μ(b)/(ab)^{1+z} · ∫_0^{C²·min(a/b,b/a)} K(u)·u^{z−1} du.

Das Faktorverhältnis steht nur in der oberen Grenze eines gestutzten Integrals: volle K̂(z) für C²·min/max ≥ obere Trägerkante, Teilintegral darunter, 0 unter der unteren Trägerkante. Kontrolle (mpmath, dps 15, C = 2, K = W, z = 1 + 0,7i): Quadratur der linken Seite über [1/4, 400], Stückung an allen Sprung- und Knickpunkten (X = (n/2)², ab, ab/2): 0,561907381928 + 0,335466155936i; rechte Seite derselben Region in geschlossener Form über die Stammfunktion von W(u)u^{z−1}: identisch, |Differenz| = 1,6·10⁻¹³. Vollformel (a, b ≤ 1200) gegen Integral über [1/4, 25] plus geschlossener Schwanz: relative Differenz 2,7·10⁻¹³ (die unabhängige Prüfung ist die Quadratur; der Schwanzvergleich prüft die Buchhaltung der Umbeschränkung). Spezialfall C = 1, K getragen in [1,2]: B_K ≡ 0 fast überall und die rechte Seite ist ebenfalls 0 (Integral bis min(a/b, b/a) ≤ 1) — konsistent, aber leer.

**Bewertung.** Beides sind Umordnungen und Kontrollen, kein Fortschritt bei der Auslöschung: Die rechte Seite ist dieselbe signierte Doppelsumme in anderen Koordinaten; die Ganzheit eines endlichen Dirichlet-Polynoms bei festem H wird nicht gebraucht und behauptet nichts über H = C√X. Die Identität für K_W taugt als Positivkontrolle für Rechteck-Zerlegungen, die den Vaughan-Kern verwenden (ENDPUNKT.md), nicht als Aussage über den Doppelproduzenten.

## 4. Konsequenz für den Arbeitsauftrag

- Die endlichen Umordnungen und Paritätsidentitäten sind bewiesen. Eine Schärfeaussage für die Box folgt nicht aus den Stichproben; das Polargument oben gilt nur für die volle Faltung mit nichtverschwindendem Fenster. Die unbedingte Potenzabschätzung des signierten Producers bleibt offen.
- Die Vaughan-Produktkern-Box ist exakt −T_W (§3e); das ist eine Kontrolle für den einfachen Pol und sagt nichts über den Doppelpol-Producer. Die Mellin-Darstellung der beweglichen Box (§3e) ist eine Umordnung derselben Doppelsumme.
- Offen bleiben der Transfer des signierten Producers in die benötigten Rechtecke (siehe [ENDPUNKT.md](ENDPUNKT.md)) und die Umkehrung der RH-Folgerung für die Box. Die endliche ggT-Zerlegung liefert keine Kontrolle der gemeinsamen Auslöschung aller Sektoren.
