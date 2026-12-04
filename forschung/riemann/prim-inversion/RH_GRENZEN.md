# RH-Grenzen: Was der signierte Producer unconditional hergibt und wo RH exactly beginnt

Stand 04.12.2026. Papierargumente (Label [HERGELEITET, Papier]) mit numerischem Gegenstück (rh_consistency.py, Label [KONTROLLIERT]); nichts davon ist in Lean formalisiert.

Nachprüfung zu §§1, 3c–4 (maßgeblich gegenüber den historischen Zahlen unten): Setze H(s)=K̂(s)X^s, s₀=ρ−1. Bei einer einfachen Nullstelle lautet das Residuum H′(s₀)/ζ′(ρ)² − H(s₀)ζ″(ρ)/ζ′(ρ)³. Der frühere Faktor 2 vor dem zweiten Term ist falsch: Die Ableitung von ζ(ρ+t)/t bei null ist ζ″(ρ)/2. Gegenkontrolle h=1, f=t+t²: Res(1/f²) = −2, nicht −4. Nach Korrektur ergeben die 79 Residuen an den drei bisherigen X die gerundeten Werte −0,0464, −0,0008, +0,0550, wie die direkte Faltung. Die frühere 6-Prozent-Restinterpretation ist zurückgezogen. RH impliziert keine Einfachheit der Nullstellen; weder die summierte Restschranke noch eine globale Ordnung mit festem Logarithmusexponenten ist gezeigt. Dasselbe gilt für die Umkehrung in §1 mit festem logarithmischem Verlust.

Einseitiges Hindernis für die **volle**, nicht auf ausgeglichene Rechtecke beschnittene Summe (Papier): Für K glatt und kompakt getragen in (1,2) gilt ∫₀∞F(X)X^(−s−1)dX = K̂(s)/ζ(1+s)² zunächst bei Re s>0 (absolute Konvergenz, Substitution v=n/X). Sei ρ=1/2+iγ eine Nullstelle und K̂(ρ−1)≠0. Dann ist F(X) **nicht** o(X^(−1/2)log X). Denn unter der little-o-Annahme konvergiert das Integral holomorph für Re s>−1/2 und setzt den Quotienten dort fort. Bei s=ρ−1+ε gilt ε²·Integral → 0: der beschränkte X-Bereich verschwindet nach Multiplikation mit ε²; für X groß ist der Betrag durch eine beliebig kleine Konstante mal ε²∫₁∞log(X)X^(−1−ε)dX beschränkt, und letzterer Faktor ist 1. Der Quotient hat dagegen bei ρ−1 einen Pol von mindestens zweiter Ordnung. Die Voraussetzung an K ist erfüllbar: ein nichtnegativer, nichttrivialer glatter Bump auf einem Teilintervall mit |γ|log(b/a)<π hat nach Phasendrehung strikt positiven Realteil seiner Mellintransformierten an der Stelle. Das benötigt weder RH noch Einfachheit. Es gibt keine obere Schranke und keinen Transfer auf eine einzelne Box. Für das numerisch verwendete konkrete K wurde Nichtverschwinden hier nicht intervallzertifiziert.

## 1. Der unverwogene Anteil ist äquivalent zu RH [HERGELEITET, Papier]

Im signierten Producer T_W(X) = −Σ_{a,b} μ(a)μ(b)/(ab)·K(ab/X) betrachte man den Anteil a = 1:
S(X) = Σ_b μ(b)/b·K(b/X). Mellin-Transformation (Σ μ(n)/n^s = 1/ζ(s), K glatt mit kompakt getragenem Mellin-Integral in einem Streifen):

    S(X) = (1/2πi) ∫ (1/ζ(s+1))·X^s·K̂(1−s) ds   →   Verschiebung über die Nullstellen ρ von ζ:  S(X) = Σ_ρ c_ρ X^{ρ−1} + Rest,

mit c_ρ = K̂(1−(ρ−1))/ζ′(ρ)-Termen. Gilt |S(X)| ≪ X^{−1/2}·log^C X für JEDE solche Glöcke K, so folgt Re ρ ≤ 1/2 für jede Nullstelle mit K̂(−ρ) ≠ 0 (sonst würde der Term X^{ρ−1} die Schranke für X → ∞ verletzen), also RH. Umgekehrt gibt RH (Re ρ = 1/2) die Schranke X^{−1/2} mal einer über die Nullstellen summierten Konstanten. Deshalb ist die für den Transfer benötigte Größenordnung X^{−1/2}log^C X im unverwogenen Anteil GENAU RH — nicht mehr und nicht weniger. Ein „vollständiger Beweis" des signierten Producers wäre ein RH-Beweis.

## 2. Was unconditional beweisbar ist [HERGELEITET, Papier]

Klassische Mertens-Schranke M(x) = Σ_{n≤x} μ(n) ≪ x·exp(−c√log x) (Korobov–Vinogradov-Region) und partielle Summation liefern für den inneren b-Summen jede Glöcke: Σ_{b∈[X/a,2X/a]} μ(b)/b·K(ab/X) ≪ exp(−c′√log X)·polylog, und damit für die ausgeglichene Box (a, b ≤ 2√(2X)):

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
- Mellin-Seite: die k-lineare glatte Form Σ μ(a₁)…μ(a_k)/(a₁…a_k)·K(a₁…a_k/X) hat die Dirichlet-Reihe 1/ζ(1+s)^k, also k-fache Pole bei s = ρ−1 mit Residuen der Form K̂(s₀)·X^{s₀}·(log X)^{k−1}/ζ′(ρ)^k + …: Ordnung X^{−1/2}·log^{k−1}X (k = 2: §3c). Höhere Multilinearität verschlechtert die Ordnung um Logarithmenfaktoren — kein Weg zu einer stärkeren Schranke als der bilinearen.
- »Singleton-Primfaktoren«: in dieser Sitzung nur als Listenpunkt vorhanden, nirgends definiert (session_search). Natürliche Lesart — Primfaktoren, die in einem Paar (a, b) genau eine Komponente teilen — ist Gegenstand der gcd-Zerlegung (GcdSplit.lean: moebius_gcd_split, gcd_split_structure, gcd_split_squarefree, gcd_split_reconstruct; 361/361, 403/403, 1369/1369 exakt) und damit bereits kernel-geprüft abgedeckt [INTERPRETATION, keine neue Aussage].

## 4. Konsequenz für den Arbeitsauftrag

- „RH vollständig beweisen" ist über diese Route nicht erreichbar, ohne RH selbst zu beweisen (Abschnitt 1). Der erzielte Stand: exakte Positive-Transport-Identitäten kernel-geprüft; Diagonale/Rest, Vaughan-Identität, Paritätszerlegung exakt; Größenordnung X^{−1/2} numerisch lokalisiert und als scharf erwiesen; unconditional nur exp(−c√log X).
- Was konkret offen bleibt und nicht RH-äquivalent ist: die Transferkette vom Producer zu einem RH-äquivalenten Endpunkt (Rechtecke, Rundung, kleine Y) — Papierstand in ENDPUNKT.md — und die Frage, ob die ausgeglichene Box (Typ II) eine schwächere als RH-äquivalente Aussage erlaubt. Literaturbefund (web_search 04.12., eine Quellgruppe — nicht zweifach gesichert): Typ-II-Potenz-Ersparnisse in Heath-Brown-Identitäten betreffen Formen mit Λ-artigen Faktoren und sparen höchstens die Wurzel der kürzeren Seite (x·x^{−ϑ/2}); für reine μ(a)μ(b)-Formen mit a, b ~ √X ist keine Potenz-Ersparnis bekannt — sie würde eine Potenz-Ersparnis für M(x) nach sich ziehen (Mertens, offen). Die einzige gesicherte unconditional Schranke bleibt Abschnitt 2.
