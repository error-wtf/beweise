# SSZ V29 · Potenzprofil und schärfere Hardy-Schranke

Carmen Casu und Lino Casu · KI als Forschungs- und Formalisierungsassistenz. Grundlage sind die korrigierten [M1-Funktionale](../ssz-v27/README.md), der [analytische Plateauentwurf](../ssz-v27/PLATEAU.md) und die [Schwellenformel von V28](../ssz-v28/README.md).

**Ergebnis.** Die optimale Potenz für den quartischen Kostenfaktor ist 2/3. Beim Abschätzen des positiven Überschusses lässt sich der Hardy-Koeffizient des vorgeschlagenen V29-Vergleichs nochmals durch vier teilen. Die daraus folgende Ladungsschranke ist bedingt. Der Beweis von T09 bleibt offen.

[Radiale Rechnung](V29Power.lean) · [Anschluss an M1](V29Bridge.lean) · [Typen und Axiome](lean.txt) · [Nanoda](nanoda.txt) · [Prüfung](REVIEW.md)

## 1 · Minimierung des quartischen Faktors

Setze Yₐ(s)=Y(r)+a log(s/r) für 0<s≤r und Z(r)=exp(Y(r)/2). Dann ist Yₐ′=a/s. Mit dem Volumenelement 4πs² ds ergibt sich für a>1/2

    W₂ = a² r/(2G)
    W₄ = a⁴ ℓ² Z(r)⁴/(2G r^(2a)) ∫₀ʳ s^(2a−2) ds
       = [a⁴/(2a−1)] ℓ² Z(r)⁴/(2G r).

Lean prüft beide eindimensionalen Integrale. Der Übergang vom schwachen dreidimensionalen Profil zu diesen Integralen gehört zur offenen Konstruktion. Die Identität

    27a⁴ − 16(2a−1) = (3a−2)²(3a²+4a+4)

zeigt die eindeutige Minimalstelle 2/3 für den quartischen Faktor. Dort sind die beiden Faktoren 4/9 und 16/27. Dies ist keine Minimierung der gesamten Energie über alle Feldprofile.

## 2 · Materie im schrumpfenden Ring

Wähle eine nichttriviale glatte Funktion ψ mit kompaktem Träger in 1<|x|<2. Für ε=n⁻³ und 2ε<r sei fₙ(x)=nψ(x/ε). Die Substitution x=εξ liefert bei a=2/3 die Faktoren ε³ für das Volumen, n² für die Dichte und ε⁻⁸ᐟ³ für das Gewicht in J. Das Gewicht in U skaliert wie ε⁻⁴ᐟ³. Mit V(ρ)≤m²ρ folgt

    J = j n,   T = t/n,   0 ≤ U ≤ v/n³,
    j = exp(−4Y(r)) r^(8/3) ∫ |ξ|^(−8/3) |ψ(ξ)|² dξ > 0,
    t = ∫ |∇ψ|²,   v = m² exp(−2Y(r)) r^(4/3) ∫ |ξ|^(−4/3) |ψ(ξ)|² dξ.

Der Lean-Satz annular_limits prüft J→∞ und das Verschwinden der skalaren Energieobergrenze. Die Zulässigkeit der zusammengesetzten M1-Profile und diese Substitutionen sind analytisch beschrieben. Erst nach ihrem Nachweis in Lean kann daraus die radiale Vergleichsprämisse folgen.

## 3 · Der Massenterm verbessert die innere Schranke

Für d=E⋆−W₂−W₄>0 und ein positives, radial nicht fallendes Z liefert der vorgeschlagene Vergleich nach innerem Ersatz und Grenzübergang für jede feste Ladung die folgende **Voraussetzung** von radial_residual.

    2Gd ≤ (4/9)r + (16/27)ℓ² Z(r)⁴/r.

Setze r₀=9Gd/4. Bis r₀ gelten mit k=Gdr, t=4r²/9 und b=16ℓ²Z(r)⁴/27 die Beziehungen 0≤t≤k und b≥2k−t. Die übliche Abschätzung ersetzt b durch k. Man kann den t-Anteil behalten. Da b²/4+tb für b≥0 wächst, gilt

    b²/4 + tb − k² ≥ (2k−t)²/4 + t(2k−t) − k²
                    = t(k−3t/4) ≥ 0.

Division durch G²r²Z(r)⁸ liefert die stärkere innere Schranke. Außerhalb genügt der Vergleich bei r₀ zusammen mit der Monotonie von Z. Damit gilt für jedes r>0

    max{d²/Z(r)⁸ − B/Z(r)⁴, 0} ≤ A/r²,
    B = 64ℓ²/(243G²),   A = 64ℓ⁴/(729G²).

Die linke Seite ist der positive Überschuss. Für d²/Z⁸ allein wäre die Verbesserung nicht gerechtfertigt.

## 4 · Vom radialen Vergleich zur Ladung

Für Z aus der Umordnung von (−y)₊ gilt Z≤1. Der Außenvergleich gibt d²≤B. Wie in V27 verschwindet daher der positive Überschuss für y≥0 und ist monoton in (−y)₊. Hardy–Littlewood auf diesen Überschuss und die umgeordnete Materiedichte sowie Hardy und Pólya–Szegő würden mit M=∫exp(−2y)|f|² und K=∫(|f|*)²/|x|² die folgenden drei Ungleichungen liefern.

    m⋆² M ≤ U,   K ≤ 4T,   Jd² ≤ BM + AK.

Genau die Existenz solcher reellen M und K für alle relevanten Profile ist die offene Voraussetzung IntegralControl. Aus ihr folgen in Lean

    Jd² ≤ C(T+U),   4J(E⋆−H) ≤ C,   Q⋆ ≤ √C,
    C = max{64ℓ²/(243G²m⋆²), 256ℓ⁴/(729G²)}.

| Vergleich | Koeffizient von ℓ²/(G²m⋆²) | Koeffizient von ℓ⁴/G² |
|---|---:|---:|
| V27 | 1 | 4 |
| V29-Vorschlag | 64/243 | 1024/729 |
| V29 mit positivem Überschuss | 64/243 | 256/729 |

Die beiden letzten Ladungsschranken stimmen überein, falls bereits beim Vorschlag der Massenterm dominiert. Der Faktor vier betrifft ausschließlich den zweiten Koeffizienten vor der Quadratwurzel.

## 5 · Minimierende Folgen

Die bereits bewiesene strikte Subadditivität in M1 schließt die Konvergenz der Summe zweier Teilenergien mit festen positiven Teilladungen gegen das gemeinsame Infimum aus. Zudem kann H−m²J auf keiner minimierenden Folge gegen null gehen. Denn Q²/(4J)+m²J≥mQ widerspräche der strikten Bindung. Beide Folgerungen gelten für alle positiven Ladungen.

Für räumliches Verschwinden braucht man insbesondere die Abschätzung der Gewichtskorrekturen und des Potentials. Für eine räumliche Spaltung muss man die Fehler beim Abschneiden beherrschen. Die zwei Energiesätze allein liefern beides nicht. Die [V28-Schranke für J](../ssz-v28/README.md) kontrolliert keine punktweisen Feldwerte. Die gleichmäßige untere Schranke für Z, die Kompaktheit nach Translation und die allgemeine Existenz unterhalb des Plateaus sind im V27-Entwurf beschrieben und noch nicht vollständig formalisiert.

Der letzte Anschluss finite_plateau_of_control hat den unveränderten Schluss FinitePlateauTarget p. Er verlangt IntegralControl und die Existenz von Minimierern für e(Q)<E⋆. Der formale Stand bleibt **8 von 9**.
