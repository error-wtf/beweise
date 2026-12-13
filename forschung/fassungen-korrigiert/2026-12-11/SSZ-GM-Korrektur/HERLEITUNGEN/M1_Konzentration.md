# Konzentrationskompaktheit für M1 am 12. Dezember 2026

Diese Fortsetzung von [Ladungsteilung und Schnitt](M1_Schnitt.md) betrifft kleine feste positive Ladungen im korrigierten Modell M1. Die Zieltypen T08 und T07 bleiben offen.

## Gemeinsame Dichte

Schreibe ρ = |f|² und F = |Dy|². Die Funktion shellData ist |Df|² + ρ + F + F² + y⁶. Der Satz homogeneous_field in M1Feldnorm beweist ∫y⁶ ≤ fieldK (∫F)³ ohne globale L²-Annahme an y. Der Weg über M1Feldring, M1FeldSobolev und M1Homogen verwendet geglättete Felder, kompakt getragene Abschneider mit kontrolliertem Randfehler, fast überall konvergente Teilfolgen auf Kugeln und Fatou. Normierung des Feldes beseitigt die additive Konstante.

Für Profile mit Funktionalwert ≤ E, SafeField und integrierbarem F² liefert low_shell_mass die obere Schranke

    E + 16E/mstar² + E/cTwo + 16E/cFour + fieldK (E/cTwo)³.

Bei kleinen Ladungen liefert small_charge_fourth die zusätzlichen Voraussetzungen schließlich entlang jeder minimierenden Folge. Die Schranke kontrolliert die Gesamtmasse.

**Grenze der Aussage.** Gleichmäßige Integrierbarkeit auf kleinen Mengen verlangt mehr. Als analytische Kontrolle wähle y = 0, eine glatte kompakt getragene Grundfunktion f mit positiver Masse und einen glatten Buckel g mit Träger in der Einheitskugel. Setze gₙ(x) = α √n g(n(x−a)) mit a weit außerhalb des Grundträgers. Für disjunkte Träger addieren sich die Massen und Gradientenintegrale. Die Zusatzmasse fällt wie α²/n², das Gradientenintegral bleibt α²∫|Dg|² auf Mengen mit Volumen O(n⁻³). Der Potentialzuwachs ist höchstens m² mal die Zusatzmasse, der Ladungsterm sinkt. Bei jeder festen positiven Energiereserve über dem Grundprofil passt ein hinreichend kleines festes α. Damit reicht eine reine Energieobergrenze im Allgemeinen für die stärkere Forderung nicht aus. Dies ist ein Skalierungsargument auf Papier und keine Aussage über Minimierer.

## Breite Ringe

M1Ringbreite von gyro-s liefert die Volumenschranke 64R³ und Hölder-Abschätzungen mit globalem sechstem Moment. M1Ringlokal wendet sie auf das mit dem Ringindikator multiplizierte Feld an. Für A = B(0,2R) ∖ B(0,R), R,C > 0 und |d| ≤ C/R auf A gilt unter den Messbarkeits- und Integrabilitätsannahmen der jeweiligen Sätze

    ∫_A |y|²|d|² ≤ 16 C² (∫_A |y|⁶)^(1/3)
    ∫_A |y|⁴|d|⁴ ≤ 4 C⁴ R⁻³ (∫_A |y|⁶)^(2/3).

Die Konstanten gelten pro Ableitung. Die Hilfsannahmen an d umfassen globale Integrierbarkeit von |d|³ bzw. |d|¹². Der direkte Schnittbeweis arbeitet auch mit einer allgemeinen messbaren Zone S und einer Ableitungsschranke r ≤ 1 bei beschränktem |S|r³.

## Nichtverschwindung

Die freie Schwelle ist mQ. Die kleinere Masse mstar = √(m²−λ) gehört zur globalen Koerzivität. M1FreieGrenze beweist m²ρ−V(ρ) ≤ λbρ². Für jedes a > 0 gilt

    |y|ρ ≤ a(ρ+y⁶) + ρ²/a⁵.

M1Mischterm kontrolliert |J−N| durch 1024∫|y|ρ und den gewichteten Potentialgewinn nach oben durch 16λb∫ρ². norm_floors gibt J ≥ chargeFloor Q E und N ≥ chargeFloor Q E / 256. Lokales Verschwinden allein würde N nicht gegen null zwingen. Die Dilatation n^(−3/2)f(x/n) erhält N.

Für e(Q) < E < mQ ergibt diffuse_estimate mit B = shellBudget p E

    mQ ≤ E + 512m²aB + (16λb + 512m²/a⁵) ∫ρ².

Wähle a so klein, dass die ersten beiden Terme rechts zusammen unter mQ liegen. Daher gibt es ein δ > 0 mit ∫|fₙ|⁴ ≥ δ für alle hinreichend großen n jeder minimierenden Folge (minimizing_rho2_gap). Die lokale Lions-Implikation zum globalen L⁴-Grenzwert bleibt zu formalisieren.

## Zwei Formen der Aufspaltung

Bei zwei positiven Grenzmassen greift no_mask_split unter den dort genannten Schnittvoraussetzungen. Im zweiten Fall genügt eine verschwindende gewichtete Masse ∫_D jSite auf der zu entfernenden Region D. M1Restenergie kontrolliert die Kosten des Ladungsterms bei unveränderter Gesamtladung. M1Entfernung zeigt mit einer glatten Maske, dass ∫_D site gegen null geht. M1Restmasse kontrolliert die Gradienten. M1Restschluss beweist mit der Gegenmaske und homogeneous_field auch ∫_D shellData → 0. Das erfasst getrennte Feldkonzentrationen einschließlich des sechsten Moments.

Beide Anwendungen benötigen passende Masken, geringe Übergangsmasse und die geometrische Schranke. Offen bleiben die vollständige Konstruktion aus der Konzentrationsalternative, Tightness nach gemeinsamer Translation, schwache Kompaktheit, Unterhalbstetigkeit und starker Normschluss. Erst anschließend kann die vorhandene Implikation T08 → T07 greifen.

## Auswahl ohne Tightness · 13. Dezember

Für g ≥ 0 mit ∫g ≤ B und beliebiges Zentrum a betrachtet cheap_annulus die N Ringe mit Innenradien 2ⁱR für 0 ≤ i < N. Ihre Massen sind Differenzen geschachtelter Kugelmassen. Wäre jede größer als ε bei Nε > B, so hätte bereits die größte Kugel Masse größer als B.

Für eine Folge mit gleicher Schranke wählt select_annuli N = n+1 und ε = (B+1)/(n+1). Bei jedem vorgegebenen Rₙ → ∞ und beliebigen Zentren aₙ erhält man rₙ zwischen Rₙ und 2ⁿRₙ mit gegen null gehender Ringmasse. Für die Anwendung auf shellData kann man mit dem beschränkten Folgenschwanz beginnen. Die reine Ringwahl bestimmt noch keine Zentren mit positiver Kernmasse und keine äußere Restmasse.
