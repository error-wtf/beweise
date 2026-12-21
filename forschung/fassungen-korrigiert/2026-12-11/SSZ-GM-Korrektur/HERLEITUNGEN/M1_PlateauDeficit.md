# T09 · Endliche Sättigung und Minimierer

[Lean-Modul](../korrektur/M1PlateauDeficit.lean) · [Asymptotische Energie](M1_PlateauAsymptotic.md)

## Wann erreicht M1 das Plateau?

Setze E = sup e(Q) über positive Ladungen. M1PlateauAsymptotic liefert 0 < E < ∞. Mit J = J4 > 0 und H = H4 aus SSZQuarticPlateau gilt für jedes Q > 0

    e(Q) = E  ⇔  für alle u gilt 4 J(u) [E − H(u)] ≤ Q².

Denn E ist genau dann eine untere Schranke aller Testenergien H + Q²/(4J), wenn es unter ihrem Infimum liegt. Die umgekehrte Ungleichung e(Q) ≤ E gilt schon. Damit ist eine endliche Plateauladung äquivalent zur Beschränktheit des Ausdrucks links von ≤. Diese Äquivalenz ist der Inhalt von `SSZ.M1.saturation_iff_deficit`.

Eine präzise Angriffsstelle ergibt sich mit W = W₂ + W₄ und T = matterT + weightedV. Bei W ≥ E ist nichts zu zeigen. Für W < E und T > 0 genügt

    J (E − W)² ≤ B T.

Denn 4T(E − W − T) ≤ (E − W)² folgt aus einem Quadrat. Bei zulässiger Amplitudenskalierung mit J ↦ t²J, T ↦ t²T und festem W ist die Bedingung auch notwendig, da t² = (E − W)/(2T) den Ausdruck maximiert. Die hinreichende skalare Ungleichung ist in `deficit_of_weighted_bound` formalisiert. Diese Skalierungsargumentation ist hier analytisch, ihre Domänenbedingungen sind gesondert zu prüfen. Für T = 0 wäre ein eigener Ausschluss nötig.

Eine Folge mit unbeschränktem Quotienten unter diesen Skalierungsbedingungen würde das endliche Plateau widerlegen. Die gleichmäßige Energieschranke allein hilft hier nicht. Auch e(Q) = Q/(1+Q) ist beschränkt, streng wachsend und erreicht sein Supremum nie. Dies ist ein logisches Beispiel, kein M1-Profil.

## Exakte Zerlegung des Zieltyps

`SSZ.M1.finitePlateauTarget_iff` verknüpft zwei noch offene Bedingungen.

1. Das gewichtete Defizit besitzt eine gemeinsame endliche obere Schranke für alle zulässigen Profile.
2. Für jede positive Ladung mit e(Q) < E existiert ein globaler Minimierer.

Aus beiden Bedingungen folgt T09 über `finite_plateau_target_of_Qbar_and_submin`. Umgekehrt liefert T09 eine Schwelle q und einen konstanten Wert oberhalb von q. Die Eindeutigkeit des Infimums identifiziert die Energiekurve. Ihr Wert bei q ist eine obere Schranke der gesamten Kurve und daher gleich ihrem Supremum. Jede echt darunter liegende Energie gehört zu einer Ladung kleiner als q. Dort liefert T09 die geforderten Minimierer.

Die Existenz bei q selbst wird nicht verlangt. Die Identifikation von E mit der Punktkapazität ist eine eigene Frage. Der Satz beweist weder diese Identifikation noch eine der beiden offenen Bedingungen.
