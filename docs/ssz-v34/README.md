# V34 · Kritischer Vakuumzweig und instabile Lichtbahn

Carmen Casu und Lino Casu, Forschungsansatz. KI-gestützte Formalisierung und interne Prüfung. [V33](../ssz-v33/README.md) · [Herleitung](../ssz-v35/DERIVATION.md) · [Prüfung](../ssz-v35/REVIEW.md).

## Was aus dem Fluss folgt

Unter den Zweigannahmen 0<q<2/3, t=b²>0, q→2/3 nach innen und den beiden Differentialgleichungen beweist [V34Orbit](V34Orbit.lean), dass F=(1+t(3q−2))/(1+6t) positiv bleibt. Würde der Zähler null, wäre seine Ableitung dort negativ. Ein Vergleich mit null verbietet die Rückkehr. q könnte den inneren Grenzwert dann nicht erreichen. Damit wächst q streng nach innen. Mit q→0 im Fernfeld gibt es genau einen Durchgang durch 1/2.

Bei der isotropen [V32-Kopplung](../ssz-v32/README.md) hat das Lichtpotential C=D⁴/ρ² dort ein striktes Maximum. Aus ρC′/C=4q−2 folgt C″/C=−4q̇/ρ² am Ring. Lean prüft den Durchgang, das negative Vorzeichen und die algebraische Auflösung der massiven Kreisbahnbedingung. Die Zuordnung zu den Geodäten ist analytisch. Die Existenz des zugrunde gelegten kritischen Zweiges bleibt eine Voraussetzung. [Sieben öffentliche Kerneldeklarationen](kernel.jsonl).

## Zwei numerische Zugänge

Das nachgereichte [Original](v32_kehle.py) ist bytegleich mit der gelieferten Datei. Nach 45 Bisektionen gibt Radau [L⋆=2,712474, K=0,368667](shooting.txt) aus. Die Anzeige max q=0,6667 ist gerundet. Die Abbruchschwelle für q=0,05 wird erst für u>0 aktiviert. Der Code ordnet jeden Lauf ohne oberes Ereignis derselben Seite zu und prüft den Integratorstatus nicht separat. Die Ausgabe allein beweist weder einen Grenzwert noch eine Schranke.

Die unabhängige [Integration in log b](../ssz-v35/orbits.py) läuft in Gegenrichtung, prüft den Solverstatus und normiert D im Fernfeld. Mit μ=GM/c² liefert sie R_ph/μ≈2,367885, gegenüber 3 bei Schwarzschild. Der kritische Stoßparameter R_ph/D_ph≈4,876965 μ ist vom dimensionslosen b der Feldgleichung zu unterscheiden. Die Helligkeitsverteilung einer Quelle folgt daraus nicht.

## Massenskala

Nur wenn M_grav c²=e(Q) und E⋆=sup e(Q) gelten, folgt M_grav≤E⋆/c². Unter zusätzlicher Identifikation des Grenzfelds mit dem Plateau wäre M⋆=(c²ℓ/G)/L⋆. Eine erreichte Maximalmasse, der Wert von ℓ und eine empirische Übereinstimmung folgen daraus nicht. T09 bleibt offen.

[Weiter zur ISCO und zur Instabilitätsrate](../ssz-v35/README.md)

## Reichweite der Zahlenwerte

Die kritischen Bahnwerte gelten für L=ℓc²/(GM)≈2,712474425. Bei festem ℓ wählt das genau eine Massenskala aus. [V36](../ssz-v36/README.md) untersucht andere L. Ein formaler Vakuumorbit kann innerhalb einer Materiequelle liegen. Existenz und Radius einer passenden Quelle sind gesondert zu zeigen.
