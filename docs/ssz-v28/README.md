# SSZ V28 · Wann erreicht die Energie ihr Plateau?

Carmen Casu und Lino Casu · Forschungs- und Formalisierungsassistenz durch KI. Alle Aussagen beziehen sich auf die korrigierten [M1-Profile](../ssz-v27/README.md). Die historische Testklasse M0 bleibt unverändert.

**Hauptergebnis ohne zusätzliche Annahmen.** Unterhalb jeder festen Energiegrenze a < E⋆ bleibt die gewichtete Normgröße J gleichmäßig beschränkt. Diese Aussage gilt für alle Ladungen zugleich. Sie schließt einen bestimmten Verlust von Kompaktheit aus. Translation und Aufspaltung von Profilen erfordern weitere Argumente.

[Lean-Modul](V28Critical.lean) · [Exakte Typen und Axiome](lean.txt) · [Nanoda](nanoda.txt) · [Quellen](SOURCES.txt) · [Prüfprogramm](verify.py)

## 1 · Vergleich zweier Ladungen

Für ein zulässiges Profil u gilt J(u)>0. Schreibe F(Q,u)=Q²/(4J(u))+H(u), e(Q)=inf F(Q,u) über u und E⋆=sup e(R) über R>0. Aus der Differenz für dasselbe Profil folgt exakt

    4J(u) [F(R,u) − F(Q,u)] = R² − Q².

Für a < E⋆ existiert per Supremumsdefinition ein R>0 mit e(R)>a. Jedes Profil mit F(Q,u)≤a erfüllt daher

    4J(u) [e(R) − a] ≤ R² − Q² ≤ R²,
    J(u) ≤ R² / [4(e(R) − a)].

Wenn e(Q)<E⋆ ist, wähle a zwischen beiden Werten. Jede minimierende Folge liegt schließlich in diesem Bereich. Umgekehrt erzwingt J(uₙ)→∞ entlang einer minimierenden Folge bei Q>0 die Gleichheit e(Q)=E⋆.

## 2 · Exakte Schwelle und ihre Voraussetzung

Definiere D(u)=4J(u)[E⋆−H(u)]. Für jedes Q>0 gilt

    e(Q)=E⋆  ⇔  für alle u gilt D(u)≤Q².

Denn rechts steht nach Umstellen genau die Forderung F(Q,u)≥E⋆ für alle u. Zugleich gilt e(Q)≤E⋆. Bei Q=E⋆/m erzwingt strikte Bindung e(Q)<mQ=E⋆. Also existiert ein Profil mit D(u)>(E⋆/m)². Ist D nach oben unbeschränkt, erreicht keine endliche positive Ladung das Plateau.

**Ab hier wird die Beschränktheit von D nach oben vorausgesetzt.** Erst unter dieser Voraussetzung ist das reelle Supremum C sinnvoll als obere Grenze interpretierbar. Setze Q⋆=√C. Dann gilt

    Q⋆² = sup D(u),     Q⋆ > E⋆/m,
    e(Q)=E⋆  ⇔  Q≥Q⋆     für Q>0.

C ist das tatsächliche Supremum. Die Konstante aus dem [analytischen V27-Entwurf](../ssz-v27/PLATEAU.md) wäre lediglich eine obere Schranke.

## 3 · Endpunkt und Folgen oberhalb der Schwelle

Die exakte Identität

    4J(u) [F(Q,u) − E⋆] = Q² − D(u) ≥ Q² − Q⋆²

liefert drei verschiedene Aussagen.

| Bereich | Folgerung |
|---|---|
| 0 < Q < Q⋆ | Minimierende Folgen haben schließlich beschränktes J. |
| Q = Q⋆ | Ein Profil minimiert genau dann, wenn es das Supremum von D erreicht. |
| Q > Q⋆ | Kein Minimum existiert. Für jede minimierende Folge gilt J(uₙ)→∞. |

Im letzten Fall ist der Zähler Q²−Q⋆² fest positiv, während F(Q,uₙ)−E⋆ gegen null geht. Am Endpunkt verschwindet dieser Zähler. Die Existenz eines Maximierers von D folgt daraus nicht.

## 4 · Reichweite und Reproduktion

Die zwölf Deklarationen stehen in [CheckV28.lean](CheckV28.lean). Ohne Defizitschranke gelten at_charge, positive_gap, charge_comparison, sublevel_bound und escape_forces_plateau. Die sieben weiteren Sätze verlangen ausdrücklich BddAbove. Die beiden offenen Teile von T09 sind weiterhin die globale Defizitschranke und die Existenz von Minimierern unterhalb des Plateaus. Eine Schranke für J allein kontrolliert keine punktweisen Feldwerte.

Mit der [V27-Toolchain](../ssz-v27/REVIEW.md) im vollständigen Checkout ausführen.

    cd docs/ssz-v28
    env -u SSZ_BUILD python -IBu verify.py

Für den dokumentierten Lauf wurden 101 historische Module aus einem kompatiblen Bestand über SSZ_BUILD geladen. Von 106 lokalen Quellen wurden fünf frisch kompiliert. Vier Fachmodule durchlaufen leanchecker. CheckV28 prüft Typen und Axiome. Zwei Negativproben entfernen die Beschränktheitsannahme bzw. vertauschen Existenz und Allgemeingültigkeit. Nanoda prüft den Export mit transitiven Abhängigkeiten. Die zugelassene Axiombasis besteht aus propext, Classical.choice und Quot.sound.
