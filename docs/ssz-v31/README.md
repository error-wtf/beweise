# SSZ V31 · Plateauenergie und gravitativer Grenzzustand

Carmen Casu und Lino Casu sind die menschlichen Ideengeber. KI diente der Forschungs- und Formalisierungsassistenz. Diese Fortsetzung des als V30 eingereichten Kapazitätsentwurfs erhält eine eigene Nummer, damit die [veröffentlichte V30 zur lokalen Masse](../ssz-v30/README.md) erhalten bleibt.

**Für die tatsächlichen korrigierten M1-Profile ist in Lean bewiesen**, dass eine einzige positive Konstante 𝒦 für sämtliche erlaubten Parametersätze existiert und E⋆=(ℓ/G)𝒦 gilt. Die Materieparameter m, λ und b verändern diesen Wert bei festen G und ℓ nicht. Hierfür wird kein radialer Minimierer angenommen.

| Teil | Formaler Stand |
|---|---|
| [Kapazität und Recovery](KAPAZITAET.md) | Exakte Charakterisierung über Materiequotienten. Der Übergang zum radialen Minimum ist analytischer Entwurf. |
| [Energieintervall](INTERVALL.md) | Untere Schranke für jedes zulässige Radialfeld. Obere Vergleichsrechnung mit exaktem Außenintegral. |
| [Virialsatz und Fluss](VIRIAL.md) | Dilatation für schwache M1-Profile. Balance am Skalenminimum. Die klassische Feldgleichung bleibt Voraussetzung. |
| [Fernfeld](FERNFELD.md) | Randwert, Flussgrenze und Restordnung aus angegebenen Feldhypothesen. |
| [Prüfprotokoll](REVIEW.md) | 52 Deklarationen mit [Lean-Typen und Axiomen](lean.txt), [Nanoda](nanoda.txt) und [Importgraph als Quellenliste](SOURCES.txt). |

## Die verbleibende T09-Frage

Für ein zulässiges Profil u seien W die reine Feldenergie und δ der Quotient der linear majorisierten Materieenergie durch J. Der Satz [saturation_iff_barrier](V31Criterion.lean) beweist die folgende Äquivalenz.

    e(Q)=E⋆ für mindestens ein endliches Q>0
    ⇔ es gibt B>0 mit E⋆−W(u) ≤ B√δ(u) für jedes u.

Die Vorwärtsrichtung folgt direkt aus der Recovery. Rückwärts ergibt die Potentialuntergrenze U≥m⋆²∫exp(−2y)ρ die Abschätzung T+U₀≤(1+m²/m⋆²)(T+U). Für d=E⋆−W>0 folgt Jd²≤B²(1+m²/m⋆²)(T+U). Quadratische Ergänzung und das bestehende Defizitkriterium liefern die Sättigung.

Die Charakterisierung des Grenzwertes allein liefert keine solche quantitative Rate. Auch der [V29-Vergleich](../ssz-v29/README.md) verlangt weiterhin IntegralControl. Für das korrigierte FinitePlateauTarget fehlen die unbedingte Sättigung und die allgemeine Existenz von Minimierern für e(Q)<E⋆. Die Bilanz bleibt bei **acht von neun**. M0 und seine Widerlegungen bleiben unverändert.
