# SSZ V30 · Wo bleibt die Materie unterhalb des Plateaus?

Carmen Casu und Lino Casu · KI als Forschungs- und Formalisierungsassistenz. Für das korrigierte M1-Modell beweisen wir eine räumliche Aussage über alle zulässigen Profile unter einer festen Energiegrenze. Die Beweise verwenden die [Schwelle aus V28](../ssz-v28/README.md) und die Definitionen des [M1-Funktionals](../ssz-v27/README.md).

[Lean-Modul](V30Mass.lean) · [10 Typen und Axiome](lean.txt) · [Nanoda](nanoda.txt) · [Prüfung](REVIEW.md) · [Offene Archiveinheiten](ARCHIV.md)

## 1 · Ein Kriterium für lokale Masse

Setze ρ=|f|² und J=∫exp(−4y)ρ. Für einen festen reellen Wert c bezeichne J_c den Teil von J aus dem Gebiet y<−c. Es gelte

    0 < E < E⋆,     E + m²R < mQ.

Dann existiert ein b>0, das nur von den Parametern, Q, E, c und R abhängt. Für jedes zulässige Profil mit Energie F(Q,u)≤E und J_c≤R existiert ein Zentrum z mit

    ∫ über die Kugel B(z,2) von ρ ≥ b.

**Ein punktweises Minimum von y ist dafür nicht nötig.** Falls y≥−c fast überall gilt, verschwindet J_c und R=0 genügt. Beide Sätze sind für den vollständigen Typ QuarticDomain p bewiesen. Das Zentrum darf vom Profil abhängen. Die untere Massenschranke ist für die ganze betrachtete Klasse gleich.

## 2 · Was beim Verschwinden passieren müsste

Sei Q>0 und e(Q)<E⋆. Nehmen wir eine minimierende Folge, deren ungewichtete Masse in jeder Kugel vom Radius zwei gleichmäßig in der Wahl des Zentrums gegen null geht. Dann gilt für jedes feste c und jedes R unterhalb der folgenden Grenze schließlich

    J_c(uₙ) > R     für jedes R < (mQ−e(Q))/m².

Der Wert rechts ist wegen strikter Bindung positiv. Zum Beweis wählt man E zwischen e(Q) und dem kleineren der Werte E⋆ und mQ−m²R. Die Folge erfüllt schließlich F≤E. Sobald J_c≤R gilt, erzwingt Abschnitt 1 eine Kugel mit mindestens b Masse. Dies widerspricht der angenommenen gleichmäßigen kleinen Masse.

Andererseits gilt für jedes E<E⋆ mit einer endlichen Konstanten B>0 für sämtliche Ladungen und Profile der Energie höchstens E

    ∫ auf {y<−c} von ρ ≤ exp(−4c) B.

Denn auf dieser Menge ist ρ≤exp(−4c) exp(−4y)ρ und [V28](../ssz-v28/V28Critical.lean) beschränkt J. Die ungewichtete Masse kann also klein sein, obwohl der gewichtete Beitrag groß bleibt. Aus einer bloßen Schranke für J folgt keine gleichmäßige Kleinheit von J_c. Der Grenzübergang in n erfolgt bei festem c.

## 3 · Beweis der lokalen Schranke

Aus dem Ladungsterm und der Nichtnegativität der übrigen Energien folgt mit U=∫exp(−2y)V(ρ)

    mQ−E ≤ m²J−U.

Hier genügt das Quadrat (Q−2mJ)²≥0. Für jedes a>0 definieren wir

    L=4 exp(4c)m²,     K=L/a⁵ + exp(2c)λb₀,

wobei b₀ den Potentialparameter p.b bezeichnet. Auf y≥−c liefert die Exponentialabschätzung exp(−4y)−exp(−2y)≤4 exp(4c)|y|. Für y≥0 ist die linke Seite nichtpositiv. Für y<0 verwendet man 1+4y≤exp(4y). Mit der M1-Potentialabschätzung m²ρ−V(ρ)≤λb₀ρ² und der gemischten Young-Ungleichung |y|ρ≤a(ρ+y⁶)+ρ²/a⁵ folgt nach Integration

    m²J−U ≤ m²J_c + La(∫ρ + ∫y⁶) + K∫ρ².

Im Gebiet y<−c reicht V≥0 aus. Die Messbarkeit der Menge wird für die schwachen Feldvertreter bis auf Nullmengen behandelt.

Die globale obere Feldschranke aus M1 und die V28-Schranke für J liefern ∫ρ≤N. Die homogene Sobolev-Abschätzung für das Feld liefert ∫y⁶≤Y. Die kinetische Energie beträgt höchstens E. Setze D=mQ−E−m²R>0, S=|N+Y|+1 und a=D/(2LS). Damit gilt

    ∫ρ² ≥ D/(2K) > 0.

Das vorhandene M1-Lemma local_mass_of_density_gap wird auf das Materieprofil mit Vakuumfeld angewandt. Dessen Hilfsenergie ist ∫ρ+T≤N+E. Das Lemma liefert die Kugel vom Radius zwei. Bei diesem Schritt wird das ursprüngliche Energieproblem nicht verändert.

## 4 · Grenze des Resultats

Offen ist, ob der gewichtete Anteil J_c für jede minimierende Folge unterhalb des Plateaus bei genügend großem festem c unter die in Abschnitt 2 angegebene Grenze fällt. Eine gleichmäßige untere Feldschranke würde genügen. Auch die räumliche Spaltung, die Grenzannahme und die globale Defizitschranke aus [V29](../ssz-v29/README.md) sind damit nicht vollständig erledigt. Der Stand der korrigierten M1-Ziele bleibt bei acht von neun.
