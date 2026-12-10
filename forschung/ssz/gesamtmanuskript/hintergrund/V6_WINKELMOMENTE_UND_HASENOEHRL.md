# V6 – Vier gerichtete Segmente, Winkelmomente und Hasenöhrls Faktor

Stand 09.12.2026. Ergänzung des Manuskripts vom 08.12. und von V5.
Mathematische Aussagen über ein diskretes Richtungsmodell. Die Gleichsetzung
der vier SSZ-Wellenphasensegmente mit räumlichen Richtungen bleibt eine
offene physikalische Verpflichtung. Keine neue empirische Bestätigung.

## GEO-001/002 – Minimalität und Eindeutigkeit
Seien n_j Einheitsvektoren in R³, w_j>0, Summe w_j=1, Summe w_j n_j=0
und Summe w_j n_j n_j^T=I₃/3. Die N×4-Matrix A mit Zeilen
sqrt(w_j)(1,sqrt(3)n_j^T) erfüllt A^T A=I₄. Ihre vier Spalten sind
linear unabhängig, also N≥4. Für N=4 ist A invertierbar und AA^T=I₄.
Die diagonalen Einträge geben 4w_j=1; die nichtdiagonalen
sqrt(w_i w_j)(1+3 n_i·n_j)=0 ergeben n_i·n_j=-1/3.
Die Gram-Matrix bestimmt die Konfiguration bis auf orthogonale
Transformation. Umgekehrt erfüllen die vier Richtungen
(1,1,1),(1,-1,-1),(-1,1,-1),(-1,-1,1), jeweils dividiert durch sqrt(3),
mit Gewicht 1/4 alle Bedingungen. Damit ist der Tetraeder die eindeutige
minimale Lösung in dieser Klasse, nicht die eindeutige SSZ-Mikrodynamik.

## GEO-003 – Exakte Momente
Für e=(x,y,z), |e|=1, sei M_k=1/4 Summe (e·n_j)^k.
Durch Ausmultiplizieren über die vier Vorzeichenkombinationen:
M1=0, M2=1/3, M3=2xyz/sqrt(3),
M4=[3-2(x⁴+y⁴+z⁴)]/9.
Da 1/3≤Summe x_i⁴≤1, gilt 1/9≤M4≤7/27.
Die untere Schranke wird an Koordinatenachsen, die obere an
Raumdiagonalen erreicht. |xyz|≤1/(3sqrt(3)) liefert |M3|≤2/9.
Entlang der x-Achse sind die geraden Momente M_(2k)=3^(-k),
die ungeraden null. Für eine kontinuierliche isotrope Verteilung
ist μ=e·n gleichverteilt auf [-1,1]; M_(2k)=1/(2k+1).
Die geometrische Projektionsreihe für |β|<1 ist
F(β)=<1/(1-βμ)>=Summe M_k β^k.
F_iso=atanh(β)/β, F_tet,axis=1/(1-β²/3).
Differenz entlang einer Achse: 4β⁴/45+O(β⁶).
In allgemeiner Orientierung treten schon kubische Abweichungen auf.
Eine antipodale Mittelung eliminiert alle ungeraden Momente, lässt
aber das anisotrope vierte Moment unverändert.

Optionales exaktes Kontrollwörterbuch: Mit p_j=e·n_j und
D(β)=Produkt_j(1-βp_j) liefern die Newton-Identitäten
D=1-(2/3)β²-(4M3/3)β³+(2/9-M4)β⁴,
F_tet=1-βD'/(4D). Das gilt für alle Richtungen.

## GEO-004 – Isotropie bis Ordnung vier
Der Raum der Einschränkungen von Polynomen vom Grad ≤2 auf S²
hat Dimension 1+3+5=9 (Kugelflächenfunktionen der Grade 0,1,2).
Eine positive gewichtete Quadratur, die alle Polynome bis Grad 4
exakt integriert, bewahrt die L²-Skalarprodukte dieser neun Funktionen.
In einer orthonormalen Basis hat die gewichtete N×9-Auswertungsmatrix
daher B^T B=I₉. Folglich N≥9. Das ist nur eine notwendige Schranke,
keine Behauptung über die Existenz einer 9-Punkt-Quadratur.
Vier feste Richtungen genügen nicht; Orientierungsmittelung oder
weitere dynamische Freiheitsgrade wären mögliche, noch zu prüfende Wege.

## GEO-005 – Lichtinterzeption versus Projektionsreihe
Bei festem anfänglichem Laborabstand L und gleichförmig bewegtem
Empfänger gilt |Ln+vt|²=c²t². Mit μ=e·n, β=v/c, t̃=ct/L:
(1-β²)t̃²-2βμ t̃-1=0.
Für |β|<1 ist die positive Lösung
t̃=[βμ+sqrt(1-β²+β²μ²)]/(1-β²).
Taylor: 1+μβ+(1+μ²)β²/2+μβ³+
(3+6μ²-μ⁴)β⁴/8+O(β⁵).
Alle ungeraden Terme der exakten Funktion stammen aus βμ/(1-β²),
verschwinden also bei M1=0. Tetraedrischer Mittelwert:
1+(2/3)β²+(5-M4)β⁴/8+O(β⁶).
Das ist nicht die geometrische Projektionsreihe, nicht die
Eigenzeit eines rotierenden Detektors und nicht die SR-Uhrenrate.
Die experimentelle Abstands- und Synchronisationsdefinition
muss vor jedem Vergleich feststehen.

## GEO-006 – Energie-Impuls-Tensor und 4/3
Für vier gleich gewichtete Nullströme k_j=(1,n_j), c=1,
T^{μν}=ρ Summe_j k_j^μ k_j^ν/4
=diag(ρ,ρ/3,ρ/3,ρ/3). Das zweite Moment reproduziert exakt p=ρ/3.
Bei einem Boost mit entsprechend gewähltem Vorzeichen folgt
T'^{01}=γ²β(ρ+p)=(4/3)γ²βρ.
Das ist eine Aussage über die transformierte Impulsdichte.
Bei einem abgeschlossenen stationären System mit konserviertem
Gesamttensor und hinreichendem räumlichem Abfall gilt der Laue-Satz
Integral T^{ij}=0; Beweis durch Integration von
∂_k(x^i T^{kj})=T^{ij}. Die Einschlussspannungen müssen mitgezählt
werden. Dann transformiert der gesamte Viererimpuls kovariant,
nicht mit einem zusätzlichen 4/3-Faktor. Das Drittel ist kein
frei einzuführender Trägheitsparameter.

## Formalisierung
SSZAngularMoments.lean formalisiert die polynomialen Momente,
Schranken, Zeilenidentitäten, Laufzeitkoeffizienten und Druckterme.
Die vollständigen Rang-, Quadratur-, Reihen- und Tensorbeweise
sind hier schriftlich ausgearbeitet, noch nicht vollständig in Lean.
