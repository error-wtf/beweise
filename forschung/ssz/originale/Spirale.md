# D048 · Welcher Radius ist normiert?

KI-assistierte Prüfung der Seiten 17–19 und der Folgerungen auf S. 19–24.
Beide Varianten sind mathematische Kandidaten. Eine Wahl durch die Autoren liegt hier nicht vor.
Die Satznamen beziehen sich auf [SSZ.D048](Spirale.lean).

## Drei Auswertungen und zwei Reparaturen

Setze φ = (1+√5)/2, a = φ/(2π), b = 2 log(φ)/π und r(k,o,t) = exp(k(t−o)).
Der Winkel t wird in Radiant gemessen. Der Radius ist in Einheiten eines Referenzradius angegeben.

| Ansatz | k | o | r(0) | r(π) | r(3π/2) | r(2π) | Viertelfaktor |
|---|---|---|---|---|---|---|---|
| Druck S. 17 | a | 0 | 1 | exp(φ/2) | exp(3φ/4) | exp(φ) | exp(φ/4) |
| A | a | π | exp(−φ/2) | 1 | exp(φ/4) | exp(φ/2) | exp(φ/4) |
| B | b | π | φ⁻² | 1 | φ | φ² | φ |

Die Einsetzung von 2π in die als r(π) bezeichnete Zeile ändert zusätzlich das Argument.
Beide Werte sind größer als eins (printed). Die Einzelrechnung bei 3π/2 auf S. 18
gehört zum Druck, die Folge ab π zu A (growth, step). B entspricht exakt der reellen
Potenz φ^(2(t−π)/π) (modelB). Für beide gilt models. Der strikte Unterschied folgt
aus 0 < a < b (slopes, quarters). Dazu genügt (127/100)² < φ < 1,62 und
log(127/100) ≥ 1−100/127, gewonnen aus log(x) ≤ x−1 am Kehrwert.

## Geometrie

Für alle reellen Winkel gilt r > 0 und r′ = kr (positive, radial). Bei k > 0 wächst
r streng (increasing). Eine Verschiebung des Normierungswinkels o um d bei festem t
multipliziert r mit exp(−kd) (origin). Eine gleichzeitige Verschiebung beider Winkel
lässt t−o unverändert und dreht die kartesische Kurve. Bei festem o erzeugt ein
Winkelschritt d den Faktor exp(kd) (growth).

Für X = r cos t, Y = r sin t liefern x_deriv, y_deriv, vx_deriv, vy_deriv

- X′ = kX−Y und Y′ = kY+X,
- X″ = kX′−Y′ und Y″ = kY′+X′.

Somit ist v² = X′²+Y′² = (1+k²)r² (speed_sq). Die Determinante X′Y″−Y′X″
ist v². Die ebene Krümmung |det|/v³ ist daher 1/(r√(1+k²)) (curvature_eq).
Für t ≤ u und k > 0 ist die Bogenlänge

L(t,u) = ∫[t,u] v(x) dx = √(1+k²) · (r(u)−r(t))/k.

Der Beweis arc benutzt die Stammfunktion √(1+k²)r/k für k ≠ 0.
Bei umgekehrten Grenzen ist das Integral orientiert. Für beide Modelle skalieren
L(t+d,u+d) und die Krümmung bei t+d mit exp(kd) bzw. exp(−kd) (scaling).

## Grenzen der physikalischen Interpretation

minimum_domain ergibt r ≥ 1 genau für t ≥ o bei k > 0. Auf der ganzen reellen
Achse gibt es zu jedem t den kleineren Radius bei t−1. Ein minimaler Radius bei
π setzt also in A und B eine Einschränkung der zulässigen Winkel voraus.

Für positives m nimmt m/r bei wachsendem t streng ab (potential). Die Zunahme
des Betrags erfordert den Weg nach innen. Das negative Potential −m/r hat die
umgekehrte Ordnung. Für einen physikalischen Radius R₀r ist m = GM/R₀ zu setzen.
Die ebene Kurvenkrümmung liefert weder eine Raumzeitmetrik noch Feldgleichungen.
Ein Ereignishorizont, ein Gleichgewicht beim extremalen Spin, ein Segmentminimum
und die Vermeidung einer Singularität bleiben eigenständige offene Behauptungen.
