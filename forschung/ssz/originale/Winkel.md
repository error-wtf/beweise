# Vierteldrehung und goldener Schnitt im Original

Geprüft sind die C-Nummern der vier Dossiers aus `64961f9` (ORIGINAL_AUDIT_BATCH1_20261213.md) im Hinblick auf ihre Abhängigkeit von der Winkeldeutung. Die Nummern bezeichnen die dortigen Sammelaussagen. Sie sind keine vollständige Zerlegung aller Sätze dieser Arbeiten. Nur die durch Lean-Namen belegten mathematischen Teilaussagen werden hier als formal geprüft geführt.

| Dokument | SHA-256 des Originals | visuell geprüfte Schlüsselseiten im PDF, Zählung ab 1 |
|---|---|---|
| D035 | `2d338ee08f9df4b60294cd21eb3843f19ead10e4557c7e2ace515ee2d2d7f34f` | 1–9, 11 |
| D044 | `7c3641a615ee75f1c58f55bd096201c4171a20362889e53ceb6a16761330f55c` | 3, 5, 9, 10, 18, 21, 25 |
| D046 | `438ac19b72ef457d93261392aba70c30d6ec19adbdd966541591cc94dc92c5a0` | 1, 3–5, 7–8 |
| D048 | `f0af3e91ad0e076470670cc41c6589b6520246354e72eb0e044f14502b5a83f3` | 1, 3, 5, 7, 13–19 |

## Formale Lesart

In `SSZ.Winkel` bedeuten q = `quarterPeriod` = 1/4 Umlauf, α = `quarterAngle` = q·2π im Bogenmaß, g = `golden` = (1+√5)/2 und F(k) = `radialFactor k` = exp(kα). Alle sind reelle Zahlen, keine dimensionsgeprüften Lean-Einheiten. `quarter_angle_eq`, `quarter_turn_chain`, `two_quarters_iff` geben die Rechnung im Satzbild exakt wieder. 2a = π gilt genau für a = α = π/2. Mit π/4 ergibt die Verdopplung erst π/2. `normalized_turns` unterscheidet den Anteil π/(2π) = 1/2 von der Zahl π. Die Abbildung des Winkels auf seinen Umlaufanteil ist keine Frequenzmessung.

`golden_square`, `distinct_scales`, `golden_gt_one` und `golden_not_half_turn` liefern g² = g+1, q < 1 < α < g < 2 und π < 2g < 2π. `radial_factor_iff` bestimmt für jedes a > 0 die eindeutige Steigung k = 2 log(a)/π mit F(k) = a. Nach `golden_radial_step` geben k = 0 und k = 2 log(g)/π bei identischem Winkel unterschiedliche Faktoren 1 und g. Eine pauschale Ungleichheit F(k) ≠ g wäre falsch. Aus der bloßen Viertelung folgt keine Wahl von k.

## D035

* **C1, S. 1.** Gedruckt ist 2·(1/4)·2π = (1/2)·2π = π. Das ist mit dem dort beschriebenen Kreisbogen konsistent. Die Lesart des alten F1 mit π/4 ist ein Rechenfehler des Audits. Die Ersetzung von α durch das spätere g wäre ebenfalls falsch.
* **C2, S. 2.** Bei f > 0 ist die kontinuierliche Zahl durchlaufener Vierteldrehungen 2πft/α. `segment_rate_period` beweist 4f in einer Zeiteinheit und genau 4 pro T = 1/f. Nur für f = 1 fallen die Zahlen zusammen. 8 und 12 bei f = 2 und 3 sind somit Werte für eine Zeiteinheit. Bei nicht ganzzahligen Werten ist eine Zählkonvention für vollständig überschrittene Grenzen zusätzlich nötig.
* **C3, S. 3.** `wavelength_from_rate` ergibt für c,f > 0 aus N = 4f die Umrechnung 4c/N = c/f. Die Zuordnung r = λ/2 ist eine Modellannahme. `wavelength_and_radius_decrease` beweist r = 2c/N und striktes Fallen beider Größen mit N bei festem c. Der letzte Wachstumssatz dieser Seite widerspricht ihren eigenen Formeln, unabhängig von g.
* **C4, S. 6–7.** Die Steigung 2 log(g)/π gibt pro α den Faktor g. Der Exponentialansatz mit Vorfaktor null bleibt null. Ein positiver Startwert ε beschreibt eine andere Anfangsbedingung. Die Winkelgleichung legt ε nicht fest.
* **C5, S. 7–8, 11.** `log_index_segmentation` zeigt für alle R,r > 0 exakt 4g^(log(R/r)/log g) = 4R/r. Die vier Millionen für R = 1 und r = 10⁻⁶ folgen damit direkt aus der Skalenwahl. Halbieren von r verdoppelt den Wert. Das liefert keine universelle Schranke. `segmentation_not_always_integral` widerlegt die allgemeine ganzzahlige Teilbarkeit durch vier schon bei n = 1, da 1 < g < 2.
* **C6, S. 8–9.** Das erste Wertepaar 299,792458 m und 1 MHz folgt aus N = 4 000 000, wenn N als Rate pro Sekunde gelesen wird. Nach Abzug von vier ergibt sich 4c/3 999 996 ≈ 299,792757793 m und f = 999 999 Hz. Der zweite gedruckte Zähler 4 796 679 328 ist 16c. Die Angaben 1,2 km und 250 kHz passen zueinander, widersprechen aber dem gedruckten Ansatz 4c/N. Ob eine solche Strahlung entsteht oder austritt, bleibt offen.
* **C7, S. 8.** Ein konstantes c in C3 postuliert bereits die verwendete Geschwindigkeit. Aussagen über Messrahmen, Lichtausbreitung und Kompression folgen weder aus C1 noch aus der Wahl von k.

## D044

* **C1, S. 10–11, F10.** §5 kehrt beide Quotienten um. `reciprocal_observations` zeigt für positive fA, fB, NA, NB die Äquivalenz fB/fA = NA/NB ↔ fA/fB = NB/NA. `reciprocal_realization` konstruiert Lösungen auch für ungleiche Dichten. Die alte Widerlegung setzt dagegen NA/NB = NB/NA voraus. Diese zusätzliche Gleichung steht dort nicht. §6.1 verlangt eine eindeutige Zuordnung der lokalen sowie ausgesendeten und beobachteten Frequenzen. Die Verträglichkeit zweier algebraischer Gleichungen begründet allein kein Übertragungsgesetz.
* **C2, S. 11, 26.** E = hfN/N₀ benötigt einen Referenzwert N₀ ≠ 0 und eine Festlegung von f. Keine Folge der Viertelung. Die Reduktion auf hf bei h,f > 0 erfordert N = N₀.
* **C3, S. 9.** Der Verstärkungsfaktor k(φ) ist dort funktional unbestimmt. Das Produkt N₀γ(v)k(φ) legt keine Gleichsetzung mit der Exponentialsteigung nahe. Für reelles endliches γ sind c > 0 und |v| < c erforderlich.
* **C4, S. 9.** §4.1.1 nennt ausdrücklich g ≈ 1,618 als Multiplikator pro Vierteldrehung. Ein logarithmischer Schrittindex benötigt einen positiven dimensionslosen Radiusquotienten. Der weitere Ansatz t ∝ log_g(R)·θ mit θ ∈ [0,2π] braucht einen Zeitmaßstab und eine zusätzliche Modellannahme.
* **C5, §6.2.** Die Aussage zur Unschärfe verlangt ein eigenes Messmodell. Keine Winkelabhängigkeit.
* **C6, S. 18.** §9 definiert φ ausdrücklich als Vierteldrehung. 2α = π ist korrekt. `grover_iterations_not_always_natural` widerlegt die universelle Deutung von (4/π)√N als exakte Iterationszahl bei N = 1. Die Viertelung erzeugt keine Resonanzbedingung und lokalisiert keinen Horizont.
* **C7, §11.** Eine Masse aus segmentweiser Energie verlangt eine Kalibrierung der Energie und der Einheiten. Die Identität 2α = π leistet das nicht.
* **C8, §§9.2, 11.** Die Frequenzumrechnung folgt wie bei D035 C3 mit N als Rate. E = hN/4 verwendet zusätzlich E = hf. Bei derselben Frequenz muss der Faktor N/N₀ aus C2 gesondert abgeglichen werden.
* **C9, S. 25.** Die φᵢ der Sinusmoden sind freie Phasen. Weder α noch g ist vorgegeben.
* **C10, S. 26–27.** Die Vergleichskurve mit √(1−rₛ/r) ist unabhängig von g. Im positiven Radialbereich ist r ≥ rₛ erforderlich.
* **C11, §4.1.2.** Sprachliches Bild, kein mathematischer Schluss aus der Viertelung.

## D046

* **C1, S. 2–3.** `signed_spiral_ratio` kürzt das gedruckte Verhältnis zu √(1+k²)/k für r₀ > 0 und k ≠ 0, bei konsistenter Verwendung von k (auf S. 3 erscheint einmal b). Die Bogenlänge stammt aus der Integration der Geschwindigkeit r√(1+k²). D = r(π)−r(0) ist eine vorzeichenbehaftete Radialdifferenz. Der Abstand der beiden Punkte bei Gegenwinkeln ist r(π)+r(0). Damit liegt kein klassisches Umfang-Durchmesser-Verhältnis vor.
* **C2, S. 3–4, F11.** `spiral_zero_limits` zeigt rechts +∞, links −∞. Im gekürzten Ausdruck steht bei null formal 1/0. Im geometrischen Problem bleibt die Halbkreislänge πr₀ positiv, D wird null. Der ungekürzte Exponentialquotient enthält isoliert 0/0. Die Autoren trennen auf S. 4 die klassische Kreisgeometrie ausdrücklich vom singulären Verhältnis. Ein beidseitiger Grenzwert π wird dadurch nicht begründet.
* **C3, S. 1, 4.** Die Normierung eines Umlaufs auf 1 ist explizit eine Konvention. In dieser Skala ist der halbe Umlauf 1/2. U = 4φr entspricht dem euklidischen Umfang genau mit φ = α.
* **C4, S. 4–6, F12.** `shrinking_limit` und `false_shrinking_limits` zeigen für λ > 0, N natürlich und jeden festen Startwert r₀ den Grenzwert null von r₀ exp(−λN). Bei λ = 0 bleibt der Startwert. S. 5 wechselt unten das Vorzeichen, S. 6 unterscheidet Expansion und Kontraktion. Die beiden Gesetze sind getrennt zu behandeln.
* **C5, S. 5.** Dasselbe Argument liefert für 4g exp(−λN) null und schließt π aus. Der Grenzwert null gilt auch mit 4α als Vorfaktor. Das Diagramm fällt gegen null. Eine endliche Schnittstelle mit π begründet keine Konvergenz dorthin.
* **C6, S. 6–8, F13.** Das Differenzkriterium für Nsφ/(2R₀ exp(λN)) auf S. 7 und die Längenschranke auf S. 8 sind verschiedene Bedingungen. Eine kleine einzelne Differenz sichert keine Fehlergrenze für Dezimalstellen. `segment_bound` beweist für s,L > 0 exakt gⁿs ≤ L ↔ n ≤ log(L/s)/log g. `arbitrary_threshold` realisiert mit s = L/gᵐ jedes natürliche m als maximale Stufe. Für s > L ist schon Stufe null unzulässig. Das gedruckte positive Potenzgesetz wächst, eine abnehmende Segmentlänge benötigte ein anderes Modell. Eine ausgezeichnete 42 folgt nicht.
* **C7, S. 8.** L = √(ℏG/c³) setzt bei positiven Konstanten einen positiven Maßstab. Dies legt s nicht fest.
* **C8, S. 1.** `circumference_iff` gilt für jedes r > 0. Bei φ = g zeigt `golden_arc_excess` für jedes solche r einen strikten Überschuss. Keine Lesart zeichnet r = 1 als einzig mögliche Lösung aus.

## D048

* **C1, S. 1, 3, 5, 8, 12.** S. 1 geht von einer Näherung für g zur exakten Viertelung über. S. 3 setzt ausdrücklich φ = 1/4, also q. Bei konstanten Winkelvierteln besitzt auch ein Kreis doppelten Radius vier Abschnitte. Acht Abschnitte erfordern eine feste Bogenlänge. Die zusätzliche Gleichung 2π = φ+φ auf S. 5 scheitert mit α und g (`full_turn_not_two_steps`). Der Verweis auf Topologie auf S. 8 beseitigt die Ungleichung nicht. Eine Verdopplung pro Vierteldrehung auf S. 12 wäre ein dritter Wachstumsfaktor, da g < 2.
* **C2, S. 7.** `pentagon_angle` beweist exakt π = 5 arccos(g/2) über cos(π/5) und den Hauptzweig des Arkuskosinus. Diese Beziehung bleibt erhalten. Die gerundete Zwischenzahl 0,6283 ergibt mit fünf multipliziert 3,1415.
* **C3, S. 12.** r₊ = GM/c² wird für den extremalen Fall als Ausgangsbeziehung verwendet. Die Kreisrechnung beweist diese Horizontformel nicht.
* **C4, S. 13–16.** Die normierten Werte sind teilweise vorausgesetzt und werden durch Quotienten 4φ/(4φ) reproduziert. Das funktioniert bei jeder von null verschiedenen Zahl. Bei a = J/(Mc) ist außerdem die Normierung einer Länge von einem dimensionslosen Spinparameter zu unterscheiden.
* **C5, S. 17.** Die gedruckte Formel hat r(0) = 1, r(π) = exp(g/2) und r(2π) = exp(g). Die Zeile r(π) setzt im Exponenten 2π ein. Der alte Audit ordnet exp(g/2) seinerseits fälschlich π/2 zu. Dort gilt exp(g/4). Die unabhängig geprüften Sätze `SSZ.D048.printed`, `quarters`, `models` unterscheiden Original, Verschiebung A und neues Wachstum B. A und B sind Reparaturkandidaten.
* **C6, S. 18.** Das positive Vorzeichen von GM/r ist eine zusätzliche Setzung. Bei GM > 0 nimmt der Ausdruck mit steigendem Radius ab (`SSZ.D048.potential`).
* **C7, S. 18–19.** r(3π/2) = exp(3g/4) stimmt mit dem Original überein. r(π+nπ/2) = exp(ng/4) entspricht dagegen A. Die gedruckte Potentialformel enthält den Faktor im Nenner. Bei wachsendem n fällt sie für GM > 0. Wachstum erfordert die umgekehrte Laufrichtung.
* **C8, S. 19–23.** Aus der Viertelung folgen weder minimale Dichte noch Zensur nackter Singularitäten. Die streng zunehmenden Radien haben auf ganz ℝ kein Minimum. Mit unterer Winkelgrenze π besitzen A und B dort den Minimalwert 1 (`SSZ.D048.minimum_domain`). Eine solche Bereichsgrenze muss physikalisch begründet werden.
* **C9, S. 13–14.** Bei r = M = 1 ist 4g > 2π. Die Gleichung gilt mit α als Bogenmaß. Zusätzlich schreibt S. 14 r = 2π/P, obwohl P = 2πr den Radius P/(2π) liefert. `circumference_inversion` zeigt, dass dieser Kehrwertfehler bei positivem Radius genau für r = 1 verborgen bleibt. Die Einsetzung begründet keine Massen- oder Radiusobergrenze.

## Prüfgrenze

`Winkel.lean`, SHA-256 `901f4d4a912e12e07cbf150e08873d11c139804e685e36439ee9f44788502cd0`, wurde mit Lean 4.35.0-rc4 und `-DwarningAsError=true` geprüft. Die 29 Deklarationen sind mathematische Einzelsätze einschließlich Hilfslemmata und Gegenbeispielen. Sie sind keine Anzahl abgeschlossener Originalaussagen. Alle exportierten Namen stimmen mit der Nanoda-Ausgabe überein. `#print axioms` und Nanoda weisen nur propext, Classical.choice, Quot.sound aus. Die Angaben zum separaten Modul Spirale beziehen sich auf die semantische Prüfung der Fassung `a637a298379b3970350a1371e704e36364e897dfc9f0f7692904a75e2729fad0`.
