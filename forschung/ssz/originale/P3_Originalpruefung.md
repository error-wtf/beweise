# Prüfung der Hinweise F4–F8 aus 64961f9 am Originalsatzbild

Die Zuordnung F4–F8 folgt der Zusammenfassung in `ORIGINAL_AUDIT_BATCH1_20261213.md`. Dessen lokale C-Nummern sind keine IDs aus dem Einzelregister. Angaben zu Seiten zählen ab der ersten PDF-Seite. Alle vier PDF-Prüfsummen wurden am Original kontrolliert.

| Papier | SHA-256 | geprüfte Stellen | Modul und Namensraum |
|---|---|---|---|
| D064 | `cb92b9e4362925e1b6c683560a7a4da66deec9ac8a36b0d410dda2226af994b6` | S. 2–4, §§2–5 | Helizitaet, Original |
| D053 | `ad2e558a49909525fd9f2189f93a54d5901af5c0a78632fc0dafa92ed89e7bb5` | S. 11–15, 19–20 | Nebelprofil, SSZ.D053 |
| D052 | `37d07a5d215849d858041c20f198060b58b7506342c3e323c34c07afddbf62ae` | S. 3, §3 | Linienabgleich, SSZ.D052 |
| D042 | `9d392644b8e5858063d99358eb64efb209efa007f3648041385acee95b22039f` | S. 2, §§3–5 | Bezugsrahmen, SSZ.D042 |

## F4 · D064 · Zwei Helizitäten und zwei Vorzeichen

S. 2 und 4 spezifizieren zwei Gleichungen. Setze x = ck > 0 und w = ω oder −ω. Für jede Gleichung Ω² − wΩ − x² = 0 existiert genau eine positive Frequenz

**Ω(w) = (√(w² + 4x²) + w)/2.**

Das folgt aus der Quadratik und dem negativen Wurzelprodukt. `freq_solution` und `freq_unique` prüfen Existenz und Eindeutigkeit. Die beiden gedruckten Ausdrücke auf S. 3 lösen dieselbe Gleichung für w = ω. Ihr Minuszweig ist −Ω(−ω) < 0 (`printed_minus`). Bereits bei ω = 0 liefert er −ck. Als vorzeichenbehaftete Frequenz ist er zulässig, als zweite positive Helizitätsfrequenz ungeeignet.

Die Differenz Ω(ω) − Ω(−ω) ist exakt ω (`helicity_gap`), der Abstand |ω|. Für beide positiven Zweige gilt durch Rationalisieren

0 ≤ Ω(w) − (x + w/2) = w² / (2(√(w²+4x²) + 2x)) ≤ w²/(8x).

`weak_rotation_bound` bestätigt damit gerade die gedruckte Näherung erster Ordnung für die korrigierten Zweige. Die relative Restschranke bezogen auf ck ist (ω/(ck))²/8. Keine gleichmäßige Aussage für k → 0 bei festem ω. Für festes w, c > 0 und k > 0 ergibt `group_speed` die Ableitung 2c²k/√(w²+4c²k²) im Intervall (0,c]. Die Differenz zu c ist c mal die obige Restgröße geteilt durch √(w²+4x²)/2 und damit höchstens c·w²/(8x²). Das Potenzprofil setzt für allgemeines reelles p > 0 positive Radien voraus.

**Grenze der Korrektur.** Auf S. 2 stehen im vereinfachten letzten Wellenterm rechts tatsächlich zwei Punkte über E. Für [ω] = 1/s steht rechts [E]/s³. Links werden [E]/s und [E]/s² subtrahiert. Dimensionsgerecht wäre Ë − c²ΔE links und ω×Ė rechts. Zur Herleitung fehlt unter anderem die Kontrolle von curl(ω×B). Für einen Wegparameter s in Metern bedarf der Polarisationswinkel auf S. 4 eines Zeitmaßes, bei zeitlicher Phasenakkumulation also ½∫ω dt mit dt = ds/v entlang des Strahls. Ein räumlicher Phasenvergleich bei festem Ω erfordert stattdessen Wellenzahlen. Dies sind Dimensions- und Modellhinweise. Die Ableitung aus den vollen Maxwell-Gleichungen und Transporttermen bleibt offen. Das zuvor lokale Modul Helizitaet wurde unverändert neu geprüft.

## F5 · D053 · Profil, Geschwindigkeit und Beobachter

**Gl. 10.** Für r ≥ 0, r_c > 0 und α > 0 wächst γ(r) = 1 − α exp(−(r/r_c)²) streng. Jeder positive Radius hat beliebig nahe einen kleineren positiven Radius mit kleinerem Wert (`increasing`, `smaller_nearby`). Die einzige Minimalstelle ist der Ursprung. Die positiven Schalenminima auf S. 12 folgen daraus nicht. Unter 0 < α ≤ 0,15 gilt 0,85 ≤ γ < 1 (`envelope`). Bei 2 pc und r_c = 1,9 pc gilt sogar γ > 0,9 (`at_two_pc`), bei α = 0,12 numerisch etwa 0,9604. Fitfehler außerhalb des angegebenen Parameterbereichs sind nicht modelliert.

**Gl. 11, 12 und 20.** Bezeichnet 14–16 km/s die gesamte beobachtete Expansion und 5 km/s den Überschuss im selben Bezugssystem, liegt die Vergleichsgeschwindigkeit v₀ bei 9–11 km/s. Für den gedruckten Hauptterm Δv = v₀(1/γ−1) beweist `speed_bound` über den ganzen Profilbereich Δv ≤ 33/17 km/s. Zur Erklärung von 5 km/s fehlten mindestens 52/17 km/s als Zusatzterm. Bei γ = 0,9 wären v₀ = 45 und die Gesamtgeschwindigkeit 50 km/s nötig (`required_speed`). Bei vorgegebener Gesamtgeschwindigkeit v dagegen müsste γ = 1−5/v zwischen 9/14 und 11/16 liegen (`required_factor`). Die Symbole ≈ allein enthalten keine Fehlerschranke. Die Zahlen prüfen den Hauptterm und beziffern den benötigten Rest. Bei unterschiedlichen Projektionen oder Beobachtern fehlt zunächst die Umrechnung.

Unter der Zusatzannahme gleicher Masse und nichtrelativistischer kinetischer Energie ergibt Gl. 11 bei Normierung auf γ = 1 stattdessen v/v₀ = 1/√γ (`kinetic_ratio`). Für ε = 1−γ ist der lineare Zuwachs ε/2 statt ε. Gl. 12 braucht somit ein eigenes Geschwindigkeitsgesetz. Auf S. 15 hat Gl. 17 links Geschwindigkeit, rechts Geschwindigkeitsquadrat. Auch mit quadrierter linker Seite gibt es für 0 < γ ≤ 0,9, |v_launch| ≤ 16 und c ≥ 299000 in km/s keine reelle Lösung, da die rechte Seite negativ ist (`negative_rhs`). Die auf S. 19 gezeichnete Formel √(v_launch² + v_char²(1−γ)) − v_launch unterscheidet sich von beiden. Bei v_launch = 10 km/s und γ = 0,88 erzwingen 5 km/s exakt v_char² = 3125/3 (km/s)² (`figure_scale`). Die Kurve liegt am Marker näher bei 10 km/s Überschuss. Eine neue freie Skala würde eine unabhängige Begründung erfordern.

**§5.4.** Für ν′ = 0,92ν und die gerundete 6-cm-Frequenz 5 GHz erhält man je nach Zuordnung 0,4 GHz Differenz bei 5 GHz Eingang oder 10/23 GHz bei 5 GHz Ausgang. Genau 1 GHz erfordert 12,5 GHz Eingang (`radio_shift`). Aus einem Kontinuum allein ergibt sich keine Identifikation eines solchen Frequenzpaars. Bei Temperaturen muss zwischen lokalem Wert, äußerer Beobachtung und innerer Darstellung unterschieden werden, vgl. Gl. 9, 15, 19 und Abb. 3.

## F6 · D053 · Masse aus Gl. 14a

Die Einheit stimmt. c²/G hat Dimension Masse/Länge, γ ist dimensionslos. In nominalen Sonnenmassen lautet Gl. 14a mit numerischer Radiuskoordinate u in pc

M/M☉ = c² · (1 pc in m) / (GM)☉ · ∫₀⁴·⁵ γ(u) du.

Nach [IAU 2015 B2, Fußnote 4](https://www.iau.org/static/resolutions/IAU2015_English.pdf#page=5) und [B3](https://www.iau.org/static/resolutions/IAU2015_English.pdf#page=7) ist 1 pc = (648000/π) au und (GM)☉ = 1,3271244·10²⁰ m³/s². Der Beweis verwendet nur c ≥ 2,99·10⁸ m/s, pc ≥ 3·10¹⁶ m und 0 < (GM)☉ ≤ 1,33·10²⁰ m³/s². `integrated_lower` vergleicht das stetige Profil von 0 bis 4,5 mit der Konstanten 17/20 und liefert Integral ≥ 153/40. `mass_mismatch` beweist M/M☉ > 7,5·10¹³, weit außerhalb 8,7 ± 1,5.

Als numerische Kontrolle ergibt sich bei zentralen Parametern 4,5 − 0,12·1,9·√π·erf(4,5/1,9)/2 ≈ 4,29810 und damit 8,982·10¹³ nominale Sonnenmassen. Die oft genannten 9,4·10¹³ entsprechen annähernd dem konstanten Profil γ = 1. Keine Einheitenumrechnung rettet Gl. 14b. Eine zusätzliche Normierung wäre eine Modelländerung.

## F7 · D052 · 21-cm-Linie

Die Zahleneinsetzung legt die Orientierung eindeutig fest. Für positive Längen a = λ_UV, b = λ_radio in m und n = N₀ > 0 gilt N′ = nb/a, f′ = fn/N′ = fa/b. Der Faktor n fällt vollständig weg (`cancellation`). Insbesondere ist f′ − c/b = (fa−c)/b (`residual`). Bei exakten Vakuumdaten fa = c reproduziert man die vorgegebene Ziellänge. Für ein unabhängiges Ergebnis wäre N′ oder b ohne Vorgabe dieser Linie zu bestimmen.

Bei wörtlichen Eingaben n = 4, a = 91 nm, b = 0,21 m, f = 3,29·10¹⁵ Hz erhält man N′ = 120000000/13, fa = 299390000 m/s und f′ = 4277000000/3 Hz (`printed_data`). Der im Papier gerundete Wert 1,426 GHz passt zur Rechnung. Der Referenzwert von rund 1420,405751 MHz aus [NRAO, Gl. 7.141](https://www.cv.nrao.edu/~sransom/web/Ch7.html) liegt im Prüfintervall [1420405750,1420405753] Hz. Für jedes r in diesem Intervall beweist `discrepancy` eine relative Überschreitung von mehr als 0,37 % und weniger als 0,38 %.

`exact_iff` und `compatible_rounding` zeigen zugleich, dass es für jedes solche r genau ein b = fa/r im offenen Rundungsintervall (0,205 m, 0,215 m) gibt. Damit ist grobe Rundung vereinbar, exakte Übereinstimmung der gedruckten Eingaben widerlegt. Gezählt wird eine positive reelle Segmentgröße. Eine zusätzliche Ganzzahligkeit wäre für diese N′ nicht erfüllt.

## F8 · D042 · Bedeutung der Geschwindigkeitsaddition

S. 2 verbindet eine anfängliche äußere Bewegung mit lokalem Fall. Es fehlen eine Vorschrift zum Vergleich verschiedener Ereignisse, ein gemeinsames Bezugssystem und die Richtung. Der bisherige pauschale Widerspruch ist zu stark. Als Definition zweier Beiträge zu einer Geschwindigkeit in demselben System kann die Summe zulässig sein.

Für aufeinanderfolgende kollineare lokale Inertialsysteme am selben Ereignis setze x = u/c, y = v/c, |x|, |y| < 1. In Einheiten c = 1 ergeben ΔX = g(ΔX′+xΔt′), ΔT = g(Δt′+xΔX′) und ΔX′ = yΔt′ für g, Δt′ > 0 eine positive Zeit und die Steigung B = (x+y)/(1+xy) (`denom`, `slope`). Diese bleibt betragsmäßig unter 1 (`causal`). Die Summe stimmt genau bei xy = 0 oder x+y = 0 (`agrees_iff`). Für x = y = 3/4 liefert sie 3/2 gegenüber 24/25 (`counterexample`). Für |x|, |y| ≤ d < 1 gilt |x+y−B| ≤ 2d³/(1−d²) (`cubic_error`). In physikalischen Einheiten ist der Fehler mit c zu multiplizieren. Die Korrektur gilt für diese lokale Zusammensetzung. Die Bewegung im Feld, der Transport der Anfangsdaten und die behauptete Energieabgabe folgen daraus nicht.

## Prüfgrenze

Alle vier Module wurden einzeln mit Mathlib, Lean 4.35.0-rc4 und `-DwarningAsError=true` kompiliert. Für jeden benannten Satz wurden der elaborierte Typ sowie `#print axioms` geprüft und der Export von Nanoda nachgeprüft. Die Namenslisten stimmen überein. Im Export erscheinen nur `propext`, `Classical.choice` und `Quot.sound`. Die Lean-Sätze verwenden reelle Größen, keine dimensionierten Typen. Die Zuordnung zu Einheiten, externen Referenzwerten, Abbildungen und Beobachtern sowie gerundete Zusatzrechnungen sind fachliche Prüfungen außerhalb des Kernels. Die Module belegen mathematische Teilfragen unter angegebenen Voraussetzungen und keine Gesamtvalidierung der vier Arbeiten.
