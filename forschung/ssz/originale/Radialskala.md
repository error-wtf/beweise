# Nachprüfung D038, D040 und D047

Bezug sind die Sammelaussagen C des Audits in `64961f9`. Für jede Seite wurde der extrahierte Inhalt abgeglichen. Die Formeln in D038 S. 3–5 und 10–12, D040 S. 5 und 7–11 sowie D047 S. 2–5 wurden zusätzlich im Satzbild kontrolliert. Die PDF-Prüfsummen stimmen mit dem Originalmanifest überein. Belege bezeichnen den mathematischen Gehalt der vorhandenen Lean-Typen. Hier erfolgte kein neuer Kernel-Lauf für diese Bestandsmodule. „Offen“ bezeichnet fehlenden direkten Beleg im untersuchten Bestand. Aus einer Definition oder einer verwandten algebraischen Rechnung folgt kein physikalischer Nachweis.

## D038 · Quantenmechanik

SHA-256 `c262a21c2d236c33df92c49d0a8e03583f909d06918f86071ccd4d328cae27f2`. Referenz ist `eigen/ssz-verwandt/radiale-transformation/7fa3bd7b5730/RadialSchrodingerTransform.lean`.

| Seite | Befund und Beweisstatus |
|---|---|
| 1 | C2–C4, C6. Die vorgeschlagene Phaseninterpretation verlangt zusätzlich zur lokalen Differentialgleichung den Vergleich der Wirkungsintegrale. Der Spektralanspruch und die Tests sind getrennt zu prüfen. |
| 2 | C1–C2. r = exp(x) parametrisiert die positive Halbachse bijektiv. Die Singularität wird an einen unendlichen Rand verschoben. Die Kettenregel in `radial_chain` belegt eine punktweise Transformation. Randbedingungen, WKB-Regularität und Integrabilität sind damit offen. |
| 3 | C4–C5. Die beiden Exponentialterme im transformierten Coulomb-Problem führen zu einer Morse-artigen Struktur. Der Energieparameter bleibt im Koeffizienten von exp(2x). Die Analogie über r* benötigt M > 0 und im Außenraum r > 2M. Dort gilt dr*/dr = r/(r−2M) mit Grenzwert r* → −∞ für r ↓ 2M. Die Lichtgeraden mit Steigung ±1 verlangen die radiale Nullbedingung in Einheiten c = 1. Diese Schritte und der Anspruch für den Grundzustand sind offen. |
| 4 | C3. `langer_residual` belegt die Zusatzkonstante 1/4 bei der angegebenen Skalierung. `naive_residual_gap` zeigt den algebraischen Abstand. Die weitergehende Aussage, das unveränderte WKB-Verfahren liefere das falsche Spektrum, braucht den direkten Vergleich beider Wirkungsintegrale. |
| 5 | C4. Mit m,κ,ℏ > 0, E < 0 und L = ℏ(ℓ+1/2) > 0 erfordern zwei verschiedene positive Umkehrpunkte m²κ²+2mEL² > 0. Das folgt aus dem quadratischen Polynom 2mEr²+2mκr−L². Offen sind die Kontrolle des Radikanden zwischen beiden Nullstellen und die Integration des positiven Impulszweiges. |
| 6 | C4. Die Gleichung κ√(m/(−2E)) = ℏn bestimmt bei n = nᵣ+ℓ+1 > 0 das Energiegesetz E = −mκ²/(2ℏ²n²). Diese algebraische Folgerung liefert weder die WKB-Bedingung selbst noch ein Spektraltheorem. Im untersuchten Bestand kein direkter Satz. |
| 7 | C6. Die angegebene Erfolgszahl betrifft eine externe Testsuite für Gravitations- und Phasenmodelle. Offen sind der konkrete Versionsbezug, die Messgrößen, Toleranzen und die unabhängige Reproduktion. Der Beitrag zum Coulomb-Spektrum ist nicht ausgewiesen. |
| 8 | C4/C6. Einschränkung auf semiklassische Phasen und Coulomb-Beispiel. Die Tests werden hier ausdrücklich von direkten Quantentests getrennt. Keine Ableitung einer universellen Quantentheorie. |
| 9 | Interpretation und Literatur. Die doppelte Nummer [7] macht den Querverweis auf das Maxwell-Paper bzw. die Testsuite mehrdeutig. Keine weitere quantitative Identität. |
| 10 | C1–C2. `reducedResidual` mit k = ℏ²/(2m), V(r) = −κ/r gibt den gedruckten Differentialausdruck nach Abzug von Eu wieder. Das ist eine Definition. Eine Reduktion aus der dreidimensionalen Gleichung mittels u = rR samt Operatorbereich und Anfangsbedingungen bleibt offen. |
| 11 | C3–C4. Die Originalbeziehung u(exp x) = exp(x/2)ψ(x) entspricht `changeRadial (-1/2)`. Sie beseitigt die erste Ableitung. Die flache L²-Maßtransformation mit entgegengesetztem Exponenten behält nach `flat_measure_chain` einen Ableitungsterm. In A.3 stehen im Satzbild **E hoch 2x und κ hoch x**. Für negative Energie ist die erste Potenz für beliebiges reelles x problematisch. Erforderliche Korrektur aus pₓ² = r²pᵣ² ist 2m E exp(2x) + 2m κ exp(x) − L². Diese Lesart erhält den Differentialausdruck und muss als Korrektur ausgewiesen werden. |
| 12 | C4. Mit t = exp x wird dx = dt/t. Das notwendige Integral von √(2mEt²+2mκt−L²)/t zwischen den positiven Nullstellen soll π(κ√(m/(−2E))−L) ergeben. Das Papier nennt das Ergebnis. Die Auswertung, die Verknüpfung mit der Quantisierungsregel und der Vergleich zum exakten Operator bleiben offen. |

## D040 · Maxwell

SHA-256 `21a649e338385dd65356bf190f79df41b87d6bf95e47031513cfab68077dea65`. Belege zu `Traversal.lean` und `Sagnac.lean` liegen unter `forschung/ssz/carmen-core/CarmenCore/`. Daneben existiert die exakte Kreisformel in `projekte/mathverify/Mathverify/Proof.lean:27`.

| Seite | Befund und Beweisstatus |
|---|---|
| 1 | C1–C3. Die Herleitung betrifft einen eindimensionalen radialen Ansatz. Die Übertragung auf den vollen Kugeloperator mit geometrischen Divergenztermen ist gesondert offen. Ein koordinatenzeitlicher Phasenansatz legt noch keine Eigenzeit fest. |
| 2 | C1. Positives s = 1+Ξ soll eine monotone Radialkoordinate mit ρ′ = s ergeben. Für stetiges s folgt dies per Integration. Die Operatorregel sowie die harmonische Lösung bei ω = ck sind offene Beweisziele. `radial_time_factor` ist eine algebraische Zeitumrechnung. |
| 3 | C1–C2. Aus der Kettenregel folgen ∂ᵣφ = ks und ∂ₜφ = −ω bei zeitunabhängiger Skala. Für s > 0 und hinreichend glatte Felder ergibt zweimalige Anwendung von (1/s)∂ᵣ die Terme Eᵣᵣ/s² − s′Eᵣ/s³. Die PDE und der Übergang zu einer gemessenen lokalen Frequenz sind offen. |
| 4 | C2. Bei identisch s = 1 fällt der Zusatzterm fort. Ein Grenzübergang nur mit s → 1 genügt für den Differentialoperator nicht. Z.B. sₙ(r) = 1+sin(nr)/n für n ≥ 2 konvergiert gleichmäßig gegen 1, während sₙ′(2π) = 1 bleibt. Keine volle Maxwell-Grenzwertaussage belegt. |
| 5 | C3. Für r₂ ≥ r₁ und integrierbares s ergibt die Subtraktion der Referenzzeit das Integral von Ξ geteilt durch c. Bei umgekehrter Laufrichtung ist für eine positive Dauer die Orientierung anzupassen. `finite_path_time` deckt die endliche Verteilung der Division ab. Ein stetiges Integral und eine Gleichsetzung mit dem GR-Verzug bleiben offen. |
| 6 | C4 und B.1. Die transversale Ablenkung benötigt eine Strahlgleichung und eine kontrollierte Wegnäherung. Der Unterschied ∇ln(1+Ξ)−∇Ξ = −Ξ∇Ξ/(1+Ξ) erfordert für absolute Fehlerkontrolle auch eine Gradientenschranke. Die Quantenphase wiederholt die räumliche Kettenregel. Offen. |
| 7 | Ergänzung B.2–B.4. Die WKB-Amplitude, θ = S/ℏ und die Differenz zweier gewichteter Linienintegrale sind eigene Ziele. Für die optische Umrechnung wird k = ω/c benötigt. `phase_increment_additive` belegt nur Distributivität. |
| 8 | C5. Das skalare Weglängenintegral auf identischer Kurve bleibt bei Umkehrung gleich. Die Verzögerung benötigt daher einen separaten Schließmechanismus. Die letzte Phasenformel lässt ω weg und hat die Einheit Zeit. Korrektur in erster Ordnung ist 4ω(Ω·A)/c² mit orientiertem Flächenvektor. Offen. |
| 9 | C5. Oben fehlt ω erneut. In der Differenzentwicklung fehlt k am zweiten Integral. Aus Φ± = kI± − ωt± und ΔΦ = Φ₊−Φ₋ folgt bei I₊ = I₋ das Vorzeichen −ω(t₊−t₋). Ein positives Vorzeichen verlangt die umgekehrte Reihenfolge oder die Angabe des Betrags. Die letzte Zeile enthält ω wieder, übernimmt jedoch eine Näherung als Gleichheit. |
| 10 | C6. Bei T = L/c, b = v/c, c > 0 und ⎮v⎮ < c liefert `CarmenCore.sagnac_difference` die exakte rationale Differenz. `SagnacFormal.deltaT` definiert die Differenz der Schlusszeiten. `sagnac_area_circle` belegt für R,Ω > 0 und ΩR < c exakt 4πR²Ω/(c²−Ω²R²). Relativ zum exakten Wert beträgt der Fehler des führenden Terms (ΩR/c)². Die Erweiterung einer rein radialen Skala auf das azimutale Linienelement ist separat anzusetzen. |
| 11 | C7. Die Eigenzeitskala D ist in A unabhängig von s. Für stationäre Beobachter mit festem Ort gilt dτ = Ddt. Wird s als physischer Längenfaktor Lᵣ verwendet, folgt aus lokaler Geschwindigkeit c die Koordinatenlaufzeit Lᵣ dr/(Dc). Die Formel auf S. 5 kann dann nur mit optischem s = Lᵣ/D oder D = 1 weitergelten. `optical_to_ruler` und `optical_and_ruler_not_both_same` belegen diesen algebraischen Unterschied. Die Metrikeinbettung, D = √(−gₜₜ) in geeigneten Einheiten, und die alternative SSZ-Zuordnung bleiben getrennte Aufgaben. |

## D047 · Anpassung der Photonenfrequenz

SHA-256 `ebe38a1bdb6df2c6dbd6baaa9b7d6057c2ba1b6ba0d054bb0890c34c72bfb2a7`. Bezug ist `forschung/ssz/carmen-core/CarmenCore/Frequency.lean`.

| Seite | Befund und Beweisstatus |
|---|---|
| 1 | C1/C4. Die Motivation betrifft vollständige proportionale Anpassung. Der Schluss auf den Ausschluss jeder denkbaren Änderung während des Flugs ist stärker und folgt daraus nicht. |
| 2 | C1. Der verwendete relative Frequenzunterschied ist (νB−νA)/νA. Für νA > 0 verschwindet er genau bei gleichen Messwerten. Die übliche alternative Definition über Wellenlängen wäre im Allgemeinen numerisch verschieden. Die experimentellen Aussagen bleiben extern. |
| 3 | C2. Erhaltung der Kontraktion mit dem Killing-Feld entlang einer affin parametrisierten Nullgeodäte benötigt die Geodätengleichung und die antisymmetrische kovariante Ableitung des Killing-Feldes. Aus der anschließenden Normierung statischer Beobachter folgt ein Verhältnis positiver Zeitfaktoren. Die Algebra ersetzt keinen Erhaltungsbeweis. Die Rindler-Spezialisierung belegt nur einen Sonderfall. |
| 4 | C1/C2. Für einen einzigen gemeinsamen Multiplikator f und positive Taktraten D ist die Gleichheit der normierten Endwerte genau der Kern von `locked_signal_no_shift`. Die Äquivalenz zwischen globaler Proportionalität und konstantem Quotienten auf dem gesamten Weg sowie die Identifikation mit der Messoperation sind gesonderte Schritte. Gleichheit zweier Endwerte erzwingt keine Konstanz dazwischen. |
| 5 | C1/C3. Für rohe Frequenzen pᵢ = fDᵢ mit f,Dᵢ > 0 ist pB/pA = DB/DA. Erst die Uhrnormierung mᵢ = pᵢ/Dᵢ liefert mB/mA = 1. Die letzte Implikation muss die Symbole unterscheiden. Für eine unveränderte rohe Frequenz erhält man dagegen mB/mA = DA/DB = (1+ΞB)/(1+ΞA), falls Dᵢ = 1/(1+Ξᵢ) und Ξᵢ > −1. `stationary_signal_ratio` belegt den N-Quotienten im Uhrenmodell. Die Zuordnung zu transportierten Phasen und das Beobachtungsgesetz bleiben offen. |
| 6 | Literatur zur elektromagnetischen Skalierung und Relativität. Keine weitere eigene Gleichung. |

Die zusätzlichen Fehler betreffen bestimmte Formeln und den jeweiligen Geltungsbereich. Sie erlauben keine pauschale Bewertung der übrigen Modellteile.
