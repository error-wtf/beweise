# Seiteninventar der mathematischen Aussagen in D052 und D053

Der Abgleich umfasst jede PDF-Seite einschließlich Vorspann, Abbildungen und Anhängen. Zahlen zu Beobachtungen bezeichnen die Eingaben der jeweiligen Arbeit. Sie sind hier nicht als unabhängig bestätigte Messwerte zu lesen. Die Originaldaten und die auf D053 S. 27 erwähnte Programmsammlung wurden dafür nicht neu ausgewertet. Wiederholungen verweisen auf die Seite der zugrunde liegenden Behauptung.

- **Formal** kennzeichnet ausschließlich die ausdrücklich genannten mathematischen Teilaussagen. Die neuen Module `Linienabgleich` und `Nebelprofil` wurden mit Lean und Nanoda geprüft. Für ältere Sätze in `forschung/ssz/carmen-core/CarmenCore/` ist der frühere Quelltyp angegeben.
- **Rechnung** bezeichnet eine hier nachvollzogene Konsequenz ohne gesonderten neuen Lean-Satz. **Konflikt** bezieht sich auf die angegebene Lesart, die jeweilige mathematische Unvereinbarkeit oder das angegebene Gegenbeispiel.
- **Ansatz** steht für Definitionen und Modellannahmen. **Daten** erfordert einen Mess- oder Reproduktionsnachweis. **Offen** bezeichnet eine fehlende Herleitung, Zuordnung oder Abgrenzung des Gültigkeitsbereichs. Näherungszeichen legen von sich aus keine Fehlertoleranz fest.

## D052 · Gruppengeschwindigkeit und Segmentzahl

14 Seiten. SHA-256 `37d07a5d215849d858041c20f198060b58b7506342c3e323c34c07afddbf62ae`. Es werden positive Frequenzen f, Längen L und Segmentgrößen N in einem angegebenen Bezugssystem benötigt. Eine Zahl pro Zyklus, eine Dichte pro Länge und eine Durchquerungsrate pro Zeit sind verschiedene Größen. Eine reelle effektive Segmentgröße und eine diskrete Anzahl sind ebenfalls getrennt zu behandeln.

### S. 1 · Übersicht

**Offen.** Die Herleitung von Gruppengeschwindigkeit, Rotverschiebung und Energie aus der Segmentdichte hängt von der Durchquerungsvorschrift auf S. 2, der Kalibrierung auf S. 3–5 und der Energiezuordnung auf S. 6–10 ab. Die Reduktion der Ruheenergie sowie die Zustandsgleichungen werden auf S. 11–13 wieder aufgegriffen. Kein eigener Nachweis einer Vereinheitlichung oder einer Abweichung von kontinuierlicher Geometrie.

### S. 2 · §§1–2

- **Ansatz.** Die Ableitung dω/dk setzt einen differenzierbaren Dispersionszweig voraus. Diskrete Ortsindizes allein verbieten einen solchen Zweig nicht. Beispielsweise ist ω(k) = 2−2 cos k glatt und periodisch. Eine allgemeine Unanwendbarkeit ist unbelegt.
- **Formal.** `Traversal.lean traversal` definiert v = Lf/N. `period_product` und `traversal_per_cycle` ergeben bei f,N ≠ 0 die Periode 1/f und den Weg L/N je Periode. `frequency_not_traversal_alone` zeigt den zusätzlichen Längenbedarf.
- **Konflikt der Auslegung.** Wenn pro Periode alle N Segmente einer Gesamtstrecke L durchlaufen werden, ist der Weg L und v = Lf. Die gedruckte Formel passt zu einem Segment der Länge L/N pro Periode. Gleichheit beider Aussagen bei L,f > 0 erfordert N = 1. Eine Identifikation mit dω/dk benötigt eine Dispersionsrelation.

### S. 3 · §3 und Anfang §4

- **Ansatz.** Der numerische Einsatz legt a = 91 nm als Ausgangslänge und b = 0,21 m als Ziellänge fest. Die Schreibweise mit Strichen muss diese Rollen explizit festlegen. N₀ = 4 ist eine Wahl. Minimalität und die Zuordnung zweier atomarer Prozesse zu demselben Zählmechanismus bleiben offen.
- **Formal.** Für N₀,a,b > 0 liefern N′ = N₀b/a und f′ = fN₀/N′ exakt f′ = fa/b. Siehe `Traversal.lean wavelength_substitution`, `wavelength_input_reproduces_c_over_lambda` sowie `SSZ.D052.cancellation`, `residual`, `exact_iff`. Bei fa = c wurde die Zielfrequenz c/b bereits über b vorgegeben. Die Eingaben identifizieren N₀ nicht.
- **Formal und Konflikt.** Für f = 3,29·10¹⁵ Hz folgen N′ = 120000000/13, fa = 299390000 m/s und f′ = 4277000000/3 Hz. Die angegebene Rundung 1,426 GHz passt. Der relative Fehler gegenüber jedem Wert zwischen 1420405750 und 1420405753 Hz liegt strikt zwischen 0,37 und 0,38 Prozent. Für jede solche Referenz gibt es genau ein b im offenen Intervall von 0,205 bis 0,215 m, das exakt passt. Siehe `printed_data`, `discrepancy`, `compatible_rounding` und [NRAO, Gl. 7.141](https://www.cv.nrao.edu/~sransom/web/Ch7.html). Ein ganzzahliges N′ liegt beim gedruckten Einsatz nicht vor.
- **Rechnung.** Aus S. 2 folgt f = vN/L. E = hf ist hier eine zusätzliche physikalische Zuordnung. Gleiche Herkunft erzwingt ohne Definition einer Klasse gleicher Prozesse keine identischen N.

### S. 4 · §§4–5

- **Formal.** `Traversal.lean traversal_energy` liefert hvN/L = hf für L,N ≠ 0 mit v aus S. 2. Aus v und f ist nur L/N bestimmt. Gemeinsame Skalierung von L und N ändert v nicht.
- **Offen.** Die Bezeichnungen Ψ(E,λ) und Ψ(τ,t) bestimmen weder Definitionsbereich und Normierung noch Dynamik, Messoperator oder bijektiven Variablenwechsel. Die Rekonstruktion eines vollständigen Zustands aus einer Frequenz folgt nicht.
- **Ansatz.** q = GM/(c²R) ist dimensionslos für G,M,c,R in SI, R,c > 0. Die Frequenzänderung Δf/f = q ist als schwaches Feld mit festgelegten Endpunkten und Vorzeichen zu verstehen. Der Faktor hängt von c⁻² ab. Für zwei endliche Radien oder die entgegengesetzte Übertragungsrichtung fehlen die korrespondierenden Potentiale und die Beobachterzuordnung.

### S. 5 · Erde

- **Rechnung und Satzbildkonflikt.** Mit G = 6,674·10⁻¹¹, M = 5,972·10²⁴, c = 299792458 und R = 6,371·10⁶ in SI erhält man q ≈ 6,9607652964·10⁻¹⁰. In der ausgeschriebenen Produktzeile wird nach der Division durch c² mit R multipliziert. Das hat Einheit m². Der Zahlenwert setzt die Klammer (c²R) im Nenner voraus.
- **Rechnung.** f′ = f(1−q) benutzt Δf = f−f′ und erfordert für positive f′ hier q < 1. Mit f = 10⁹ Hz folgt f′ ≈ 999999999,3039235 Hz. N_E = N₀f/f′ = 4/(1−q) ≈ 4,000000002784306. Erst mit dem zwischengerundeten f′ = 999999999,30 Hz ergibt sich 4,00000000280 auf die gezeigten Stellen. Der Rest gegenüber 4(1+q) ist 4q²/(1−q). Die Inversion ersetzt keine physikalische Herleitung höherer Ordnungen.
- **Offen.** Eine Referenz im Vakuum bezeichnet noch keinen bestimmten Sender oder Empfänger. Die Messung liefert eine Verhältnisgröße. `Frequency.lean clock_frequency_ratio` behandelt ein bestimmtes Uhrenmodell, keine Erdbeobachtung.

### S. 6 · §6

**Rechnung.** f = f′N′/N₀ folgt durch Umkehrung der S. 3 bei positiven Faktoren. Das rekonstruierte E = hf′N′/N₀ ist dann identisch hf. Bei festem f sinkt f′ mit wachsendem N′. Bei festem f′ wächst die rekonstruierte Energie mit N′. Diese unterschiedlichen Versuchsbedingungen sind entscheidend. Eine Veränderung der transportierten Energie oder Verletzung einer Erhaltungsgleichung ist aus der Inversion nicht ableitbar. Lokale Energie hf′ und zurückgerechnete Quellenergie müssen unterschieden werden.

### S. 7 · Stern S2

**Rechnung und Daten.** Aus f = 138394255537000 Hz und f′ = 134920458147000 Hz folgen f/f′ ≈ 1,0257470026244293 und 4f/f′ ≈ 4,102988010497717. Die Benennung als dopplerkorrigierter Quotient erfordert Rohspektrum, Linienidentifikation, Epoche, Bezugssystem, Geschwindigkeitskorrektur und Unsicherheiten. Der Quotient allein trennt keine Beiträge. Unter (N₀,N′) ↦ (sN₀,sN′), s > 0, bleibt f′/f unverändert. Eine absolute ortsunabhängige Normierung ist offen, vgl. `PhysicalLimits.lean frequency_ratio_has_scale_freedom`.

### S. 8 · Differenz und Radiusgrafik

- **Rechnung.** 4,102988010497717 − 4,0000000028 ≈ 0,102988007697717. Die S. 7 relativ zum Sender bestimmte Größe und die S. 5 relativ zum Vakuum bestimmte Größe benötigen vor der Subtraktion dieselbe Referenz. Aus der Differenz folgt weder die absolute Zählung am Stern noch ein räumlicher Gradient ohne Weglänge und Abbildung N(r).
- **Konflikt im Satzbild.** Die Kurve hat bei r = 1 ein Minimum um 4 und wächst zu beiden Seiten. Sie ist insgesamt nicht monoton und liegt bei r = 10 sichtbar oberhalb 6. Eine generelle äußere Schranke unter 6 passt nicht zur gezeigten Domäne. Eine logarithmische Vergleichskurve 4 + |ln r| würde für r > exp(2) ebenfalls 6 überschreiten. Das ist eine Prüfhypothese, keine identifizierte Plotformel. Eine dimensionierte Radiusvariable müsste zuerst normiert werden.

### S. 9 · Energieeinsatz und §7

- **Rechnung.** Im Zähler steht 4f/f′ aus S. 7. Der Nenner des Zahlenbeispiels ist N_E aus S. 5, während die Rückrechnung der S. 6 denselben Ausgangswert 4 wie S. 7 verlangt. Mit [h = 6,62607015·10⁻³⁴ J s](https://physics.nist.gov/cuu/pdf/JPCRD2022CODATA.pdf#page=44) ergibt sich hf ≈ 9,17010045545·10⁻²⁰ J gegenüber hf·4/N_E ≈ 9,17010044903·10⁻²⁰ J. Beide runden auf den gedruckten Wert. Die Übereinstimmung der Rundungen prüft die Wahl der Referenz nicht.
- **Ansatz.** h_eff = hN′/N₀ mit N₀ > 0 hat Dimension einer Wirkung. E = h_eff f′ ist die gleiche Rückrechnung wie S. 6. Eine universelle Änderung des Wirkungsquantums oder eine eigenständige Zustandsfunktion wurde damit nicht hergeleitet.

### S. 10 · §8

**Ansatz und offen.** E = hf′N_acc/N_loc mit N_loc > 0 steigt bei festem h,f′,N_loc > 0 linear mit N_acc. Sind Frequenz oder Standort ebenfalls veränderlich, folgt keine allgemeine Zunahme. Die proportionale Abhängigkeit von Geschwindigkeitsänderung, die Gleichbehandlung von Stößen und Gravitation sowie eine Invarianz gegenüber der Entstehungsgeschichte erfordern je eine Abbildung der Zustände. Beschleunigung und Geschwindigkeit haben verschiedene Dimensionen. Die Zählung pro Zeit lautet bei N Segmenten pro Zyklus Nf und ist bei der inversen Frequenzvorschrift der S. 3 konstant.

### S. 11 · Zusammensetzung und §9

- **Ansatz.** N′_gesamt = N′_Ort + N′_Beschleunigung ist nur ohne Doppelzählung sinnvoll. Ohne Beschleunigung muss der zweite Summand null sein. Ein in S. 10 als Gesamtwert verwendeter N_acc wäre im selben Grenzfall dagegen N_loc, falls E = hf′ gelten soll. Gesamtwert und Zuwachs sind deshalb gesondert zu definieren. Aus der Summe sind die Anteile ohne Zusatzmessung nicht bestimmt.
- **Offen.** Langsamere Prozesse folgen aus f′/f = N₀/N′ bei festem f,N₀ und N′ > N₀. Aussagen zu gebundenen Zuständen, Kohärenz und Energieerhaltung brauchen ein Entwicklungsgesetz. Bei N′ = N₀ folgt lediglich E = hf′. E = mc² erfordert zusätzlich hf′ = mc² oder eine entsprechend definierte Masse. Eine Herleitung der Masse und die Einschränkung auf Ruhesysteme bleiben offen.

### S. 12 · Anwendungen

**Offen.** Die Kalibrierung von Rotverschiebung und Uhrensensoren benötigt unabhängig bestimmbare Referenzwerte. Dekohärenz und Verschränkungsabbau erfordern einen normierten Mehrteilchenzustand und Zeitentwicklung. Diskretisierung allein beweist weder Stabilität noch Konvergenz eines FDTD-Verfahrens. Für mehrere Regionen fehlen Kopplungsregel und Randbedingungen.

### S. 13 · Schluss

**Abhängig von S. 2–12.** Die Formelumstellungen gelten unter den dortigen Voraussetzungen. Relativistische Invarianz erfordert ein Transformationsgesetz für Frequenzen, Längen und Segmentgrößen. Eine Messbestätigung der S2-Korrektur, die Emergenz der Masse und eine geschlossene Quantendynamik werden durch die Zusammenfassung nicht zusätzlich belegt.

### S. 14 · Literatur

**Daten.** Quellen der Vorarbeiten und S2-Beobachtungen. Die Referenzen ersetzen keine dokumentierte Herleitung der beiden Frequenzen auf S. 7. Keine zusätzliche mathematische Aussage.

## D053 · Profil, Dynamik und Nebelstruktur

Die Tabelle dokumentiert die Prüfstellen. Formale Belege und Voraussetzungen für die
Seiten 11–15 und 19 stehen in der [Prüfung F5 und F6](P3_Originalpruefung.md).
Andere Rechnungen in der Tabelle sind analytische Einwände oder offene Prüfziele.

| S. | Prüfpunkt |
|---|---|
| 1 | Temperaturzonen, Expansion und Kernmasse werden zusammengefasst. Separate Begründungen sind nötig, weil die Zahlen verschiedene Messverfahren voraussetzen. |
| 2 | Entfernung und Winkelgröße bestimmen die Längenskala. Die Radien müssen bei einer Änderung der Entfernung gemeinsam reskaliert werden. |
| 3 | Räumliches Nebeneinander verschiedener Temperaturen begründet allein keine Kausalbeziehung zur lokalen Zeitrate. |
| 4 | Das Modell soll Schichtung und Dynamik gleichzeitig erklären. Eine Anpassung an die Schichtung ist noch kein unabhängiger Test der Dynamik. |
| 5 | Instrumente und Spektralbereiche liefern unterschiedliche Tracer. Gleiche Position, Auflösung und optische Tiefe sind vor einem Temperaturvergleich zu prüfen. |
| 6 | Impuls pro Zeit braucht Ṁv statt Mv bei M als Masse. Die Bezugszeiten der Geschwindigkeitsdifferenz und die Geometrie des Windes bleiben zu spezifizieren. |
| 7 | Die lokale Relation dτ/dt = γ ist bei positivem γ invertierbar. Der Kehrwert gehört zum inversen Zeitvergleich. |
| 8 | Für den stückweisen Metrikansatz müssen die Grenzwerte am Übergang übereinstimmen. In Gl. 5 ergibt Gl. 10 den Integranden α exp(−(r/r_c)²)/r². Für 0 < r ≤ r_c ist dieser mindestens α/(e r²) bei α,r_c > 0. Das Integral bis null divergiert. |
| 9 | Die Eigenzeitformel mit √g₀₀ erfordert eine passende Signatur und ortsfeste Weltlinie. Ein konformer Faktor γ der Metrik liefert für die Zeitrate √γ bei gleicher Referenz. |
| 10 | Aus einer Hierarchie lokaler Uhren folgt ohne Übergangsgesetz weder eine thermische Bilanz noch molekulare Stabilität. |
| 11 | CO, NH₃, Staubtemperaturen und Massen sind verschiedene Eingaben. Die Radien und Temperaturstufen benötigen Unsicherheiten und ein unabhängiges Anpassungsverfahren. |
| 12 | Gl. 10 hat ihr Minimum bei null für α,r_c > 0. Die lokale Temperatur mit inverser Skalierung ist bei α < 1 wohldefiniert. Ein positives inneres Minimum folgt nicht. |
| 13 | Gl. 11 und 12 erfordern getrennte Prüfung der Energie- und Geschwindigkeitsskalierung. Gleiche Masse und quadratische kinetische Energie liefern eine Wurzel. |
| 14 | In Gl. 14a ist das Integral eine Länge. Die Umrechnung pc in m führt bei den angegebenen Parametern zum Widerspruch mit Gl. 14b. |
| 15 | Temperaturverhältnis und Energiedichte müssen bei u ∝ T⁴ die vierte Potenz beachten. Bei γ < 1 ist der Zusatz 2c²(1−1/γ) in Gl. 17 negativ. Ein negativer rechter Wert kann kein reelles Geschwindigkeitsquadrat sein. |
| 16 | Ein glatter Verlauf von γ allein beweist weder Regularität des Potentials von S. 8 noch den behaupteten Energieübertrag. |
| 17 | Für einen dynamischen Entstehungsmechanismus fehlen Anfangsdaten, Entwicklungsgleichung und Stabilitätskriterium. |
| 18 | Der Vergleich von Datensätzen benötigt Kalibrierung, Abbildung auf dieselbe räumliche Skala und dokumentierte Residuen. |
| 19 | Abb. 3 und 4 verlangen getrennte Zuordnung von lokaler und beobachteter Temperatur sowie von Gesamtgeschwindigkeit und Überschuss. Die Skalierung der Grafik ist von Gl. 12 zu unterscheiden. |
| 20 | Ein Temperaturgradient proportional zu −γ′ folgt mit festem Vorfaktor nicht direkt aus T₀/γ. Bei konstantem T₀ ist T′ = −T₀γ′/γ². Für den Entropiefluss ist eine Bilanz nötig. |
| 21 | dr/dt hat Geschwindigkeitseinheit und 1/γ ist dimensionslos. Selbst nach Normierung wäre eine räumliche Rate von einem Uhrengang zu unterscheiden. |
| 22 | Eine lineare Abhängigkeit der Leuchtkraft von γ ist separat vom Temperaturgesetz zu begründen. Gl. 10 erlaubt γ → 0 am Zentrum nur im Grenzfall α → 1. |
| 23 | Die Interpretation geometrischer Trägheit setzt eine dynamische Kopplung voraus. Eine radiale Profilfunktion spezifiziert keine Bewegungsgleichung. |
| 24 | Die wiederholten Zahlen zur Masse und Geschwindigkeit unterliegen denselben Einwänden. Eine synthetische Frequenzkarte braucht ein frequenzabhängiges Transportmodell. |
| 25 | Weitere Zielobjekte sind Vorschläge. Eine Übertragung der Parameter muss von einer Neuanpassung unterschieden werden. |
| 26 | Literatur. Keine neue Modellrechnung. |
| 27 | Angaben zu Code und Daten. Ein reproduzierter Fit samt Fehlerfortpflanzung steht aus. |
