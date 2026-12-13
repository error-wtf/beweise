# D042 und D064 · Seiteninventar und Gegenprüfung der Hinweise F4–F8

Die Seitennummern zählen ab dem ersten PDF-Blatt. Z bezeichnet die LF-Zeilen des registrierten Layouttexts. Die Inhaltsprüfung erfasst Hauptformeln, Zwischenschritte, Anwendungsbedingungen und Beobachtungsaussagen getrennt. Wiederholungen verweisen auf den ersten Eintrag. Einzelne Befunde sind keine Zähleinheiten für eine Erfolgsquote.

| Dokument | SHA-256 des geprüften PDF | SHA-256 des Layouttexts |
|---|---|---|
| D042 | `9d392644b8e5858063d99358eb64efb209efa007f3648041385acee95b22039f` | `3390db6880cbe27a06bf88ffdae489a4987a8ab665d871426fe66f5c0d47d7a7` |
| D064 | `cb92b9e4362925e1b6c683560a7a4da66deec9ac8a36b0d410dda2226af994b6` | `85e8198379d45990036d71cc47e1427ebc34fd24f419a5a4af206661b0564999` |

**Status.** „Formal“ bezieht sich ausschließlich auf die angegebene Konsequenz mit den Voraussetzungen des Lean-Typs. „Rechnung“ bezeichnet hier überprüfbare Mathematik außerhalb der genannten Lean-Sätze. „Ansatz“ und „offen“ kennzeichnen Modellannahmen und fehlende Ableitungen. Empirische Aussagen bedürfen von den Gleichungen unabhängiger Daten. Es wird keine Beobachtung als bestätigt ausgegeben.

## D042 · Einfallende Materie und Radiowellen

### S. 1 · Z 1–57 · Zusammenfassung, §§1–2

- **42.1a · Z 6–15, 20–28 · empirisch offen.** Radiovorläufer werden als beobachtet vorausgesetzt. Dass unter ideal kugelsymmetrischem Einfall kein klassischer niederfrequenter Mechanismus existiere, wäre ein Ausschlusssatz über eine zu spezifizierende Klasse von Materie- und Feldmodellen. Ein Modell ohne Plasmafreiheitsgrade beweist keine solche allgemeine Unmöglichkeit.
- **42.1b · Z 23–25 · getrennte Referenzaussagen.** Horizont als nicht emittierende Grenze, fehlende Gravitationswellen bei Kugelsymmetrie und asymptotisches Verblassen einfallender Quellen betreffen verschiedene Objekte. Für den letzten Punkt sind Beobachter, Weltlinie, Signaltransport und Detektionsgrenze erforderlich. Zur Symmetrie siehe 42.5b.
- **42.1c · Z 34–56 · Ansatz.** g₁ bezeichnet die äußere, schwach segmentierte Region mit Expansion, g₂ die innere mit langsamerem Takt, höherer Dichte und kleinerem Radius zum Kern. Offen sind die Funktionen für Takt und Dichte, die radiale Orientierung, die Metrik und ein Kriterium für die Trennfläche. Die Arbeit unterscheidet diese Energiegrenze ausdrücklich vom GR-Ereignishorizont.
- **42.1d · Z 9–15 · Folgekette.** Absorption des Fallanteils → Abgabe zusätzlicher Energie → Unterdrückung schneller Moden → überwiegend Radio → Rückschluss auf die Anfangsbewegung. Jeder Pfeil benötigt eine eigene Begründung. Der letzte Schritt ist ein inverses Problem (42.4d).

### S. 2 · Z 58–115 · §§3–5

- **42.2a · Z 60–68, 103–114 · Ansatz.** v_fall wird durch das Feld, v_eigen durch die Anfangsbewegung bestimmt. Unabhängigkeit, monotone Annäherung an einen relativistischen Wert und die Behauptung, der Fallanteil sei im Inneren maximal, erfordern ein radiales Gesetz und einen gemeinsamen Messrahmen. Ein Grenzwert ist nicht automatisch ein angenommenes Maximum.
- **42.2b · Z 62 · F8, teilweise formal.** Die Summe v_total = v_fall + v_eigen kann zwei Beiträge zu einer Koordinatengeschwindigkeit definieren. Für die Zusammensetzung aufeinanderfolgender kollinearer lokaler Geschwindigkeiten gilt unter den in 42.2c genannten Transformationsannahmen eine andere Regel. Anfangsdaten an einem anderen Ereignis brauchen zuerst eine Transportvorschrift. Aus dem Wort „effektiv“ folgt keine eindeutige Wahl.
- **42.2c · formal in `SSZ.D042`.** Für c > 0 sei x = u/c, y = v/c mit |x|, |y| < 1. In Lichtgeschwindigkeitseinheiten gelte s = yt, t > 0, T = g(t+xs), X = g(s+xt), g > 0. Dann ist 1+xy > 0 (`denom`), T > 0 und X/T = B = (x+y)/(1+xy) (`slope`). Der gemeinsame Faktor kürzt sich heraus. Seine Identifikation mit einem Lorentzfaktor und die Gültigkeit der Transformation in g₂ werden nicht bewiesen.
- **42.2d · formal.** |B| < 1 (`causal`). B = x+y gilt genau für xy = 0 oder x+y = 0 (`agrees_iff`). x = y = 3/4 liefert 3/2 gegenüber 24/25 (`counterexample`). Für |x|, |y| ≤ d < 1 liefert `cubic_error` die Schranke 2d³/(1−d²). Für einen dimensionsbehafteten Fehler ist mit c zu multiplizieren. Die Schranke ist für d nahe 1 keine kleine Näherung.
- **42.2e · Z 72–75 · offen.** Masseneintrag bei gleichzeitiger Abweisung des freien kinetischen Anteils ist eine Randbedingung. Die Konsequenz einer vollständigen Abgabe verlangt zusätzlich den Ausschluss anderer Speicher-, Transport- und Umwandlungswege.
- **42.2f · Z 79–97 · Schlusslücke.** Eine Aussage über ein sphärisch symmetrisches Vakuumaußengebiet setzt weder einen bestimmten Kernradius fest noch folgt aus der Symmetrie des Außenfelds allein die behauptete notwendige Beschaffenheit des Inneren. Rotationen fixieren auch den Ursprung. Eine kugelsymmetrische Punktverteilung ist beispielsweise durch δ₀(A) = 1 genau für 0 ∈ A gegeben. Ihre Rotationsinvarianz widerlegt nur den geometrischen Einwand gegen Symmetrie am Punkt. Dies konstruiert keine reguläre GR-Lösung.
- **42.2g · Z 87–105 · offen.** Fehlende reguläre Kugeloberfläche bei r = 0, Koordinatenentartung, Krümmungssingularität und Stabilität sind unterschiedliche Fragen. Ein Körper mit Außenradius R > 0 kann das Zentrum enthalten. Einfallende Bahnen stoppen erst durch eine zusätzliche Dynamik oder eine vorgeschriebene undurchdringliche Grenze bei positivem Radius.

### S. 3 · Z 116–170 · §5 und Beginn §6

- **42.3a · Z 116–120 · Rechnung.** Die wiederholte Geschwindigkeitssumme ist 42.2b. Selbst bei klassischer gleichgerichteter Addition und konstanter Masse m > 0 ist die kinetische Differenz gegenüber reinem Fall m·v_fall·v_eigen + m·v_eigen²/2. Sie hängt vom Hintergrund ab. Bei Vektoren erscheint das Skalarprodukt. Die Aussage über ausschließlich v_eigen als Energieüberschuss folgt daraus nicht.
- **42.3b · Z 122–127 · offen.** Fehlende schnelle Ladungsbewegung und Plasmabedingungen sollen optische, UV- und Röntgenmoden verhindern. Erzeugung, Ausbreitung und Dämpfung brauchen getrennte Modelle. Eine lange charakteristische Zeit ist keine strikte Frequenzschranke. Schon ein langes Signal mit einer kleinen schnellen Zusatzschwingung widerlegt diesen allgemeinen Schluss.
- **42.3c · Z 129–143 · offen.** Ein positiver rücklaufender Massenanteil, seine Umkehr und die erste Kopplung an g₁ werden vorausgesetzt. Die behauptete Reihenfolge Kernkontakt → Umkehr → Radio → sichtbarer Ausfluss erfordert eine Dynamik sowie die Unterscheidung zwischen Emissions- und Ankunftszeit.
- **42.3d · Z 136–156 · empirisch offen.** Berichtet werden Vorläufe von Tagen bis Wochen, für GX 339−4 relativ zu Röntgenzustandswechseln bzw. aufgelösten Auswürfen und für GRS 1915+105 auch Zeitskalen von Ausbrüchen. Dauer und Vorlauf sind verschiedene Messgrößen. Eine frühere Radioaktivität identifiziert allein keine bereits vollzogene Kernumkehr. Späte Synchrotronstrahlung und frühe Komponenten sind getrennt zuzuordnen.
- **42.3e · Z 161–167 · Vorhersage.** Eine systematische zeitliche Priorität gegenüber jeder späteren optischen oder hochenergetischen Signatur ist stärker als die Existenz einzelner früher Radiomessungen. Sie braucht Zuordnung zum selben Ausflussereignis, Zeitauflösung und eine Auswahlregel.

### S. 4 · Z 171–217 · §6

- **42.4a · Z 171–175 · Rechnung.** Für vergleichbare Uhren gilt Δt_Ankunft = Δt_Emission + Δt_Laufweg. Der beobachtete Abstand zu optischem Jet, Röntgenaufhellung oder thermischer Emission entspricht nur nach Laufzeitkorrektur und begründeter Zuordnung der Ereignisse der behaupteten Aufstiegszeit. Wird Radio erst bei der Rückkopplung sichtbar, ist ein schon vor dieser Rückkopplung verstrichener Aufstieg nicht automatisch im gemessenen Abstand enthalten.
- **42.4b · Z 179–183 · offen.** Eine Dauer von Tagen bis Wochen verlangt Radiusintervall, Geschwindigkeit und Taktumrechnung. Bei radial monotonem Aufstieg und positiver Koordinatengeschwindigkeit v(r) wäre die Dauer im selben System ∫dr/v(r), sofern das Integral existiert. Das Papier liefert dafür keine Eingaben.
- **42.4c · Z 187–190 · empirisch offen.** Ein striktes Fehlen früher optischer, UV- und Röntgenstrahlung ist stärker als eine überwiegende Radioemission in 42.1d. Der behauptete spätere Einsatz durch Scherung, Stöße und Magnetkopplung braucht bandabhängige Obergrenzen und ein Erwärmungsmodell. Nichtdetektion ist nur eine obere Schranke.
- **42.4d · Z 194–198 · offen.** Größere Geschwindigkeit beziehungsweise schrägerer Einfall sollen Stärke oder Asymmetrie erhöhen. Es fehlen eine Winkelkonvention, ein Asymmetriemaß und eine Vorwärtsabbildung. Aus monotoner Zunahme einer Intensität folgt keine gemeinsame eindeutige Rekonstruktion zweier unbekannter Größen. Schon I(v,α) = v+α wäre in beiden Variablen steigend und mehrdeutig.
- **42.4e · Z 202–212 · offen.** Die erwartete positive Korrelation mit Jetleistung folgt nicht aus gemeinsamer Materieherkunft. Selbst bei einer festen positiven Gesamtenergie K und einem veränderlichen Anteil p ∈ (0,1) wären pK und (1−p)K gegenläufig. Leuchtkraft, Energie und Dauer müssen getrennt behandelt werden. Langzeitmonitoring ist ein Testvorschlag.

### S. 5 · Z 218–270 · §§7–8

- **42.5a · Z 220–225 · offen.** Ein Außenraum wie in der Schwarzschild-Lösung setzt neben Symmetrie geeignete Feldgleichungen, Vakuum und passende Parameter voraus. Ein Kernmodell braucht Anschlussbedingungen. Kompatibilität, Notwendigkeit und Ununterscheidbarkeit der Geometrie sind drei verschiedene Behauptungen. Siehe 42.2f.
- **42.5b · Z 227–232 · Rechnung.** Bei exakter Rotationssymmetrie ist ein symmetrischer Quadrupoltensor proportional zur Identität und sein spurfreier Teil null. Daraus allein folgt keine allgemeine Strahlungsanalyse. Unterdrückung von Asymmetrie durch Segmentierung ist zusätzlich zu zeigen. Die schrägen Einschläge aus 42.4d liegen außerhalb exakter Kugelsymmetrie.
- **42.5c · Z 234–240 · offen.** Die Abwesenheit gravitativer Strahlung entscheidet nicht über elektromagnetische Emission. Bei exakt rotationsinvarianten vektoriellen Feldern an r > 0 sind beide Feldvektoren radial und ihr Kreuzprodukt verschwindet. Ein elektromagnetischer Energiefluss benötigt daher eine genauere Angabe, welche Felder oder nur welche gemittelten Daten symmetrisch sind. Die Verbindung der Übergangszone zum äußeren Beobachter ist kausal zu prüfen.
- **42.5d · Z 247–260 · offen.** Endlicher Radius, Dissipation, Richtungsumkehr und erste Detektierbarkeit sind keine logisch äquivalenten Bedingungen. Eine absorbierende Oberfläche könnte dissipieren, ohne Materie zurückzusenden. Ein Radioausbruch ohne unmittelbares Röntgensignal entscheidet zwischen den Mechanismen nicht.
- **42.5e · Z 262–268 · ausdrücklich offen.** Abbildung von Geschwindigkeit auf Intensität, Drehimpulseinfluss und statistischer Vergleich von Dauer und Verzögerung sind im Manuskript als künftige Aufgaben benannt.

### S. 6 · Z 271–314 · §9 und Literatur

- **42.6a · Z 271–288 · Synthese.** Der Schluss setzt erneut Kern, Rückkehr von g₂ nach g₁, Energieabgabe und ausschließliche Kompatibilität langer Wellen voraus. Die früheste Signatur und der Schluss auf die Dynamik hängen an 42.3–42.5. Die Gleichungen aus `Bezugsrahmen` belegen davon nur die lokale Geschwindigkeitsprüfung.
- **42.6b · Z 293–314.** Literatur zu Symmetrie, Segmentierung und Jets. Keine zusätzliche Herleitung oder eigene Datenreihe auf dieser Seite.

## D064 · Rotation und Dispersion

1. **S. 1.** Für antisymmetrisches F ergibt die Kontraktion Fₐᵦuᵃuᵇ durch Indexvertauschung ihr Negatives und verschwindet. Analog gilt das für den dualen Tensor. Das erklärt die Orthogonalität der Felder zum Beobachter. Die Vakuumgleichungen und die Wahl eines normierten Beobachterfelds sind Ausgangsannahmen. Die kovariante Zerlegung ist noch offen.
2. **S. 2.** Die Reduktion lässt Expansion und Scherung weg. Bereits bei einer flachen Rechnung mit vertauschbaren Ableitungen erzeugt das Differenzieren von curl B und Einsetzen der Gleichung für Ḃ auch curl(ω×B). Bei konstanter Rotation und div B = 0 bleibt −(ω·∇)B. Sein Wegfall folgt nicht aus konstanter Rotation. Die folgende Zeile vertauscht zusätzlich die Ableitungsordnungen von E. Die Quadratik ist daher ein eigenständiger Ansatz. Die Bedingungen an die Ausrichtung von Wellenvektor, Rotation und Polarisationsbasis bleiben zu zeigen.
3. **S. 3.** Für x = ck > 0 folgen Eindeutigkeit, Vorzeichen und Näherungsfehler aus Original.freq_unique, printed_minus und weak_rotation_bound. Bei radialem Profil ω₀(r₀/r)^p und positiven Radien gilt die Rechnung punktweise. Für p > 0 und ω₀ ≠ 0 ist die Kleinheitsbedingung bei festem x in Richtung r = 0 nicht gleichmäßig erfüllt.
4. **S. 4.** Die positive Zweigaufspaltung ist im quadratischen Ansatz exakt ω. Bei der Gruppengeschwindigkeit bleibt ω beim Ableiten nach k fest. Der Polarisationswinkel als Phasenintegral verlangt eine Parametrisierung und ein Transportgesetz. Die Behauptungen über räumliche Drehung und Messbarkeit bleiben offen.

Die [Gegenprüfung der Dispersion](P3_Originalpruefung.md) trennt exakte Aussagen ab der Quadratik von der Herleitung dieser Quadratik.
