# Offene Verpflichtungen – was verifiziert ist und was nicht

Stand 10. Dezember 2026. Diese Seite trennt die maschinell verifizierten mathematischen Teilresultate von dem, was
offen bleibt. Sie ändert kein Prüfurteil; sie bündelt es. Maßgeblich sind [Prüfstand](PRUEFSTAND.md) und
[Satzregister](SATZREGISTER.md).

## Verifiziert

Jeder Satz in [SATZINDEX.json](SATZINDEX.json) und [SATZREGISTER.md](SATZREGISTER.md) ist mit seinem elaborierten Typ
und seiner Axiombasis festgehalten: 2586 Theoreme in 185 Modulen, 2444 öffentliche zusätzlich mit Nanoda
nachgerechnet, nur `propext`, `Classical.choice`, `Quot.sound`, kein `sorry`, keine deklarierten Axiome. Das gilt
für die Aussagen *unter ihren Voraussetzungen*. Welche Voraussetzungen das sind, steht im jeweiligen Typ. Seit dem zweiten Lauf
vom 10. Dezember 2026 gehören die eigenen Quellsätze dazu (RH-Replay, Portal V2, verwandte Beweise); was davon nicht gedeckt ist,
steht unten in der Tabelle.

## Offen

| Offen | Wo | Was fehlt |
|---|---|---|
| Acht analytische Hauptziele: flacher Schwellwert, flache Kompaktheit, Gravitationskollaps, Deckel-Existenz, Deckel-Kompaktheit, quartisches positives Infimum, quartische kleine Ladung, quartische Kompaktheit | [SSZExactClosureGate.lean](ssz/gesamtmanuskript/SSZExactClosureGate.lean) | Formale Beweise der Zieltypen aus [SSZAnalyticTargets.lean](ssz/gesamtmanuskript/SSZAnalyticTargets.lean). Im Dossier begründet, nicht formalisiert. Das Tor ist bewusst rot. |
| Neuntes analytisches Hauptziel `FinitePlateauTarget` (seit V5): positives Energieplateau `EStar` oberhalb einer Ladung `QStar`, darunter Minimierer mit Energie unterhalb des Plateaus, auf dem Plateau konstante Infima, darüber kein Minimierer | [SSZPlateauGate.lean](ssz/gesamtmanuskript/SSZPlateauGate.lean) | Formaler Beweis von `FinitePlateauTarget` aus [SSZQuarticPlateau.lean](ssz/gesamtmanuskript/SSZQuarticPlateau.lean). Weder durch ein Dossier begründet noch formalisiert; bis zum 10.12.2026 in keinem Tor erfasst. Das Tor ist bewusst rot. |
| Ohne formalen Zieltyp: kritischer Endpunkttyp, fundamentale Traversal, kovariante Gravitation | [Formalisierungsregister der Entwurfsfassung](ssz/gesamtmanuskript/hintergrund/FORMALISIERUNGSREGISTER.md) | Laut Register „zusätzlich offen“. Es gibt noch keine Zielproposition in Lean; sie muss zuerst mit dem ursprünglichen Aussagegehalt formuliert werden. |
| CC-B01 Eigenzeit aus strukturellen Übergängen | [Carmen Core](ssz/carmen-core/README.md) | Keine unabhängig bestimmte Übergangsdauer; Phase allein nicht monoton. |
| CC-B02 Notwendigkeit genau vier Phasen | Carmen Core | Vierzahl ist Postulat; beliebige zyklische Perioden sind möglich. |
| CC-B03 Notwendigkeit der goldenen Skalierung | Carmen Core | Eindeutig nur bei zusätzlicher Fibonacci-Rekursion; diese folgt nicht aus der Vierzahl. |
| CC-B04 Dreidimensionaler Raum aus Phasen | Carmen Core | Zustandsraum-Chart ist bedingte Repräsentation; Gegenmodelle existieren. |
| CC-B05 Dynamische innere/äußere Faktorisierung | Carmen Core | Rechtecktest vorhanden; unabhängige Messprotokolle und Dynamik fehlen. |
| CC-B06 Gerichtete Bewegung und Trägheit | Carmen Core | Skalare Differenz allein legt keine Richtung fest. |
| CC-B07 Materieentstehung aus Resonanz | Carmen Core | Kein spezifizierter Operator, keine Energieeinheit, kein Stabilitätsgesetz. |
| CC-B08 Photon-/Materiedynamik und Gravitation | Carmen Core | Keine lokale Wirkung, keine Metrikherleitung, keine globale Kausaltheorie. |
| CC-B09 Falsifizierbare Vorhersagen | Carmen Core | Endpunktquotienten integrabel; Transportwege, Fehlerbudget und feste Parameter fehlen. |
| Übergang von der Boxschranke zur RH-äquivalenten Familie; signierter Producer | [RH-Grenzen](riemann/prim-inversion/RH_GRENZEN.md), [ENDPUNKT.md](riemann/prim-inversion/ENDPUNKT.md) | Die ε-Schranken-Familie für den geglätteten Anteil a = 1 ist RH-äquivalent; der Weg von der bewiesenen Boxschranke dorthin ist nicht geführt. Kein RH-Beweis. |
| Volle Faltung μ∗μ | [MuMuCoefficients.lean](riemann/prim-inversion/MuMuCoefficients.lean) | Träger und Werte sind für kubikfreie n bewiesen; Potenzschranke und Gleichwertigkeit mit der vollen Faltung sind durch die Boxmessungen nicht belegt. |
| Herleitung von Gitterweite, Metrikfunktionen, Uhrenauswahl | [Traversal-Uhr](ssz/traversal-uhr/README.md) | Die Sätze gelten innerhalb der jeweiligen Modellannahmen; aus SSZ-Postulaten ist nichts davon hergeleitet. Kein Existenz- oder Stabilitätsnachweis eines frei reisenden Solitonenzweigs. |
| Partielle Differentialgleichungen, Metrik aus Phasen | [Phasenmodelle V16–V24](ssz/phasemodelle/README.md) | Algebraische Vergleichsmodelle; keine Herleitung der Metrik aus den Phasen. |
| Eindeutigkeit der Lösung für `p = 3` | [Item 9](mathverify-korrektur/Mathverify/SszItem9Unterbestimmung.lean) | Nur als Skizze im Kommentar (Picard–Lindelöf); nicht formalisiert. |
| `huir_sorry_test : 1 = 2` | `GoalTest.lean` im Mathverify-Schnappschuss | Bewusste Lücke (Negativkontrolle); ausgenommen, zählt nicht als Beweis. |
| 171 eigene Dateipfade ohne jeden Laufbeleg, zwölf nur mit älteren Belegen | [Prüfstatus je Datei](../docs/PRUEFSTATUS.md) | Historische Fassungen in Hash-Ordnern, Prüf- und Gegenprobedateien unter `eigen/`. Nicht Teil der Quittung, nicht als geprüft gezählt; 48 bestehen einen strengen Compile auch isoliert. |

## Was die Verifikation nicht aussagt

- Nicht, dass die Voraussetzungen der Sätze in der Natur erfüllt sind.
- Nicht, dass die Sätze die beabsichtigten physikalischen Aussagen treffen.
- Nicht, dass SSZ oder RH bestätigt wären.
- Keine unabhängige empirische Bestätigung; die unabhängige Modellkritik bleibt `NOT_REVIEWED`.
- Die Manuskripte der Entwürfe sind nicht veröffentlicht und ohne dokumentierte Autorenfreigabe.
