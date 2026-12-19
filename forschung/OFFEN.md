# Offene Verpflichtungen – was verifiziert ist und was nicht

Stand 19. Dezember 2026 (Gesamtlauf vom 19.12.2026; die Absätze zu M1 stammen vom 13.12.2026). Diese Seite trennt die maschinell verifizierten mathematischen Teilresultate von dem, was
offen bleibt. Sie ändert kein Prüfurteil; sie bündelt es. Maßgeblich sind [Prüfstand](PRUEFSTAND.md) und
[Satzregister](SATZREGISTER.md).

## Verifiziert

Jeder Satz in [SATZINDEX.json](SATZINDEX.json) und [SATZREGISTER.md](SATZREGISTER.md) ist mit seinem elaborierten Typ
und seiner Axiombasis festgehalten: 6843 Theoreme in 433 Modulen, 6843 zusätzlich mit Nanoda
nachgerechnet, nur `propext`, `Classical.choice`, `Quot.sound`, kein `sorry`, keine deklarierten Axiome. Das gilt
für die Aussagen *unter ihren Voraussetzungen*. Welche Voraussetzungen das sind, steht im jeweiligen Typ. Seit dem zweiten Lauf
vom 10. Dezember 2026 gehören die eigenen Quellsätze dazu (RH-Replay, Portal V2, verwandte Beweise); was davon nicht gedeckt ist,
steht unten in der Tabelle.

Die [direkte Abschätzung](fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/HERLEITUNGEN/M1_Direkte_Schranke.md) enthält in beiden Energieuntergrenzen den Term m* Q/4 mit m*=√(m²−λ). Für jede positive Ladung gilt strikte Bindung. Der Nachweis der Annahme des Infimums fehlt. T08 würde T07 implizieren. Die [Dossiers](abdeckung/dossiers/README.md) trennen M0 von M1. Die [Teilbeweise V17/V18](teile/README.md) schließen keine der folgenden physikalischen Verpflichtungen.

[Strikte Skalierung und Subadditivität](fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/HERLEITUNGEN/M1_Subadditivitaet.md) gelten im quartischen Modell M1 für alle positiven Ladungen. Die Kompaktheit modulo Translationen und die Existenz eines Minimierers bleiben offen.

[Gemeinsame Dichte und Schnittargumente](fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/HERLEITUNGEN/M1_Konzentration.md) liefern eine positive L⁴-Untergrenze und schließen unter Maskenvoraussetzungen auch eine reine Feldabspaltung aus. Die allgemeine Dichotomie und T08 bleiben offen.

[Verschiebungsinvarianz und Nichtverschwinden](fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/HERLEITUNGEN/M1_Verschiebung_Nichtverschwunden.md) (13.12., drei neue kernelgeprüfte Module): Translationssinvarianz von Integralen, Integrabilität und L^p; Verschiebungsinvarianz der schwachen Gradientenrelation (`weakGradient_comp_add_right`); Markov-Chebyshev für die Materiedichte und Nichtverschwinden als erster Baustein der T08-Kompaktheitsstraße. Die vollen Lions-Kompaktheit, Tightness und der starke Normschluss für T08/T07 bleiben offen.

## Offen

| Offen | Wo | Was fehlt |
|---|---|---|
| Sechs offene M1-Ziele im ersten Tor – flacher Schwellwert, flache Kompaktheit, Deckel-Existenz, Deckel-Kompaktheit, quartische kleine Ladung, quartische Kompaktheit – dazu im historischen Modell Gravitationskollaps und quartisches positives Infimum | [SSZExactClosureGate.lean](ssz/gesamtmanuskript/SSZExactClosureGate.lean) | Formale Beweise der Zieltypen aus [SSZAnalyticTargets.lean](ssz/gesamtmanuskript/SSZAnalyticTargets.lean). Im Dossier begründet, nicht formalisiert. Das Tor ist bewusst rot. In der [Korrekturfassung M1](fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/) (glatte Testfunktionen in `WeakGradient`, gleiche Zieltypen) sind zwei der neun Ziele bewiesen und kernel- wie Nanoda-geprüft: T02 (Gravitationskollaps, `SSZ.M1.unbounded_gravity_collapse`) und T06 (quartisches positives Infimum, `SSZ.M1.quartic_positive_infimum`); die sieben anderen sind dort ebenso offen ([Zielstatus](abdeckung/ANALYTIC_TARGETS_STATUS.md)). |
| Neuntes analytisches Hauptziel `FinitePlateauTarget` (seit V5): positives Energieplateau `EStar` oberhalb einer Ladung `QStar`, darunter Minimierer mit Energie unterhalb des Plateaus, auf dem Plateau konstante Infima, darüber kein Minimierer | [SSZPlateauGate.lean](ssz/gesamtmanuskript/SSZPlateauGate.lean) | Formaler Beweis von `FinitePlateauTarget` aus [SSZQuarticPlateau.lean](ssz/gesamtmanuskript/SSZQuarticPlateau.lean). Weder durch ein Dossier begründet noch formalisiert; bis zum 10.12.2026 in keinem Tor erfasst. Das Tor ist bewusst rot; in der Korrekturfassung M1 ist das Ziel (T09) ebenfalls offen. |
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
| Ergodizität und Mischen der Torusdynamik (`torusMap_ergodic`, `torusMap_mixing`, acht Spezialisierungen) | [OFFEN_CatMapDynamics.lean](ssz/phasemodelle/v25/OFFEN_CatMapDynamics.lean) | Bewusst rotes Tor (10 Aussagen). Der Fourier–Parseval-Beweis ist nicht formalisiert. Die Hypothese der ursprünglichen Fassung (`∀ k ≥ 1, (A^k)ᵀ ≠ 1`) genügt nicht (parabolische Matrix); jetzt gefordert: `((A^k)ᵀ − 1).det ≠ 0`. Eine formale Widerlegung der ursprünglichen Fassung liegt nicht vor. |
| Geometrische Rekonstruktion: Skaleninvarianz, Grenzwerte π und 2, Fehlerentwicklungen, inverse Euler-Segmentierung | [OFFEN_SegmentationReconstruction.lean](ssz/phasemodelle/v25/OFFEN_SegmentationReconstruction.lean) | Bewusst rotes Tor (22 Aussagen), nicht bewiesen. Bewiesen ist allein die Bogen-Sehnen-Formel `arcChord_eq`. |
| Analytische Schranken zur Segmentierung von π (drei Modelle von `π_eff`, Cutoff-Aussagen, exponentieller Grenzwert) | [SpiralScalingBounds.lean](ssz/phasemodelle/v25/SpiralScalingBounds.lean) | Bewusst rotes Tor (31 Aussagen), nicht bewiesen. |
| Metrische Struktur aus Phasen, Trägheit und Uhr: `h^Phase = h^Trägheit = h^Uhr` und Anschluss `h^SSZ → h^PPN` | [Phasenmodell V25](ssz/phasemodelle/v25/README.md) | Bewiesen sind bedingte Rekonstruktionssätze (Metrik bzw. Wirkung vorausgesetzt), `clock_reconstruction` und die Eindeutigkeit der Metrik je Lesart; die Gleichheit der drei Routen und der PPN-Anschluss sind nicht hergeleitet. |
| Abschätzung der bilinearen Summe im Möbius-Producer-Reduction-Theorem | [riemann/ptatg](riemann/ptatg/README.md) | Nur die exakte Identität ist bewiesen; jede Abschätzung und damit jeder Bezug zur RH bleibt offen. |
| Eindeutigkeit der Lösung für `p = 3` | [Item 9](mathverify-korrektur/Mathverify/SszItem9Unterbestimmung.lean) | Nur als Skizze im Kommentar (Picard–Lindelöf); nicht formalisiert. |
| `huir_sorry_test : 1 = 2` | `GoalTest.lean` im Mathverify-Schnappschuss | Bewusste Lücke (Negativkontrolle); ausgenommen, zählt nicht als Beweis. |
| 71 Lean-Pfade ohne strengen Replay-Beleg (15 bewusst rote Tore oder Ausnahmen, 55 Originale streng geprüfter Korrekturen, 1 bestandener Axiom-Prüfaufbau; 49 davon ohne jeden erfassten Lauf) | [Prüfstatus je Datei](../docs/PRUEFSTATUS.md), [Pfade ohne strengen Beleg](abdeckung/PFADE_OHNE_STRENGEN_BELEG.md) | Historische Fassungen in Hash-Ordnern, Prüf- und Gegenprobedateien unter `eigen/`. Nicht Teil der gezählten Quittung, nicht als geprüft gezählt; ältere Läufe bleiben als Historie sichtbar. |

## Was die Verifikation nicht aussagt

- Nicht, dass die Voraussetzungen der Sätze in der Natur erfüllt sind.
- Nicht, dass die Sätze die beabsichtigten physikalischen Aussagen treffen.
- Nicht, dass SSZ oder RH bestätigt wären.
- Keine unabhängige empirische Bestätigung; die unabhängige Modellkritik bleibt `NOT_REVIEWED`.
- Die Manuskripte der Entwürfe sind nicht veröffentlicht und ohne dokumentierte Autorenfreigabe.
