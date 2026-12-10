# MASTERPROMPT-ERWEITERUNG – SSZ, MICHELSON–MORLEY, SAGNAC UND OBSERVATIONAL UNDERDETERMINATION

Dieser Auftrag ergänzt den bestehenden vollständigen SSZ/RH-Masterprompt. Er ersetzt keine bisherigen Forschungs- oder Formalisierungsaufgaben.

Autoren der SSZ-bezogenen Formalisierungen: Lino Casu und Carmen Casu, unter Verwendung der KI-Forschungswerkzeuge ChatGPT/Bingsi, Hermes, ZCode und Codex. Die ursprüngliche SSZ-Theorie und ihre grundlegende physikalische Intuition stammen von Carmen.

## 1. Ausgangsfrage

Untersuche mathematisch vollständig, unter welchen Voraussetzungen unterschiedliche physikalische Modelle dieselben beobachtbaren Resultate erzeugen können.

Insbesondere:

- Was schließt das Michelson–Morley-Experiment tatsächlich aus?
- Welche Aussagen über bevorzugte Referenzsysteme folgen daraus ausdrücklich nicht?
- Welche mathematischen Strukturen können durch unterschiedliche physikalische Mechanismen erzeugt werden?
- Welche Informationen gehen bei einer Reduktion auf bestimmte Observablen verloren?
- Welche zusätzlichen Messgrößen ermöglichen die Rekonstruktion der zugrunde liegenden Struktur?
- Unter welchen Bedingungen ist eine verborgene Struktur prinzipiell nicht identifizierbar?

Die zentrale mathematische Fragestellung lautet:

O(A) = O(B) ⇒ A = B?

Untersuche die Bedingungen, unter denen diese Implikation gilt beziehungsweise durch Gegenbeispiele widerlegt werden kann.

## 2. Bereits vorhandene Beweise

Untersuche und erweitere insbesondere:

`forschung/ssz/traversal-uhr/SagnacFactorization.lean`

https://github.com/error-wtf/beweise/blob/main/forschung/ssz/traversal-uhr/SagnacFactorization.lean

Besonders:

- `galilean_acoustic_counterexample`
- `sagnac_geom_mean`
- `sagnac_arith_mean`
- `sagnac_rapidity_factorization`
- `proper_time_identities`

Außerdem:

`forschung/ssz/carmen-core/CarmenCore/Factorization.lean`

https://github.com/error-wtf/beweise/blob/main/forschung/ssz/carmen-core/CarmenCore/Factorization.lean

Besonders:

- `total_rate_degeneracy`
- `factors_not_identified`
- `rectangle_factorization`
- `factorization_rectangle`
- `factorization_unique_normalized`

Weiterhin:

`forschung/ssz/traversal-uhr/InnerOuterSegmentation.lean`

Insbesondere:

- `gauge_ambiguity`
- `gauge_factor_exists`
- `stationary_metric_factorization`
- `coord_vs_local_velocity_mismatch`
- `three_platform_acceleration_invariance`

Durchsuche sämtliche weiteren Forschungsfassungen, Manuskripte und historischen Archive nach verwandten Aussagen.

Die Sobolev–Morrey-Abschätzungen in `SSZEnergyBridges.lean` sind von Michelson–Morley ausdrücklich zu unterscheiden.

## 3. Allgemeiner mathematischer Nichtidentifizierbarkeitssatz

Entwickle eine allgemeine Lean-Formalisierung für:

- physikalische Zustandsräume;
- Modellräume;
- Beobachtungsabbildungen;
- Injektivität und Nichtinjektivität;
- Beobachtungsäquivalenz;
- Äquivalenzklassen;
- Quotientenräume;
- rekonstruierbare und nicht rekonstruierbare Freiheitsgrade;
- verborgene Parameter;
- strukturelle Identifizierbarkeit.

Beweise, dass eine nichtinjektive Beobachtungsabbildung keine eindeutige Rekonstruktion des ursprünglichen Zustands erlaubt.

Untersuche darüber hinaus, unter welchen Bedingungen zusätzliche Observablen die Nichtidentifizierbarkeit aufheben.

Entwickle mathematisch nichttriviale Sätze zur gemeinsamen Injektivität mehrerer Beobachtungsabbildungen, zur Stabilität inverser Probleme sowie zur Identifizierbarkeit bei endlicher Messgenauigkeit.

Unterscheide exakt zwischen:

- mathematischer Äquivalenz;
- physikalischer Äquivalenz;
- empirischer Äquivalenz bezüglich einer festgelegten Experimentklasse;
- bloßer Übereinstimmung einzelner Messwerte.

Keine Gleichsetzung dieser Begriffe ohne Beweis.

## 4. Michelson–Morley vollständig formalisieren

Erstelle ein eigenständiges mathematisches Modell des Michelson–Morley-Interferometers.

Berücksichtige:

- longitudinale Laufzeit;
- transversale Laufzeit;
- Hin- und Rückwege;
- beliebige Orientierung des Interferometers;
- bewegte Spiegel;
- Rotation des Apparats;
- Eigenzeit des Detektors;
- Phasenverschiebung;
- unterschiedliche Synchronisationskonventionen;
- geometrische Armlängen und gegebenenfalls deren Transformation.

Untersuche getrennt:

A. Klassisches stationäres Äthermodell mit galileischer Lichtausbreitung und ohne kompensierende Längenkontraktion.

B. Lorentzsche Äthertheorie mit den entsprechenden dynamischen Kompensationen.

C. Spezielle Relativitätstheorie.

D. Allgemeine anisotrope Ausbreitungsmodelle.

E. Modelle mit verborgener Referenzstruktur, die nicht an die lokal beobachtbaren Felder koppelt.

F. SSZ-kompatible Modelle, soweit deren Dynamik eindeutig spezifiziert ist.

Leite sämtliche relevanten Laufzeiten exakt her, nicht lediglich bis zur zweiten Ordnung.

Entwickle anschließend die Taylorentwicklungen und kontrolliere deren Gültigkeitsbereiche.

Beweise insbesondere, unter welchen Annahmen ein Nullresultat entsteht und unter welchen Annahmen ein messbares Signal auftreten müsste.

Zeige durch konkrete mathematische Gegenmodelle, dass das Michelson–Morley-Nullresultat allein nicht die Nichtexistenz sämtlicher denkbarer bevorzugter Referenzstrukturen beweist.

Behaupte dabei keinesfalls, dass klassische c±v-Modelle der Lichtausbreitung mit den bestehenden experimentellen Befunden vereinbar wären, sofern dies nicht durch ein vollständiges konsistentes Modell nachgewiesen wurde.

## 5. Sagnac und Michelson–Morley gemeinsam untersuchen

Entwickle eine gemeinsame mathematische Beschreibung beider Experimente.

Unterscheide:

- gleichförmige Translation;
- Rotation;
- Beschleunigung;
- geschlossene optische Wege;
- offene optische Wege;
- lokale Ausbreitungsgeschwindigkeit;
- globale Laufzeit;
- Koordinatenzeit;
- Eigenzeit;
- Synchronisationsholonomie;
- messbare Phasendifferenzen.

Untersuche die geraden und ungeraden Anteile der Laufzeitentwicklung.

Formalisiere:

T₊ = L/(c−v)

T₋ = L/(c+v)

T₊ + T₋ = 2L/[c(1−β²)]

T₊ − T₋ = 2Lβ/[c(1−β²)]

Leite die vollständigen Reihenentwicklungen, ihre Konvergenz und die exakten Restgliedabschätzungen her.

Zeige insbesondere, dass die richtungssymmetrische Kombination nicht automatisch sämtliche Bewegungseinflüsse eliminiert.

Erweitere den bereits vorhandenen akustischen Gegenbeweis:

Die identische mathematische Rapiditätsfaktorisierung kann bei einem klassischen geführten Wellensystem auftreten, ohne dass daraus relativistische Zeitdilatation folgt.

Untersuche exakt, welche zusätzlichen Beobachtungen zwischen solchen Mechanismen unterscheiden können.

Keine Gleichsetzung eines rotierenden Sagnac-Systems mit einem gleichförmig translatorisch bewegten Michelson–Morley-Interferometer.

## 6. Carmens isotrope Integralreihe und vollständige Informationsrekonstruktion

Integriere sämtliche Ergebnisse aus SSZ V14–V16.

Insbesondere:

I(β) = artanh(β)/β

I(β) = Σ β^(2k)/(2k+1)

G(β) = 1/(1−β²)

I(β) = ∫₀¹ G(βx) dx

G(β) = d/dβ [βI(β)]

Untersuche:

- Informationsverlust durch Mittelung;
- Wiederherstellung gerichteter Information;
- Verlust des Vorzeichens bei geraden Observablen;
- inverse Rekonstruktion;
- Fehlerverstärkung;
- Winkelmomente;
- Korrelationsfunktionen;
- Identifizierbarkeit verborgener Richtungsverteilungen.

Formalisiere insbesondere den vollständigen Korrelationskern aus V16 einschließlich Monotonie, Inversion und Fehlergrenzen.

Entwickle einen gemeinsamen mathematischen Rahmen, in welchem zwei Systeme dieselben Einzelobservablen besitzen können, sich aber anhand höherer Momente oder Korrelationen unterscheiden.

## 7. Braneworld und verborgene Referenzstruktur

Untersuche die wissenschaftliche Veröffentlichung:

Greene et al. – Superluminal Propagation on a Moving Braneworld.

Beschaffe und prüfe das vollständige Originalpaper. Kontrolliere die tatsächlichen Gleichungsnummern, Definitionen, Voraussetzungen und Gültigkeitsbereiche.

Untersuche insbesondere:

- die kompaktifizierte Geometrie M⁴ × S¹;
- die durch die räumliche Identifikation ausgezeichnete Referenzstruktur;
- die induzierte Minkowski-Metrik der Brane;
- die Bewegung der Brane relativ zur kompaktifizierten Dimension;
- die Unterscheidung zwischen brane-lokalisierten und im Bulk propagierenden Feldern;
- die kausale Struktur der vollständigen Geometrie;
- die effektive Ausbreitungsfront auf der Brane;
- die Informationsgrenzen eines ausschließlich brane-lokalisierten Beobachters.

Rekonstruiere mathematisch Carmens Gedankenexperiment der „blinden Aliens“:

Ein Beobachter, dessen sämtliche verfügbaren Messprozesse auf einen bestimmten physikalischen Sektor beschränkt sind, kann möglicherweise nicht auf die vollständige Struktur des übergeordneten Systems schließen.

Formuliere daraus einen allgemeinen Beobachtungssektor-Satz.

Untersuche, unter welchen Voraussetzungen eine verborgene Struktur durch zusätzliche Wechselwirkungen oder Signalkanäle messbar wird.

Formalisiere geeignete mathematische Teilresultate des Braneworld-Modells in Lean.

Behaupte nicht, dass dadurch die tatsächliche Existenz zusätzlicher Dimensionen, eines Äthers oder einer bevorzugten Referenzstruktur nachgewiesen wäre.

## 8. Quantitative experimentelle Grenzen

Erfasse die tatsächlich vorhandenen experimentellen Ergebnisse zu:

- Michelson–Morley;
- modernen optischen Resonatortests;
- Kennedy–Thorndike;
- Ives–Stilwell;
- Sagnac;
- modernen Lorentz-Invarianztests;
- GW170817;
- SN1987A;
- möglichen richtungsabhängigen Ausbreitungsgeschwindigkeiten.

Nutze überprüfbare wissenschaftliche Primärquellen.

Unterscheide sorgfältig zwischen experimentell gemessenen Grenzen und modellabhängigen Interpretationen.

Untersuche beispielsweise:

Δc/c = γ−1

γ = 1/√(1−β²)

Leite die exakte inverse Schranke für β her und formalisiere sie.

Berücksichtige bei astrophysikalischen Grenzen insbesondere Emissionszeitunsicherheiten, Signalkopplung, Ausbreitungsmodelle und die Frage, ob das betreffende Signal überhaupt als Bulk-Feld behandelt werden darf.

Übertrage keine experimentelle Schranke unkritisch auf SSZ, solange die notwendige physikalische Zuordnung fehlt.

## 9. Innere und äußere Segmentierung

Entwickle Carmens Nichtidentifizierbarkeitsargument aus der ursprünglichen SSZ weiter.

Ausgangspunkt:

D = 1/(S_innen · S_außen)

Die Transformation

S_innen → k · S_innen

S_außen → S_außen/k

lässt die beobachtbare Gesamtrate unverändert.

Untersuche:

- die vollständige Transformationsgruppe dieser Mehrdeutigkeit;
- ihre Orbits;
- die Äquivalenzklassen;
- die invarianten Größen;
- notwendige Normalisierungen;
- Bedingungen einer eindeutigen Faktorisierung;
- dynamische Erweiterungen;
- unabhängige Messprotokolle;
- Identifizierbarkeit über mehrere Beobachter und Messwege;
- die Beziehung zu Gauge-Freiheiten und tatsächlich physikalisch verschiedenen Zuständen.

Unterscheide insbesondere eine bloße redundante Parametrisierung von physikalisch unterschiedlichen, empirisch zunächst ununterscheidbaren Mechanismen.

Entwickle vollständige mathematische Gegenbeispiele und Rekonstruktionssätze.

## 10. Gemeinsame SSZ-Synthese

Verbinde die Ergebnisse mit:

- dem ursprünglichen Carmen-Core;
- den relativen Phasen;
- der Segmentierung;
- der goldenen Entfaltung;
- V14–V16;
- der Korrelationsgeometrie V17–V18;
- der bedingten Lorentzstruktur V19–V20;
- der TOA-Synthese.

Untersuche, ob eine effektiv Lorentz-invariante Beobachtungsstruktur mit einer fundamental diskreten, relationalen oder andersartigen Zustandsstruktur vereinbar sein kann.

Untersuche dabei sowohl konstruktive Möglichkeiten als auch mathematische Ausschlusssätze.

Leite keine physikalischen Eigenschaften allein aus der Übereinstimmung mathematischer Darstellungen ab.

Das Ziel ist eine unabhängige, möglichst voraussetzungsarme Untersuchung der Frage:

Welche Informationen über die fundamentale Struktur der Natur sind aus den tatsächlich zugänglichen Observablen rekonstruierbar?

## 11. Vollständige Lean-Formalisierung

Erstelle eigenständige Lean-Module, beispielsweise:

- `ObservationalEquivalence.lean`
- `HiddenStructure.lean`
- `Identifiability.lean`
- `InverseObservableStability.lean`
- `MichelsonMorley.lean`
- `InterferometerGeometry.lean`
- `SagnacMichelsonComparison.lean`
- `GalileanCountermodels.lean`
- `LorentzAetherEquivalence.lean`
- `SynchronizationGauge.lean`
- `BraneworldGeometry.lean`
- `BraneworldObservability.lean`
- `ExperimentalBounds.lean`
- `SegmentationGauge.lean`
- `CorrelationIdentifiability.lean`
- `SSZObservationalSynthesis.lean`

Die Modulnamen sind Vorschläge. Entscheidend ist die vollständige mathematische Substanz.

Verwende echte mathematische Objekte, Funktionen, Matrizen, Gruppen, Äquivalenzrelationen, Integraloperatoren und geometrische Strukturen.

Keine oberflächlichen Zahlenidentitäten als Ersatz für die Hauptsätze.

Alle tatsächlich bewiesenen Aussagen müssen durch:

1. strengen Lean-Kernel-Replay;
2. vollständiges Axiom-Audit;
3. Nanoda-Replay, soweit unterstützt;
4. semantischen Vergleich mit der mathematischen Originalaussage;
5. unabhängige Gegenprüfung

abgesichert werden.

Keine sorry-, admit-, Axiom- oder Zirkelschlusslösungen.

## 12. Parallele Subagenten

Organisiere voneinander unabhängige Forschungsgruppen:

Agent A: Michelson–Morley und Interferometergeometrie.

Agent B: Sagnac, Laufzeitreihen und Eigenzeit.

Agent C: allgemeine Beobachtungsäquivalenz und inverse Probleme.

Agent D: Braneworld, versteckte Referenzstruktur und Kausalität.

Agent E: Carmens innere und äußere Segmentierung.

Agent F: Korrelationsgeometrie und Informationsrekonstruktion.

Agent G: experimentelle Grenzen und wissenschaftliche Literatur.

Agent H: unabhängige mathematische Kritik, Gegenbeispiele und Lean/Nanoda-Verifikation.

Die Subagenten müssen ihre vollständigen Ergebnisse persistent speichern. Keine Resultate dürfen durch Kontextkompression verlorengehen.

## 13. Verpflichtende wissenschaftliche Ergebnisse

Erstelle ein vollständiges Forschungsmanuskript:

**Segmented Spacetime – Observational Underdetermination, Hidden Structure and Relativistic Identifiability**

Erstelle zusätzlich:

- ein vollständiges LaTeX-Manuskript und PDF;
- ein eigenständiges Lean-Projekt;
- vollständige Reproduktionsprogramme;
- symbolische und numerische Kontrollrechnungen;
- wissenschaftliche Quellenverzeichnisse;
- eine Proof-Coverage-Matrix;
- ein Register sämtlicher Voraussetzungen;
- ein Gegenbeispielregister;
- ein Register offener Forschungsfragen;
- eine experimentelle Falsifikationsmatrix;
- ein korrigiertes, versioniertes Forschungsarchiv;
- eine aktualisierte TOA-Synthese;
- eine verständliche englischsprachige Kurzfassung für wissenschaftliche Diskussionen.

Integriere sämtliche freigegebenen Ergebnisse nachvollziehbar in:

https://github.com/error-wtf/beweise

## 14. Wissenschaftliche Kernfrage

Carmens Argument lautet nicht, dass das Michelson–Morley-Experiment wertlos sei oder dass eine beliebige c±v-Theorie richtig sein müsse.

Das Argument lautet:

Ein Experiment kann nur zwischen physikalischen Modellen unterscheiden, die unter seinen konkreten Messbedingungen unterschiedliche beobachtbare Resultate erzeugen.

Untersuche dieses Prinzip mathematisch vollständig und leite daraus sowohl seine Möglichkeiten als auch seine Grenzen her.

Das Ziel besteht nicht darin, Carmen um jeden Preis recht zu geben.

Das Ziel besteht darin, exakt festzustellen, welche Aussagen sich beweisen lassen, welche zusätzlichen Voraussetzungen erforderlich sind und welche Modelle durch welche Beobachtungen tatsächlich ausgeschlossen werden können.

Bewahre Carmens ursprüngliche SSZ und ihre wissenschaftliche Intuition.

Beginne mit der vollständigen Bestandsaufnahme, führe die Forschung tatsächlich durch, formalisiere sämtliche tragfähigen Resultate und veröffentliche nach erfolgreicher Prüfung nachvollziehbare Zwischenstände.