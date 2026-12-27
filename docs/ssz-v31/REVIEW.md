# Prüfbericht V31

[CheckV31](CheckV31.lean) · [Lean-Ausgabe](lean.txt) · [Nanoda](nanoda.txt) · [Prüfprogramm](verify.py) · [Quellverzeichnis](SOURCES.txt)

| Modul | Sätze | Gegenstand |
|---|---:|---|
| [Recovery](V31Recovery.lean) | 9 | Skalierte Materie, große Ladung, kleinster Recovery-Wert |
| [Scale](V31Scale.lean) | 13 | Schwache Profile, Dilatation, universelle Konstante |
| [Flux](V31Flux.lean) | 10 | Virial, Produktregel und Fernfeldschranke |
| [Origin](V31Origin.lean) | 4 | Ursprungsspur, Integration, Energie und Flussgrenze |
| [Field](V31Field.lean) | 2 | Klassische Feldannahmen und Big-O |
| [Bounds](V31Bounds.lean) | 5 | Exaktes Außenintegral, Radiuswahl und Vergleich |
| [Morrey](V31Morrey.lean) | 4 | Gewichtete Ungleichung und Grenzwert |
| [Lower](V31Lower.lean) | 3 | Logarithmische Kettenregel und untere Radialschranke |
| [Criterion](V31Criterion.lean) | 2 | Äquivalenz für endliche Sättigung |

## Reproduzieren

Mit der [V27-Toolchain](../ssz-v27/REVIEW.md) und den angegebenen Werkzeugen im Checkout starten.

    cd docs/ssz-v31
    env -u SSZ_BUILD python -IBu verify.py

Das Programm validiert die [fixierten Eingaben](INPUTS.sha256), löst 118 lokale Quellen auf und prüft das Typ- und Axiomprotokoll. Ohne SSZ_BUILD baut es die lokalen Quellen neu. Ein separater Test mit SSZ_BUILD nutzt 101 historische Module und baut 17 Dateien frisch. Die 16 Fachmodule ab V27 durchlaufen leanchecker. Der [Nanoda-Export](independent.py) umfasst alle 52 V31-Sätze samt transitiven Abhängigkeiten. Zugelassen sind propext, Classical.choice und Quot.sound. Diese Prüfung ist vom GitHub-Replay des historischen Archivs getrennt.

Die drei Negativkontrollen entfernen den positiven Recovery-Fehler, lassen die Voraussetzung des Virialsatzes weg oder ersetzen die bewiesene untere Schranke durch eins. Gefordert ist jeweils ein Typfehler. Das ist keine Widerlegung der stärkeren Aussagen durch ein Gegenmodell.

Bei der Entwicklung mussten die schwache Variablensubstitution, die Einschränkung von Integralen auf positive Intervalle und die Umschreibung von Funktionsprodukten präzisiert werden. Die frühen Fassungen scheiterten bei der Elaboration bzw. bei algebraischen Zwischenschritten. Ausschlaggebend sind die versionierten Beweisterme.

## Grenzen

Die Definition von capacity ist keine Bescheinigung der Nichtleere oder Annahme. Der universelle M1-Skalierungssatz verwendet stattdessen recoveryLevels. Vor einer Identifikation der beiden Größen sind insbesondere Einbettung des Ringtests, Umordnung, Grenzprofil, Erreichen des Minimums und erste Variation zu formalisieren. Die T09-Brücken sind in der [Übersicht](README.md) getrennt ausgewiesen.

| ID | Status | Priorität | Evidenz | Fundstelle und Maßnahme |
|---|---|---|---|---|
| P01 | PASS | P1 | L1 | trial_radius aus der Vergleichsenergie, ohne Messdaten |
| P02 | PASS | P0 | L1 | universal_scaling verwendet keine Kapazitätsgleichheit |
| P03 | PASS | P1 | L1 | outer_exact über Stammfunktion, zusätzlicher Vergleich mit 1/5 |
| P04 | PASS | P1 | L1 | INPUTS.sha256 vor isoliertem Replay fixiert |
| P05 | JUDGMENT | P2 | L0 | Variationsmodell ohne empirischen Schluss |
| P06 | PARTIAL | P1 | L0 | KAPAZITAET, dreidimensionale Grenzargumente offen |
| P07 | PASS | P1 | L1 | 52 Satztypen, drei Negativtests und unabhängiger Export |
| P08 | PARTIAL | P0 | L1 | far_field_energy erfordert klassische Gleichung und Identifikation von P |
