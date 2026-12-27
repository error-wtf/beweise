# Prüfbericht V29

[15 Aussagen](CheckV29.lean) · [exakte Typen](lean.txt) · [unabhängiger Export](nanoda.txt) · [108 lokale Quellen](SOURCES.txt)

## Abgleich mit den elf Arbeitsaufträgen

| Ziel | Formaler Stand |
|---|---|
| Profilenergie | Beide radialen Integrale bewiesen. Die schwache dreidimensionale Verklebung fehlt. |
| Optimaler Exponent | Vollständig bewiesen einschließlich Eindeutigkeit. |
| Ringfamilie | Skalare Grenzwerte bewiesen. Die M1-Konstruktion fehlt. |
| Innerer Vergleich | Folgerungen aus der Vergleichsprämisse bewiesen. |
| Gemischte Hardy-Schranke | Radialer Überschuss bewiesen. Das Integralargument ist Voraussetzung. |
| Globales Defizit | Bedingt durch IntegralControl. |
| Gleichmäßige Feldschranke | Analytischer Entwurf V27. |
| Verschwinden | Freier Energiegrenzfall ausgeschlossen. Räumliche Folgerung offen. |
| Spaltung | Energetische Spaltung ausgeschlossen. Räumliche Abschneidefehler offen. |
| Minimierer | Allgemeine Existenz unterhalb des Plateaus offen. |
| T09 | Exakter korrigierter Schluss unter zwei expliziten Annahmen. |

## Reproduktion

Mit der [V27-Toolchain](../ssz-v27/REVIEW.md) und den angegebenen Werkzeugen im vollständigen Checkout ausführen.

    cd docs/ssz-v29
    env -u SSZ_BUILD python -IBu verify.py

[verify.py](verify.py) prüft den [Eingabestand](INPUTS.sha256), den Importgraphen und sämtliche Typen. Zum Wiederverwenden eines kompatiblen historischen Modulbestands kann SSZ_BUILD auf dessen Wurzel zeigen. Der lokale Test nutzt 101 historische Module und baut sieben Dateien neu. Sechs Fachmodule durchlaufen leanchecker. Die Typenprüfung deckt 15 Sätze ab. Die Negativtests versuchen die Schranke und das Plateauziel ohne die benötigten Hypothesen zu beweisen. [Nanoda](independent.py) prüft die exportierten Sätze mit transitiven Abhängigkeiten und erlaubt nur propext, Classical.choice und Quot.sound.

## Integrität

| ID | Status | Priorität | Evidenz | Fundstelle und Maßnahme |
|---|---|---|---|---|
| P01 | PASS | P1 | L1 | quartic_exponent_optimal, Faktor exakt minimiert |
| P02 | PASS | P0 | L1 | finite_plateau_of_control, Zieltyp unverändert |
| P03 | PASS | P1 | L1 | residual_square, Massenterm vor Hardy berücksichtigt |
| P04 | PASS | P1 | L1 | INPUTS.sha256, vor dem Wiederholungslauf fixiert |
| P05 | JUDGMENT | P2 | L0 | Variationsrechnung ohne empirischen Anspruch |
| P06 | PARTIAL | P1 | L0 | annular_limits, Zulässigkeit der Profile noch zu beweisen |
| P07 | PASS | P1 | L1 | CheckV29 und Nanoda, 15 Aussagen |
| P08 | PARTIAL | P0 | L1 | IntegralControl und allgemeine Existenz bleiben offen |
