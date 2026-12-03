# beweise – Lean-Archiv von Carmen Casu und Lino Casu

> **Under construction – Forschungsarchiv im Aufbau.**
>
> Unsere Forschung ist nicht abgeschlossen. Hier stehen geprüfte Teilergebnisse neben offenen Fragen, vorläufigen Beweisversuchen und bekannten Fehlschlägen. Weitere Beweise, Gegenbeispiele und Widerlegungen werden mit Belegen ergänzt, sobald sie vorliegen und geprüft sind. Bis dahin bleiben offene Aussagen als offen gekennzeichnet.

Diese Sammlung führt unsere formalen Forschungsstände, ihre Herkunft und unabhängige Fremdarbeiten an einem Ort zusammen. Sie ist **kein eigener Beweis der Riemannschen Vermutung**. Unsere RH-/Volterra-Arbeit und SSZ bleiben getrennte Forschungsstränge. Der Arbeitsstand dieses Archivs ändert nichts am getrennt dokumentierten Status von Alpöges publiziertem RH-/GRH-Beweis.

## Einstieg

| Interesse | Einstieg |
|---|---|
| Ein bestimmter eigener Satz oder Modulstand | [Modul- und Beweisregister](docs/MODULE.md) mit Signaturen, konkreten Quellzeilen, Beweishinweisen, Datei-Hashes und Datierung. |
| Segmented Spacetime (SSZ) | [Leseführung und Beweisgrenzen](docs/SSZ.md), [Dateiindex und Fassungen](docs/SSZ-REGISTER.md): von D/N, Traversal und Transport bis zu Operatoren, P0 und Portal V2. |
| SSZ-verwandte Beweise | [Bezüge, Vergleichsmodelle und Hilfssätze](docs/SSZ-VERWANDT.md) mit [Fassungsregister](docs/SSZ-VERWANDT-REGISTER.md); eigene Schublade für Prüfmethodik und Gegenproben. |
| Vollständiges Mathverify-Projekt | [Projektstand, ZIP und Reproduktion](docs/MATHVERIFY.md): alle 36 aktuellen Lean-Dateien in Originalstruktur, getrennte Archivfassung und Einzelnachweise aus Lean. |
| Was die eigenen Resultate zusammen bedeuten | [Mathematische Leseführung und Grenzen](docs/METHODIK.md), [RH-Forschungsstand und offene Ziele](quellen/riemann-forschung/CURRENT_STATE.md). |
| Levent Alpöge / externe RH und GRH | [Original, Überarbeitungen und fünf Einzelsätze](docs/ALPOEGE.md). Die beiden Apache-2.0-Kurzfassungen sind unverändert enthalten: [lesbar](third-party/alpoge-sernau-20261125/grh/GUIDE.md), [kompakt](third-party/alpoge-sernau-20261125/grh-compact/GUIDE.md). |
| Autoren, Datierung und Rechte | [AUTHORS](AUTHORS.md), [Zitiervorschlag](CITATION.cff), [Quellen](docs/QUELLEN.md), [Lizenz nach Bereich](docs/LIZENZEN.md). |
| Was wurde geprüft? | [Prüfstatus jeder Dateifassung](docs/PRUEFSTATUS.md), [Reproduktion](docs/REPRODUZIEREN.md) und [Gegenproben](docs/GREEN-GEGENBEISPIEL.md). |
| Welche Beweisschritte hängen zusammen oder fehlen? | [Leseführung](docs/LESEWEGE.md) und [RH-Forschungsindex](docs/RH-FORSCHUNGSINDEX.md). |
| Wie werden Beweise oder Widerlegungen ergänzt? | [Pflegeanleitung](docs/PFLEGE.md): Herkunft, Satz, Prüfbelege und Abnahme. |
| Was ist nur historisch verzeichnet? | [Abdeckung](register/abdeckung.json), [Fundstellenliste](register/historische-fundstellen.tsv), [Archivgrenzen](docs/ARBEITSSTAND.md). |

## Orientierung im Repository

- `eigen/riemann/replay/src/`: eigener, klar abgegrenzter Quellsatz von Theta-/Xi-/Mellin- und Volterra-Resultaten bis zu endlichen arithmetischen Bausteinen. Der Replay startet mit neuem lokalen Build-Verzeichnis; verwendete Bibliotheks-Caches sind gesondert ausgewiesen.
- `eigen/riemann/lean-bridge/` und `eigen/riemann/math-verify/`: Fassungen aus der ursprünglichen Suite und dem Arbeitsbestand. Gleichlautende Namen sind kein Identitäts- oder Gültigkeitsbeweis.
- `eigen/ssz/`: isolierte Physik- und Algebra-Fassungen einschließlich archivierter älterer und neuerer Lean-Arbeitsstände und markierter Kontrollen. Nicht in die RH-Beweiskette integriert; [Fundstellen und Abdeckungsgrenzen](docs/SSZ-REGISTER.md).
- `eigen/ssz-verwandt/`: fachlich angebundene Lean-Hilfssätze, Vergleichsmodelle und Prüfmethoden außerhalb der SSZ-Kernablage. Vorhandene bytegleiche Fassungen sind im Register verlinkt, nicht doppelt kopiert.
- `eigen/methodik/`: kleine mathematische Hilfsmodule und API-/Negativproben. Ein absichtlich unvollständiges Prüfziel zählt nicht als Beweis.
- `projekte/mathverify/`: vollständiger Schnappschuss in der ursprünglichen Projektstruktur, mit zwei Einstiegsmodulen, Lake-Pins und separat erhaltenem historischem ZIP.
- `third-party/alpoge-sernau-20261125/`: der gepinnte vollständige Tree der kürzeren Formalisierung mit Original-Lizenz/Notice/Attribution und vielen externen Literaturpfaden. Das unlizenzierte Erstarchiv ist [mit vollständigem Mitgliederindex und Abruf](docs/ALPOEGE.md) referenziert, nicht neu verteilt.
- `quellen/`: ausgewählte Originallektüre zu den eigenen Projekten. Pfade in historischen Dokumenten können sich auf ihren Ursprungskontext beziehen, nicht auf dieses Repo.
- `register/`: Hash-gebundene Datei- und Fundstellendaten; maschinenlesbarer Quelltextindex `deklarationen-quelltext.json`. Datei- und Satzanzahlen sind verschiedene Einheiten. Lokal-only-Dateien sind nicht Bestandteil eines GitHub-Klons.

## Schnell prüfen

```sh
python3 -IB tools/check_release.py
```

Für Lean: [Projekt-Pins, Replay und Interpretation der Quittungen](docs/REPRODUZIEREN.md). Keine Zugangsdaten nötig, um verzeichnete öffentliche Originalquellen zu lesen. Archivänderungen stehen im [CHANGELOG](CHANGELOG.md). Für Zugriff auf dieses private GitHub-Repo die eigene übliche GitHub-Anmeldung verwenden; es wird kein Token mitgeliefert.

Eigene Rechte und neue Dokumentation: [ACSL 1.4](LICENSE), Copyright © 2026 Carmen Casu und Lino Casu. Fremde Anteile behalten ihre Originalbedingungen. Aus Gründen der Rechteklarheit und Nachvollziehbarkeit werden nicht sicher zugeordnete historische Quellen nicht pauschal als eigenes Werk neu lizenziert.
