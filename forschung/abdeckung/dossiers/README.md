# Wegweiser zu den neun analytischen Zielen

Die hier versammelten Dossiers und Gegenprüfungen dokumentieren die Arbeit am **historischen Modell M0**. Ihre Datumsangaben, Zähler und damaligen Schlussfolgerungen bleiben als Zeitstand erhalten. Für den heutigen Stand im korrigierten Modell M1 siehe [Zielregister](../ANALYTIC_TARGETS_STATUS.md) und [direkte Abschätzungen und Bindung](../../fassungen-korrigiert/2026-12-11/SSZ-GM-Korrektur/HERLEITUNGEN/M1_Direkte_Schranke.md).

| Ziel | Dossier | Gegenprüfung |
|---|---|---|
| T01 | [FlatThresholdTarget](T01_FlatThresholdTarget.md) | [Prüfung T01](gegenpruefung/T01.md) |
| T02 | [UnboundedGravityCollapseTarget](T02_UnboundedGravityCollapseTarget.md) | [Prüfung T02](gegenpruefung/T02.md) |
| T03 | [CappedGravityExistenceTarget](T03_CappedGravityExistenceTarget.md) | [Prüfung T03](gegenpruefung/T03.md) |
| T04 | [FlatCompactnessTarget](T04_FlatCompactnessTarget.md) | [Prüfung T04](gegenpruefung/T04.md) |
| T05 | [CapCompactnessTarget](T05_CapCompactnessTarget.md) | [Prüfung T05](gegenpruefung/T05.md) |
| T06 | [QuarticPositiveInfimumTarget](T06_QuarticPositiveInfimumTarget.md) | [Prüfung T06](gegenpruefung/T06.md) |
| T07 | [QuarticSmallChargeTarget](T07_QuarticSmallChargeTarget.md) | [Prüfung T07](gegenpruefung/T07.md) |
| T08 | [QuarticCompactnessTarget](T08_QuarticCompactnessTarget.md) | [Prüfung T08](gegenpruefung/T08.md) |
| T09 | [FinitePlateauTarget](T09_FinitePlateauTarget.md) | [Prüfung T09](gegenpruefung/T09.md) |

## Unterschied der Modelle

In M0 erzwingt die analytische Testklasse mit kompaktem Träger verschwindende Tests. Die schwache Gradientenrelation bindet den Gradienten dadurch nicht wie beabsichtigt an das Feld. Die [Kollapsfamilie](beweisversuche/M0/B01_profil_kollaps.lean) nutzt diesen Defekt. Sie belegt [T02](beweisversuche/M0/M0Collapse.lean) im historischen Modell und trägt die Widerlegungen zu [T06](beweisversuche/M0/B02_widerlegung.lean), [T07](beweisversuche/M0/T07.lean), [T08](beweisversuche/M0/sonde_w08.lean) und [T09](beweisversuche/M0/T09.lean). Die früheren formalen Tore bleiben unverändert. Die Gegenbeispiele sind keine positiven Zertifikate dieser Ziele.

In M1 sind glatte Testfunktionen mit kompaktem Träger zugelassen. T02 und T06 sind dort bewiesen. Für T07 gilt die strikte Bindung, die Existenz eines Minimierers bleibt offen. Die M0-Gegenbeispiele funktionieren in M1 nicht automatisch.

## Prüfstatus der Dossiers

Die [Einzelprotokolle](../../REGISTER.md) unterscheiden erfolgreiche Übersetzungen von Fehlversuchen und absichtlichen Negativkontrollen. 68 von 82 Dateien wurden erfolgreich übersetzt und auf die in den Protokollen ausgewiesenen Axiome geprüft. Darunter sind mehrfach abgelegte Hilfsmodule. Die übrigen 14 umfassen elf Kontrollen oder Sonden und drei unvollständige Versuche (Nichtleerheit, Real1D und T07g_profilversuch). Keine dieser 82 Dateien zählt zum strikten Replay. Die 14 separaten roten Tore im Gesamtreplay sind eine andere Grundgesamtheit.

Die Dossiers T03, T06, T07 und T09 sowie die M0-Gruppe wurden am 12. Dezember 2026 gegen die Bauausgaben des sechzehnten Replays erneut mit Warnungen als Fehler geprüft. Für die unveränderten Gruppen gelten die neben den Quellen abgelegten älteren Belege. Ein Protokoll enthält den Quellhash, die erfolgreich übersetzten Nachbarmodule, die Lean-Ausgabe und den Prozessstatus.

## Audit der Originalarbeiten (Carmen Casu / Lino Casu)

Die formale Abdeckungsprüfung der ursprünglichen SSZ-Papers wird Charge für Charge auditiert und liegt als [ORIGINAL_AUDIT_BATCH1_20261213.md](ORIGINAL_AUDIT_BATCH1_20261213.md) vor (17 Einheiten D035–D068, Stand 13.12.2026): SHA-256-Verifikation aller PDFs gegen das [Originalpapier-Register](../ORIGINALPAPIER_REGISTER.md), vollständige Textextraktion, Grep-Abgleich gegen den gesamten Lean-Bestand, Klassifikation jeder Aussage (formalisiert / teilw. / nicht / N/A) und ein Flag-Register nachweislich falscher oder intern inkonsistenter Aussagen (dominant: 2ϕ=π, das der Lean-Bestand als strenge Ungleichung π<2ϕ widerlegt). Der Audit ist eine Abdeckungsprüfung, kein Beweis der physikalischen Zielaussagen; die Originalautorenschaft bleibt bei Carmen Casu und Lino Casu.
