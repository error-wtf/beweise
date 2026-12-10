# Mathverify – vollständige Quellenkopie, laufende Forschung

[Alle Module mit Einzelnachweisen](../projekte/mathverify/MODULE.md) · [Provenienz je Datei](../projekte/mathverify/PROVENIENZ.json)

**Under construction.** Vollständig ist die Kopie des erfassten Projektstands, nicht die Beweisarbeit. Offene Beweisversuche und fehlgeschlagene Läufe bleiben als solche erkennbar. Beweise oder Widerlegungen werden erst nach Prüfung ergänzt; frühere Fassungen bleiben erhalten.

## Was vollständig enthalten ist

Der Projektbaum `projekte/mathverify/` enthält alle 36 `.lean`-Dateien des beim Abgleich vorliegenden lokalen `math-verify`-Arbeitsbaums, auch die ungetrackten. `Main.lean` und `Mathverify.lean` waren in der ersten thematischen Ablage nicht enthalten; alle 34 Dateien aus `Mathverify/` waren dort bereits bytegleich vertreten. Hier liegen sie zusätzlich in ihrer ursprünglichen Projektstruktur, damit etwa `import Mathverify.SagnacFormal` nicht auf drei Verzeichnisse verteilt aufgelöst werden muss. Die beiden Einstiegsmodule sind keine eigenständigen Beweise. Die Datei `GoalTest.lean` ist eine absichtliche Negativkontrolle und wird nicht als Beweis zugelassen.

Spiegel und Original wurden für jede Datei byteweise abgeglichen. Der Snapshot umfasst die ursprüngliche Toolchain, Lake-Konfiguration, den Lock-Stand sowie beide Begleitdateien zu E067RH. Es wurden keine `.lake`-Caches, Abhängigkeitsspiegel oder erzeugten `.olean`-Dateien übernommen. Die fachliche Trennung zwischen RH und SSZ bleibt in den thematischen Verzeichnissen erhalten; der Projektspiegel dokumentiert unverändert, was ihre ältere Arbeitsumgebung tatsächlich enthält.

## Historische ZIP-Fassung

Das unveränderte [Mathverify_new.zip](../projekte/mathverify/archiv/Mathverify_new.zip) aus dem früheren Mathverify-Audit enthält 33 Lean- und zwei Begleitdateien, SHA-256 `035a6f95cdabab74c4d060f604ae7d47f00ee6cf3cbcee0da5b206ff07393fa5`. 32 der 33 Lean-Dateien und die zwei Begleitdateien sind mit ihren gleichnamigen aktuellen Pendants bytegleich. Die [ältere Fassung von SszItem9Unterbestimmung](../projekte/mathverify/archiv/abweichend/Mathverify/SszItem9Unterbestimmung.lean) wird auch separat lesbar erhalten; sie enthält den späteren p=3-Abschnitt nicht. Ein erfolgreicher ZIP-Lauf gilt nicht für die erweiterte Datei im aktuellen Arbeitsbaum. Das ZIP enthält keinen eigenen Lake-Pin; beim Replay der abweichenden Fassung wurde die ausdrücklich dokumentierte Mathverify-Umgebung verwendet.

Der Quellstand kommt aus Git-`HEAD` `262f80c86533cac23c57bf61c1d22f0078edc76d` plus den darüberliegenden Änderungen und ungetrackten Dateien. Die [Provenienz](../projekte/mathverify/PROVENIENZ.json) erfasst diese Unterschiede. Git-Autorzeit, Dateisystem- und Archivzeitstempel sind keine belegten individuellen Schöpfungsdaten. Für Rechte und Rollen gelten die [Autorenangaben](../AUTHORS.md) und die [Lizenzübersicht](LIZENZEN.md). Andere Arbeitsverzeichnisse mit ähnlich benannten Fassungen sind nicht der hier behauptete `math-verify`-Projektbaum.

## Ergebnis des frischen Lean-Laufs

| Stand | Geprüftes Ergebnis |
|---|---|
| Aktueller Projektbaum | 27 Module neu gebaut und auditiert, 211 Theorem-Deklarationen mit ausschließlich den Standardaxiomen `propext`, `Classical.choice`, `Quot.sound` oder ohne Axiome. Davon enthalten zwei Module Warnungen; die Theoremzahl enthält auch generierte Hilfsdeklarationen. |
| Eingebaute Gegenprobe | `GoalTest.lean` meldet das erwartete `sorryAx` am absichtlich falschen Testsatz `1 = 2`. Diese Datei zählt nicht als sauber gebautes Beweismodul. |
| Projektstamm | Die Einstiegsdateien `Mathverify.lean` und `Main.lean` sind enthalten, aber durch den fehlerhaften Import `Mathverify.E067B2A3Derivative` blockiert. |
| Abweichende ZIP-Fassung | Die alte Fassung von `SszItem9Unterbestimmung.lean` wurde separat gebaut und mit 10 Theorem-Deklarationen auditiert. |

Sechs aktuelle Dateien melden eigene Elaborationsfehler; der unveränderte Quelltext und die Rohlogs bleiben erhalten:

| Datei | Erster konkreter Befund |
|---|---|
| `E067B2A3Derivative.lean` | `No goals to be solved` ab Zeile 78, weitere Taktikfehler. |
| `E067RH_Volterra.lean` | Typfehler bei den `Complex.exp_add`-Umschreibungen in Zeilen 50 und 72. Aus späteren Axiomausgaben folgt kein grüner Modulstatus. |
| `E067_LEAN_B_Reduction.lean` | Typfehler und offene Ziele ab Zeile 40. |
| `Probe.lean` | Die API-Probe findet `conj` und `Complex.conj` in ihren Imports nicht. |
| `SpectralDiagnostics.lean` | `hr` ist in Zeile 38 unbekannt. |
| `SszItem9Unterbestimmung.lean` | Im späteren Abschnitt scheitert der definitorische Abgleich von Potenz und Quadratwurzel (`rfl`, Zeile 92); weitere Fehler ab Zeile 137. |

Die vollständige [Modulliste](../projekte/mathverify/MODULE.md) verlinkt auf die Rohlogs und die aus Lean ausgelesenen Typen. Die erste Audit-Auswertung erwartete irrtümlich Standortpräfixe vor den Lean-Ausgabezeilen. Ihre [Quittung](../evidence/mathverify-20261203/verifier-attempt-01/receipt.json) bleibt erhalten. Der neue Lauf änderte nur den Ausgabefilter, keine Lean-Quelldatei. Ein erfolgreicher Prüfskriptlauf bedeutet vollständige Klassifikation, nicht einen grünen Gesamtbuild.

## Nachtrag 10.12.2026: strikter Replay mit Korrektur-Overlay

Der Schnappschuss `projekte/mathverify/` bleibt bytegleich; er ist an den historischen Lauf vom 3. Dezember gebunden. Korrigierte Fassungen von acht Dateien liegen als [Korrektur-Overlay](../forschung/mathverify-korrektur/README.md) unter `forschung/mathverify-korrektur/`: die sechs Dateien mit Elaborationsfehlern aus der Tabelle oben, dazu `LyapunovEntries.lean` (unbenutzte Hypothese) und `Sylvester3x3.lean` (veraltete Taktiksyntax). Der strikte Replay vom 10.12.2026 (Lean `v4.35.0-rc4`, `-DwarningAsError=true`, Volldiagnose jedes Theorems, Nanoda) läuft über das Overlay und quittet im [Modulregister](../forschung/REGISTER.md) und im [Satzregister](../forschung/SATZREGISTER.md) (Gruppe `Mathverify`):

| Stand 10.12.2026 | Geprüftes Ergebnis |
|---|---|
| Inhaltmodule | 33 Module strikt kompiliert, **302 Theoreme**, jedes mit elaboriertem Typ und nur `propext`, `Classical.choice`, `Quot.sound`; alle 302 öffentlichen Theoreme zusätzlich mit Nanoda nachgerechnet. |
| Axiom-Abfragen | 92 `#print axioms`-Zeilen, alle vom Kernel aufgelöst und mit der Volldiagnose abgeglichen. |
| Einstiegsmodule | `Mathverify.lean` und `Main.lean` bauen jetzt als Abhängigkeiten. |
| `GoalTest.lean` | Bleibt die ausgenommene Negativkontrolle (`1 = 2` mit `sorry`), wird nicht kompiliert und zählt nicht als Beweis. |

Die Theoremzahl schließt automatisch erzeugte Hilfssätze ein. Sie setzt sich aus den 211 Theorem-Deklarationen des historischen Laufs und den Theoremen der seither fehlerhaften Module zusammen, mit einer Aussage-Korrektur: In `SszItem9Unterbestimmung.lean` war der Satz `sol_p3_satisfies` falsch (der „Beweis“ ein `sorry`, der Exponent `1/2` ohne Typangabe die Natürliche-Division `0`). Ersetzt durch `sol_p3_satisfies_quarter_mass` (Gleichung mit der Viertel-Masse `M/4`) und die Widerlegung `sol_p3_original_claim_is_false`. Art und Umfang aller Korrekturen stehen je Modul im Register. Das Projekt `math-verify` selbst wurde nicht geändert; ob die Korrekturen dorthin übernommen werden, ist nicht Teil dieses Repos.

## Reproduktion

```sh
python3 -IB tools/verify_mathverify.py --require-replay
python3 -IB tools/build_mathverify_catalogue.py --check
```

Für einen aktuellen Abgleich gegen das lokale Original optional `--check-source /pfad/zu/math-verify` ergänzen. Das Prüfsystem verlangt Mengen- und Byteübereinstimmung, nicht nur dieselbe Dateianzahl. Die [Build- und Axiomquittung](../evidence/mathverify-20261203/receipt.json) ist an SHA-256 der Quelltexte, der Logfiles und der aus Lean extrahierten Theorem-Typen gebunden.

Für einen Wiederholungslauf unter Linux mit `bwrap`, Lean `v4.35.0-rc4` und den [gepinnten Mathlib-/Bibliotheks-Caches](../projekte/mathverify/lake-manifest.json):

```sh
python3 -IB tools/replay_mathverify.py \
  --packages /pfad/zu/.lake/packages \
  --toolchain /pfad/zur/installierten/Lean-Toolchain \
  --out /pfad/zu/neuem-nachweis
```

Der Replay baut alle aktuellen Module und die eine abweichende Archivfassung im neu angelegten Arbeitsverzeichnis. Lean sieht kein Netz und greift schreibgeschützt auf die gemounteten System- und Bibliotheksdateien zu. Die Arbeitskopie ist der einzige beschreibbare Host-Pfad; `/tmp` ist temporärer Sandbox-Speicher. Die Bibliotheken werden nicht aus Quellen neu gebaut. Der Audit liest die Theorem-Deklarationen mit ihrem jeweiligen Modulindex aus Lean, einschließlich dabei erzeugter Hilfssätze; Axiome werden transitiv geprüft. Fehlende `.olean` aus einem gescheiterten lokalen Import werden als echte Abhängigkeitssperre ausgewiesen, nicht aus alten Produktartefakten ersetzt. Ein nachgewiesener Elaborationsfehler ist kein mathematischer Gegenbeweis.
