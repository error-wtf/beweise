# Reproduktion

Stand: 10. Dezember 2026. Diese Seite hält fest, was an diesem Tag tatsächlich gelaufen ist, mit welchen Befehlen es
sich wiederholen lässt und was sich nur auf diesem Rechner wiederholen lässt. Die allgemeine Anleitung steht in
[docs/REPRODUZIEREN.md](../../docs/REPRODUZIEREN.md); diese Seite ergänzt sie um den Arbeitsstand der Prüfung
(Inventur, Abdeckungsaudit, Einzeldossiers). Nicht gelaufene Läufe stehen nicht in den Tabellen.

## Umgebung

| Was | Wert | Beleg |
|---|---|---|
| Toolchain | Lean 4.35.0-rc4 (Commit `c29b6dd`), `lean`, `leanexport`, `nanoda_bin` mit festgehaltenen SHA-256 | [TOOLCHAIN_LOCKS.md](TOOLCHAIN_LOCKS.md) |
| Bibliotheken | neun Pakete auf gepinnten Git-Revisionen (Mathlib `2da3ab0a` …), gebaute Oleans unter `/home/error/math-verify/.lake/packages` | [TOOLCHAIN_LOCKS.md](TOOLCHAIN_LOCKS.md), `forschung/module.json` |
| Arbeitsweise | kein Lake, kein Netz; der Replay liest die Bibliothekscaches nur | `forschung/replay.py` |
| Rechner | 16 Kerne, 62 GB Arbeitsspeicher; Replay mit `--jobs 6` | – |

## Strikter Replay

```sh
cd /home/error/Dokumente/beweise
python3 -IB forschung/replay.py \
  --bin /home/error/.elan/toolchains/leanprover--lean4---v4.35.0-rc4/bin \
  --packages /home/error/math-verify/.lake/packages \
  --out /home/error/.local/share/lean-pruefung/scratch/replay-voll-N --jobs 6 \
  --belegverzeichnis belege/replay-20261211
```

Je Modul, in Abhängigkeitsreihenfolge: Quelle bytegenau kopieren und mit `-DwarningAsError=true` kompilieren,
jedes Theorem mit elaboriertem Typ und Axiombasis lesen, öffentliche Theoreme mit Nanoda nachrechnen. Vorab drei
Negativkontrollen (eingeschmuggeltes Axiom, `sorry`, Nanoda-Ablehnung). Ausgaben im Zielverzeichnis: `quittung.json`,
`nanoda.json`, `logs/`, `typen/`, `sonden/`, `bau/`, `export/`. Seit dem 11.12.2026 (Lauf 14) besteht ein Tor nur als rot, wenn sein Fehlerbild den in der Modulliste vorgesehenen Erwartungstext enthält (`tore_erwartet`); Tore mit `tore_basis` werden vorher ohne „Warnung gleich Fehler“ gebaut, damit die Kettenglieder sie importieren können (Protokolle `*.basis.log`); Grund und Ziel der Prüfaufbauzeile stehen in der Quittung.

**Übernehmen der Belege:** `quittung.json` nach `forschung/belege/`, `logs/` und `typen/` nach
`forschung/belege/replay-20261211/`. Danach die Werkzeuge ohne `--check` neu laufen lassen (siehe unten), damit
Register, Belegindex und Berichte zur neuen Quittung passen.

**Dauer:** Lauf 9 brauchte 26 Minuten 23 Sekunden (11:37:24 Uhr bis 12:03:47 Uhr UTC) bei unverändertem Bestand,
Lauf 11 (mit den drei Torkontrollen) 26 Minuten 28 Sekunden (13:00:41 Uhr bis 13:27:09 Uhr UTC),
Lauf 12 (40 Gruppen) 33 Minuten 44 Sekunden (22:11:04 Uhr bis 22:44:48 Uhr UTC),
Lauf 13 (keine Ausnahme mehr, 83 Fassungszeilen) 29 Minuten 1 Sekunde (00:13:31 Uhr bis 00:42:32 Uhr UTC am 11.12.2026),
Lauf 14 (Tore aus vorgesehenem Grund, 14 Tore) 36 Minuten 46 Sekunden (07:41:50 Uhr bis 08:18:36 Uhr UTC am 11.12.2026).

Mit `--liste ENTWURF.json` lässt sich eine Modulliste außerhalb des Repos probeweise laufen lassen (zusammen mit `--nur GRUPPE`).
Eine Quittung aus einem Entwurfslauf ist kein Beleg; Belege sind nur Läufe gegen `forschung/module.json`.

## Läufe am 10. Dezember 2026

| Lauf | Anlass | Ergebnis |
|---|---|---|
| 1 | Erster Replay aller Gruppen | 113 Dateien, 14 Gruppen, 108 Module, 1903 Theoreme (950 im Quelltext), 1880 Nanoda, 1 Tor, 1 Ausnahme |
| 2 | Eigene Quellsätze aufgenommen (`eigen/riemann/replay/src`, Portal V2, vier verwandte Beweise) | 17 Gruppen, 175 Module, 2586 Theoreme (1258 im Quelltext), 2444 Nanoda |
| 3 | Sammeldateien der Fassungen v1 bis v11 | 18 Gruppen, 185 Module, 191 Dateien |
| 4 | Zusatztor für das neunte Ziel (`SSZPlateauGate`) | 2 Tore; Zahlen wie Lauf 3 |
| 5–8 | Wiederholungen desselben Bestands am selben Tag | Zahlen wie Lauf 4; die Quittungen sind jeweils durch die spätere ersetzt, die Anlässe der Einzelläufe sind nicht mehr belegt |
| 9 | Korrigiertes Zusatztor (`open SSZPaper.Analytic`); nach der Berechtigungsreparatur | Zahlen wie Lauf 4; das Tor scheitert nur noch am fehlenden Zertifikat |
| 10 | Gruppe `Tor-Kontrollen` (Kontrollen der Torform); `replay.py` mit `--liste` | 18 Gruppen, 185 Module, 2586 Theoreme (1258 im Quelltext), 2444 Nanoda, Basis 4, Tore 4; 12:30:36 bis 12:55:17 UTC (24 min 41 s). Quittung verworfen: Der Schlüssel für den Hash der Modulliste war in `replay.py` falsch geschrieben (`modelliste_sha256`, eigene Änderung vom selben Tag); Register-, Verifikations- und Toolchain-Werkzeug lehnten die Quittung ab |
| 11 | Korrigierter Schlüssel `modulliste_sha256`; sonst derselbe Bestand | Zahlen wie Lauf 10; 13:00:41 bis 13:27:09 UTC (26 min 28 s); alle 194 Modulzeilen inhaltsgleich mit Lauf 10 (`tools/compare_receipt.py`: nur die zwei erwarteten Abweichungen Schlüsselname und Hash des Replay-Werkzeugs) |
| 12 | 21 weitere Gruppen unter `eigen/` und `projekte/` (Arbeitsfassungen, Nachträge, Prüfstücke, je als Modul, Tor oder Ausnahme mit Grund); `replay.py` liest Kommentare und überwacht gleiche Modulnamen in mehreren Gruppen | 40 Gruppen, 386 Modulzeilen, 267 Module, 3165 Theoreme (1539 im Quelltext), 2974 Nanoda, Basis 4, Tore 10, 105 Ausnahmen; 22:11:04 bis 22:44:48 UTC (33 min 44 s). Alle 194 Zeilen des elften Laufs sind unverändert (Status, Satzzahlen, Quellhashes); von 386 Compile- und Diagnoseprotokollen dieser Zeilen unterscheiden sich fünf nur im Namen des Arbeitsverzeichnisses |

Die Läufe 1 bis 4 sind in [CHANGELOG.md](../../CHANGELOG.md) und [docs/ARBEITSSTAND.md](../../docs/ARBEITSSTAND.md)
beschrieben. Nur die Quittung des letzten Laufs liegt im Repo ([belege/quittung.json](../belege/quittung.json)); die
früheren Läufe sind durch ihre dokumentierten Zahlen belegt, nicht durch eine aufbewahrte Quittung.

## Läufe am 11. Dezember 2026

| Lauf | Anlass | Ergebnis |
|---|---|---|
| 13 | Die 105 Ausnahmen des zwölften Laufs erhalten Rollen im Replay-Werkzeug (`fassungen` mit `als` und `gegen`, `vorlagen`, `identisch`, `kontrollen`); 35 nicht kompilierbare oder falsche Dateien als separat versionierte reparierte Fassungen | 40 Gruppen, 386 Modulzeilen (390 Quittungszeilen: zwei Prüfskripte je gegen drei Fassungen), 267 Module, 3165 Theoreme (1539 im Quelltext), 2974 Nanoda, Basis 4, Tore 13, Fassungen 83, Vorlagen 20, Doppelgaben 2, Prüfaufbau 1, Ausnahmen 0; 00:13:31 bis 00:42:32 UTC (29 min 1 s). Verglichen mit dem zwölften Lauf (`JE_MODUL`-Felder von `tools/compare_receipt.py`): die 281 gemeinsamen Zeilen, die schon am 10.12. keine Ausnahme waren, sind inhaltsgleich (0 Abweichungen); alle 556 Compile- und Diagnoseprotokolle des zwölften Laufs unterscheiden sich höchstens im Namen des Arbeitsverzeichnisses |
| 14 | `replay.py` prüft jedes Tor gegen den vorgesehenen Erwartungstext (`tore_erwartet`), baut die Negativbasis der Abnahmekette nachsichtig (`tore_basis`: `DirtyBase`, `Indirect`) und schreibt Grund und Ziel der Prüfaufbauzeile in die Quittung; der rote Stummel `ClosureEvaluatorSoundness.red.lean` kommt als Tor in die Liste; das Belegverzeichnis heißt jetzt `replay-20261211` | 40 Gruppen, 387 Modulzeilen (391 Quittungszeilen), 267 Module, 3165 Theoreme (1539 im Quelltext), 2974 Nanoda, Basis 4, Tore 14, Fassungen 83, Vorlagen 20, Doppelgaben 2, Prüfaufbau 1, Ausnahmen 0, 0 fehlgeschlagen; 07:41:50 bis 08:18:36 UTC (36 min 46 s). Verglichen mit dem dreizehnten Lauf (`tools/compare_receipt.py`): 388 von 390 gemeinsamen Zeilen inhaltsgleich; Abweichungen nur bei `Indirect` (jetzt Volldiagnose gegen die Negativbasis, 2 Theoreme) und der Prüfaufbauzeile (Grund und Ziel jetzt in der Quittung); eine neue Zeile. Alle 14 Tore sind mit ihrem vorgesehenen Fehlerbild rot: `DirtyBase` und der Stummel an `declaration uses `sorry``, `Indirect` über die Axiome `privateOracle` und `sorryAx`, `RejectOracle` an `disallowed dependencies of oracleUse: [privateOracle]`, `RejectSorry` an `disallowed dependencies of indirect: [sorryAx]` |

## Was sich nur auf diesem Rechner wiederholen lässt

- **Quellen außerhalb des Repos.** Inventur ([COMPLETE_SOURCE_INVENTORY.md](COMPLETE_SOURCE_INVENTORY.md)),
  Fassungsabgleich (`tools/verify_versions.py`), Textgrundlagen der Manuskripte (pdftotext im Arbeitsbereich) und
  damit der ganze Abdeckungsaudit (`tools/check_coverage.py`) lesen unter `/home/error/Dokumente/…`. In einem frischen
  Klon prüft `verify_versions.py --check` Repo-Seite, Zählung und Aufbau der Abgleichsdatei, nicht aber, ob eine Datei wirklich am genannten Ort liegt (das nennt die Schlusszeile); `check_coverage.py --check` prüft Zitate nur, wenn die
  Textgrundlage vorhanden ist.
- **Bestände, die nobody lesen kann.** Zwei Ordner unter `/home/error/physics` und Teile von `/mnt/data` sind für
  `error` unlesbar ([BERECHTIGUNGEN.md](../../docs/BERECHTIGUNGEN.md)); sie sind nicht untersucht.
- **Bauausgaben.** Die Beweisversuche der Einzeldossiers (`dossiers/beweisversuche/`) und die Kontrollen der Torform
  werden gegen die Bauausgaben eines abgeschlossenen Replays kompiliert; das geht nur nach einem Lauf auf demselben
  Rechner. Jeder Beweisversuch führt sein Protokoll `<Modul>.compile.log` mit dem Hash der übersetzten Datei (`QUELLE`),
  den Ständen der mitgebauten Mitmodule (`MITMODUL`) und dem Endecode (`ENDE`); `build_research_register.py --check`
  weist Protokolle ab, die nicht zum Stand der Dateien passen, und prüft jeden übersetzten Versuch auf sein Axiom: kein
  `sorryAx`, nur die drei erlaubten Axiome, jeder Satz mit Axiomzeile. Nach einer Unterbrechung von Arbeitern am 10.12.2026
  (Modellkontingent, 14:29 UTC) hat die Koordination die Protokolle der Dossiers T03 und T05 bis T09 in zwei Runden neu
  übersetzt: 38 Dateien, 27 mit Endecode 0, 11 gescheitert.

## Prüfungen und ihre Wiederholung

| Prüfung | Befehl | Was sie zeigt |
|---|---|---|
| Release-Tor | `python3 -IB tools/check_release.py` | Berechtigungs-Vorprüfung (nur wo Forschungsbestände liegen), Manifest, 22 Teilprüfungen; auf diesem Rechner rot wegen der Vorprüfung (zwei Ordner unter `physics`) |
| Release-Tor ohne örtliche Bestände (Nachstellung des Runners) | `bash tools/simulate_runner.sh <Repo> <Zielordner außerhalb von /home> --commit=<Hash>` (frischer Klon; `unshare -r -m` verdeckt `/home` mit einem tmpfs; dann Release-Tor und Gegenproben wie im Workflow) | Was das Tor auf dem Runner wirklich prüft: 21 von 22 Teilprüfungen; Zitate, Originalregister, Toolchain-Hashes und die Ortsangaben des Fassungsabgleichs werden dort nicht nachgeprüft, und die Schlusszeile sagt es |
| Einheiten des Archivs | `python3 -IB -m unittest discover -s tests` | 115 Gegenproben (eine auf diesem Rechner übergangen): Ablehnung fehlerhafter Dateisätze und Quittungen, Prüflauf jedes Erzeugers, Aufbau des Fassungsabgleichs (Register, Abdeckung, Schema, Verifikationsbericht, Rechte-Skript), Zahlen der README gegen Quittung und Modulliste |
| Strikter Replay aus frischem Klon | siehe [docs/REPRODUZIEREN.md](../../docs/REPRODUZIEREN.md) | `compare_receipt.py` vergleicht die neue Quittung mit der archivierten |
| Inventur | `python3 -IB tools/build_source_inventory.py --check` | Vollständige Quelleninventur, unverändert |
| Abdeckung | `python3 -IB tools/check_coverage.py --check` | Jede Aussage gegen Textgrundlage und Typprotokoll |
| Verifikation und Zählung | `python3 -IB tools/build_verification.py --check` | Kernel- und Nanoda-Status je Deklaration; Zählungen |
| Ziele | (in `build_verification.py`) | Status der neun analytischen Ziele aus den Torprotokollen |
| Pfade ohne strengen Beleg | `python3 -IB tools/classify_unverified.py --check` | 469 Pfade: 398 streng, 71 nicht (15 bewusst rote Tore, 55 Vorlagen, 1 Prüfaufbau) |
| Originalarbeiten | `python3 -IB tools/register_originals.py --check` | 21 genannte Titel, 24 Dateien |
| Toolchain | `python3 -IB tools/build_toolchain_locks.py --check` | Hashes und Revisionen gegen Quittung und Rechner |
| Korrekturen | `python3 -IB tools/build_correction_register.py --check` | Korrekturen aus drei Quellen mit Belegen |
| Replay aus frischem Klon (CI) | GitHub-Aktion `lean-replay.yml` | mit Erfolg belegt für `173745e`, `1fb189c`, `4415737`, `957f378` und `09ec756` (Lauf 48642669067 auf `main`, beendet 21:32 UTC; Lauf 48642663077 auf dem Forschungszweig, beendet 21:35 UTC); die Läufe für `eed68f4` wurden beim nächsten Push abgebrochen; die Läufe für `433881e` (48653564650 auf `main`, 48653561400 auf dem Forschungszweig, 21:38 UTC angestoßen) brachen beim Push der Korrektur ab, bevor sie endeten (gleicher Lean-Bestand und gleiche Modulliste wie `09ec756`); danach mit Erfolg: `e52942b` (00:15:25 und 00:24:11 UTC am 11.12.2026) und `530b541` (08:24:47 und 08:12:59 UTC am 11.12.2026) |

## Nicht ausgeführt

- Das Release-Tor war auf dem Runner seit dem Push `eed68f4` (20:08 UTC) rot (drei Teilprüfungen setzen örtliche Bestände voraus; behoben, siehe [CHANGELOG](../../CHANGELOG.md)) und ist für `09ec756` (20:40 UTC auf beiden Zweigen) wieder grün; der strikte Replay aus dem Klon für `09ec756` ist auf beiden Zweigen mit Erfolg beendet (21:32 und 21:35 UTC). Jeder neue Push bricht die laufenden Replay-Läufe ab: Vor einem Push ist abzuwarten, bis der Replay des zuletzt veröffentlichten Stands beendet ist, sonst gibt es für keinen Stand des Abends einen Replay aus dem Klon.
- Der Push `433881e` (21:38 UTC) machte den Schritt „Gegenproben“ des Release-Tor-Workflows auf dem Runner rot (drei Fälle von `tests/test_check_modes.py` setzten örtliche Bestände voraus; das Tor selbst bestand; behoben, siehe [CHANGELOG](../../CHANGELOG.md)). Seitdem stellt `tools/simulate_runner.sh` den Runner vor jedem Push nach.
- Der letzte mit Erfolg belegte frische Klon ist `530b541` (386 Modulzeilen in 40 Gruppen, keine Ausnahme): Release-Tor-Workflow grün auf `main` (Lauf 48736525174, beendet 07:29:08 UTC am 11.12.2026) und auf dem Forschungszweig (Lauf 48736522753, 07:29:14 UTC); der strikte Replay aus dem Klon ist auf `main` (Lauf 48736525204, beendet 08:24:47 UTC) und auf dem Forschungszweig (Lauf 48736523111, beendet 08:12:59 UTC) mit Erfolg beendet. Davor: `e52942b` (386 Modulzeilen in 40 Gruppen, 105 Ausnahmen): Release-Tor-Workflow grün auf `main` (Lauf 48673365526) und auf dem Forschungszweig (Lauf 48673363861); der strikte Replay aus dem Klon ist auf `main` (Lauf 48673365681, beendet 00:15:25 UTC am 11.12.2026) und auf dem Forschungszweig (Lauf 48673364005, beendet 00:24:11 UTC) mit Erfolg beendet. Davor: `8c1e12c` (194 Modulzeilen in 19 Gruppen): Release-Tor-Workflow grün auf `main` (Lauf 48657654653, beendet 22:01:37 UTC am 10.12.2026) und auf dem Forschungszweig (Lauf 48657650464, beendet 22:02:00 UTC); strikter Replay aus dem Klon auf `main` (Lauf 48657654567, beendet 22:41:21 UTC) und auf dem Forschungszweig (Lauf 48657650452, beendet 22:55:12 UTC). Ein früherer Satz hier („letzter belegter frischer Klon ist `173745e`“) war veraltet und ist berichtigt.
- Die 105 in der Modulliste ausgeschlossenen Dateien sind seit Lauf 13 keine Ausnahmen mehr (Rollen und Zahlen in der Tabelle oben und im [Prüfstand](../PRUEFSTAND.md)). Nicht kompiliert werden weiterhin die 20 Vorlagen und die 35 Originale der reparierten Fassungen; sie sind über die Herkunftsliste an die streng geprüfte Fassung gebunden. Die am 10.12.2026 noch ohne Laufzeile geführte Datei `eigen/ssz-verwandt/abschluss-und-kondition/4a046a89dadb/ClosureEvaluatorSoundness.red.lean` ist seit Lauf 14 ein bewusst rotes Tor.
- Die numerischen Läufe stehen im eigenen [Numerik-Reproduktionsbericht](NUMERICAL_REPRODUCTION_REPORT.md): 30 von 32 Skripten
  am 10.12.2026 ausgeführt, Belege unter `forschung/belege/numerik-20261210/`. Der dort vermerkte Abbruch von `replay.py` nach
  900 Sekunden betraf den Lauf des Numerik-Auditoren unter seiner Zeitgrenze; die vollständigen Läufe stehen in der Tabelle oben.
- Keine zweite Rechte-Reparatur für `/home/error/physics`; kein Zugriff auf `/mnt/data`.
