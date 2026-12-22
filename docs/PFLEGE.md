# Weitere Beweise und Widerlegungen einpflegen

Das Archiv ist im Aufbau. Fortschritt wird als zusätzlicher überprüfter Beleg dokumentiert, nicht durch Umbenennung eines offenen Knotens. Ein Nachtrag kann ein Beweis, ein Gegenbeispiel, eine eingeschränkte Version, ein Fehllauf oder eine präzisierte offene Verpflichtung sein. Die alten Fassungen und ihre damaligen Prüfaussagen bleiben nachvollziehbar.

## Einen Nachtrag vorbereiten

1. **Aussage zuerst.** Exakten Lean-Satz oder analytischen Claim, Definitionen, Gebiet, explizite Annahmen und das zu beweisende Ziel festlegen. Bei Physik mathematische Modellidentität, Bindung an die konkrete Wirkung und Bezug zu Messungen getrennt beschreiben. RH- und SSZ-Arbeit nicht vermengen.
2. **Herkunft sichern.** Quelle, Dateiname, SHA-256, maßgeblichen Commit oder Archivstand, Autorenrollen und Lizenz angeben. Ein Dateidatum oder Git-Label ist kein Beleg persönlicher Urheberschaft. Fremdmaterial erhält seinen Originalhinweis; ohne nachgewiesene Weiterverbreitungsrechte nur Fundstelle oder Digest führen.
3. **Belege beilegen.** Für eine Lean-Aussage den exakten elaborierten Typ und die transitive Axiombasis festhalten. Quellhash, Toolchain, Bibliothekspins, Rohlog und Laufkontext zusammen speichern. Ein **Modulbuild** und ein **Audit der Theoreme** sind unterschiedliche Ergebnisse. Keine vorhandene Axiomabfrage auf einen nur namensgleichen Satz übertragen.
4. **Eine Widerlegung genau fassen.** Welche behauptete Implikation oder Ungleichung scheitert, welches Gegenbeispiel erfüllt ihre Voraussetzungen und auf welchem Gebiet? Bei Intervallbelegen die ganze für den Schluss verwendete Domäne, strikte Schranken und Restabschätzungen angeben. Ein fehlerhaftes Lean-Skript ist kein Gegenbeispiel. Ein bewusst falscher Test mit `sorry` bleibt eine Kontrolle.
5. **Status nur bei erfüllter Bedingung ändern.** Ein bedingter Consumer beweist den eigenen Satztyp, schließt aber nicht den offenen Produzenten. Kein Nachtrag nennt eine mathematische Endaussage abgeschlossen, weil alle Archivchecks grün sind. Bei Änderungen des RH-Ziels ist der [Forschungsgraph](../quellen/riemann-forschung/PROOF_GRAPH.json) als historischer Quellstand zu behandeln; ein neuer Expertenstand braucht einen eigenen Nachtrag statt stiller Umschreibung.

## Abgeleitete Doku neu erzeugen

```sh
python3 -IB tools/build_evidence_index.py
python3 -IB tools/build_contributions.py
python3 -IB tools/build_catalogue.py
python3 -IB tools/build_mathverify_catalogue.py
python3 -IB tools/build_rh_roadmap.py
python3 -IB tools/build_ssz_index.py
python3 -IB tools/build_ssz_related_index.py
python3 -IB tools/build_research_register.py
python3 -IB tools/check_scientific_integrity.py
python3 -IB tools/compare_statements.py
python3 -IB tools/verify_versions.py   # nur vor Ort: braucht die Ordner ausserhalb des Repos
python3 -IB tools/verify_mathverify.py --require-replay   # Prüfer: schreiben nichts
python3 -IB tools/verify_ssz.py
python3 -IB tools/verify_ssz_related.py
python3 -IB tools/verify_archive.py
python3 -IB tools/build_source_inventory.py --check   # schreiben nur vor Ort und nur mit --voll, siehe unten
python3 -IB tools/check_coverage.py     # nur wo die Textgrundlagen liegen; sonst --check (siehe REPRODUCTION.md)
python3 -IB tools/build_verification.py
python3 -IB tools/classify_unverified.py
python3 -IB tools/register_originals.py   # nur vor Ort: braucht die Originaldateien
python3 -IB tools/build_toolchain_locks.py
python3 -IB tools/build_correction_register.py
python3 -IB tools/build_version_graph.py
python3 -IB tools/build_manifest.py      # zuletzt, aus dem beabsichtigten Dateisatz
```

Die vollständige Liste der Erzeuger mit ihrem `--check` ist `TEILPRUEFUNGEN` in `tools/check_release.py`. Ein Test hält
fest, dass diese Seite jedes Werkzeug der Liste nennt. Die Quelleninventur `tools/build_source_inventory.py --voll
VERZEICHNIS` wird nur vor Ort geschrieben (und braucht die Bestände außerhalb des Repos); sonst ist sie nur zu prüfen:
`python3 -IB tools/build_source_inventory.py --check`.

Nur prüfen und nichts schreiben die Prüfer: `tools/verify_mathverify.py --require-replay`, `tools/verify_ssz.py`,
`tools/verify_ssz_related.py`, `tools/check_scientific_integrity.py` und `tools/verify_archive.py` (Quittungen, Rohbelege, Importmengen, Axiomzeilen, Register
und Links gegen die festgehaltenen Hashes) und `tools/check_release.py` als Ganzes (Manifest, Prüfer, alle `--check`,
auf diesem Rechner zusätzlich die Berechtigungs-Vorprüfung). Was das Tor auf einem Rechner ohne örtliche Bestände nicht
prüfen kann, sagt seine Schlusszeile ([REPRODUCTION.md](../forschung/abdeckung/REPRODUCTION.md)).

Das Forschungsregister `forschung/REGISTER.md` und das Satzregister `forschung/SATZREGISTER.md` werden aus der Replay-Quittung `forschung/belege/quittung.json`, der Modulliste `forschung/module.json` und den Rohbelegen erzeugt. Ihr `--check` vergleicht zusätzlich die Quellhashes, die Rohbelege gegen die Quittung, die Herkunftsliste `forschung/belege/herkunft-20261210.json`, die aufgelösten Axiom-Abfragen und die Zählung im Prüfstand.

## Rollen, Tore, Ausnahmen und Korrekturen im Replay

- **Jede Lean-Datei unter `forschung/` und unter den Quellwurzeln der Modulliste (z. B. `eigen/riemann/replay/src`) ist in `module.json` geführt.** Eine nicht geführte Datei ist ein unregisterierter Beweis und wird vom Register-Tor abgewiesen.
- **Ein Tor (`tore`) bleibt rot.** Es steht für eine offene Verpflichtung mit dem ursprünglichen Zieltyp. Der Replay verlangt sein Scheitern und bricht ab, wenn es grün wird; wird es bewiesen, ist es als Nachtrag mit Satz, Typ und Axiombasis umzuwidmen, nicht einfach umzubenennen.
- **Eine Ausnahme (`ausgenommen`) braucht einen Grund in der Liste** und wird nicht kompiliert. Ein absichtlich unvollständiges Prüfziel (`sorry`, Gegenprobe) zählt nicht als Beweis.
- **Modulnamen und Abfragen.** `#print axioms` zählt nur außerhalb von Kommentaren. Führen mehrere Gruppen denselben Modulnamen (sie teilen sich das Bauziel `bau/<Name>.olean`), darf ihn kein Modul importieren, und diese Module laufen nacheinander; mit Importeur bricht der Lauf ab. Ein Import, dessen Name mehrere fremde bauende Zeilen trägt, bricht den Lauf ebenfalls ab. Derzeit ist `Audit` (SSZ-Core und SSZ-V16) der einzige gleich geführte Name; `tests/test_replay_quelltext.py` bindet das an Liste und Quittung.
- **Fortschritt als Nachtrag:** Ein fehlerhafter Satz wird nicht still umgeschrieben. Entweder ist nur das Beweisinnere korrigiert (Art `Beweis`), oder die Änderung ist in `korrekturen` je Modul mit Art (`Aussage`, `Deklaration`, `Sonde`) und Begründung festgehalten und steht dadurch im Register. Eine falsche Aussage wird widerlegt und ersetzt, nicht abgeschwächt.
- **Herkunft:** Zu jeder korrigierten Quelle steht die Vorlage mit SHA-256 in der Herkunftsliste. Die Vorlage selbst liegt unverändert im Repo (`quellen/ssz-vorlagen/`, bei Mathverify `projekte/mathverify/`); das Register-Tor prüft ihren Hash.
- **Aussagen abgleichen:** `python3 -IB tools/compare_statements.py` vergleicht Name, Sorte und Aussagetext jeder Deklaration (bei Definitionen den Rumpf) zwischen Vorlage und Fassung und schreibt `forschung/belege/aussagen-abgleich-20261210.json`. Sein `--check` ist Teil des Release-Tors und schlägt an, wenn eine Aussage abweicht, obwohl das Modul als reine Beweiskorrektur geführt wird, oder wenn Deklarationen verschwinden, ohne dass eine Aussage-Korrektur vermerkt ist. Die Originaldateien unter `eigen/` und `projekte/` bleiben dabei unverändert; Korrekturen liegen als Overlay in `forschung/`.
- **Historische Fassungen außerhalb des Repos.** `python3 -IB tools/verify_versions.py --check` prüft [ABGLEICH.json](../quellen/ssz-vorlagen/fassungen-v1-bis-v11/ABGLEICH.json) für den Bestand vom 10.12.2026. Zu den 285 Vorkommen in 24 Ordnern gehören 57 verschiedene Dateien. 21 sind strikte Quellen, zu 36 Vorlagen gibt es eine geprüfte Korrekturfassung. Ein frischer Klon prüft die Repo-Dateien, die Zuordnung und die Zählung. Auf dem Ursprungsrechner prüft das Werkzeug auch die Ortsangaben. Ohne `--check` schreibt es den Abgleich neu.
- **Später entpackte ZIP-Dateien.** Unter `lean/` prüft dasselbe Werkzeug die Zusatzordner `m0-pruefung` (16 Lean-Dateien) und `m1` (1.471) aus `11.12.2026.zip` sowie `quellen` (190) aus `quellen.zip` separat. Der Vergleichswert pro Ordner ist SHA-256 über die nach relativem POSIX-Pfad sortierten UTF-8-Zeilen `Pfad + NUL + SHA-256(Dateibytes) in Kleinbuchstaben + LF`. Der Pfad beginnt mit dem jeweiligen Zusatzordner. Die Werte stammen aus den ZIP-Mitgliedern. Bei abweichendem Pfad, Inhalt oder Bestand bricht die Prüfung ab. Die Ausgabe `SUPPLEMENT_INTEGRITY_OK` bestätigt die Dateiintegrität. Die zusätzlichen Vorkommen erhöhen keine Beweiszahl.
- **Drei Schichten je Modul:** strenger Compile, Volldiagnose jedes Theorems (elaborierter Typ, transitive Axiome), Nanoda. Erst das Zusammenspiel trägt den Status `STRENG_NANODA`; ein Modulbuild allein ist kein Audit.

Diese Befehle ändern ausschließlich die von den Generatoren verantworteten Indexdateien und Seiten. Individuelle fachliche Einordnungen zu eigenen Modulen stehen in `docs/module-einordnung.tsv`, nicht in den generierten Markdown-Dateien. Die Ablage `quellen/` enthält bewusst unveränderte Dokumente, die auf ihren Ursprungskontext verweisen können. Der [RH-Forschungsindex](RH-FORSCHUNGSINDEX.md) löst eindeutige Querverweise für dieses Archiv auf, ohne vertrauliche oder nicht freigegebene Arbeitsunterlagen zu kopieren.

## Vor dem Push prüfen

- Laufumfang und Prüfnachweis vergleichen; ein vollständiger RH-Replay muss alle vorgesehenen Quellen und die Negativkontrolle enthalten. Ein Einzellauf bleibt ein Einzellauf. Lange Lean-Läufe sind separat im [Reproduktionsleitfaden](REPRODUZIEREN.md) beschrieben.
- Manifest zuletzt aus dem beabsichtigten Dateisatz erzeugen (nicht aus einem halbfertigen Arbeitsbaum), danach mit dem tatsächlichen Satz und den Dateibytes vergleichen. `python3 -IB tools/check_release.py` führt alle statischen Prüfungen aus, ohne Netzwerk und ohne neuen Lean-Build. Ausgaben neuer Läufe außerhalb der geprüften Arbeitskopie oder im ignorierten `.audit/`-Verzeichnis ablegen. Schreibender Manifestgenerator: `python3 -IB tools/build_manifest.py` (dieselben Ausschlüsse wie der Prüfer, Read-back über `verify_manifest`).
- `python3 -IB -m unittest discover -s tests -v` prüft die Ablehnung fehlerhafter Dateisätze und Quittungen. Misslingt die Gegenprobe, ist das Prüfsystem noch nicht abgenommen.
- **Vor jedem Push die CI nachstellen**, ohne Ausnahme und auch nach Änderungen nur an Tests oder Dokumentation: `bash tools/simulate_runner.sh <Repo> <Zielordner außerhalb von /home> --commit=<Hash>` klont frisch, verdeckt `/home` mit einem tmpfs (keine örtlichen Bestände, kein Heimatverzeichnis – wie der Runner) und lässt Release-Tor und Gegenproben laufen wie im Workflow. Der Snapshot der laufenden Arbeit führt das mit dem fertigen Commit selbst aus. Der Runner hat Python 3.12; weicht die örtliche Version ab, ist das eine Grenze der Nachstellung. Anlass am 10.12.2026: Der Push `433881e` war im Schritt „Gegenproben“ rot, weil die Nachstellung ausgelassen wurde.
- Die Auswahl auf der [Beitragsseite](BEITRAEGE.md) wird in `register/eigene-beitraege.json` gepflegt. Pro Beispiel Aussage, Grenze und exakten Satz oder Intervallbeleg nennen. `build_contributions.py --check` prüft Zuordnung und Beleg, nicht die Qualität der fachlichen Zusammenfassung.
- Keine Tokens, Caches oder nicht freigegebenen lokalen Dateien mitarchivieren. Bei einer öffentlichen Veröffentlichung auch frühere erreichbare Commits und serverseitige Inhalte prüfen. Sichtbarkeit, exakten Commit und Dateibaum nach dem Push zurücklesen. Eine Signatur für ein numerisches oder formales Resultat ist davon unabhängig.
