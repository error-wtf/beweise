# Reproduktion und Nachweise

## Archiv- und Dokumentationsprüfungen

Aus dem Repo-Wurzelverzeichnis mit Python ≥3.11:

```sh
python3 -IB tools/check_release.py
```

Die Prüfung verlangt vollständige Manifestabdeckung und identische Dateibytes, vergleicht generierte Übersichten mit ihren Eingaben und prüft die gespeicherten Laufbelege. Der Befehl startet weder Lean noch FLINT und greift nicht aufs Netzwerk zu. Mit `--local-history` wird zusätzlich der nicht getrackte Inhaltsspeicher in `.audit/altbestand/` geprüft; diese Option ist nicht für einen frischen GitHub-Klon gedacht. Die [Pflegeanleitung](PFLEGE.md) beschreibt die Gegenproben und die Regeneration.

## Eigener RH-Quellsatz

Lean `v4.35.0-rc4`; Mathlib `2da3ab0a20dc0c66f56a557e37df39f7d36cb953` sowie transitive Pins in [lake-manifest.json](../eigen/riemann/replay/lake-manifest.json). Der Repo-Quellsatz baut auf einem frischen, temporären Verzeichnis auf; `LEAN_PATH` enthält nur dieses und die gepinnten Bibliotheks-Caches. Er setzt nicht voraus, dass irgendein eigenes `.olean` vorhanden ist.

Um einen verfügbaren Cache zu benutzen:

```sh
python3 -IB tools/replay_rh.py --packages /pfad/zur/.lake/packages --out .audit/replay-nachweis
```

Die Checkouts müssen auf genau den manifestierten Git-Revisionen stehen und die `.olean`-Caches bereits enthalten. Neues Setup: unter `eigen/riemann/replay` das gepinnte `elan`-Toolchain installieren (genaue Version aus `lean-toolchain`) und `lake exe cache get` versuchen. Bringt ein eigenes `lake update` andere Commit-IDs hinein, bricht der Prüfpfad ab. Ein vorhandener Biblio-Cache ist kein Nachweis eines Bibliotheks-Builds aus dem Quelltext. Für die verwendete Lean-Binärdatei lässt sich `--lean /pfad/zu/lean` explizit setzen. Das Ziel von `--out` darf noch nicht existieren.

Der Replay baut jede vorgesehene Datei separat mit `-DwarningAsError=true`, verlangt `.olean`-Erzeugung und liest die expliziten Axiomabfragen aus. Er akzeptiert nur `propext`, `Classical.choice` und `Quot.sound` und prüft eigens, ob ein über einen Zwischensatz eingeschleustes Axiom enthalten ist. Prüfkommandos ohne ausgegebene Axiome sind separat zu zählen. Die Prüfläufe erfassen nicht automatisch jedes durch Lean generierte Lemma und sind kein unabhängiger Kernel. Die Aussage und ihre mathematische Rolle bleiben separat zu beurteilen.

### Ausgeführte Läufe (03.12.2026)

- [Frischer vollständiger RH-Replay](../evidence/replay-rh/receipt.json): **53 Module**, **151 ausgewertete Axiomabfragen**; Status `negative_control_pass: true`. Die [Negativkontrolle](../evidence/replay-rh/ArchiveAxiomControl.log) meldet `archiveContamination` am Endsatz, obwohl dessen Beweis nur den Zwischensatz verwendet. Die Zahl der Axiomabfragen ist keine allgemeine Anzahl unabhängiger mathematischer Sätze.
- [Separater PrimeCompensator-Lauf](../evidence/replay-prime/receipt.json): `--only PrimeCompensator`, 1 Modul und 6 Axiomabfragen; zu diesem Ziel gehören keine lokalen Importe. `--only MODULE` ist wiederholbar; lokale Importe werden automatisch einbezogen.
- [Historischer RH-Replay vom 02.12.2026](../evidence/rh-20261202/receipt.json): 52 quellenidentische Module und 145 Axiomabfragen; der Rohbeleg wurde nur dort zugeordnet, wo Name, Quell- und Loghash übereinstimmen. [Strukturierte Deklarationssicht](../evidence/rh-20261202/declarations.json) für eine ältere Auswahl zusätzlich erhalten.
- [Modellkritik](../evidence/model-review/receipt.json): `NOT_REVIEWED`. Das isolierte lokale CPU-Modell antwortete vor dem Prefill-Timeout nicht; kein separater Modellbefund und kein Cloud-Versand. Die tatsächlichen Lean-Prüfungen und der Quellvergleich sind davon unabhängig.

Andere Fassungen, der SSZ-Arbeitsbestand und bewusst unvollständige Proben sind durch diese Läufe nicht automatisch mitgeprüft.

## SSZ-Portal V2

Der [SSZ-Nachweis](../evidence/ssz-portal-v2/receipt.json) ist ein eigener, netzloser Lauf. Er benutzt Lean 4.35.0-rc4 und die im Mathverify-Manifest gepinnten Bibliotheks-Oleans. Eigene Module werden frisch gebaut; ein fremder Katalog, Portaltext oder zuvor erzeugtes lokales `.olean` ist kein Eingabebeweis. Der erste Anlauf scheiterte am Mount-Pfad der Sandbox; der [Fehllauf](../evidence/ssz-portal-v2/attempt-01-bwrap.log) bleibt erhalten.

```sh
python3 -IB tools/replay_ssz_portal.py \
  --packages /pfad/zur/.lake/packages \
  --lean /pfad/zum/toolchain/bin/lean --out .audit/ssz-portal-v2
```

`--through HermiteBridgeExact` prüft nur das erste Modul. Ein solcher Teillauf ist kein Ersatz für die volle Quittung. Das Werkzeug vergleicht Quellhash und transitive Axiome der aufgezeichneten Deklarationen. Der Archivcheck verlangt den vollständigen Modulsatz und die beiden Nahtkontrollen. Die [Oktober-Protokolle](SSZ.md) werden dadurch nicht unter neuer Toolchain wiederholt.

## Numerische Gegenprobe und Beweisgrenze

Der [Green-Zeuge](GREEN-GEGENBEISPIEL.md) hat ein getrenntes Originalpaket und eine reproduzierte Quittung. Die numerische Wiederholung ist nicht Teil des statischen Archivchecks und kein zusätzlicher Lean-Lauf. Die [Leseführung](LESEWEGE.md) trennt diese Arten von Evidenz vom bedingten RH-Consumer und von Modellidentitäten.

Die [historischen Kontrollen](RH-KONTROLLEN.md) wurden als Originalausgaben übernommen, nicht neu ausgeführt. Eine separate lokale Modellkritik der neuen Leseführung kam wegen eines CPU-Decodier-Timeouts ebenfalls nicht zustande (`NOT_REVIEWED`); dafür wurde nichts an einen Cloud-Dienst übertragen.

## Forschungszweig `forschung/` (Primzahlinversion, Traversal & innere Segmentierung)

Die sechsundzwanzig Module des Forschungszweigs (13 RH unter `forschung/riemann/prim-inversion/` und 13 SSZ unter `forschung/ssz/traversal-uhr/`, insgesamt 144 exportierte Deklarationen) werden mit `python3 forschung/replay.py --bin TOOLCHAIN/bin --packages MATHLIB_PROJEKT/.lake/packages --out NEUES_VERZEICHNIS` einzeln gegen die gepinnten Mathlib-Oleans kompiliert, per `leanexport` exportiert und mit Nanoda geprüft; die Quittung `forschung/belege/nanoda.json` ist die Quelle des Registers [forschung/REGISTER.md](../forschung/REGISTER.md). `python3 -IB tools/build_research_register.py --check` (Teil des Release-Tors) vergleicht Quittung, Modullisten, Quellhashes und die Zählung im [Prüfstand](../forschung/PRUEFSTAND.md); es baut kein Lean. Die endlichen und symbolischen Kontrollskripte beider Linien stehen neben den Modulen, ihre Ausgaben im [Kontrollprotokoll](../forschung/belege/kontrollen.txt). Stand, Grenzen und dokumentierte Korrekturen: [Prüfstand](../forschung/PRUEFSTAND.md) sowie [Innere Segmentierung](../forschung/ssz/traversal-uhr/INNERE_SEGMENTIERUNG.md).

## Alpöge / Sernau

[Bezugsweg, Index und fünf Einzelsätze](ALPOEGE.md). Für den lizenzierten Quellstand gelten die Befehle in den unveränderten upstream READMEs. Das externe Projekt benutzt Lean `v4.35.0` und seinen eigenen Mathlib-Pin. Externe Comparator- und Kernel-Logs werden als fremde Ergebnisse zitiert und sind nicht als hiesiger Wiederholungslauf deklariert.

Alpöges Originaldateien werden nicht vom Archivprüfer ausgeführt. Eine eigene Prüfung nicht vertrauenswürdiger Lean-Quellen gehört in eine isolierte Umgebung mit gepinnten Bibliotheken, ohne Zugangsdaten und ohne Netz für den Build.
