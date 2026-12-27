# Reproduktion und Nachweise

Vor jedem Prüflauf gelten die [verbindlichen Integritätsprinzipien](SCIENTIFIC_INTEGRITY.md). Eingaben und Akzeptanzkriterien werden vorab eingefroren; die Regeneration erfolgt aus versionierten Quellen in einem frischen Ausgabeverzeichnis. Koordinatoren-Läufe, Subagenten und externe Drittprüfungen werden nicht gleichgesetzt.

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

## Forschungszweig `forschung/` und strikter Replay aller Gruppen (Nachtrag 10.12.2026)

Die Modulliste [forschung/module.json](../forschung/module.json) führt, welche Lean-Dateien zu welcher Gruppe gehören und in welcher Rolle: `forschung` und `nachtrag` werden gezählt, `basis` ist eine Abhängigkeit, `tore` muss rot bleiben, `ausgenommen` wird mit Begründung nicht kompiliert. Die Liste enthält die Quellordnungen (spätere Quellen überschreiben frühere, so liegt ein Korrektur-Overlay über einem unveränderten Schnappschuss), die Korrekturen je Modul und die Gründe für Tore und Ausnahmen. Seit den weiteren Läufen vom 10.12.2026 gehören auch drei eigene Quellsätze dazu: `eigen/riemann/replay/src` (53 Dateien), `eigen/ssz/ergaenzungen/portal-v2` (10) und vier Dateien unter `eigen/ssz-verwandt`, dazu die zehn Sammeldateien der Fassungen v1 bis v11 (Gruppe `SSZ-Fassungen`); das Register-Tor überwacht jeden dieser Quellordner. Der volle Lauf dauert lokal mit sechs parallelen Jobs rund 25 Minuten, den größten Anteil hat Nanoda bei den RH-Modulen. Der Replay liest nur diese Liste:

```sh
python3 -IB forschung/replay.py --bin /pfad/zur/toolchain/bin \
  --packages /pfad/zu/mathlib-projekt/.lake/packages --out NEUES_VERZEICHNIS \
  --belegverzeichnis belege/replay-JJJJMMTT
```

Je Modul, in Abhängigkeitsreihenfolge, drei Schichten: (1) bytegenaues Kopieren der Quelle und Kompilieren mit `-DwarningAsError=true`, ein `.olean` muss entstehen – `sorry` ist in Lean nur eine Warnung und wird dadurch rot. (2) Volldiagnose: jedes im Modul deklarierte Theorem wird mit elaboriertem Typ und transitiver Axiombasis (`Lean.collectAxioms`) gelesen; zugelassen sind nur `propext`, `Classical.choice` und `Quot.sound`, deklarierte Axiome sind verboten. (3) Nanoda: alle öffentlichen Theoreme werden exportiert (`leanexport`) und von `nanoda_bin` mit `unpermitted_axiom_hard_error` nachgerechnet. Vorab drei Negativkontrollen: ein hinter einem Zwischensatz verstecktes Axiom muss sichtbar werden, ein `sorry` muss rot sein, Nanoda muss ein Axiom ablehnen. Der Export kann sehr groß werden (ein Modul mit 13 Sätzen: 68 MB) und wird nach der Prüfung gelöscht; in der Quittung stehen nur Prüfsumme und Größe.

Seit dem 10.12.2026 (Abend) liest das Werkzeug den Quelltext kommentarbewusst (`#print axioms` zählt nur außerhalb von Kommentaren) und verweigert gleiche Modulnamen mit Importeur: Führen mehrere Gruppen denselben Namen (derzeit nur `Audit` in SSZ-Core und SSZ-V16), laufen diese Module nacheinander, und nichts darf sie importieren.

Voraussetzungen: Toolchain `leanprover/lean4:v4.35.0-rc4` mit `lean`, `leanexport` und `nanoda_bin`; die neun in der Modulliste gepinnten Bibliotheken auf genau diesen Git-Revisionen, mit bereits gebauten Oleans. Kein Lake, kein Netz, kein Download; die Bibliothekscaches werden nur gelesen. Ein vorhandener Cache ist kein Nachweis eines Bibliotheks-Builds aus dem Quelltext. `--nur GRUPPE` läuft nur über diese Gruppe und ihre Importe und ersetzt keine volle Quittung.

Die archivierte Quittung ist [belege/quittung.json](../forschung/belege/quittung.json), die Rohbelege (Laufprotokolle, elaborierte Typen) liegen unter [belege/replay-20261211/](../forschung/belege/replay-20261211/). Daraus erzeugt `python3 -IB tools/build_research_register.py` das [Modulregister](../forschung/REGISTER.md) und das [Satzregister](../forschung/SATZREGISTER.md) (jeder Satz mit Typ und Axiombasis). `--check` davon ist Teil des Release-Tors und baut kein Lean; er vergleicht Quittung, Modulliste, Quellhashes, Rohbelege, Herkunftsliste, aufgelöste Axiom-Abfragen und die Zählung im [Prüfstand](../forschung/PRUEFSTAND.md). Stand bis zum 08.12.2026 war der Forschungszweig allein (26 Module, 144 exportierte Deklarationen, Quittung `belege/nanoda.json`); er ist als Gruppe `RH` und `SSZ-Uhr` Teil desselben Laufs. Die endlichen und symbolischen Kontrollskripte beider Linien stehen neben den Modulen, ihre Ausgaben im [Kontrollprotokoll](../forschung/belege/kontrollen.txt). Stand, Grenzen und dokumentierte Korrekturen: [Prüfstand](../forschung/PRUEFSTAND.md) sowie [Innere Segmentierung](../forschung/ssz/traversal-uhr/INNERE_SEGMENTIERUNG.md).

## Aus einem frischen Klon und in der CI

Der verbindliche Lauf ist der aus einem frischen Klon, nicht aus dem Arbeitsverzeichnis:

```sh
git clone https://github.com/error-wtf/beweise.git
cd beweise
python3 -IB tools/check_release.py
python3 -IB forschung/replay.py --bin /pfad/zur/toolchain/bin \
  --packages /pfad/zu/mathlib-projekt/.lake/packages --out /pfad/außerhalb/des/klons \
  --belegverzeichnis belege/replay-20261211
python3 -IB tools/compare_receipt.py /pfad/außerhalb/des/klons/quittung.json
```

`compare_receipt.py` vergleicht die neue Quittung inhaltlich mit der archivierten – je Modul Quellhash, Status, Satz- und Abfragezahlen, aufgelöste Abfragen mit Axiomen und der Hash der elaborierten Typen. Nicht verglichen werden Zeitstempel, Laufzeiten und Hashes von `.olean`-Dateien und Protokollen, weil sie Pfade des Rechners enthalten. `RECEIPT_MATCH` heißt: derselbe Bestand, derselbe Ausgang.

Zwei Läufe erledigen das auf GitHub: [Release-Tor](../.github/workflows/release-gate.yml) bei jedem Push und Pull-Request (statisch, ohne Lean) und [Strikter Lean- und Nanoda-Replay](../.github/workflows/lean-replay.yml) bei jedem Push und Pull-Request, zusätzlich von Hand (holt Toolchain und Bibliotheks-Oleans aus dem Lake-Cache; mehrere Gigabyte, kein Neubau der Bibliotheken; auf dem GitHub-Runner gegenwärtig etwa zwei bis zweieinhalb Stunden). Gemessen am 27.12.2026 an den vollständigen Läufen 95, 96 und 99: der Schritt „Strikter Replay aller Gruppen" brauchte 134, 149 und 109 Minuten, das Laufzeitlimit ist 240 Minuten. Die frühere Angabe „rund 18 Minuten" wird durch diese Messungen nicht bestätigt; die Läufe 100 bis 109 wurden jeweils durch einen neueren Push abgebrochen, bevor sie eine Laufzeit belegen konnten. Der statische Lauf prüft den gespeicherten Zustand; erst der Lean-Lauf baut die Beweise neu auf. Was auf GitHub gelaufen ist, steht unter den Aktionen des Repos.

## Alpöge / Sernau

[Bezugsweg, Index und fünf Einzelsätze](ALPOEGE.md). Für den lizenzierten Quellstand gelten die Befehle in den unveränderten upstream READMEs. Das externe Projekt benutzt Lean `v4.35.0` und seinen eigenen Mathlib-Pin. Externe Comparator- und Kernel-Logs werden als fremde Ergebnisse zitiert und sind nicht als hiesiger Wiederholungslauf deklariert.

Alpöges Originaldateien werden nicht vom Archivprüfer ausgeführt. Eine eigene Prüfung nicht vertrauenswürdiger Lean-Quellen gehört in eine isolierte Umgebung mit gepinnten Bibliotheken, ohne Zugangsdaten und ohne Netz für den Build.
