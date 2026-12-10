# Eigene Lean-Inhalte außerhalb des Repos

Stand: 10. Dezember 2026, 14:08 UTC. Messung von ZCode im Auftrag der Inventur (Arbeitsjournal INV-07). Sie ergänzt die
[Quelleninventur](COMPLETE_SOURCE_INVENTORY.md) um eine Frage, die die Inventur nur zählend beantwortet: Wie viel eigener
Lean-Quelltext liegt außerhalb des Repos, und wie viel davon ist fremd?

## 1. Ursprung der beiden großen Archive

Das Archiv `LEAN_RESEARCH_COMPLETE_2026-11-25.zip` (SHA-256 `ce2e4ecc…a4b45`) führt einen eigenen Herkunftsindex
(`INDEX.tsv`, 261 912 Zeilen: Originalseite, Speicherseite, SHA-256, Dublette, Kategorie). Danach setzen sich seine
208 087 verschiedenen Inhalte so zusammen:

| Ursprung | verschiedene Inhalte |
|---|---:|
| `/home/error/alpoge-lean-rh` (fremdes Referenzprojekt) | 182 790 |
| 46 Arbeitsbäume unter `/home/error/physics` (die größten: `ssz-full-complete` 15 028, `riemann-pr2-lean.ZoLU79g3` 9 925) | 25 291 |
| andere Wurzeln (`lean-verify` 3, `QRH78_LEAN_CERT_PIN70F85D4` 2, `math-verify` 1) | 6 |

`LEAN_OWN_SOURCES.zip` enthält genau diese 208 087 Inhalte; `LEAN_RESEARCH_COMPLETE` hat 84 Mitglieder mehr (Index und
Lesdateien). Der Name „OWN" trifft also auf höchstens 25 297 der 208 087 Inhalte zu, und von den 25 291 aus `physics`
tragen 23 485 eine fremde Urhebervermerk-Kopfzeile (Bibliothekskopien mit Copyright- oder Autorenzeile ohne Casu).

**Eine Kopfzeilenprüfung allein genügt nicht.** Die erste Messung ordnete 166 491 Inhalte mit eigenen Sätzen (830 534 Sätze)
als „ohne fremde Kopfzeile" ein; 166 434 davon stammen aus dem Referenzprojekt, dessen Dateien keine Kopfzeile tragen.
Erst die Herkunft aus dem Index trennt eigen und fremd.

## 2. Eigene Inhalte außerhalb des Repos

**Regel.** Ein Inhalt gilt als eigen Kandidat, wenn er kein bytegleiches Gegenstück unter den versionierten Lean-Dateien
des Repos hat (2 020 verschiedene SHA-256), in keinem fremden Bestand liegt (Ordner `alpoge*`, `alpoge-lean-rh`,
`alpoge_lean`, `alpoge_work`, `third-party`, `extern`, `clones`, `mirrors`, `packages`, `.lake`, Bestandteile mit
`leancert`; für Archivmitglieder der Originalseite im Herkunftsindex) und keine fremde Urhebervermerk-Kopfzeile trägt.

| Klasse | Inhalte | Sätze |
|---|---:|---:|
| mit eigenen Sätzen (`theorem`/`lemma` außerhalb von Kommentaren) | 111 | 471 |
| nur Definitionen oder `example` | 71 | 0 |
| Prüfskript (`run_cmd`/`run_meta`) ohne eigene Sätze | 27 | 0 |
| Prüfstück oder leer | 20 | 0 |
| mit `sorry` | 10 | 25 |
| mit `axiom`-Deklaration | 4 | 8 |
| mit fremder Urhebervermerk-Kopfzeile | 2 | 2 |
| **Summe** | **245** | **506** |

Fundorte (Mehrfachnennung nach Fundort, nicht nach Inhalt): `LEAN_FLACH` (Ordner und ZIP, je 3 873), Arbeitsbäume unter
`/home/error/physics` (vorwiegend `riemann-pr2-*`), `readiness-20261126` (129), die beiden großen Archive (je 142) und
`/mnt/data/hermes-meta-d3nxa337` (32).

**Abgleich nach Dateiname** für die 125 Inhalte mit Sätzen (einschließlich derer mit `sorry` oder `axiom`, zusammen
504 Sätze):

| Dateiname | Inhalte |
|---|---:|
| kommt als strenge Quelle des strikten Replays vor | 12 |
| kommt im Repo vor, aber nicht als Replay-Quelle | 8 |
| kommt im Repo nicht vor (92 verschiedene Namen) | 105 |

Die 105 ohne Gegenstück sind überwiegend RH-nahe Arbeitsstände, zum Beispiel `BoundaryRootClassification.lean`,
`CertificateQuantityBridge.lean`, `GuinandRelativeVolterra.lean`, `GreenAnalysis.lean`, `DiscretePrimeTorus.lean`,
`KernelSemanticEquivalence.lean`, `MultiplierNoGoGeneral.lean`.

## 3. Was das bedeutet

- Diese 245 Inhalte sind in der Inventur erfasst (Fundorte mit SHA-256 in den Vollauszügen), aber **nicht auditiert und in
  keinem strikten Replay**. Der Abdeckungsaudit und die Replay-Zählung des Repos erfassen sie nicht.
- Ob sie in den Audit einbezogen werden (Aufnahme in den Arbeitsbaum als Quellen mit Herkunft und SHA-256, Eintrag in
  die Modulliste), ist eine Entscheidung des Nutzers: Sie erweitert den Umfang über das Repo hinaus und berührt die
  Veröffentlichungsfrage.
- Die Einordnung „eigen" steht und fällt mit der Herkunfts- und Kopfzeilenregel. Eine inhaltliche Prüfung der Urheberschaft
  fand nicht statt; unter den 105 können Dateien sein, die aus anderen Quellen stammen und keine Kopfzeile tragen.
- Der Namensabgleich erkennt frühe Fassungen nur über gleiche Dateinamen; Fassungen unter anderem Namen gelten als
  „ohne Gegenstück".

## 4. Wiederholung der Messung

Das Messskript liegt im Arbeitsbereich (`werkzeug/inv07_eigen.py`, SHA-256 `4c737d7d…9afaf56`); es liest nur und schreibt
eine JSON-Datei in den Arbeitsbereich (`inv07-eigen.json`, SHA-256 `32ab50b1…101aeb`). Eingaben:

- die 208 Vollauszugsdateien der Inventur (`inventar-voll-3`, SHA-256 der sortierten Prüfsummenliste
  `e1a6e308…42f220`), ohne den fremden Referenzbaum, der nur gezählt wird;
- der Herkunftsindex des großen Archivs, ausgelesen mit `unzip -p` (SHA-256 `938d37c4…b7316f44f`);
- die versionierten Dateien des Repos (`git ls-files`).

Die Sätze zählt das Skript mit den Mustern von `tools/classify_unverified.py` außerhalb von Kommentaren; die Klasse
„mit eigenen Sätzen" sagt nichts über die Richtigkeit der Sätze.
