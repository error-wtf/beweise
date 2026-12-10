# Freigabe-, Datenschutz- und Rechteprüfung

Stand: 10. Dezember 2026, 13:32 Uhr (Ortszeit; Gitleaks-Lauf), ergänzt um 20:05 UTC (Entscheidung des Nutzers) und um 22:15 UTC
(veröffentlichte Stände, Abschnitt 5a). Prüfung
durch ZCode vor jedem Push. Das Release-Tor ist rot (Berechtigungs-Vorprüfung: zwei nicht betretbare Ordner unter
`/home/error/physics`); die Veröffentlichungsfragen waren offen (USR-02) und sind für den Push am Abend entschieden
(Abschnitt 5).

## 1. Was im Repo liegt – gemessen

| Gegenstand | Befund | Wie gemessen |
|---|---|---|
| PDF- oder TeX-Dateien im Git-Baum | **0** | `git ls-files \| grep -c -E '\.(pdf\|tex)$'` |
| PDF- oder TeX-Dateien im Arbeitsbaum | **0** | `find . -path ./.git -prune -o -type f \( -name '*.pdf' -o -name '*.tex' \) -print` |
| Originalarbeiten von Carmen im Repo | **0 von 24**; nur Pfade außerhalb, SHA-256 und gedruckte Titel | [ORIGINALPAPIER_REGISTER.md](ORIGINALPAPIER_REGISTER.md) |
| Manuskripte und Berichte im Repo | 0 Dateien; nur Metadaten und **wörtliche Zitate** | [EINHEITEN.json](EINHEITEN.json), [claims/](claims/) |
| Fremde Bestände im Repo | `third-party/alpoge-sernau-20261125` (Apache-2.0 mit NOTICE); Alpöges Erstarchiv nur als Metadaten | [docs/LIZENZEN.md](../../docs/LIZENZEN.md) |
| Inhalte des `physics`-Archivs mit fremdem Urhebervermerk (23 485) | nicht im Repo, nur gezählt | [COMPLETE_SOURCE_INVENTORY.md](COMPLETE_SOURCE_INVENTORY.md) |

**Zitate aus unveröffentlichten Manuskripten.** Die Auditdateien unter `claims/` führen je Aussage ein wörtliches
Zitat (20 bis 600 Zeichen) aus dem Manuskript, und die Berichte wiederholen es (`geprueft/`, `MANUSCRIPT_PROOF_COVERAGE.json`,
`SEMANTIC_EQUIVALENCE_AUDIT.md` …). Damit stünde beim nächsten Push ein zusammenhängender, wenn auch zitathafter
Auszug der Manuskripte öffentlich. Das ist für ein wissenschaftliches Abdeckungsarchiv zweckmäßig, aber es ist eine
Veröffentlichung von Inhalten, für die eine Freigabe nötig ist. **Der Nutzer hat sie am 10.12.2026 um 20:05 UTC erteilt**
(Abschnitt 5).

**Autorenzeilen.** Die PDFs nennen die Autoren teils unter einem anderen Namen als [AUTHORS.md](../../AUTHORS.md)
und [CITATION.cff](../../CITATION.cff). Die Register dieser Abdeckung führen keine Autorenzeilen; wo der Name bereits
im Repo steht (`AUTHORS.md`, Quellen der RH-Suite), stammt das aus früheren Ständen. Die Namensform ist eine
persönliche Angabe; eine Veröffentlichung neuer Dateien mit Autorenzeilen aus den PDFs unterbleibt.

## 2. Private Daten

- Erfasst und gehasht wurden nur Forschungsbestände: unter `/home/error/Dokumente` ausschließlich Einträge mit
  Forschungsbezug (`SSZ*`, `Mathverify*`, `V11-Fortsetzung`, `V13`, `lean`, `reference`, die genannten Berichte und
  Arbeiten, `Sagnac.pdf`, `rapidity_chart.html`, die zwei Auftragsdateien). Private medizinische, behördliche,
  finanzielle und persönliche Dateien wurden nicht geöffnet, nicht indiziert, nicht gehasht und nicht an Arbeiter
  übergeben.
- Schlüsselsuche: `gitleaks detect --source . --no-git --redact` über den Arbeitsbaum (69,96 MB in 7,1 s):
  **keine Funde**. Zusatzsuche nach Schlüsselmustern und E-Mail-Adressen in `forschung/abdeckung`, `tools`, `docs`,
  `CHANGELOG.md`: keine Treffer.
- Das GitHub-Zugangstoken liegt außerhalb des Repos (`/home/error/gittoken.env`), wurde nur für Leseabrufe über eine
  temporäre Konfigurationsdatei benutzt und erscheint in keiner Datei, keinem Protokoll und keinem Commit.
- Die Belege enthalten Pfade des Rechners (`/home/error/…`, Benutzername `error`). Das ist kein Geheimnis (der
  GitHub-Account heißt `error-wtf`), aber ein Hinweis darauf, dass die Läufe auf diesem Rechner stattfanden.
- Extrahierte Textgrundlagen (pdftotext) liegen außerhalb des Repos im Arbeitsbereich
  `/home/error/.local/share/ssz-abdeckung/2026-12-10/`.

## 3. Rechte und Urheberschaft

- **Eigene Inhalte.** Das Repo steht unter der Anti-Capitalist Software License für die Rechte von Carmen Casu und
  Lino Casu ([LICENSE](../../LICENSE), [docs/LIZENZEN.md](../../docs/LIZENZEN.md)). Die Angabe zu den SSZ-Lean-Arbeiten
  (Lino Casu und Carmen Casu mit Hilfe von Hermes, ZCode und Codex) ist die Erklärung des Nutzers vom 10.12.2026 und
  steht in [AUTHORS.md](../../AUTHORS.md); sie ist keine dateiweise Herkunftsprüfung.
- **Neue Texte dieser Prüfung** (Auditdateien, Dossiers, Register, Berichte, Werkzeuge) sind von ZCode als
  KI-Assistenz im Auftrag erstellt. Sie sind **nicht von Carmen autorisiert** und werden nicht als ihre Aussage
  ausgegeben. Carmens ursprüngliche SSZ, ihre Urheberschaft und ihre wissenschaftliche Intuition bleiben gewahrt:
  Manuskripte, PDFs und historische Archive wurden nicht verändert; Korrekturen sind Vorschläge
  ([CORRECTION_REGISTER.md](CORRECTION_REGISTER.md)).
- **Originalarbeiten.** Das Urheberrecht liegt bei den genannten Autoren. Das Repo enthält davon nichts außer Titel
  und Prüfsummen.
- **Fremde Arbeiten.** Alpöge/Sernau: Apache-2.0, unveränderter Git-Tree mit LICENSE und NOTICE; Alpöges Erstarchiv
  ohne Lizenztext: nur Metadaten. Kein fremder Beweis wird als eigenes Ergebnis geführt; RH und GRH gelten als offen.
  Lean, Mathlib und die acht weiteren Pakete werden nicht verbreitet, nur gepinnt ([TOOLCHAIN_LOCKS.md](TOOLCHAIN_LOCKS.md)).
- **Mathverify-Spiegel** (`projekte/mathverify`, `eigen/`): eigene Projektfassung mit Quellzuordnung
  ([docs/MATHVERIFY.md](../../docs/MATHVERIFY.md)).

## 4. Was ohne Freigabe nicht veröffentlicht wird

1. Manuskripte, Berichte und Originalarbeiten als PDF oder TeX. Die zitierten Auszüge in den Auditdateien sind vom
   Nutzer freigegeben (10.12.2026).
2. SSZ-TOA V0.1 (Synthese, Gesamtmanuskript, Quellenordner, Reproduktionsarchiv).
3. Lokale Archive (ZIP, TAR) und die extrahierten Textgrundlagen.
4. Jede neue Fassung, die den Eindruck erweckt, Carmen habe sie geprüft oder freigegeben.
5. Inhalt von `/home/error/physics` und `/mnt/data`, soweit er nicht als eigener Forschungsbestand ausdrücklich
   freigegeben ist.

## 5. Entscheidungen des Nutzers (USR-02)

Entscheidung vom 10.12.2026, 20:05 UTC (ZCode fragte vor dem ersten Push; Antworten des Nutzers wörtlich: „Alles online“,
„Forschungszweig und main“):

| Frage | Entscheidung | Umsetzung |
|---|---|---|
| Dürfen die wörtlichen Manuskriptzitate in den Auditdateien öffentlich werden? | **ja** | Push der Abdeckung mit `claims/`, `geprueft/`, `gegenpruefung/` und den Berichten |
| Dürfen die neuen Dossiers (ZCode-Texte) veröffentlicht werden? | **ja** („Alles online“) | Push; die Dossiers sind als KI-assistierte Arbeitsstände gekennzeichnet, nicht von Carmen autorisiert |
| Dürfen Manuskripte, Originalarbeiten und TOA V0.1 selbst veröffentlicht werden? | nicht Gegenstand der Frage | bleiben lokal; eine Aufnahme wäre eine eigene, separat versionierte Fassung mit Herkunft und SHA-256 |
| Ist `/mnt/data` Forschungsbestand? | offen (USR-04) | bleibt ausgeschlossen |
| Wohin wird gepusht? | **Forschungszweig und main** | Schnellvorlauf beider Zweige auf denselben Stand, kein Force |

Nicht Gegenstand der Entscheidung: Inhalt von `/home/error/physics` und `/mnt/data`, fremde Bestände ohne Lizenztext,
Archive und extrahierte Textgrundlagen; sie bleiben unveröffentlicht. Ein bereits öffentliches Repo ist keine
Pauschalfreigabe; jede neue Klasse von Inhalten wird vor dem Push erneut vorgelegt.

### 5a. Veröffentlichte Stände am 10.12.2026

Jeder Push ging als Schnellvorlauf auf `main` und den Forschungszweig; vor jedem Push lief Gitleaks ohne Fund, und seit
21:50 UTC zusätzlich die Nachstellung des Runners (`tools/simulate_runner.sh`).

| Push (UTC) | Stand | Inhalt gegenüber dem Stand davor |
|---|---|---|
| 20:08 | `eed68f4` | Erste Veröffentlichung des Abdeckungsaudits: Auditdateien mit wörtlichen Manuskriptzitaten, Gegenprüfungen, Berichte, Dossiers, Journal |
| 20:40 | `09ec756` | Release-Tor auf Rechnern ohne örtliche Bestände, acht Gegenproben |
| 21:38 | `433881e` | Audits D028, D033, D036, D037, D041; Gegenprüfungen D075, D076, D032, D033, D036; Zeilenzählung; Gegenprobe für alle Prüfläufe; README und Pflegeanleitung |
| 22:00:27 | `8c1e12c` | Gegenprüfungen D037 und D041 eingetragen; Aufbauprüfung des Fassungsabgleichs; `tools/simulate_runner.sh`; Journal |

Keiner dieser Stände enthält Manuskripte, Originalarbeiten, Archive, extrahierte Textgrundlagen oder Inhalte aus
`/home/error/physics` und `/mnt/data`. Der Push von 21:38 UTC machte den Schritt „Gegenproben“ des Release-Tor-Workflows
auf dem Runner rot (BLOCKERS BL-10); seit 22:02 UTC ist der Workflow wieder grün.

## 6. Wiederholung der Prüfung

```sh
cd /home/error/Dokumente/beweise
git ls-files | grep -c -E '\.(pdf|tex)$'                      # muss 0 bleiben, solange keine Freigabe vorliegt
gitleaks detect --source . --no-git --redact                  # keine Funde
python3 -IB tools/register_originals.py --check               # Originalarbeiten: 0 im Repo
python3 -IB tools/check_release.py                            # Release-Tor (hier zurzeit rot: Vorprüfung physics)
```

Diese Prüfung ist eine Momentaufnahme. Sie ersetzt keine rechtliche Beratung und keine Freigabe durch die
Rechteinhaber.
