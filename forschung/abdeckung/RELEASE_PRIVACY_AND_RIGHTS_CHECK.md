# Freigabe-, Datenschutz- und Rechteprüfung

Stand: 10. Dezember 2026, 13:32 Uhr (Ortszeit; Gitleaks-Lauf). Prüfung durch ZCode vor jedem Push; **es wurde nichts
veröffentlicht**. Das Release-Tor ist rot (Berechtigungs-Vorprüfung: zwei nicht betretbare Ordner unter
`/home/error/physics`), und die Veröffentlichungsfragen unten sind beim Nutzer offen (USR-02).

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
Veröffentlichung von Inhalten, für die bisher keine Freigabe vorliegt. **Vor einem Push ist hier die Entscheidung des
Nutzers nötig** (siehe Abschnitt 5).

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

1. Manuskripte, Berichte und Originalarbeiten als PDF oder TeX – und die zitierten Auszüge in den Auditdateien, bis
   der Nutzer entschieden hat.
2. SSZ-TOA V0.1 (Synthese, Gesamtmanuskript, Quellenordner, Reproduktionsarchiv).
3. Lokale Archive (ZIP, TAR) und die extrahierten Textgrundlagen.
4. Jede neue Fassung, die den Eindruck erweckt, Carmen habe sie geprüft oder freigegeben.
5. Inhalt von `/home/error/physics` und `/mnt/data`, soweit er nicht als eigener Forschungsbestand ausdrücklich
   freigegeben ist.

## 5. Offene Entscheidungen des Nutzers (USR-02)

| Frage | Folge bei „nein“ | Folge bei „ja“ |
|---|---|---|
| Dürfen die wörtlichen Manuskriptzitate in den Auditdateien öffentlich werden? | Zitate vor dem Push auf Fundstellen kürzen oder das Repo privat lassen | Push der Abdeckung möglich |
| Dürfen Manuskripte, Originalarbeiten und TOA V0.1 selbst veröffentlicht werden? | Repo bleibt bei Metadaten und Quellen | eigene, separat versionierte Aufnahme mit Herkunft und SHA-256 |
| Dürfen die neuen Dossiers (ZCode-Texte) veröffentlicht werden? | nur lokal | Push mit dem Vermerk „KI-Assistenz, nicht von Carmen autorisiert“ |
| Ist `/mnt/data` Forschungsbestand? | bleibt ausgeschlossen | zweite Rechte-Reparatur und Inventur ergänzen |

Bis zur Entscheidung: nur lokale Commits, kein Push. Ein bereits öffentliches Repo ist keine Pauschalfreigabe.

## 6. Wiederholung der Prüfung

```sh
cd /home/error/Dokumente/beweise
git ls-files | grep -c -E '\.(pdf|tex)$'                      # muss 0 bleiben, solange keine Freigabe vorliegt
gitleaks detect --source . --no-git --redact                  # keine Funde
python3 -IB tools/register_originals.py --check               # Originalarbeiten: 0 im Repo
python3 -IB tools/check_release.py                            # Release-Tor (zurzeit rot: Vorprüfung physics)
```

Diese Prüfung ist eine Momentaufnahme. Sie ersetzt keine rechtliche Beratung und keine Freigabe durch die
Rechteinhaber.
