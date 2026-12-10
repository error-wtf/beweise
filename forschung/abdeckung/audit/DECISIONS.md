# Entscheidungen und Weisungen (Arbeitsjournal)

Stand 2026-12-10T13:52:07Z (fortgeführt; Beginn 10:34:54Z). Reihenfolge: älteste zuerst. Nutzerangaben wörtlich, eigene Deutungen als solche gekennzeichnet.

| Datum | Wer | Entscheidung oder Weisung | Quelle |
|---|---|---|---|
| 10.12.2026 | Lino Casu (Chat) | „die ssz related lean sachen wurden alle von Lino Casu und Carmen Casu mit Hilfe von Hermes, Zcode und Codex gemacht - vermerke das im beweise repo“ | Chat; umgesetzt in `AUTHORS.md` und `docs/SSZ.md` |
| 10.12.2026 | Lino Casu (Chat) | „wie kommst du darauf ein python script zu schreiben wenn nen bash script reicht“ | Chat; Folgerung von ZCode: eine Funktion, ein Werkzeug. Das überflüssige Python-Werkzeug zur Vorprüfung ist entfernt; es gilt nur `tools/fix_research_permissions.sh` |
| 10.12.2026 | Lino Casu (Chat, über Bingsi) | Keine vorzeitigen Abschlussmeldungen; kein künstliches Grün; offene und widerlegte Aussagen bleiben als solche registriert; Carmens Original, Urheberschaft und Intuition bleiben gewahrt | mehrfach bekräftigt |
| 10.12.2026 | Lino Casu (Chat) | Masterprompt `SSZ_ZCODE_FULL_MASTERPROMPT_2026-12-10.txt` vollständig lesen und ausführen; `SSZ_PROOF.txt` berücksichtigen; Subagenten nutzen; persistentes Arbeitsjournal führen | Chat |
| 10.12.2026 | Lino Casu (Chat) | Reparaturskript als Bash unter `/home/error/Dokumente/fix_research_permissions.sh`; privilegierte Ausführung durch den Nutzer selbst | Chat |
| 10.12.2026 | Lino Casu (Chat) | Private medizinische, behördliche, finanzielle und persönliche Dateien in `Dokumente` sind nicht Teil des Auftrags: nicht öffnen, nicht hashen, nicht veröffentlichen | Chat |

Eigene Festlegungen von ZCode (änderbar, mit Begründung):

- Das neunte Ziel steht als eigenständiges Zusatztor `SSZPlateauGate.lean` neben Carmens unverändertem Tor `SSZExactClosureGate.lean`; der Replay verlangt das Scheitern beider Tore.
- Die Inventur erfasst Ordner mit mehr als 5000 Dateien und Archive mit mehr als 3000 Mitgliedern nur als Übersicht (Zählung, Hashes, Herkunftsnachweis aus dem Archivindex), mit vollständigem Einzelauszug auf Wunsch (`--voll`, außerhalb des Repos). Grund: die drei großen Lean-Archive haben allein 427 000 Mitglieder; ihre verschiedenen Inhalte und ihre Herkunft werden nach Herkunftspfad und Urhebervermerk getrennt ausgewiesen. Eine frühere, am 10.12.2026 10:34 getroffene Deutung, es handele sich um „Bau- und Fremdbestände von Lean-Arbeitsbäumen“, war unzutreffend und ist hiermit zurückgenommen (Beleg: Archivindex, siehe COMPLETE_SOURCE_INVENTORY.md).
- Von Bingsi genannte und aus früheren Sitzungen übernommene Zahlen werden erst nach eigener Messung verwendet.

Weitere eigene Festlegungen von ZCode am 10.12.2026 nach Befunden der ersten Auditoren (änderbar, mit Begründung):

- **Die Statusachsen sind getrennt.** Der mathematische Status sagt, ob das *Manuskript* beweist; die Abdeckung sagt, ob *Lean* beweist. Bisher schloss das Werkzeug „im Manuskript unbelegt (`OPEN`)“ und „in Lean exakt bewiesen (`EXACT`)“ gegenseitig aus. Das war falsch: Genau dieser Fall – Lean schließt eine Lücke des Manuskripts – muss abbildbar sein. Jetzt ist `OPEN`/`CONDITIONAL`/`NUMERICAL_ONLY` mit `EXACT` zulässig und heißt `FULLY_FORMALIZED`; die Berichte zählen diese Fälle gesondert („nur in Lean bewiesen“). Nicht zulässig bleiben `REFUTED`, `UNKLAR`, `PHYSICAL_POSTULATE`. Anlass: Bericht des V20-Auditors.
- **`NOT_APPLICABLE` als mathematischer Status** ist zulässig bei `INTERPRETATION`, `NOTATION`, `QUESTION`, `PHYSICAL_ASSUMPTION`. Vorher blieb für Abgrenzungs- und Deutungssätze nur `PHYSICAL_POSTULATE` oder `OPEN`. Anlass: Berichte der Auditoren V20 und des Gegenprüfers V17.
- **Coverage-Zeile:** Jede Zeile von `MANUSCRIPT_PROOF_COVERAGE.json` trägt die Feldliste aus Abschnitt 10 des Masterprompts, abgeleitet aus der geprüften Aussage, der Einheitentabelle und dem Replay-Beleg (`tools/check_coverage.py`). Dazu `CLAIM_SCHEMA.json` (JSON Schema 2020-12) und `tests/test_claim_schema.py`.
- **Beweisversuche der Einzeldossiers** liegen als Arbeitsstand unter `forschung/abdeckung/dossiers/beweisversuche/` und sind nicht Teil des Replays. Das Registerwerkzeug verlangt für jede dieser Dateien ihr Compile-Protokoll mit Endecode und führt sie im Register sichtbar als „nicht im Replay“ auf; jede andere Lean-Datei unter `forschung/` ohne Replay-Beleg bleibt ein Fehler. Die Tor-Kontrollen und alle eigenen Dateien mit Sätzen sollen dagegen ordentlich in den Replay (VER-04).
- **Replay-Erweiterung (VER-04):** 196 indizierte Lean-Pfade haben keinen strengen Beleg, darunter 100 mit eigenen Sätzen (549 Sätze). Sie sollen im nächsten Replay als Modul, Tor oder Ausnahme mit Begründung geführt werden. Der Entwurf entsteht mit einer Entwurfsliste außerhalb des Repos und Probe-Läufen (`--liste`, `--nur`); `module.json` und die Quellen bleiben bis zur Prüfung unverändert.

Weitere eigene Festlegungen von ZCode am 10.12.2026, Nachmittag (änderbar, mit Begründung):

- **Protokolle der Beweisversuche sind an den Quellstand gebunden.** `dossier_bau.sh` schreibt in jedes Protokoll den Hash der übersetzten Datei (`QUELLE`) und die Stände der mitgebauten Mitmodule (`MITMODUL`); `tools/build_research_register.py` weist Protokolle ab, die nicht zu den Dateien passen. Anlass: Ein Protokoll blieb weiterhin grün, wenn die Datei danach geändert wurde; Beweisversuche sind die Stelle, an der „Beweise" behauptet werden.
- **Dateien in Arbeit heißen `.json.wip`.** Auditoren und Gegenprüfer führen ihre Datei erst unter dem endgültigen Namen, wenn ihre Selbstprüfung besteht; `check_coverage.py <EINHEIT>.json.wip` prüft eine Arbeitsdatei, ohne etwas zu schreiben. Anlass: Eine halb geschriebene Datei blockierte die Berichte aller Einheiten.
- **Commits während laufender Arbeiter:** staged wird die feste Teilmenge; die erzeugten Dateien entstehen in einem sauberen Checkout dieses Commits, wo alle Gegenproben, Tests und das Manifest laufen müssen, bevor der Zweig vorgespult wird. Was Arbeiter noch schreiben, bleibt unversioniert bis zum nächsten Commit.
