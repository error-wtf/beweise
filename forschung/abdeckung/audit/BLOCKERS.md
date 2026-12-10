# Blocker

Stand 2026-12-10T20:06:58Z.

| ID | Was | Warum blockiert | Wer kann lösen | Zustand |
|---|---|---|---|---|
| BL-01 | ~~Unlesbare Forschungsbestände unter `/home/error/beweise`~~ | – | – | **behoben** am 10.12.2026, 11:31 Uhr durch den Nutzer (7 843 Änderungen, Sicherung `20261210-113143`); Inventur neu gerechnet |
| BL-02 | ~~Veröffentlichung der Auditdateien mit wörtlichen Manuskriptzitaten und der Dossiers~~ | Fehlende Freigabe | Lino Casu | **behoben** am 10.12.2026, 20:05 UTC: Der Nutzer gab „Alles online“ frei, Push auf Forschungszweig und main. Weiter nicht freigegeben und nicht gefragt: Manuskripte, Originalarbeiten und TOA V0.1 als Dateien, Archive, `/mnt/data` |
| BL-03 | Root-seitige Schritte aus BINGSI² Einheit 09 | Nur als root ausführbar | root-Instanz | offen; nicht Teil dieses Audits |
| BL-04 | `/home/error/physics/P0_MAGNETISCH_20261203` und `/home/error/physics/primzahl-und-statischer-strom.20261204` (je `root:root`, Modus 700; Inhalt unbekannt) sowie 36 root-eigene Einträge in `P0_CHARAKTERISTIK_20261203`, `P0_GEOMETRIE_20261203` | Lag nicht in den Wurzeln des ersten Reparaturlaufs; `error` hat kein `sudo` | Lino Casu: `cd /home/error/Dokumente && sudo bash fix_research_permissions.sh --dry-run`, dann `--apply`, dann `--verify` | offen; betrifft USR-03 |
| BL-05 | `/mnt/data`: 12 nicht betretbare Einträge, 319 root-eigene von 319 Dateien | Außerhalb der zulässigen Wurzeln des Skripts (`/home/error/<Name>`); Zugehörigkeit zum Forschungsauftrag beim Nutzer zu klären | Lino Casu | offen; betrifft USR-04 |
| BL-06 | ~~„Geometric Correction-Series Derivation of the Sagnac Effect“ (genannter Original-Titel)~~ | Unter diesem Titel keine Datei auffindbar; nur `Sagnac.pdf` vorhanden | Lino Casu | **behoben** am 10.12.2026: Der Titel ist die vorhandene `Sagnac.pdf` (gedruckt: „A Geometric Correction-Series Derivation of the Sagnac Return-Time Difference“); siehe `forschung/abdeckung/ORIGINALPAPIER_REGISTER.md` |
| BL-07 | ~~Modellkontingent des Anbieters erschöpft~~: 21 gleichzeitige Arbeiter um 14:29 UTC gestoppt („Weekly/Monthly Limit Exhausted“) | Zu hohe Parallelität | Anbieter (Reset 19:27:44 UTC) | **behoben** durch den Reset; Folgen beseitigt: Protokolle der Beweisversuche neu übersetzt, Belege nachgepflegt; seitdem höchstens sechs Arbeiter gleichzeitig; Dossiers T03, T06, T07, T09 ohne Text, T05 und T08 ungeprüft (siehe QUEUE) |
| BL-08 | Automation BINGSI² pausiert | Eigene Regel der Automation (vier Läufe ohne ausführbare Einheit, `consecutive_idle` 4) | Lino Casu | pausiert am 10.12.2026, 19:37 UTC mit CronPauseSelf; läuft nach Fortsetzen durch den Nutzer; Entscheidungen des Nutzers stehen in /home/error/BINGSI2_EXECUTION/state/state.json |
