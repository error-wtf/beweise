# Blocker

Stand 2026-12-10T11:28:01Z.

| ID | Was | Warum blockiert | Wer kann lösen | Zustand |
|---|---|---|---|---|
| BL-01 | ~~Unlesbare Forschungsbestände unter `/home/error/beweise`~~ | – | – | **behoben** am 10.12.2026, 11:31 Uhr durch den Nutzer (7 843 Änderungen, Sicherung `20261210-113143`); Inventur neu gerechnet |
| BL-02 | Veröffentlichung von Manuskripten (im Repo liegen 0 PDF/TeX), TOA V0.1 und neuen lokalen Archiven | Fehlende Freigabe und Rechteprüfung | Lino Casu | offen; betrifft REL-01 |
| BL-03 | Root-seitige Schritte aus BINGSI² Einheit 09 | Nur als root ausführbar | root-Instanz | offen; nicht Teil dieses Audits |
| BL-04 | `/home/error/physics/P0_MAGNETISCH_20261203` und `/home/error/physics/primzahl-und-statischer-strom.20261204` (je `root:root`, Modus 700; Inhalt unbekannt) sowie 36 root-eigene Einträge in `P0_CHARAKTERISTIK_20261203`, `P0_GEOMETRIE_20261203` | Lag nicht in den Wurzeln des ersten Reparaturlaufs; `error` hat kein `sudo` | Lino Casu: `cd /home/error/Dokumente && sudo bash fix_research_permissions.sh --dry-run`, dann `--apply`, dann `--verify` | offen; betrifft USR-03 |
| BL-05 | `/mnt/data`: 12 nicht betretbare Einträge, 319 root-eigene von 319 Dateien | Außerhalb der zulässigen Wurzeln des Skripts (`/home/error/<Name>`); Zugehörigkeit zum Forschungsauftrag beim Nutzer zu klären | Lino Casu | offen; betrifft USR-04 |
| BL-06 | ~~„Geometric Correction-Series Derivation of the Sagnac Effect“ (genannter Original-Titel)~~ | Unter diesem Titel keine Datei auffindbar; nur `Sagnac.pdf` vorhanden | Lino Casu | **behoben** am 10.12.2026: Der Titel ist die vorhandene `Sagnac.pdf` (gedruckt: „A Geometric Correction-Series Derivation of the Sagnac Return-Time Difference“); siehe `forschung/abdeckung/ORIGINALPAPIER_REGISTER.md` |
