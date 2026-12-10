# Berechtigungen in den Forschungsbeständen

Stand 10. Dezember 2026. Reparaturskript: [tools/fix_research_permissions.sh](../tools/fix_research_permissions.sh)
(dieselbe Fassung liegt ausführbar unter `/home/error/Dokumente/fix_research_permissions.sh`).

## Ursache

Arbeitsprozesse, die als `root` liefen, haben vom 2. bis 4. Dezember 2026 Forschungsdateien unter `/home/error` mit
Eigentümer `root:root` erzeugt. Der Benutzer `error` (UID 1000), unter dem die Agenten dieser Seite arbeiten, konnte
Dateien mit Modus `600`/`640` nicht lesen und Ordner mit Modus `700` nicht betreten. Keine ACLs, keine symbolischen
Links, keine andere Ursache.

## Durchgeführte Reparatur (10. Dezember 2026, 11:30 Uhr, vom Nutzer als root ausgeführt)

Belege: `/home/error/Dokumente/fix_research_permissions.protokoll.txt` und `.bericht.txt` (Aufrufer uid 0).

| Wurzel | Eigentümerwechsel (CHOWN) | Lese-ACL für `error` (LESER) |
|---|---:|---:|
| `/home/error/beweise` (vor allem `RH_RESEARCH`, `VERIFICATION_INFRASTRUCTURE`) | 1540 | 1096 |
| `/home/error/math-verify` (9 `.git/index` der Bibliothekspakete) | 9 | 0 |
| `/home/error/beweise-repo` (ältere Repo-Kopie) | 1851 | 7 |
| `/home/error/beweise-prim-coin-20261203` (ältere Repo-Kopie) | 3326 | 13 |
| **Summe** | **6727** | **1116** |

`AUSGEFÜHRT: 7843 Änderungen, 0 misslungen`. Sicherung jedes vorherigen Zustands (Eigentümer, Gruppe, Modus, ACL):
`/var/backups/fix_research_permissions/20261210-113143`. Erkennungsmuster für Zugangsdaten (PRUEFEN): 0 Treffer.
Nachprüfung im selben Lauf und mit `--verify`: „Alles lesbar und betretbar."

Die unabhängigen Quittungen und Audit-Ordner (`INDEPENDENT_AUDITS`, `review-*`, `*receipt*`) bleiben absichtlich
Eigentum von root; `error` liest sie per ACL `user:error:r-x` und kann sie nicht verändern. 44 symbolische Links
wurden gezählt und nicht verfolgt.

**Folge für frühere Läufe:** Die Inventuren und der Abdeckungsaudit der error-Instanz vor dem 10.12.2026, 11:31 Uhr,
konnten die Inhalte dieser 7 843 Einträge nicht berücksichtigen. Sie gelten als ergänzungsbedürftig; die Inventur
wurde nach der Reparatur neu gerechnet (`forschung/abdeckung/COMPLETE_SOURCE_INVENTORY.md`).

## Was weiterhin nicht lesbar ist

| Ort | Befund | Grund der Offenheit |
|---|---|---|
| `/home/error/physics/P0_MAGNETISCH_20261203` | Ordner `root:root`, Modus 700; Inhalt für `error` unbekannt | lag nicht in den Wurzeln des ersten Laufs; zweite Ausführung nötig |
| `/home/error/physics/primzahl-und-statischer-strom.20261204` | Ordner `root:root`, Modus 700; Inhalt für `error` unbekannt | dito |
| `/home/error/physics/P0_CHARAKTERISTIK_20261203`, `/home/error/physics/P0_GEOMETRIE_20261203` | 36 root-eigene Einträge, Modus 644/755, lesbar, aber nicht schreibbar | dito |
| `/mnt/data` | 323 Dateien, 373 root-eigene Einträge, 12 für `error` nicht lesbar | außerhalb der zulässigen Wurzeln (`/home/error/<Name>`); der Ordner ist in `SCOPE.json` von `LEAN_FLACH.zip` als Forschungswurzel genannt. Entscheidung des Nutzers nötig |

`/mnt/data` ist kein eigener Datenträger (liegt auf dem Root-Dateisystem) und enthält Arbeitsordner wie
`repos-beweise-20261125`, `rh-pr2-audit-*`, `mathverify-*`, `ssz_fullclosure_attempt_build` und `ssz_p5_*`-Dateien.

## Reparaturskript

Das Skript ist Bash, idempotent und arbeitet ohne rekursives `chown`: Es rechnet einen Plan, zeigt ihn, sichert jeden
Zustand und ändert dann Eintrag für Eintrag. Geprüft mit `bash -n`, ShellCheck und einem Prüflauf ohne root an einem
eigenen Baum ([tests/fix_research_permissions_pruefung.sh](../tests/fix_research_permissions_pruefung.sh): Vorprüfung,
Plan, Ausführung, Sicherung, Nachprüfung, Rückrollung, Schutzregeln; 22 Prüfungen). Der echte Lauf als root ist oben
belegt.

| Klasse | Bedeutung | Maßnahme |
|---|---|---|
| `CHOWN` | root-eigene Forschungsarbeitsdatei | Eigentümer `error:error`, Eigentümer erhält Lese- und Schreibrecht; übrige Rechte bleiben |
| `MODUS` | `error` gehört die Datei, Eigentümerrechte fehlen | nur Eigentümerrechte ergänzen |
| `LESER` | unabhängige Quittungen und Audit-Ordner (`INDEPENDENT_AUDITS`, `review-*`, `*receipt*`) | Eigentümer bleibt root; nur `error` erhält ein reines Lesezugriffsrecht per ACL. `--receipts-auf-error` hebt das auf |
| `PRUEFEN` | Erkennungsmuster für Zugangsdaten (Name oder Inhalt), Setuid-/Setgid-/Sticky-Bit, fremde Eigentümer | keine Änderung, nur Meldung |

Wurzeln (10.12.2026): `/home/error/beweise`, das Repo, die SSZ-Forschungsordner unter `/home/error/Dokumente`,
`/home/error/math-verify`, die älteren Repo-Kopien und seit dem 10.12.2026 die weiteren eigenen Forschungswurzeln
`/home/error/physics`, `/home/error/research`, `/home/error/SSZ_METRIK_UPGRADE`, `/home/error/CLOSURE_WEISZ`,
`/home/error/SSZ-Spectroscopy-Bridge`, `/home/error/SSZ-Transport-Bridge`, `/home/error/QRH78_LEAN_CERT_PIN70F85D4`,
`/home/error/lean-verify` (genannt in `LEAN_FLACH.zip`, `SCOPE.json` vom 23.11.2026). `/home/error/ssz-full-closure`
ist ein symbolischer Link nach `/home/error/physics/clones/SSZ_FULL_CLOSURE` und wird nicht verfolgt.

Grenzen: nur Pfade der Form `/home/error/<Name>`; `/home/error/Dokumente`, `/home/error/Projekte`,
`/home/error/KI-Verbesserungen`, Punkteordner und Systempfade sind gesperrt; symbolische Links werden nie verfolgt;
keine anderen Dateisysteme; kein `chmod 777`; Rechte anderer werden weder vergeben noch entzogen. Die privilegierte
Ausführung liegt beim Nutzer.

```bash
cd /home/error/Dokumente
sudo bash fix_research_permissions.sh --dry-run    # Plan zeigen, nichts ändern; Bericht und Plan werden geschrieben
sudo bash fix_research_permissions.sh --apply      # nach Eingabe von REPARATUR; Sicherung unter /var/backups/fix_research_permissions/
sudo bash fix_research_permissions.sh --verify     # alles für error lesbar und betretbar? Ende 0 ja, 1 nein
sudo bash fix_research_permissions.sh --rollback /var/backups/fix_research_permissions/<Zeitstempel>   # bei Bedarf
```

## Vorprüfung vor jedem Lauf

`bash /home/error/Dokumente/fix_research_permissions.sh --preflight` läuft ohne root und ohne Änderung (lokal rund
20 Sekunden) und endet mit 0 (in Ordnung), 1 (Probleme) oder 2 (Bestände fehlen).

- **Probleme** (Ende 1): Dateien, die `error` nicht lesen kann, und Ordner, die er nicht betreten kann.
- **Hinweise** (kein Fehler): Einträge anderer Eigentümer, die für `error` zugänglich sind. Das ist der gewollte
  Zustand der Klasse LESER (1150 Einträge am 10.12.2026, 11:59 Uhr).

Bis zum 10.12.2026, 11:50 Uhr, zählte die Vorprüfung auch diese zugänglichen Einträge als Probleme; nach einer
korrekten Reparatur blieb sie deshalb rot. Das ist behoben. Als root aufgerufen kann die Vorprüfung die Lesbarkeit
für `error` nicht beurteilen (root darf alles lesen); sie weist darauf hin.

Das Release-Tor ([tools/check_release.py](../tools/check_release.py)) ruft sie auf; Probleme vor Ort sind dort ein
Fehler. Die Regel steht in POLICY.md des Pakets BINGSI² (Abschnitt 10.12.2026).
