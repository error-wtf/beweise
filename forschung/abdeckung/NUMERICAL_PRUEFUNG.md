# NUMERICAL_PRUEFUNG — Unabhängige Prüfung des Numerik-Reproduktionsberichts (10.12.2026)

**Geprüft:** `NUMERICAL_REPRODUCTION_REPORT.md` gegen `forschung/belege/numerik-20261210/` (quittung.json: 32 Einträge, quittung-lauf.jsonl: 32 Einträge, 31 .log-Dateien) und die zitierten Referenzdateien (kontrollen.txt, README/RH_GRENZEN/KG_EMT/uhr-README, historical green-separation-Logs, symbolic-receipt.json, REPRODUCTION.md).
**Methode:** Vollabgleich Pfad/SHA-256/Endecode/Dauer/Urteil je Skript; Nachlesen aller Zeilenreferenzen; 7 eigene Neuläufe (6 gefordert + 1 Kontrolllauf) mit `timeout 900` in frischen Kopien unter `/tmp/numerik-pruefung-20261210/`, Vergleich byte-weise (`cmp`); keine Repo-Änderung, kein Netz, kein sudo, keine GPU.

## **Urteil: FEHLERHAFT** (Dokumentation) — numerische Substanz vollständig bestätigt

Alle 32 Hashes stimmen, alle Urteilseinstufungen halten der Nachprüfung stand (durch Belegabgleich und 7/7 byte-identische Neuläufe), die Statistik 30/2 zählt die Tabelle richtig. Der Bericht enthält aber **7 dokumentierbare Fehler** (2 falsche Zeilenreferenzen, 1 falsche Ziffern-/Exponentenangabe, 1 falsche Quittungsbehauptung, 1 fehlende Quittungszeile, 1 Zähl-Schwäche, 1 Dateizählfehler), siehe Abschnitte 3–5.

## 1. Abgleich der 32 Skripte (Bericht ↔ Belege)

Für alle 32 Zeilen bestätigt: Pfade identisch mit quittung.json; alle 32 SHA-256-Kürzel (§3) stimmen; Dauern stimmen (Ausnahme: #32); Urteile stimmen. Endecodes: 30× exit 0, #32 exit 2, #31 exit 124, #8 nicht ausgeführt.

| # | Skript | q.json Code/Dauer | Bericht | Übereinst. |
|---|--------|-------------------|---------|------------|
| 1 | euler.py | 0 / 0 s | REPRO / <1 s | ja |
| 2 | exact.py | 0 / 0 s | REPRO / <1 s | ja |
| 3 | small_core.py | 0 / 0 s | REPRO / <1 s | ja |
| 4 | gcd_rearrange_check.py | 0 / 6 s | REPRO / 6 s | ja |
| 5 | gcd_split_check.py | 0 / 0 s | REPRO / <1 s | ja |
| 6 | mumu_check.py | 0 / 0 s | REPRO / <1 s | ja (aber README:95 falsch, s. K3) |
| 7 | bilinear_mu.py | 0 / 1 s | REPRO / 1 s | ja |
| 8 | bilinear_mu_gpu.py | nicht ausgef. | NICHT_GETESTET | ja (GPU-Begründung korrekt) |
| 9 | box_vs_full.py | 0 / 256 s | REPRO / 256 s | ja |
| 10 | rh_consistency.py | 0 / 78 s | REPRO / 78 s | ja |
| 11 | mellin_bilinear.py | 0 / 15 s | REPRO / 15 s | ja |
| 12 | mellin_zeros.py | 0 / 141 s | REPRO / 141 s | ja |
| 13 | residual_factor.py | 0 / 0 s | REPRO / <1 s | ja |
| 14 | support_check.py | 0 / 5 s | REPRO / 5 s | ja |
| 15 | vaughan_box_identity.py | 0 / 111 s | REPRO / 111 s | ja |
| 16 | cone_check.py | 0 / 0 s | REPRO / <1 s | ja |
| 17 | moving.py | 0 / 1 s | REPRO / 1 s | ja |
| 18 | neutral.py | 0 / 1 s | REPRO / 1 s | ja |
| 19 | verify.py | 0 / 1 s | REPRO / 1 s | ja |
| 20 | kg_emt_check.py | 0 / 1 s | REPRO / 1 s | ja |
| 21 | laue_check.py | 0 / 1 s | REPRO / 1 s | ja |
| 22 | modelA_variational.py | 0 / 4 s | REPRO / 4 s | ja (Ziffern identisch; gespeicherte Quelle nutzt altes Label „vs −3 int V′f²", s. Anm. A1) |
| 23 | modelA_variational_eff.py | 0 / 8 s | REPRO / 8 s | ja |
| 24 | second_order_check.py | 0 / 0 s | REPRO / <1 s | ja (außer Befund-1-Darstellung, s. K1/K2) |
| 25 | walk_continuum.py | 0 / 1 s | REPRO / 1 s | ja |
| 26 | spur.py | 0 / 0 s | REPRO / <1 s | ja (Log byte-identisch mit histor. spur.log) |
| 27 | segment.py | 0 / 0 s | REPRO / <1 s | ja (durch eigenen Neulauf bestätigt) |
| 28 | gegenprobe.py | 0 / 0 s | REPRO / <1 s | ja (Log byte-identisch mit histor. Gegenstück) |
| 29 | theta_interval.py | 0 / 0 s | REPRO (indirekt) | ja |
| 30 | theta_tail_bounds.py | 0 / 0 s | REPRO (indirekt) | ja |
| 31 | forschung/replay.py | 124 / 900 s | NICHT_GETESTET / 900 s | ja (Einordnung s. Verdacht d) |
| 32 | check_symbolic.py | **2** / 0 s | REPRO / 1 s, ohne Code | **teilweise** (s. Verdacht b) |

**Zählung:** 30 REPRODUZIERT + 2 NICHT_GETESTET = 32 ✓. Aber die Klammer „davon 26 wörtlich ziffern-/bytegleich, 2 Bibliotheksmodule indirekt“ summiert 26+2=28≠30; die fehlenden 2 sind nicht zugeordnet (K5).

## 2. Eigene Neuausführungen (7 Läufe, alle `timeout 900`, rc=0, frische Kopien unter /tmp)

Kein Skript versuchte Netz, Downloads oder GPU-Nutzung (vorher per Quelltext geprüft, nachher stderr leer).

| Skript (Art) | Dauer | Vergleich mit Beleg |
|---|---|---|
| euler.py (kurz) | 0,5 s | byte-identisch mit euler.log **und** kontrollen.txt:3 |
| verify.py (kurz) | 0,5 s | byte-identisch mit verify.log |
| cone_check.py (kurz) | 0,02 s | byte-identisch mit cone_check.log |
| mellin_bilinear.py (länger) | 13,6 s | byte-identisch mit mellin_bilinear.log |
| check_symbolic.py | 0,6 s | rc=0; byte-identisch mit check_symbolic.log und symbolic-replay.log |
| segment.py (venv, flint 0.9.0) | 0,06 s | byte-identisch mit Beleg-segment.log **und** historischem segment.log |
| Kontrolllauf: second_order_check.py | <1 s | byte-identisch mit second_order_check.log (klärt Verdacht c) |

Damit sind 7 der 30 REPRODUZIERT-Einstufungen unabhängig bestätigt; die übrigen 23 wurden Beleg-für-Beleg (Log ↔ kontrollen.txt/MD-Referenz) abgeglichen — alle zitierten Werte stimmen mit den Logs und Referenzzeilen überein (geprüft: kontrollen.txt Z. 1–6, 19, 35–36, 45–61, 90–102, 111, 127–137, 179–191, 208–223, 251, 266–274, 282, 299–308, 311–330, 377–379, 410–412; RH_GRENZEN 28/75; KG_EMT 73–74/110/113–114; uhr-README 17/39/65/75; prim-README 90).

## 3. Die vier Verdachtspunkte

**(a) Zeilenangabe „kontrollen.txt:291“ — bestätigt, falsch.** kontrollen.txt:291 enthält die CFL-Formelzeile („|a| ≤ 1 ⇒ every root has modulus 1 …“); die abgekürzte Angabe `2.06e174` steht in **kontrollen.txt:303**. Korrektur K1.

**(b) check_symbolic.py mit Endecode 2 — bestätigt, Beleglage fehlerhaft.** quittung.json enthält **nur einen** Eintrag: exit 2, 0 s, Anmerkung „… wurde wiederholt“. Der erfolgreiche Wiederholungslauf (13:27:56→13:27:57, exit 0, 1 s) steht **nur** in quittung-lauf.jsonl — nicht in quittung.json. Die Berichtsbehauptung „beide Einträge in quittung.json“ (§4.5) ist falsch; die Tabellenzeile 32 nennt den exit-2-Fehlstart nicht. Die Einstufung REPRODUZIERT ist empirisch richtig (eigener Neulauf rc=0, byte-identisch), aber die Quittungskette ist unvollständig: quittung.json sollte den exit-0-Lauf enthalten. Korrektur K2 (Bericht) + K6 (quittung.json ergänzen).

**(c) Handnotiz „2.06e174“ — geklärt; heute gilt 2,0557·10²¹⁵, und der Berichts-Befund 1 selbst ist fehlerhaft.**
- Heute berechnet und von mir reproduziert (Kontrolllauf byte-identisch): Verhältnis E₃₀₀/E₁₀ = 2,0557…·10**215** (216 Ganzzahl-Stellen, log10 = 215,313).
- Gespeichert: kontrollen.txt:303 „2.06e174“ (dieselbe Zahl steht auch in uhr-README:75 als „≈ 10¹⁷⁴“); kein Roh-.out im Repo (suche bestätigt) — also unbelegbare Handnotiz.
- Exponentendifferenz heute ↔ gespeichert: **41 Größenordnungen**; nur die Mantisse (2,06 vs 2,0557) stimmt. Runden/Float-Rauschen erklärt das nicht; entweder Typos in der Handnotiz oder geänderte Skriptfassung am 04.12. — entscheidbar ist das ohne Rohzeile nicht.
- **Neuer Fehler:** Berichts-Befund 1 beschreibt den heutigen Wert als „207 Ziffern, ≈ 2,0557·10²⁰⁶“ — falsch, richtig sind **216 Stellen / 10²¹⁵**. Die Einstufung „Anmerkung, kein Wertebefund“ bleibt gleichwohl gerechtfertigt (Gespeichertes ist gekürzte Handnotiz, alle zertifizierenden Werte des Laufs sind ziffernidentisch, Einstufung STABIL/INSTABIL beide Male UNSTABIL). Korrekturen K1 + K2.

**(d) replay.py — Berichtszeile korrekt, Einordnung aber unvollständig.** Die Zeile 31 (exit 124, 900 s, 3 Negativkontrollen PASS, 160 Module STRENG_NANODA) stimmt exakt mit quittung.json und replay.log. Was der Bericht verschweigt: am selben Tag lief replay.py laut `REPRODUCTION.md` (Läufe 9 und 11, oraz 10) **elfmal vollständig durch**, Lauf 9 in 26:23 min, Lauf 11 in 26:28 min (Quittung belege/quittung.json). Der 900-s-Abbruch betraf nur den Numerik-Auditoren unter seiner eigenen Zeitgrenze. REPRODUCTION.md:99–101 stellt das richtig; der Numerikbericht sollte auf diese vollständigen Läufe verweisen, sonst entsteht der falsche Eindruck, ein vollständiger Lauf sei heute nie gelungen. Korrektur K4.

**Anmerkung A1:** kontrollen.txt:208–223 (modelA) zeigt altes Label „vs −3 int V′f²“, heutiger Lauf „vs 3 int [V-u*dV]“ — alle **Ziffern** der 16 Zeilen identisch (Bericht „ziffernidentisch“ also zutreffend); nur Skript-Wording hat sich geändert. Kein Korrekturbedarf, nur dokumentiert.

## 4. Korrekturvorschläge (Datei · Stelle · alt → neu)

- **K1** · NUMERICAL_REPRODUCTION_REPORT.md, Befund 1 · „steht in `forschung/belege/kontrollen.txt:291` die abgekürzte Angabe `2.06e174`“ → „steht in `forschung/belege/kontrollen.txt:303` (zusätzlich uhr-README:75 „≈ 10¹⁷⁴“) die abgekürzte Handnotiz `2.06e174`“.
- **K2** · NUMERICAL_REPRODUCTION_REPORT.md, Befund 1 · „(207 Ziffern, ≈ 2,0557·10²⁰⁶)“ → „(216 Ganzzahl-Stellen, ≈ 2,0557·10²¹⁵; Exponentendifferenz zur Handnotiz: 41 Größenordnungen; heutiger Wert durch Kontrolllauf byte-identisch reproduziert)“.
- **K3** · NUMERICAL_REPRODUCTION_REPORT.md, §2 Zeile 6 und §4.1 mumu_check · „README:95“ → „README:90“ (Inhalt „Gegenproben 4 → +1 …“ steht in Zeile 90).
- **K4** · NUMERICAL_REPRODUCTION_REPORT.md, §2 Zeile 31 / §4.4 / „Was nicht lief“ · nach dem Satz „… zeigt nur, dass es anläuft und bis dahin fehlerfrei ist“ ergänzen: „Vollständige Läufe desselben Tages: elf Replay-Läufe gemäß `REPRODUCTION.md` (Lauf 9: 26:23 min, Lauf 11: 26:28 min, Quittung `belege/quittung.json`); der 900-s-Abbruch betraf nur diesen Auditlauf unter seiner Zeitgrenze.“
- **K5** · NUMERICAL_REPRODUCTION_REPORT.md, Statistikzeile §2 · „30 × REPRODUZIERT (davon 26 wörtlich ziffern-/bytegleich, 2 Bibliotheksmodule indirekt)“ → Summe präzisieren, z. B. „(davon 28 mit eigenem Lauf — 26 wörtlich ziffern-/bytegleich geprüfte plus 2 byte-identische cmp-Vergleiche — sowie 2 Bibliotheksmodule indirekt)“ oder die tatsächliche eigene Zählung der 26 benennen.
- **K6** · forschung/belege/numerik-20261210/quittung.json · zweiten Eintrag für check_symbolic.py ergänzen (beginn 2026-12-10T13:27:56Z, ende 13:27:57Z, ende_code 0, dauer_s 1, Befehl/Hash wie im Fehlstart-Eintrag); Anmerkung des exit-2-Eintrags bleibt dann kongruent („wurde wiederholt“).
- **K7** · NUMERICAL_REPRODUCTION_REPORT.md, §4.5 und §6 · „beide Einträge in quittung.json“ → „beide Einträge in `quittung-lauf.jsonl`; `quittung.json` führt nur den Fehlstart (exit 2)“; in §6 die Datei `quittung-lauf.jsonl` als Beleg aufführen; zudem §6: „32 Dateien“ → **31** .log-Dateien (geprüft per ls; 32 trifft nur auf die Quittungseinträge zu); §2 Zeile 32 um den Fehlstart ergänzen: „erster Versuch exit 2 (falscher Pfad), Wiederholung exit 0, 1 s“.

## 5. Fazit

Die behauptete Reproduktion vom 10.12.2026 ist im Kern echt und vollständig belegt: 30 Skripte liefen, 7 davon wurden von mir unabhängig byte-identisch neu erzeugt, kein Zahlenwert des Berichts widerspricht den Belegen. FEHLERHAFT gilt der Dokumentation wegen K1–K7; alle sieben Korrekturen sind Text-/Belegpflege, keine berühren die numerischen Ergebnisse oder Urteile.

*Prüfumgebung: Python 3.14.10 (numpy 2.4.6, sympy 1.14.0, mpmath 1.4.1), venv flint 0.9.0 — identisch zur Berichtsangabe §1. Arbeitskopien: /tmp/numerik-pruefung-20261210/. Keine Datei im Repo verändert; einzige Schreibaktion ist diese Datei.*
