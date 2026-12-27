# Umfang der Prüfung

**B11–B12** · Acht Module, 22 Theoreme und vier Definitionen. Lean prüft die tatsächlichen Typen, einschließlich der Voraussetzungen in PTATGMain. Lean.collectAxioms prüft 43 Konstanten einschließlich erzeugter Hilfsnamen transitiv. Zugelassen sind nur propext, Classical.choice und Quot.sound. DEPS zeigt direkte interne Abhängigkeiten. leanchecker ist ein Kernel-Replay, Nanoda die getrennte Prüfung der exportierten Theoreme. Keine unabhängige mathematische Begutachtung der analytischen Abschnitte.

**Revision 5** · Das unveränderte verify.sh wurde separat mit Python-Flint 0.9.0 reproduziert, einschließlich des Zertifikats. Alle sechs Module wurden zusätzlich mit leanchecker geprüft. Die ursprüngliche Liste von 65 ausgewählten Theoremen ist eine Teilmenge des vollständigen Quellbestands von 116 theorem- und 33 def-Deklarationen. AuditV5.lean ergänzt die 149 Typen und Axiomlisten. Die 65 werden nicht zu den 116 addiert.

## Wiederholung

1. Im gepinnten Mathlib-Umfeld hier `bash verify.sh` für den isolierten B12-Lauf. Die Sortierung beim Protokollvergleich berücksichtigt nur die nicht garantierte Ausgabereihenfolge. Der Ordner enthält zusätzlich AuditV5.lean, das ausschließlich für den getrennten V5-Lauf bestimmt ist.
2. Für den unabhängigen Lauf ein leeres Build-Verzeichnis B anlegen, vorne in LEAN_PATH setzen. In der Reihenfolge aus verify.sh mit `lean -DwarningAsError=true -o "$B/$m.olean" "$m.lean"` kompilieren. Dann `python3 -IB independent.py`. Der Vergleich umfasst die Namen aller exportierten Theoreme ohne Duplikate.
3. Für V5 mit einem separaten leeren B unter `BUILD_DIR="$B" bash ../rh-green-v5/verify.sh` bauen. B vorne in LEAN_PATH aufnehmen, `lean -DwarningAsError=true AuditV5.lean` und leanchecker pro Modul ausführen. Für Nanoda `python3 -IB independent.py --v5` bzw. `python3 -IB independent.py --v5 --all-v5`. Der letzte Digest bezieht sich jeweils auf die unveränderte Standardausgabe vor dem angehängten Status.

| ID | Status | Priorität | Evidenz | Befund und Maßnahme |
|---|---|---|---|---|
| P01 | PASS | P1 | L1 | Fenster unverändert, r und q aus Trapez- und Restschranke gewählt |
| P02 | PASS | P0 | L1 | §2 nutzt klassische unbedingte Sätze, §5 vermeidet den divergenten Integraltausch |
| P03 | PASS | P1 | L1 | §§3–5 trennen signierte Koeffizienten von absoluten Resten |
| P04 | PASS | P1 | L1 | INPUTS.sha256 vor isoliertem Replay, feste rationale Tests in check.py |
| P05 | JUDGMENT | P2 | L0 | Rationales Testfenster prüft nur die Algebra, keine empirische Kalibrierung |
| P06 | PASS | P1 | L1 | §1 trennt kurze Verschiebungen von der Gesamtsumme |
| P07 | PARTIAL | P1 | L1 | Lean und Nanoda für Teilsätze, analytischer Transfer und Fachreview offen |
| P08 | PASS | P0 | L1 | §7 konstruiert bewegliche Gegenpunkte und grenzt den Ursprung explizit ab |
