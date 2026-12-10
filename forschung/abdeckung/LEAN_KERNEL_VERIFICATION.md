# Kernel-Verifikation je Deklaration

Stand des strikten Replays: 2026-12-10T13:27:09Z, Beleg `belege/replay-20261210` (ABGESCHLOSSEN), Lean Lean (version 4.35.0-rc4, x86_64-unknown-linux-gnu, commit c29b6dda4f7c20e3eeaa717c4e565663c5cfa364, Release).
Erzeugt von `tools/build_verification.py` aus der Quittung und den Typprotokollen; Maschinenfassung [LEAN_KERNEL_VERIFICATION.json](LEAN_KERNEL_VERIFICATION.json).

**2601 Einträge im Typprotokoll (2597 verschiedene Namen): 2601 LEAN_OK, 0 mit fremden Axiomen, 0 nicht im strengen Lauf.**

| Gruppe | Module | gezählt | Theoreme (Quittung) | Typprotokoll | davon LEAN_OK |
|---|---:|---:|---:|---:|---:|
| Mathverify | 33 | 33 | 302 | 302 | 302 |
| RH | 13 | 13 | 129 | 129 | 129 |
| RH-Eigen | 53 | 53 | 528 | 528 | 528 |
| SSZ-Core | 14 | 14 | 467 | 467 | 467 |
| SSZ-Fassungen | 10 | 10 | 0 | 0 | 0 |
| SSZ-GM | 25 | 25 | 594 | 594 | 594 |
| SSZ-Portal | 10 | 10 | 115 | 115 | 115 |
| SSZ-Uhr | 14 | 13 | 321 | 321 | 321 |
| SSZ-V16 | 2 | 2 | 21 | 21 | 21 |
| SSZ-V17 | 1 | 1 | 8 | 8 | 8 |
| SSZ-V18 | 1 | 1 | 8 | 8 | 8 |
| SSZ-V19 | 1 | 1 | 10 | 10 | 10 |
| SSZ-V20 | 1 | 1 | 7 | 7 | 7 |
| SSZ-V21 | 1 | 1 | 9 | 9 | 9 |
| SSZ-V22 | 1 | 1 | 13 | 13 | 13 |
| SSZ-V23 | 1 | 1 | 14 | 14 | 14 |
| SSZ-V24 | 1 | 1 | 14 | 14 | 14 |
| SSZ-Verwandt | 4 | 4 | 40 | 40 | 40 |
| Tor-Kontrollen | 1 | 0 | 1 | 1 | 1 |

## Abweichungen und Ausnahmen

- Nicht im strengen Lauf: 5 Module (ausgenommen, tor). Die zwei Tore sind bewusst rot; ihre Gründe stehen in der Quittung.
- Im Quelltext deklarierte Axiome: 0.
- Module mit `#print axioms`-Abfragen zu Konstanten anderer Module: 3 (`SSZ-Core/Audit`, `SSZ-Portal/Check`, `SSZ-V16/Audit`).
- Negativkontrollen des Laufs: {'axiom_sichtbar': True, 'sorry_rot': True, 'nanoda_lehnt_ab': True}.
- Namen, die in zwei Gruppen stehen: 4 (`volterraUminus.eq_1` in `Mathverify/Mathverify.VolterraCore` und `RH-Eigen/VolterraCore`, Quellen bytegleich; `volterraUplus.eq_1` in `Mathverify/Mathverify.VolterraCore` und `RH-Eigen/VolterraCore`, Quellen bytegleich; `volterra_difference_identity` in `Mathverify/Mathverify.VolterraCore` und `RH-Eigen/VolterraCore`, Quellen bytegleich; `volterra_states_equal_at_zero` in `Mathverify/Mathverify.VolterraCore` und `RH-Eigen/VolterraCore`, Quellen bytegleich).

## Grenzen

- LEAN_OK heißt: Die Deklaration wurde im strikten Lauf mit -DwarningAsError=true elaboriert; ein sorry oder ein admit hätte den Lauf beendet. Ihre Axiombasis enthält nur propext, Classical.choice und Quot.sound.
- LEAN_OK sagt nichts über die mathematische Bedeutung: Auch eine Zifferngleichung ist LEAN_OK. Ob ein Lean-Satz eine Manuskriptaussage beweist, untersucht der semantische Abdeckungsaudit (MANUSCRIPT_PROOF_COVERAGE.md).
- Leere Typprotokolle (Module ohne eigene Theoreme) sind über ihren Hash nicht eindeutig zuordenbar und hier nicht aufgeführt: 21 Dateien.
