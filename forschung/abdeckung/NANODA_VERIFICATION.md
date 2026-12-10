# Nanoda-Verifikation je Deklaration

Stand des strikten Replays: 2026-12-10T13:27:09Z, Beleg `belege/replay-20261210`. Erzeugt von `tools/build_verification.py`; Maschinenfassung [NANODA_VERIFICATION.json](NANODA_VERIFICATION.json).

**2601 Deklarationen: 2014 NANODA_OK, 572 in Modulen mit privaten Deklarationen (je Name nicht unterscheidbar), 15 nicht geprüft (Basismodule).** Die Quittung zählt 2444 mit Nanoda nachgerechnete und 142 private Sätze.

| Gruppe | Typprotokoll | NANODA_OK | Modul teilgeprüft | nicht geprüft | privat (Quittung) |
|---|---:|---:|---:|---:|---:|
| Mathverify | 302 | 302 | 0 | 0 | 0 |
| RH | 129 | 100 | 29 | 0 | 11 |
| RH-Eigen | 528 | 222 | 306 | 0 | 111 |
| SSZ-Core | 467 | 467 | 0 | 0 | 0 |
| SSZ-Fassungen | 0 | 0 | 0 | 0 | 0 |
| SSZ-GM | 594 | 594 | 0 | 0 | 0 |
| SSZ-Portal | 115 | 81 | 34 | 0 | 6 |
| SSZ-Uhr | 321 | 111 | 196 | 14 | 12 |
| SSZ-V16 | 21 | 21 | 0 | 0 | 0 |
| SSZ-V17 | 8 | 8 | 0 | 0 | 0 |
| SSZ-V18 | 8 | 8 | 0 | 0 | 0 |
| SSZ-V19 | 10 | 10 | 0 | 0 | 0 |
| SSZ-V20 | 7 | 7 | 0 | 0 | 0 |
| SSZ-V21 | 9 | 9 | 0 | 0 | 0 |
| SSZ-V22 | 13 | 13 | 0 | 0 | 0 |
| SSZ-V23 | 14 | 14 | 0 | 0 | 0 |
| SSZ-V24 | 14 | 14 | 0 | 0 | 0 |
| SSZ-Verwandt | 40 | 33 | 7 | 0 | 2 |
| Tor-Kontrollen | 1 | 0 | 0 | 1 | 0 |

## Grenzen

- NANODA_OK heißt: Der Nanoda-Lauf des Moduls hat so viele Sätze nachgerechnet, wie das Typprotokoll Einträge hat; dann ist jeder Eintrag des Moduls erfasst.
- NANODA_MODUL_TEILGEPRUEFT heißt: Das Modul hat private Deklarationen, die Nanoda nicht exportsieht; die Quittung zählt sie je Modul, das Typprotokoll unterscheidet sie je Name nicht. Für keinen Namen des Moduls wird NANODA_OK behauptet.
- NICHT_GEPRUEFT heißt: Basismodul mit diagnostischer Kompilierung ohne Nanoda-Lauf.
- NANODA_OK ist eine zweite, unabhängige Prüfung desselben elaborierten Satzes, keine Aussage über dessen Inhalt.
