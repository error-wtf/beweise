# Nanoda-Verifikation je Deklaration

Stand des strikten Replays: 2026-12-21T15:38:02Z, Beleg `belege/replay-20261221`. Erzeugt von `tools/build_verification.py`; Maschinenfassung [NANODA_VERIFICATION.json](NANODA_VERIFICATION.json).

**8170 Deklarationen: 8170 NANODA_OK, 0 in Modulen mit privaten Deklarationen (je Name nicht unterscheidbar), 0 nicht geprüft (Basismodule).** Die Quittung zählt 8170 mit Nanoda nachgerechnete und 809 private Sätze.

| Gruppe | Typprotokoll | NANODA_OK | Modul teilgeprüft | nicht geprüft | privat (Quittung) |
|---|---:|---:|---:|---:|---:|
| Mathverify | 304 | 304 | 0 | 0 | 0 |
| Mathverify-Arbeitsbestand | 0 | 0 | 0 | 0 | 0 |
| Mathverify-SondeArbeitsbestand | 0 | 0 | 0 | 0 | 0 |
| Mathverify-Vorlagen | 10 | 10 | 0 | 0 | 0 |
| RH | 486 | 486 | 0 | 0 | 62 |
| RH-Eigen | 528 | 528 | 0 | 0 | 111 |
| RH-LeanBruecke | 15 | 15 | 0 | 0 | 4 |
| RH-PTATG | 130 | 130 | 0 | 0 | 42 |
| RH-Xi | 142 | 142 | 0 | 0 | 5 |
| SSZ-AbnahmeNegativ | 41 | 41 | 0 | 0 | 0 |
| SSZ-Abschluss | 59 | 59 | 0 | 0 | 6 |
| SSZ-ArbeitsFassungen | 10 | 10 | 0 | 0 | 0 |
| SSZ-Core | 490 | 490 | 0 | 0 | 0 |
| SSZ-Einzelbezug | 104 | 104 | 0 | 0 | 5 |
| SSZ-Fassungen | 0 | 0 | 0 | 0 | 0 |
| SSZ-Fusion | 54 | 54 | 0 | 0 | 4 |
| SSZ-GM | 594 | 594 | 0 | 0 | 0 |
| SSZ-GM-Korrektur | 1877 | 1877 | 0 | 0 | 167 |
| SSZ-Identifizierbarkeit | 92 | 92 | 0 | 0 | 0 |
| SSZ-NachtragMason | 114 | 114 | 0 | 0 | 31 |
| SSZ-NachtragSagnac | 11 | 11 | 0 | 0 | 0 |
| SSZ-Operatoren | 126 | 126 | 0 | 0 | 0 |
| SSZ-Originale | 528 | 528 | 0 | 0 | 4 |
| SSZ-Portal | 115 | 115 | 0 | 0 | 6 |
| SSZ-PortalHistorisch | 4 | 4 | 0 | 0 | 0 |
| SSZ-ProfilQNM | 80 | 80 | 0 | 0 | 1 |
| SSZ-Pruefquellen | 0 | 0 | 0 | 0 | 0 |
| SSZ-RadialP0 | 58 | 58 | 0 | 0 | 22 |
| SSZ-Teile | 169 | 169 | 0 | 0 | 0 |
| SSZ-TransportErg | 27 | 27 | 0 | 0 | 0 |
| SSZ-TransportFehler | 3 | 3 | 0 | 0 | 0 |
| SSZ-TraversalKernel | 12 | 12 | 0 | 0 | 2 |
| SSZ-TraversalKernelV1 | 22 | 22 | 0 | 0 | 0 |
| SSZ-Traversalsegmente | 123 | 123 | 0 | 0 | 3 |
| SSZ-Uhr | 445 | 445 | 0 | 0 | 27 |
| SSZ-V16 | 21 | 21 | 0 | 0 | 0 |
| SSZ-V17 | 8 | 8 | 0 | 0 | 0 |
| SSZ-V18 | 8 | 8 | 0 | 0 | 0 |
| SSZ-V19 | 10 | 10 | 0 | 0 | 0 |
| SSZ-V20 | 7 | 7 | 0 | 0 | 0 |
| SSZ-V21 | 9 | 9 | 0 | 0 | 0 |
| SSZ-V22 | 13 | 13 | 0 | 0 | 0 |
| SSZ-V23 | 14 | 14 | 0 | 0 | 0 |
| SSZ-V24 | 14 | 14 | 0 | 0 | 0 |
| SSZ-V25 | 1252 | 1252 | 0 | 0 | 305 |
| SSZ-Verwandt | 40 | 40 | 0 | 0 | 2 |
| Tor-Kontrollen | 1 | 1 | 0 | 0 | 0 |

## Grenzen

- NANODA_OK heißt: Der Nanoda-Lauf des Moduls hat so viele Sätze nachgerechnet, wie das Typprotokoll Einträge hat; dann ist jeder Eintrag des Moduls erfasst.
- NANODA_MODUL_TEILGEPRUEFT heißt: Das Modul hat private Deklarationen, die Nanoda nicht exportsieht; die Quittung zählt sie je Modul, das Typprotokoll unterscheidet sie je Name nicht. Für keinen Namen des Moduls wird NANODA_OK behauptet.
- NICHT_GEPRUEFT heißt: Basismodul mit diagnostischer Kompilierung ohne Nanoda-Lauf.
- NANODA_OK ist eine zweite, unabhängige Prüfung desselben elaborierten Satzes, keine Aussage über dessen Inhalt.
