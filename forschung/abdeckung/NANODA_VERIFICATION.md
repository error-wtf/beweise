# Nanoda-Verifikation je Deklaration

Stand des strikten Replays: 2026-12-10T22:44:48Z, Beleg `belege/replay-20261210`. Erzeugt von `tools/build_verification.py`; Maschinenfassung [NANODA_VERIFICATION.json](NANODA_VERIFICATION.json).

**3180 Deklarationen: 2428 NANODA_OK, 737 in Modulen mit privaten Deklarationen (je Name nicht unterscheidbar), 15 nicht geprüft (Basismodule).** Die Quittung zählt 2974 mit Nanoda nachgerechnete und 191 private Sätze.

| Gruppe | Typprotokoll | NANODA_OK | Modul teilgeprüft | nicht geprüft | privat (Quittung) |
|---|---:|---:|---:|---:|---:|
| Mathverify | 302 | 302 | 0 | 0 | 0 |
| Mathverify-Arbeitsbestand | 0 | 0 | 0 | 0 | 0 |
| Mathverify-SondeArbeitsbestand | 0 | 0 | 0 | 0 | 0 |
| Mathverify-Vorlagen | 0 | 0 | 0 | 0 | 0 |
| RH | 129 | 100 | 29 | 0 | 11 |
| RH-Eigen | 528 | 222 | 306 | 0 | 111 |
| RH-LeanBruecke | 15 | 1 | 14 | 0 | 4 |
| SSZ-AbnahmeNegativ | 41 | 41 | 0 | 0 | 0 |
| SSZ-Abschluss | 51 | 25 | 26 | 0 | 6 |
| SSZ-ArbeitsFassungen | 10 | 10 | 0 | 0 | 0 |
| SSZ-Core | 467 | 467 | 0 | 0 | 0 |
| SSZ-Einzelbezug | 92 | 78 | 14 | 0 | 2 |
| SSZ-Fassungen | 0 | 0 | 0 | 0 | 0 |
| SSZ-GM | 594 | 594 | 0 | 0 | 0 |
| SSZ-Identifizierbarkeit | 41 | 41 | 0 | 0 | 0 |
| SSZ-NachtragMason | 114 | 46 | 68 | 0 | 31 |
| SSZ-NachtragSagnac | 11 | 11 | 0 | 0 | 0 |
| SSZ-Operatoren | 107 | 107 | 0 | 0 | 0 |
| SSZ-Portal | 115 | 81 | 34 | 0 | 6 |
| SSZ-PortalHistorisch | 4 | 4 | 0 | 0 | 0 |
| SSZ-ProfilQNM | 48 | 30 | 18 | 0 | 1 |
| SSZ-Pruefquellen | 0 | 0 | 0 | 0 | 0 |
| SSZ-RadialP0 | 5 | 0 | 5 | 0 | 2 |
| SSZ-TransportErg | 7 | 7 | 0 | 0 | 0 |
| SSZ-TransportFehler | 1 | 1 | 0 | 0 | 0 |
| SSZ-TraversalKernel | 0 | 0 | 0 | 0 | 0 |
| SSZ-TraversalKernelV1 | 0 | 0 | 0 | 0 | 0 |
| SSZ-Traversalsegmente | 32 | 12 | 20 | 0 | 3 |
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
