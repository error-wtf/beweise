# Nanoda-Verifikation je Deklaration

Stand des strikten Replays: 2026-12-13T20:39:28Z, Beleg `belege/replay-20261211`. Erzeugt von `tools/build_verification.py`; Maschinenfassung [NANODA_VERIFICATION.json](NANODA_VERIFICATION.json).

**4903 Deklarationen: 4077 NANODA_OK, 811 in Modulen mit privaten Deklarationen (je Name nicht unterscheidbar), 15 nicht geprüft (Basismodule).** Die Quittung zählt 4672 mit Nanoda nachgerechnete und 216 private Sätze.

| Gruppe | Typprotokoll | NANODA_OK | Modul teilgeprüft | nicht geprüft | privat (Quittung) |
|---|---:|---:|---:|---:|---:|
| Mathverify | 302 | 302 | 0 | 0 | 0 |
| Mathverify-Arbeitsbestand | 0 | 0 | 0 | 0 | 0 |
| Mathverify-SondeArbeitsbestand | 0 | 0 | 0 | 0 | 0 |
| Mathverify-Vorlagen | 10 | 10 | 0 | 0 | 0 |
| RH | 129 | 100 | 29 | 0 | 11 |
| RH-Eigen | 528 | 222 | 306 | 0 | 111 |
| RH-LeanBruecke | 15 | 1 | 14 | 0 | 4 |
| SSZ-AbnahmeNegativ | 41 | 41 | 0 | 0 | 0 |
| SSZ-Abschluss | 59 | 33 | 26 | 0 | 6 |
| SSZ-ArbeitsFassungen | 10 | 10 | 0 | 0 | 0 |
| SSZ-Core | 467 | 467 | 0 | 0 | 0 |
| SSZ-Einzelbezug | 104 | 78 | 26 | 0 | 5 |
| SSZ-Fassungen | 0 | 0 | 0 | 0 | 0 |
| SSZ-GM | 594 | 594 | 0 | 0 | 0 |
| SSZ-GM-Korrektur | 1025 | 1025 | 0 | 0 | 0 |
| SSZ-Identifizierbarkeit | 92 | 92 | 0 | 0 | 0 |
| SSZ-NachtragMason | 114 | 46 | 68 | 0 | 31 |
| SSZ-NachtragSagnac | 11 | 11 | 0 | 0 | 0 |
| SSZ-Operatoren | 126 | 126 | 0 | 0 | 0 |
| SSZ-Originale | 197 | 197 | 0 | 0 | 0 |
| SSZ-Portal | 115 | 81 | 34 | 0 | 6 |
| SSZ-PortalHistorisch | 4 | 4 | 0 | 0 | 0 |
| SSZ-ProfilQNM | 80 | 62 | 18 | 0 | 1 |
| SSZ-Pruefquellen | 0 | 0 | 0 | 0 | 0 |
| SSZ-RadialP0 | 58 | 3 | 55 | 0 | 22 |
| SSZ-Teile | 169 | 169 | 0 | 0 | 0 |
| SSZ-TransportErg | 27 | 27 | 0 | 0 | 0 |
| SSZ-TransportFehler | 3 | 3 | 0 | 0 | 0 |
| SSZ-TraversalKernel | 12 | 0 | 12 | 0 | 2 |
| SSZ-TraversalKernelV1 | 22 | 22 | 0 | 0 | 0 |
| SSZ-Traversalsegmente | 123 | 103 | 20 | 0 | 3 |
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
