# Green-Bilanz und Gegenmodell

[Analytischer Bericht](RH_ABSCHLUSS.md) · [Prüfvermerk](INTEGRITY_V3.md) · [Rechenprotokoll](replay.txt)

**Forschungsstand vom 26.12.2026.** Dieser Nachtrag prüft die [Weyl–Volterra-Vorlage](https://github.com/error-wtf/Riemann-Zeta-Zero-Finding-Suite/blob/2ec72af9b67ca3563142f797d8a79bc99255e70c/docs/RH_PROOF_CANDIDATE_COMPLETE.md). Die positiven Halbgeradenenergien stimmen beim Matching überein. Das Gegenmodell widerlegt den Schluss von diesen Bedingungen auf Nullstellenfreiheit. Es ist eine andere Funktion als der Riemann-Kern. Die RH-Verpflichtungen im Lean-Archiv bleiben unverändert.

Der Bericht und die Rechenprogramme stammen aus der assistierten Portalprüfung. Die nachstehende Kontrolle ist eine lokale Reproduktion im frischen Verzeichnis. Sie enthält keine externe Begutachtung und keinen neuen Lean-Satz. Die ältere Intervallquittung und die Randpolynome sind Vergleichseingaben. Das zweite Profilprogramm berechnet die Intervallgrenzen unabhängig davon.

## Reproduktion

Im Verzeichnis dieses Dokuments mit Python 3.14, python-flint 0.9.0, SymPy 1.14.0 und mpmath 1.4.1 ohne Optimierungsflag ausführen.

    sha256sum -c INPUTS.sha256
    python scripts/independent_profile.py
    python scripts/verify_compact.py
    python scripts/global_check.py
    sha256sum -c RESULTS.sha256

Die Hashprüfung verlangt bytegleiche Ausgaben. Auf abweichenden Plattformen sind mögliche Unterschiede der Zahlendarstellung separat zu prüfen.

## Interner Review für Profil, Schur-Abschätzung und Gegenmodell

| ID | Status | Priorität | Evidenz | Fundstelle und Maßnahme |
|---|---|---|---|---|
| P01 | PASS | P1 | L1 | Bericht §2, A=10 und L=1 beibehalten, erledigt |
| P02 | PASS | P0 | L1 | Bericht §§4–5, Bilanz getrennt von Nullstellenformel geprüft, erledigt |
| P03 | PASS | P1 | L1 | independent_profile.py und Bericht §3, Quotient und Restglied neu hergeleitet, erledigt |
| P04 | PASS | P1 | L1 | INPUTS.sha256 und RESULTS.sha256, Eingaben und Sollwerte vor dem Wiederholungslauf fixiert, erledigt |
| P05 | JUDGMENT | P2 | L0 | Bericht §5, algebraische Konstruktion ohne empirische Vorhersage, entfällt |
| P06 | PASS | P1 | L1 | INTEGRITY_V3.md, Verfeinerung der Abschätzung dokumentiert, erledigt |
| P07 | PARTIAL | P1 | L1 | replay.txt, lokale Reproduktion durchgeführt, externe Kontrolle offen |
| P08 | PASS | P0 | L1 | global_check.py und Bericht §§4–6, reelle Negativkontrolle und Gegenmodell geprüft, erledigt |
