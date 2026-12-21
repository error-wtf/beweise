# M1_CapDichotomy — Energiespaltung und Schalendichte (T03/T05)

- **Lean-Datei:** [`../korrektur/M1CapDichotomy.lean`](../korrektur/M1CapDichotomy.lean)
- **Zugehörige Ziele:** T03 (`CappedGravityExistenceTarget`) und T05 (`CapCompactnessTarget`)
- **Prüfstand:** Exit 0 unter Lean 4 v4.35.0-rc4 mit `-DwarningAsError=true`, 0 `sorry`, 0 eigene `axiom`-Deklarationen. *(Noch nicht im älteren Voll-Replay vom 15.12.2026 in `forschung/module.json` registriert.)*

## Mathematischer Inhalt

Dieses Modul bereitet den Ausschluss der Dichotomie für das gedeckelte Funktional vor:

- `capShell`, `capShell_nonneg`, `capShell_integrable`, `capShell_integral_eq`: Nichtnegative integrierbare Schalendichte, die Materie- und Feldenergie in einem gemeinsamen Maß bündelt.
- `cap_partialD_complement`: Partielle Ableitung der Komplementärmaske $1 - \chi$.
- `cap_energy_split_le`: Kontrollierte Zerlegung der Gesamtenergie in Innen- und Außenteil unter einer Ringmaske `m : Mask` mit expliziten Abschneidekosten.
