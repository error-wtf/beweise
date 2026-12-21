# M1_FlatThreshold — Abschluss von T01 (`FlatThresholdTarget`)

- **Lean-Datei:** [`../korrektur/M1FlatThreshold.lean`](../korrektur/M1FlatThreshold.lean)
- **Bewiesenes Hauptziel:** **T01** — `SSZ.M1.flat_threshold_target (p : Parameters) : FlatThresholdTarget p` (Zieltyp wortgleich unverändert)
- **Prüfstand:** Exit 0 unter Lean 4 v4.35.0-rc4 mit `-DwarningAsError=true`, 0 `sorry`, 0 eigene `axiom`-Deklarationen. *(Noch nicht im älteren Voll-Replay vom 15.12.2026 in `forschung/module.json` registriert.)*

## Mathematischer Inhalt

Das Modul beweist das vollständige Schwellwertverhalten des flachen Funktionals mit einer expliziten kritischen Ladung `flatQc p > 0`:

1. **Kritische Ladung und Energieverhalten:**
   - `flatQc (p : Parameters) : ℝ`, `flatQc_pos`: Definition und Positivität der kritischen Ladung $Q_c > 0$.
   - `flatInfimum_eq_mQ_of_le_Qc`: Für $0 < Q \le Q_c$ ist $e_{\mathrm{flat}}(Q) = m Q$.
   - `flatInfimum_lt_mQ_of_Qc_lt`: Für $Q > Q_c$ gilt die strikte Bindung $e_{\mathrm{flat}}(Q) < m Q$.

2. **Nichtexistenz und Existenz von Minimierern:**
   - `flat_no_minimum_below_Qc`: Für $0 < Q < Q_c$ existiert kein globaler Minimierer.
   - `flat_minimum_above_Qc`: Für $Q > Q_c$ existiert (mittels [`M1FlatClosure.flat_compactness_target`](M1_FlatClosure.md)) ein globaler Minimierer.
   - `flat_endpoint_minimum`: Am kritischen Punkt $Q = Q_c$ selbst wird das Infimum $m Q_c$ durch einen globalen Minimierer angenommen.

3. **Haupttheorem:**
   - `flat_threshold_target (p : Parameters) : FlatThresholdTarget p`.
