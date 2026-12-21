# M1_CapTightness — Stetigkeit, Skalierung und lokale Masse im gedeckelten Modell (T03/T05)

- **Lean-Datei:** [`../korrektur/M1CapTightness.lean`](../korrektur/M1CapTightness.lean)
- **Zugehörige Ziele:** T03 (`CappedGravityExistenceTarget`) und T05 (`CapCompactnessTarget`)
- **Prüfstand:** Exit 0 unter Lean 4 v4.35.0-rc4 mit `-DwarningAsError=true`, 0 `sorry`, 0 eigene `axiom`-Deklarationen. *(Noch nicht im älteren Voll-Replay vom 15.12.2026 in `forschung/module.json` registriert.)*

## Mathematischer Inhalt

Dieses Modul etabliert die Nichtverschwindungs- und Konzentrationsschranken für Minimierungsfolgen des gedeckelten Funktionals:

- `capInfimum_continuous_at`: Stetigkeit von $Q \mapsto e_{\mathrm{cap}}(Q)$ auf $(0, \infty)$.
- `field_six_scale_bound`: Gleichmäßige $L^6$-Skalierungsschranke für das Gravitationsfeld $y$ über $W_2(y)$.
- `cap_minimizing_rho2_gap`: Positive $L^2$-Dichtelücke $\int \rho^2 \ge \delta > 0$ aus der strikten Bindung $e < mQ$ (Ausschluss von Diffusion).
- `cap_minimizing_local_mass`: Existenz einer Translationsfolge $a_n \in \mathbb{R}^3$, sodass eine strikt positive Mindestmasse in einer festen Einheitskugel um $a_n$ konzentriert bleibt.
