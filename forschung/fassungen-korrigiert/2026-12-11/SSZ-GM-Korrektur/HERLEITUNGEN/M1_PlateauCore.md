# M1_PlateauCore — `quarticInfimum`, `BoundedField` und Plateau-Abschlusslogik (T09)

- **Lean-Datei:** [`../korrektur/M1PlateauCore.lean`](../korrektur/M1PlateauCore.lean)
- **Zugehöriges Ziel:** **T09** (`FinitePlateauTarget`, **noch in Arbeit**)
- **Prüfstand:** Exit 0 unter Lean 4 v4.35.0-rc4 mit `-DwarningAsError=true`, 0 `sorry`, Axiome laut `#print axioms`: `[propext, Classical.choice, Quot.sound]`. *(Noch nicht im älteren Voll-Replay vom 15.12.2026 in `forschung/module.json` registriert.)*

## Mathematischer Inhalt

1. **Eigenschaften von `quarticInfimum p Q` (alle unbedingt aus T06 und `quartic_strict_binding`):**
   - `quarticInfimum_witness`, `quarticInfimum_eq_of_witness`: Wohlbestimmtheit als `InfimumWitness`.
   - `quarticInfimum_pos`, `quarticInfimum_lt_mQ`: Strikte Schranken $0 < e(Q) < mQ$ für alle $Q > 0$.
   - `quarticInfimum_mono`: Monotonie in $Q$.
   - `quarticInfimum_scale_sq_le`: Für $t \ge 1$ gilt $e(tQ) \le t^2 e(Q)$.
   - `quarticInfimum_continuousAt`: Stetigkeit von $Q \mapsto e(Q)$ auf $(0, \infty)$.

2. **Verallgemeinerte Feldschranke `BoundedField d M`:**
   - Definiert $0 < d \le e^{y/2} \le M$ f.ü.
   - `boundedField_weight_bounds`: Explizite Schranken für $e^{-4y}$, $e^{-2y}$, $e^{2y}$ sowie $|y| \le 2 \max(|\log d|, |\log M|)$ als Grundlage für die spätere Verallgemeinerung der `SafeField`-Kompaktheit (`M1BoundedT08`).

3. **Reduktion von T09:**
   - `finite_plateau_target_of_analytic`: Reduziert `FinitePlateauTarget p` exakt auf drei offene analytische Verpflichtungen:
     1. `hrec`: $\forall Q > 0,\; e(Q) \le E^*$,
     2. `hQbar`: $\forall Q \ge \bar{Q},\; E^* \le e(Q)$,
     3. `hsub_min`: $\forall Q > 0,\; e(Q) < E^* \implies \exists u,\; \mathrm{GlobalMinimum}$.
