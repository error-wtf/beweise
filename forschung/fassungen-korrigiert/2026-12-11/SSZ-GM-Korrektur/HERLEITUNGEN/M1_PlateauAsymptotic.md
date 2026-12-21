# M1_PlateauAsymptotic — Asymptotische Plateauenergie `E* = sup_{Q>0} e(Q)` (T09)

- **Lean-Datei:** [`../korrektur/M1PlateauAsymptotic.lean`](../korrektur/M1PlateauAsymptotic.lean)
- **Zugehöriges Ziel:** **T09** (`FinitePlateauTarget`, **noch in Arbeit**)
- **Prüfstand:** Exit 0 unter Lean 4 v4.35.0-rc4 mit `-DwarningAsError=true`, 0 `sorry`, Axiome laut `#print axioms`: `[propext, Classical.choice, Quot.sound]`. *(Noch nicht im älteren Voll-Replay vom 15.12.2026 in `forschung/module.json` registriert.)*

## Mathematischer Inhalt

Aufbauend auf der unbedingten gleichmäßigen oberen Schranke `M1PlateauRecovery.quarticInfimum_uniform_upper` etabliert dieses Modul die asymptotische Plateauenergie
$$E^* := \mathrm{asymptoticPlateau}(p) = \sup_{Q > 0} \mathrm{quarticInfimum}(p, Q)$$
ohne Zusatzannahmen:

- `recoveryUpperConst p = (72 + 2π³)ℓ / (4πG)` und `recoveryUpperConst_pos`.
- `quarticInfimum_le_asymptoticPlateau`: Automatisch $\forall Q > 0,\; e(Q) \le E^*$ (`hrec`).
- `asymptoticPlateau_pos`: Strikte Positivität $0 < E^*$.
- `asymptoticPlateau_le_recoveryUpper`: Endlichkeit $E^* \le \frac{(72 + 2\pi^3)\ell}{4\pi G} < \infty$.
- `quarticInfimum_tendsto_asymptoticPlateau`: $\mathrm{quarticInfimum}(p, Q) \to E^*$ für $Q \to \infty$.
- `finite_plateau_target_of_Qbar_and_submin`: Reduziert `FinitePlateauTarget p` exakt auf die zwei verbleibenden analytischen Aussagen:
  1. `hQbar`: $\exists \bar{Q} > 0,\; E^* \le \mathrm{quarticInfimum}(p, \bar{Q})$,
  2. `hsub_min`: $\forall Q > 0,\; e(Q) < E^* \implies \exists u,\; \mathrm{GlobalMinimum}$.
