# M1_CapCore — Grundlegende Schranken für das gedeckelte Funktional (T03/T05)

- **Lean-Datei:** [`../korrektur/M1CapCore.lean`](../korrektur/M1CapCore.lean)
- **Zugehörige Ziele:** T03 (`CappedGravityExistenceTarget`) und T05 (`CapCompactnessTarget`)
- **Prüfstand:** Exit 0 unter Lean 4 v4.35.0-rc4 mit `-DwarningAsError=true`, 0 `sorry`, 0 eigene `axiom`-Deklarationen. *(Noch nicht im älteren Voll-Replay vom 15.12.2026 in `forschung/module.json` registriert.)*

## Mathematischer Inhalt

Für das gedeckelte Gravitationsfunktional (`CapDomain p cap`, d. h. $-\mathrm{cap} \le y \le 0$ f.ü.) stellt dieses Modul alle elementaren Gewichtungs- und Energieabschätzungen bereit:

- `exp_sub_one_le_linear_of_le`, `cap_exp_neg4_sub_one_le`, `cap_exp_bounds`: Gleichmäßige Schranken an $e^{-4y}$, $e^{-2y}$ und die Differenz $e^{-4y} - 1$.
- `cap_W2_nonneg`, `cap_weightedV_nonneg`, `cap_matterT_nonneg`: Nichtnegativität der Energiebausteine.
- `cap_normSq_le_weightedNorm`, `cap_weightedNorm_le_exp_normSq`, `cap_matterV_le_weightedV`, `cap_mstar_normSq_le_weightedV`: Direkte Vergleiche zwischen gewichteten und flachen Normen/Potentialen.
- `cap_bounds_of_le`, `cap_y_abs_le`, `cap_cubic_grad_L2_bound`: Gleichmäßige $H^1$- und $L^6$-A-priori-Schranken aus einer Energieschranke $E$.
- `capInfimum_witness`, `capInfimum_eq_of_witness`: Wohlbestimmtheit des gedeckelten Infimums $e_{\mathrm{cap}}(Q)$ als `InfimumWitness`.
