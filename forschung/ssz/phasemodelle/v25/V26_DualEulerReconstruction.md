# V26: `DualEulerReconstruction` — Zwei unabhängige Rekonstruktionen & Varianzdefekt

- **Lean-Datei:** [`beweisversuche/V26_SagnacClosure/DualEulerReconstruction.lean`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/DualEulerReconstruction.lean)
- **Axiom-/Compile-Protokoll:** [`DualEulerReconstruction.compile.log`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/DualEulerReconstruction.compile.log)
- **Prüfstand:** Exit 0 unter Lean 4 `v4.35.0-rc4` mit `-DwarningAsError=true`, **0 `sorry`**, `#print axioms`: ausschließlich `[propext, Classical.choice, Quot.sound]`.

## Bewiesene Sätze

- **Zwei Rekonstruktionen** aus positiven Laufzeiten $(a, b)$ und unabhängig bestimmter Referenzlaufzeit $T_0 > 0$:
  $D_{\mathrm{rel}} = 2\sqrt{ab}/(a+b)$, $D_{\mathrm{sum}} = \sqrt{2T_0/(a+b)}$, $V = D_{\mathrm{rel}}^2 - D_{\mathrm{sum}}^2 = 2(T_H - T_0)/(a+b)$.
- `betaD_sq_add_dRel_sq` ($\beta^2 + D_{\mathrm{rel}}^2 = 1$), `betaD_sq_add_dSum_sq` ($\beta^2 + D_{\mathrm{sum}}^2 = 1 - V$), `dRel_eq_dSum_iff_tHarm_eq` ($D_{\mathrm{rel}} = D_{\mathrm{sum}} \iff T_H = T_0$).
- **Komplexe Dual-Euler-Koordinaten:** `zRel_normSq` ($\|z_{\mathrm{rel}}\|^2 = 1$), `zSum_normSq` ($\|z_{\mathrm{sum}}\|^2 = 1 - V$), `zRel_eq_zSum_iff_tHarm_eq`.
- **Anti-Zirkularität:** `defectV_neg_counterexample` ($a=b=1, T_0=2 \Rightarrow V = -1 < 0$).
- **Brücke zu `SagnacTraversalVariance`:** `seg_defectV_eq_normalized_variance` ($V = \sum \ell_i w_i (\beta_i - \beta_{\mathrm{eff}})^2 / \sum \ell_i w_i$), `seg_defectV_nonneg`, `seg_defectV_lt_one`, `seg_dSum_le_dRel`.

## Grenzen
- Der Varianzdefekt $V$ misst im stationären Traversalmodell die normierte gewichtete Profilvarianz — nicht unmittelbar Raumzeitkrümmung.
- Wird $T_0$ tautologisch als $T_H$ definiert, verschwindet $V$ trivial.
