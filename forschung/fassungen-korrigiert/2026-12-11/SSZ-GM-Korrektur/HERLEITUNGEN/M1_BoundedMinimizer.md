# M1_BoundedMinimizer — Minimiererexistenz aus konvergenter `BoundedField`-Folge (T09)

- **Lean-Datei:** [`../korrektur/M1BoundedMinimizer.lean`](../korrektur/M1BoundedMinimizer.lean)
- **Zugehöriges Ziel:** **T09** (`FinitePlateauTarget`, **noch in Arbeit**)
- **Prüfstand:** Exit 0 unter Lean 4 v4.35.0-rc4 mit `-DwarningAsError=true`, 0 `sorry`, Axiome laut `#print axioms`: `[propext, Classical.choice, Quot.sound]`. *(Noch nicht im älteren Voll-Replay vom 15.12.2026 in `forschung/module.json` registriert.)*

## Mathematischer Inhalt

Dieses Modul schließt den allgemeinen Minimiererbeweis für jede `BoundedField d M`-Minimierungsfolge ab, deren Grenzprofile `(fLim, yLim)` extrahiert sind:

- `bounded_weighted_integral_tendsto`: Dominierte Konvergenz für gewichtete Integrale $\int w_n g_n \to \int w g$ bei $0 \le w_n \le M$, $w_n \to w$ f.ü. und $g_n \to g$ in $L^1$.
- `bounded_potential_L1_tendsto`: $L^1$-Konvergenz $\int |U(\rho_n) - U(\rho)| \to 0$ aus $\int |\rho_n - \rho| \to 0$ mittels `M1FlatClosure.flat_potential_lipschitz` (exakte Lipschitz-Konstante $m^2$).
- `grad_energy_lsc_of_weak_L2`: Schwache Unterhalbstetigkeit der quadrierten $L^2$-Gradientennorm.
- `bounded_quartic_global_min_of_limits`: Kombiniert starke $L^2$-Konvergenz der Materie, f.ü.-Konvergenz des Feldes, schwache $L^2$-Konvergenz aller Gradienten, `bounded_weighted_integral_tendsto`, Bolzano–Weierstrass auf $(T_n, T_{\mathrm{re},n}, W_{2,n}, W_{4,n})$ und [`M1BoundedT08.weighted_W4_lsc_of_bounded`](M1_BoundedT08.md) zu:
  - `QuarticAdmissible p fLim yLim`,
  - `quarticEnergy p Q fLim yLim ≤ e`,
  - `∃ u : QuarticDomain p, SSZPaper.GlobalMinimum (quarticFunctional p Q) u`.
