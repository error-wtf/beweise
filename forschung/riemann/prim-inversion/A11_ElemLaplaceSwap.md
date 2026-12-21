# A11-DIRECT – ElemLaplaceSwap

**Lean-Modul:** [`ElemLaplaceSwap.lean`](../../abdeckung/dossiers/beweisversuche/RH_A11/ElemLaplaceSwap.lean)  
**Namensraum:** `RH.A11.Swap`  
**Prüfstatus:** `-DwarningAsError=true`, 0 `sorry`, ausschließlich Standardaxiome `[propext, Classical.choice, Quot.sound]`.

## Inhalt

Vollständiger Summen-Integral-Austausch für den elementaren Zweifenster-Producer `elemT(e^u)`:

- `elemLogLen_eq`, `elemLogLen_pos`: konstante Trägerlänge `L = log(C/A) = log(25/16) > 0`.
- `elemIntegrand_aestronglyMeasurable`, `elemIntegrand_eq_zero_of_not_mem`: Messbarkeit und Träger in `Ioc (log(n/C)) (log(n/A))`.
- `elemIntegrand_lintegral_enorm_le`: explizite `ENNReal`-Majorante `L · C^σ · n^{-1-σ}` (`σ = Re(s) > 0`).
- `elemT_mul_exp_eq_tsum`: punktweise endlicher Träger der Möbius-Summe für jedes `u > 0`.
- **`elemT_laplace_eq_LSeries_mul_mellin`**: Für alle `s : ℂ` mit `0 < Re(s)` gilt exakt
  `∫_0^∞ T_*(e^u) e^{-su} du = (LSeries μ (1 + s) - 1) · Ŵ_*(s)` (über `MeasureTheory.integral_tsum`).

## Nächster Schritt

Vollständige Kopplung mit `eta`-Holomorphie (`(s-1)η(s) = (1-2^{1-s})J(s-1)`),
`FiniteTaylorContinuation.lean` und `riemannHypothesis_of_elem_product_identity`.
Der unbedingte arithmetische Producer und **`RiemannHypothesis`** bleiben **offen**.
