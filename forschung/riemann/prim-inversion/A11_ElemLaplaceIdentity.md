# A11-DIRECT – ElemLaplaceIdentity

**Lean-Modul:** [`ElemLaplaceIdentity.lean`](../../abdeckung/dossiers/beweisversuche/RH_A11/ElemLaplaceIdentity.lean)  
**Namensraum:** `RH.A11.Laplace`  
**Prüfstatus:** `-DwarningAsError=true`, 0 `sorry`, ausschließlich Standardaxiome `[propext, Classical.choice, Quot.sound]`.

## Inhalt

Direkte logarithmische Intervallintegration für den elementaren Zweifenster-Kern `W_*`
(`A = 6/5`, `B = 3/2`, `C = 15/8`, `q = 5/4`) — ohne allgemeine komplexe Mellin-Substitution:

- `elemW_exp_zero_of_one`: Für `u > 0` gilt `W_*(e^{-u}) = 0` (da `e^{-u} < 1 < A`).
- `mem_Ico_nat_mul_exp_iff`: `n e^{-u} ∈ [p, q) ⟺ u ∈ (log(n/q), log(n/p)]`.
- `log_div_pos_of_two_le`: Für `n ≥ 2` und `0 < q < 2` liegen alle Integrationsintervalle strikt in `(0, ∞)`.
- `laplace_Ioc_log_eval`: `∫_{log a}^{log b} e^{-su} du = (a^{-s} - b^{-s}) / s`.
- **`elemW_laplace_eq_cpow_mul_mellin`**: Für alle `n ≥ 2` und `s ≠ 0` gilt exakt
  `∫_0^∞ W_*(n e^{-u}) e^{-su} du = n^{-s} · Ŵ_*(s)`.

## Offen

Die Summen-Integral-Vertauschung für `T_*(e^u)` (über `integral_tsum`), der
Identitätssatz für `η(s) = (1 - 2^(1-s))ζ(s)` auf `{Re(s) > 0}`, die Kopplung mit
`FiniteTaylorContinuation.lean` und `riemannHypothesis_of_elem_product_identity`,
sowie der unbedingte arithmetische Producer und **`RiemannHypothesis`** bleiben **offen**.
