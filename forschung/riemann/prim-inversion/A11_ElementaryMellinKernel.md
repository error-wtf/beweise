# A11-ALT – ElementaryMellinKernel

**Lean-Modul:** [`ElementaryMellinKernel.lean`](../../abdeckung/dossiers/beweisversuche/RH_A11/ElementaryMellinKernel.lean)  
**Namensraum:** `RH.A11.Elem`  
**Prüfstatus:** `-DwarningAsError=true`, 0 `sorry`, ausschließlich Standardaxiome `[propext, Classical.choice, Quot.sound]`.

## Inhalt

Elementarer, stückweise konstanter Testkern auf zwei logarithmisch gleich langen
Intervallen in `(1, 2)`:

- `A = 6/5`, `B = 3/2`, `C = 15/8`, `q = 5/4` mit `B/A = C/B = q`.
- `W_*(y) = 1_{[A, B)}(y) - 1_{[B, C)}(y)`.

Bewiesene Hauptsätze:
- `elem_order`, `elem_ratios`: `1 < A < B < C < 2` und geometrisches Verhältnis `q = 5/4`.
- `elemW_measurable`, `elemW_support_subset`, `elemW_abs_le_one`: Messbarkeit, Träger in `(1, 2)`, Beschränktheit.
- `elemW_haar_moment_zero`: exaktes Nullmoment `∫_0^∞ W_*(y) / y dy = 0`.
- `elemMellin_eq_closed`: geschlossene Mellin-Transformierte `Ŵ_*(s) = -A^s (q^s - 1)² / s` für `s ≠ 0`.
- `elemMellinClosed_ne_zero_of_re_ne_zero`: **Nichtverschwindung für alle `Re(s) ≠ 0`** (da `|q^s| = q^(Re s) ≠ 1`).
- `elemT_term_support`: exakte Reduktion auf zwei endliche Möbius-Intervalle.

## Offen

Dieser Kern liefert einen unabhängigen direkten Mellin–Landau-Consumer ohne unendliche
Faltung. Der zugehörige arithmetische Producer `T_*(X) ≥ -C_ε X^{-1/2+ε}` (bzw. ein
bewiesener Transfer vom dyadischen Kern) und **`RiemannHypothesis`** bleiben **offen**.
