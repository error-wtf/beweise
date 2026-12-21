# V27 – DiscreteSagnacTicks

**Lean-Modul:** [`DiscreteSagnacTicks.lean`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/DiscreteSagnacTicks.lean)  
**Namensraum:** `SSZ.V27`  
**Prüfstatus:** `-DwarningAsError=true`, 0 `sorry`, ausschließlich Standardaxiome `[propext, Classical.choice, Quot.sound]`.

## Inhalt

Dieses Modul formalisiert die diskrete Sagnac-Kinematik aus positiven ganzzahligen
Tick-Anzahlen `n₊, n₋ : ℕ` (`0 < n₊`, `0 < n₋`) und einer positiven Zeiteinheit `τ > 0`
mit `t₊ = n₊ · τ` und `t₋ = n₋ · τ`.

| Theorem | Aussage |
| :--- | :--- |
| `tickBeta_indep_tau`, `tickD_indep_tau`, `tickGamma_indep_tau` | `β`, `D` und `γ` sind exakt unabhängig von `τ > 0`. |
| `tick_unit_circle` | `β² + D² = 1` für alle positiven Tick-Anzahlen. |
| `abs_tickBeta_lt_one` | Strikte Subluminalität `\|β\| < 1`. |
| `tickD_mul_tickGamma` | Reziprozität `D · γ = 1`. |
| `tickBeta_div_factor`, `tickD_div_factor`, `canonical_gcd_reduction` | Kanonische Kürzung durch `g = gcd(n₊, n₋)` erhält `β` und `D` und liefert teilerfremde Tick-Zahlen. |
| `fixed_budget_level_count` | Bei festem Segmentbudget `N = n₊ + n₋ ≥ 2` gibt es genau `N - 1` positive Geschwindigkeitsstufen. |
| `fixed_budget_step` | Konstante Schrittweite `2 / N` zwischen benachbarten Stufen. |
| `fixed_budget_max_beta` | Maximale Geschwindigkeit `β_max = 1 - 2 / N`. |
| `fixed_budget_rest_iff_even` | Der Ruhezustand `β = 0` liegt genau dann im Raster, wenn `N` gerade ist. |
| `tickBeta_dense_in_open_unit_interval` | Die rationalen Tick-Geschwindigkeiten liegen dicht in `(-1, 1)`. |

## Methodische Einordnung

Diese Resultate sind rein mathematische Eigenschaften positiver ganzzahliger Tick-Verhältnisse.
Eine physikalische Fundamentalisierung einer bestimmten Tick-Einheit `τ` oder eines festen
Budgets `N` wird hiermit ausdrücklich **nicht** behauptet.
