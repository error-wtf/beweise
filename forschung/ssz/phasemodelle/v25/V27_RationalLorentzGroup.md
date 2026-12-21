# V27 – RationalLorentzGroup

**Lean-Modul:** [`RationalLorentzGroup.lean`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/RationalLorentzGroup.lean)  
**Namensraum:** `SSZ.V27.RationalGroup`  
**Prüfstatus:** `-DwarningAsError=true`, 0 `sorry`, ausschließlich Standardaxiome `[propext, Classical.choice, Quot.sound]`.

## Inhalt

Dieses Modul analysiert die multiplikative Gruppenstruktur der positiven rationalen
Sagnac-Verhältnisse `r = n₊ / n₋ ∈ ℚ_{>0}` (entsprechend `(a, b) ⋆ (p, q) = (a·p, b·q)`),
die Nicht-Abgeschlossenheit fester Raster sowie die Inkompatibilität nichttrivialer
goldener Rapiditätsschritte mit rationalen Tick-Verhältnissen.

| Deklaration | Aussage |
| :--- | :--- |
| `CommGroup PosRat` | Die positiven rationalen Verhältnisse bilden eine abelsche Gruppe. |
| `betaOfRatio_mul` | Gruppenhomomorphismus auf die Möbius- und Einstein-Geschwindigkeitsaddition `β(r₁ · r₂) = (β(r₁) + β(r₂)) / (1 + β(r₁) · β(r₂))`. |
| `posRat_dense` | `PosRat` liegt dicht in `ℝ_{>0}`. |
| `fixed_budget_not_closed` | **Gegenbeispiel:** Festes Budget `N = 4` ist unter `(a, b) ⋆ (p, q) = (ap, bq)` selbst nach `gcd`-Kürzung nicht abgeschlossen (`(1, 3) ⋆ (1, 3) = (1, 9)`). |
| `fixed_diophantine_not_closed` | **Gegenbeispiel:** Feste diophantische Skala `m = 6` ist nicht abgeschlossen (`(4, 12)` löst `2ab = 6(a+b)`, das Verhältnis `1 : 9` besitzt jedoch keine Lösung für `m = 6`). |
| `goldenRatio_pow_eq_fib` | Fibonacci-Darstellung `φ^(n+1) = F_{n+1} · φ + F_n`. |
| `goldenRatio_pow_nat_irrational` | `φ^n` ist für jedes `n ≥ 1` irrational. |
| `goldenRatio_zpow_even_irrational` | `φ^(2n)` ist für jedes `n ∈ ℤ \ {0}` irrational. |

## Methodische Einordnung

Damit ist formal bewiesen, dass nichttriviale goldene Rapiditätsschritte `η = n · log φ`
(`n ≠ 0`, also `t₊ / t₋ = q² = φ^(2n)`) **nicht** exakt auf rationale Tick-Verhältnisse
fallen können. Eine physikalische Quantisierung der Rapidität wird daraus nicht abgeleitet.
