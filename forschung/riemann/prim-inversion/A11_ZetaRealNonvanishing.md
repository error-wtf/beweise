# A11-DIRECT – ZetaRealNonvanishing

**Lean-Modul:** [`ZetaRealNonvanishing.lean`](../../abdeckung/dossiers/beweisversuche/RH_A11/ZetaRealNonvanishing.lean)  
**Namensraum:** `RH.A11.RealZeta`  
**Prüfstatus:** `-DwarningAsError=true`, 0 `sorry`, ausschließlich Standardaxiome `[propext, Classical.choice, Quot.sound]`.

## Inhalt

Gepaarte Dirichlet-Eta-Reihe `η(s) = ∑' k, (1/(2k+1)^s - 1/(2k+2)^s)` für den
reellen Nichtverschwindungsschritt in `A11-DIRECT`:

- `realEtaTerm_pos`, `etaTerm_ofReal`: Strikte Positivität jedes reellen gepaarten Terms für `x > 0`.
- `etaTerm_norm_le`: Integralschranke `‖etaTerm s k‖ ≤ ‖s‖ · (2k+1)^{-(Re(s)+1)}` für `0 < Re(s)`.
- `etaTerm_summable`: Absolute Konvergenz auf der gesamten offenen Halbebene `0 < Re(s)`.
- `dirichletEta_real_pos`, `dirichletEta_real_ne_zero`: Strikte Positivität `(η(x)).re > 0` für alle `x > 0`.
- `dirichletEta_eq_factor_mul_zeta_of_one_lt_re`: Exakte Identität `η(s) = (1 - 2^(1-s)) · ζ(s)` für `1 < Re(s)`.
- `zetaJ_ne_zero_of_real_gt_neg_one`: Reduziert `zetaJ (s : ℂ) ≠ 0` für alle reellen `s > -1` auf die Identität `η(x) = (1 - 2^(1-x)) · ζ(x)` für `x ∈ (0, 1)`.

## Offen

Die globale Anwendung des Identitätssatzes auf `{s : ℂ | 0 < s.re}` (um die Voraussetzung
`hcont` zu entladen), die Kopplung an `FiniteTaylorContinuation.lean` sowie der
unbedingte arithmetische Producer und **`RiemannHypothesis`** bleiben **offen**.
