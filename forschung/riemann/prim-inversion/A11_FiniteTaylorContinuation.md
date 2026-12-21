# A11-DIRECT – FiniteTaylorContinuation

**Lean-Modul:** [`FiniteTaylorContinuation.lean`](../../abdeckung/dossiers/beweisversuche/RH_A11/FiniteTaylorContinuation.lean)  
**Namensraum:** `RH.A11.Continuation`  
**Prüfstatus:** `-DwarningAsError=true`, 0 `sorry`, ausschließlich Standardaxiome `[propext, Classical.choice, Quot.sound]`.

## Inhalt

Direkter analytischer Landau-Abschluss per endlicher Taylor-Fortsetzung entlang
eines kompakten reellen Intervalls `[σ, b₀]` — ohne abstrakte Konvergenzabszisse:

- `compact_interval_uniform_ball`: über jedem kompakten reellen Intervall `[σ, b₀]`
  in einer offenen Menge `U ⊆ ℂ` existiert ein einheitlicher Radius `r > 0` mit
  `ball (b : ℂ) r ⊆ U` für alle `b ∈ [σ, b₀]`.
- `laplace_step_left`: wandelt die Konvergenz der nichtnegativen reellen Momentenreihe
  bei `b - h` über `laplace_integrableOn_halfplane_of_tsum_lt_top` (Tonelli) in
  absolute Integrabilität von `(g u : ℂ) * exp(-(b - h) * u)` auf `Ioi 0` um.
- `laplace_finite_continuation`: endliche Induktion von `b₀` bis zu jedem `σ ≤ b₀`
  mit fester Schrittweite `step > 0`.
- `off_axis_contradiction_of_product_identity`: direkter Widerspruch aus
  `J(s₀)(F(s₀) - C/(s₀ - a)) = (s₀ - J(s₀))Ŵ(s₀)`, `J(s₀) = 0`, `s₀ ≠ 0`, `Ŵ(s₀) ≠ 0`
  ohne Laurent-Entwicklung und ohne Vielfachheitsanalyse.

## Offen

Die globale Anbindung an Mathlibs `riemannZeta` (`J(s) = s · ζ(1+s)`), die vollständige
Mellin–Dirichlet-Identität, der unbedingte arithmetische Producer
`R(X, Y(X)) ≤ C_ε X^{-1/2+ε}` sowie **`RiemannHypothesis`** bleiben **offen**.
