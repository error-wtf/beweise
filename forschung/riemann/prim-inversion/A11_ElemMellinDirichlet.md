# A11-DIRECT – ElemMellinDirichlet

**Lean-Modul:** [`ElemMellinDirichlet.lean`](../../abdeckung/dossiers/beweisversuche/RH_A11/ElemMellinDirichlet.lean)  
**Namensraum:** `RH.A11.Dirichlet`  
**Prüfstatus:** `-DwarningAsError=true`, 0 `sorry`, ausschließlich Standardaxiome `[propext, Classical.choice, Quot.sound]`.

## Inhalt

Verbindung zwischen `ElementaryMellinKernel.lean`, `ZetaPoleFactor.lean` und Mathlibs
Möbius-`LSeries` / `riemannZeta`:

- `LSeries_moebius_mul_riemannZeta`: Für `1 < Re(s)` gilt `LSeries μ s * ζ(s) = 1`
  (über `LSeries_convolution'`, `LSeries.convolution_def`, `ArithmeticFunction.moebius_mul_coe_zeta` und `LSeries_delta`).
- `LSeries_moebius_eq_inv_riemannZeta`: Für `1 < Re(s)` gilt `LSeries μ s = (ζ(s))⁻¹`.
- `elemT X := ∑' n, if n = 0 then 0 else (μ(n)/n) · W_*(n/X)`.
- `elemT_eq_elemW_inv_of_lt_one`: Für `0 < X < 1` trägt nur `n = 1` bei (`T_*(X) = W_*(1/X)`).
- `elemT_eq_zero_of_le_half`: Für `0 < X ≤ 1/2` gilt exakt `T_*(X) = 0`.
- `elem_product_identity_of_re_pos`: Exakte Produktidentität
  `zetaJ(s) · (LSeries μ (1 + s) - 1) · Ŵ_*(s) = (s - zetaJ(s)) · Ŵ_*(s)` auf `Re(s) > 0`.

## Offen

Die globale Fortsetzung der Produktidentität auf `Re(s) > -1/2 + ε` (inkl. reeller
Nichtverschwindung von `zetaJ` auf `(-1/2, 0)`), die Poisson–Fourier-Inversion, der
unbedingte arithmetische Producer `T_*(X) ≥ -C_ε X^{-1/2+ε}` und **`RiemannHypothesis`**
bleiben **offen**.
