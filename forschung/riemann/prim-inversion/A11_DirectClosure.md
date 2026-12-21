# A11-DIRECT — Vollständige analytische Schließung des Landau–Mellin–Zeta-Consumers

**Lean-Modul:** [`A11DirectClosure.lean`](../../abdeckung/dossiers/beweisversuche/RH_A11/A11DirectClosure.lean)  
**Compile-Log:** [`A11DirectClosure.compile.log`](../../abdeckung/dossiers/beweisversuche/RH_A11/A11DirectClosure.compile.log)  
**Status:** `12/12` `#print axioms` streng geprüft (`-DwarningAsError=true`, `0 sorry`, ausschließlich `propext`, `Classical.choice`, `Quot.sound`).

## Mathematisches Ergebnis

Dieses Modul verbindet sämtliche Bausteine von `RH_A11/` (12 Module, 89/89 Whitelist-geprüfte Sätze) zu einem geschlossenen analytischen Consumer **`A11-DIRECT`**:

1. **`elemMellinClosed_differentiable`**: Der geschlossene Zweifenster-Kern $\widehat{W}_*(s) = -(6/5)^s((5/4)^s - 1)^2/s$ (mit Wert $0$ bei $s=0$) ist auf ganz $\mathbb{C}$ holomorph.
2. **`laplaceMoments_summable`** & **`laplaceC_hasFPowerSeriesOnBall`**: Aus absoluter Integrabilität von $g(u)e^{-(b-\delta)u}$ ($g \ge 0$) auf $(0,\infty)$ folgt die Summierbarkeit der Momentenreihe für $0 \le t < \delta$ und die konvergente Potenzreihendarstellung von $F(s) = \int_0^\infty g(u)e^{-su}\,du$ auf der offenen Kugel $B_\delta(b)$.
3. **`laplaceC_differentiableAt`**: Differentiation unter dem Integral liefert Holomorphie von $F(s)$ auf der gesamten Halbebene $\operatorname{Re} s > \sigma$.
4. **`laplaceC_eq_elemQ_of_re_pos`**: Für $\operatorname{Re} s > 0$ stimmt $F(s)$ mit
   $$Q(s) = \frac{(s - J(s))\widehat{W}_*(s)}{J(s)} + \frac{C}{s - a}$$
   überein (über `ElemLaplaceSwap`, `ElemMellinDirichlet` und `laplace_exp_eq_div`).
5. **`product_identity_of_elem_producer`**: Über `compact_interval_uniform_ball`, Cauchy-Potenzreihen, Eindeutigkeit der Potenzreihenkoeffizienten, `laplace_step_left`, `laplace_finite_continuation` und die unbedingte reelle Nichtverschwindung `zetaJ_ne_zero_of_real_gt_neg_one_uncond` wird die holomorphe Produktidentität
   $$J(s)\left(F(s) - \frac{C}{s - a}\right) = (s - J(s))\widehat{W}_*(s)$$
   auf der gesamten Halbebene $\operatorname{Re} s > a = -\tfrac12 + \varepsilon$ bewiesen.
6. **`riemannHypothesis_of_elem_producer`**: Direkter Aufruf von `riemannHypothesis_of_elem_product_identity`:
   ```lean
   theorem riemannHypothesis_of_elem_producer
       (hprod : ∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
         ∃ C : ℝ, ∀ X : ℝ, 1 ≤ X → -C * X ^ (-1 / 2 + ε) ≤ elemT X) :
       RiemannHypothesis
   ```

## Ehrlicher Forschungsstatus

Damit ist der **analytische Consumer `A11-DIRECT` vollständig geschlossen**: außer dem explizit formulierten einseitigen arithmetischen Producer $T_*(X) \ge -C_\varepsilon X^{-1/2+\varepsilon}$ verbleibt keine analytische Voraussetzung.

**Offene Hauptverpflichtungen:**
- Der unbedingte arithmetische Producer für `elemT` (und damit ein unbedingter Beweis von `RiemannHypothesis`) bleibt weiterhin **offen**.
- Der separate Poisson–Fourier-Zweig bleibt unabhängig davon dokumentiert.
