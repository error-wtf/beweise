# A11 — Holomorphe Fortsetzung von η und unbedingte reelle Nichtverschwindung von `zetaJ`

**Lean-Modul:** [`EtaHolomorphicExtension.lean`](../../abdeckung/dossiers/beweisversuche/RH_A11/EtaHolomorphicExtension.lean)  
**Compile-Log:** [`EtaHolomorphicExtension.compile.log`](../../abdeckung/dossiers/beweisversuche/RH_A11/EtaHolomorphicExtension.compile.log)  
**Status:** `6/6` `#print axioms` streng geprüft (`-DwarningAsError=true`, `0 sorry`, ausschließlich `propext`, `Classical.choice`, `Quot.sound`).

## Mathematisches Ergebnis

Dieses Modul entlädt die Fortsetzungshypothese `hcont` aus [`ZetaRealNonvanishing.lean`](../../abdeckung/dossiers/beweisversuche/RH_A11/ZetaRealNonvanishing.lean) vollständig und ohne erneute Behandlung der Polstelle bei $s = 1$:

1. **`etaTerm_differentiableAt`**: Jeder gepaarte Summand
   $$t_k(s) = \frac{1}{(2k+1)^s} - \frac{1}{(2k+2)^s}$$
   ist auf ganz $\mathbb{C}$ komplex differenzierbar.
2. **`dirichletEta_differentiableAt` / `dirichletEta_differentiableOn`**: Auf jeder offenen Teilmenge $U_{\delta, M} = \{w \in \mathbb{C} : \operatorname{Re} w > \delta,\ \|w\| < M\}$ ($\delta > 0$) gilt dank `etaTerm_norm_le` die gleichmäßige summierbare Majorante
   $$\|t_k(w)\| \le M \cdot (2k+1)^{-(\delta+1)}.$$
   Damit ist $\eta(s)$ auf der gesamten offenen Halbebene $\operatorname{Re} s > 0$ holomorph.
3. **`eta_mul_sub_one_eq_factor_mul_zetaJ`**: Beide Seiten von
   $$(s - 1)\,\eta(s) = \left(1 - 2^{1-s}\right) J(s - 1)$$
   sind auf $\operatorname{Re} s > 0$ holomorph (ohne Pol bei $s = 1$) und stimmen für $\operatorname{Re} s > 1$ überein. Der Identitätssatz dehnt die Gleichheit auf die gesamte rechte Halbebene aus.
4. **`dirichletEta_eq_factor_mul_zeta_of_real_Ioo`**: Für jedes reelle $x \in (0, 1)$ liefert Kürzen durch $x - 1 \neq 0$ exakt $\eta(x) = (1 - 2^{1-x})\zeta(x)$.
5. **`zetaJ_ne_zero_of_real_gt_neg_one_uncond`**: Unbedingt und ohne jede RH-Annahme gilt
   $$J(s) \neq 0 \qquad \forall s \in \mathbb{R},\ s > -1.$$

## Grenzen der Aussage

Dies ist ein Baustein des analytischen Consumers `A11-DIRECT`. Ein unbedingter Beweis des arithmetischen Producers $T_*(X) \ge -C_\varepsilon X^{-1/2+\varepsilon}$ oder der Riemannschen Vermutung folgt hieraus allein **nicht**.
