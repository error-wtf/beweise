# V26: `EulerClosureGate` — Formales 9-Zertifikate-Abschlussgate (J6)

- **Lean-Datei:** [`beweisversuche/V26_SagnacClosure/EulerClosureGate.lean`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/EulerClosureGate.lean)
- **Axiom-/Compile-Protokoll:** [`EulerClosureGate.compile.log`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/EulerClosureGate.compile.log)
- **Prüfstand:** Exit 0 unter Lean 4 `v4.35.0-rc4` mit `-DwarningAsError=true`, **0 `sorry`**, `#print axioms`: ausschließlich `[propext, Classical.choice, Quot.sound]`. *(Außerhalb des zentralen Voll-Replays.)*

## Gebündelte Zertifikate in `eulerMathematicalClosure_holds`

Alle neun Felder von `EulerMathematicalClosure` werden direkt durch bewiesene Satzterme aus `EulerSagnacController.lean` (J1–J5) und `SagnacTraversalVariance.lean` (G) geschlossen:

1. `unitCircle`: $\beta^2 + D^2 = 1$
2. `cayleyRoundTrip`: $z = (q+i)/(q-i)$ und $i(z+1)/(z-1) = q$
3. `timesRoundTrip`: $Tq = a$ und $T/q = b$
4. `eulerAngleBridge`: $e^{i\theta_E(\eta)} = \operatorname{cayleyZ}(e^\eta)$ und $\eta = \log\cot(\theta_E/2)$
5. `differentialController`: $d\beta/d\eta = D^2$, $dD/d\eta = -\beta D$, $d\theta_E/d\eta = -D$
6. `invariantConservation`: Ableitung von $\beta^2 + D^2$ und $e^\eta e^{-\eta}$ gleich $0$
7. `circleHyperbolaSeparation`: $J^2 = -I$, $K^2 = I$, $J$ und $K$ über $\mathbb{R}$ nicht ähnlich
8. `goldenSpiralClosure`: $Z(\alpha+\pi/2) = i\varphi Z(\alpha)$, Injektivität für $R_0 > 0$, $\beta_1 = 1/\sqrt{5}$, $D_1 = 2/\sqrt{5}$
9. `traversalVariance`: Gegenbeispiel $\beta = (b, -b)$ mit $\beta_{\mathrm{eff}} = 0$, $D_{\mathrm{eff}} = 1$, $T_H = (L/c)/(1 - b^2) > L/c$

## Ausdrücklich nicht im Gate enthalten (weiterhin offen)
- Physikalische Selektion von $D_{\mathrm{in}} = 1/\cosh\eta$ aus Carmens fundamentaler Phasendynamik (Anti-Zirkularität).
- Gemeinsame dynamische Herleitung von $h^{(\Phi)} = h^{(M)} = h^{(D)} = h^{(\mathrm{Sagnac})}$.
