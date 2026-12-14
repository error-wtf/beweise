# Kompakter Wiedereinstiegspunkt für den nächsten Forschungsdurchlauf (Phase II → III)

1. **Aktuelles mathematisches Ziel:** Schließung von `UNCONDITIONAL_ONE_SIDED_ARITHMETIC_PRODUCER` (vgl. [`RH_OPEN_OBLIGATIONS.md`](RH_OPEN_OBLIGATIONS.md)): Übergang von der vollen Torus-Haar-Identität $\int_{\mathbb{T}^d} P_H(\theta)^2\,d\theta = 1$ auf die 1D-Primzahlphasenbahn $t \mapsto (e^{it\log p})_{p \le H}$ im gewichteten Integral $\int_{\mathbb{R}} \widehat{k}(t)e^{-it\log X} M_H(t)^2\,dt$, unter Kontrolle der Nahfrequenzen $\log(n+1)-\log n \sim 1/n$ (oder äquivalent $A(X) = O_\varepsilon(X^{1/2+\varepsilon})$ bzw. simultane Nichtverschwindung der beiden Volterra-Komponenten in `volterra_off_axis_re_im`).
2. **Relevante bewiesene Lean-Module:** `TraceCriterion.lean`, `ConditionalConsumer.lean`, `XiFourierReduction.lean`, `MuMuCoefficients.lean`, `GcdRearrange.lean`, `ModularPhaseMod9.lean`, `LandauMellinBridge.lean`, `TorusMoebiusMellin.lean`, `DirectedCorrelationAndTorus.lean`.
3. **Verbindliche Gegenbeispiele:** Siehe [`RH_COUNTEREXAMPLE_REGISTRY.md`](RH_COUNTEREXAMPLE_REGISTRY.md) (CE-01 bis CE-08).
4. **Nächste sinnvolle Operationen:**
   - Multiskalenzerlegung der Nahfrequenz-Paare $n = ab, n' = a'b'$ mit $|\log(n'/n)| \le \Delta$ in `TorusMoebiusMellin` / `DirectedCorrelationAndTorus`.
   - Quantitative Kopplung von `volterra_off_axis_re_im` mit dem geschlossenen Off-Axis-Energiedetektor `offAxisEnergy_exp_lower` ohne Annahme einer maximal rechts liegenden Nullstelle.
