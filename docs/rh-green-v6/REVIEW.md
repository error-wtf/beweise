# Independent Review Notes — RH Revision 6

## Geprüfte Punkte

1. **Punktweises Möbius-Rotations-No-Go (`MoebiusRotationNoGo.lean`)**:
   - Exakt formalisiert: `Re(MZ)/‖M‖ ≤ ‖Z‖` für `M ≠ 0`.
   - Die endlichen Möbius-Flips aus Revision 5 (`H=1 FAIL → H=8 PASS` im Realteilkriterium) verbessern die Phasenlage von `Re(M_H Z_N)`, überwinden aber punktweise niemals das rotationsinvariante Betragskriterium `‖Z_N‖ > D_N`.
   - **Intervallbox-Befund (`certificate_v6.json`)**: Auf drei getesteten komplexen Intervallboxen (`(0.7, 21.02204, δ=0.005)`, `(0.8, 25.010858, δ=0.01)`, `(1.1, 14.134725, δ=0.05)`) scheitert `box_mod_Z_pass` (Wrapping-Effekt), während `box_re_MZ_pass` und `box_re_MmidZ_pass` bestehen — ebenso wie `box_re_Z_pass`. Eine allgemeine Überlegenheit gegenüber der direkten Realteilbox ist damit **nicht** gezeigt.

2. **Gekoppelte Möbius–Trapez-Zerlegung (`MoebiusCoupledTrapezoid.lean`, `DirectedArithmeticRemainder.lean`)**:
   - `c_H(1) = 1` und `c_H(n) = 0` für alle `1 < n ≤ H` sind formal bewiesen; alle Randterme der Trapez-Fortsetzung bleiben explizit erhalten.
   - Skalierungsinvariante Transformation `u = dx` vereint alle `d ≤ H` unter dem **gemeinsamen** Restkern `K_H(u) = ∑_{d ≤ H} μ(d) d B₂({u/d})/2` gegen `u^{-s-2}` auf `(X, ∞)`.
   - Exakte `(d, 2d)`-Randauslöschung der `−1/2`-Terme für ungerades `d` mit `X/d = 2(X/(2d))` (numerisches Residuum in Arb: `≤ 3.08e-50`).
   - Numerische Restglied-Auslöschung in Arb (nicht als asymptotischer Beweis gewertet!): Verhältnis `|E_{X,H}| / naive_Schranke` fällt von `0.0196` (`H=20, X=200`) über `0.0099` (`H=40, X=400`) auf `0.0039` (`H=50, X=500`).

3. **Exakte-Theta-Ränder-Gegenmodell (`ExactThetaTailGluing.lean` .. `ExactThetaTailNoGo.lean`)**:
   - **Vollständige** Theta-Reihe `θ_R` (nicht nur der führende Summand!) über die Faktorisierung `θ_R(t) = π exp(9t/2 − π e^{2t}) h(t)` mit `h(t) ≥ 3` und expliziten `O(e^{-2t})`-Schranken für `h', h'', h'''`.
   - Kritische Feinheit abgefangen: `|(p_R'/p_R)'|` kürzt den `16π² e^{4t}`-Hauptterm exakt aus und fällt wie `9 e^{-2t} ≤ 9/R` (nicht bloß `O(1)`!). Ebenso nutzt `|(p₀'/p₀)'|` die neue gleichmäßige Schranke `|L'''(t)| ≤ 6` statt `4|t|`.
   - Glatte geometrische Verbindung (`Real.smoothTransition`) liefert `C^∞`-Glattheit auf `ℝ`, strikte Konvexität von `-log θ̃_R`, `P_R > 0`, `P_R < 22` auf `[0, 1/2]`, `T_R > 27t` für alle `t > 0`, Positivdefinitheit von `H₊` und `H₋` mit ursprünglicher Korrektur `A = 10, L = 1`, **exakte** Gleichheit `θ̃_R(t) = θ_R(|t|)` für alle `|t| ≥ 2R` und eine **eindeutige einfache nichtreelle Fourier-Nullstelle** in `0 < Im z < 1/2`.
   - **Explizite Grenze zwischen Glattheit und Analytizität**: `thetaTilde_not_real_analytic` beweist via Identitätssatz (`real_analytic_tail_rigidity`), dass `θ̃_R` **nicht** global reell-analytisch ist. Die reell-analytische Kandidatenfamilie `θ_R_ext(t)(1 + ε e^{-10 t²})` ist als global reell-analytisch und asymptotisch äquivalent (`ratio → 1`) formalisiert; die Existenz oder Abwesenheit einer nichtreellen Nullstelle für diese Familie bleibt **OFFEN**.

## Externe Prüfungen & Offene Verpflichtungen

- **Revision-6 Formale Verifikation**: 8 Lean-Module + `CheckV6.lean` (`3.728` Zeilen, `-DwarningAsError=true`, `0 sorry`, **142** auditierte Theoreme, **275** `DEPS`-Einträge, ausschließlich Standardaxiome `[propext, Classical.choice, Quot.sound]`).
- **Revision-6 `leanchecker`-Replay**: Alle 8 Revision-6-Module (`MoebiusRotationNoGo`, `MoebiusCoupledTrapezoid`, `DirectedArithmeticRemainder`, `ExactThetaTailGluing`, `LogSlopeInterpolation`, `GluedGreenPositivity`, `ExactTailFourierStability`, `ExactThetaTailNoGo`) bestanden `leanchecker` mit Exit-Code 0.
- **Revision-5 `leanchecker`-Replay**: Alle 6 Revision-5-Module (`GreenOrientationNoGo`, `DoubleExponentialCountermodel`, `CountermodelSchurPositivity`, `GaussianCoshCountermodel`, `FourierPerturbationStability`, `ArithmeticThetaSeparation`) bestanden `leanchecker` mit Exit-Code 0. (Kein `nanoda`-Binary im lokalen System verfügbar.)
- **Klassischer Primzahlsatz (PNT)**: Bereits klassisch bewiesen; nicht als offenes Weltproblem dargestellt.
- **Weiterhin OFFEN**: `T_*(X) ≥ −C_ε X^{−1/2+ε}`, gleichmäßiger arithmetischer Producer `A11-DIRECT` / `elemT`, Mertens-Schranken und die Riemannsche Vermutung (RH).
