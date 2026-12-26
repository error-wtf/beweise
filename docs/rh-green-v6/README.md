# RH Revision 6 — Exact Theta Tail Countermodel & Coupled Möbius–Trapezoid Cancellation

Aufbauend auf Revision 5 (`docs/rh-green-v5`, Commit `a601fe8405de5d7e2d9392aec03ee2a7dd876611`) verschärft Revision 6 das Green-No-Go-Resultat auf Profile, die **außerhalb eines kompakten Intervalls `[-2R, 2R]` exakt mit der vollständigen Riemannschen Theta-Reihe `θ_R` übereinstimmen**, und präzisiert zugleich die Möbius-Vorkonditionierung sowie die gekoppelte Möbius–Trapez-Restgliedstruktur.

## Strikte Terminologie- und Integritätsgrenze

- Der **klassische Primzahlsatz (PNT)** ist seit 1896 (Hadamard, de la Vallée Poussin) bewiesen. Offen sind hier gegebenenfalls eigene formale Herleitungen sowie RH-äquivalente Fehlerabschätzungen wie `T_*(X) ≥ −C_ε X^{−1/2+ε}`, Mertens-Schranken und der arithmetische Producer `A11-DIRECT` / `elemT`.
- Die **Riemannsche Vermutung (RH)** bleibt ausdrücklich **OFFEN**.
- Alle Gegenmodelle (`θ̃_R`, `θ_{b,δ}`) sind konstruierte mathematische Gegenbeispiele, keine physikalischen oder zahlentheoretischen Modelle von `ξ`.
- **Null Fitting, strikte Antizirkularität, 0 `sorry`, ausschließlich Standardaxiome `[propext, Classical.choice, Quot.sound]`.**

## Module (8 Lean-Module + `CheckV6.lean`)

1. **`ExactThetaTailGluing.lean`** — Exakte `h(t)`-Faktorisierung der vollständigen Theta-Reihe `θ_R(t) = π exp(9t/2 − π exp(2t)) h(t)`, Holomorphie auf `{|Im z| < 1/4}`, `C^ω`-Glattheit, gleichmäßige Schranke `|L'''(t)| ≤ 6` und `O(e^{-2t})`-Asymptotik von `p_R, p_R', p_R''`.
2. **`LogSlopeInterpolation.lean`** — Glatte geometrische Interpolation `p_R(t) = p₀(t)^{1−χ_R(t)} p_R(t)^{χ_R(t)}` mit Mathlibs `Real.smoothTransition`, `C^∞`-Glattheit, exakte Formel für `q_R = p_R'/p_R` und `R`-unabhängige Schranken `c₁/R ≤ q_R ≤ c₂`, `|q_R'| ≤ c₃/R` für alle `R ≥ 100, t ≥ R`.
3. **`GluedGreenPositivity.lean`** — `P_R = p_R q_R > 0`, `P_R < 22` auf `[0, 1/2]`, `T_R ≥ 38t − c₂ − c₃/c₁ > 27t` für alle `R ≥ R₀, t > 0`, Schur-Positivität `G_β > 0` und strikte Positivdefinitheit beider 2×2-Matrizen `H₊, H₋` mit der ursprünglichen Korrektur `A = 10, L = 1` (skalierungsinvariant).
4. **`ExactTailFourierStability.lean`** — Rekonstruktion `Θ_R = exp(−Φ_R)`, Normierung `θ̃_R = e^{C_R} Θ_R = θ_R(|t|)` exakt für alle `|t| ≥ 2R`, Dominationsbound `0 < Θ_R ≤ θ_{b,0}`, Entierheit der Fourier-Transformierten, Streifenbound `≤ 2 ∫_R^∞ θ_{b,0}(t) e^{Bt} dt → 0` und Anwendung von `rouche_unique_simple_zero` aus Revision 5.
5. **`ExactThetaTailNoGo.lean`** — End-to-End-Satz `exact_theta_tail_nogo_theorem`, Identitätssatz `real_analytic_tail_rigidity`, Beweis `thetaTilde_not_real_analytic` (explizite Trennung von `C^∞` und `C^ω`) sowie Untersuchung der reell-analytischen asymptotischen Familie `realAnalyticAsympVar ε t = θ_R_ext(t)(1 + ε e^{-10 t²})` (ohne Behauptung einer nichtreellen Nullstelle).
6. **`MoebiusRotationNoGo.lean`** — Punktweises Rotations-No-Go: `Re(MZ)/|M| ≤ |Z|`, Äquivalenz `(∃ M, |M|D < Re(MZ)) ↔ D < |Z|`, und Übertragung auf `zeta_ne_zero_of_moebius_trapezoid`.
7. **`MoebiusCoupledTrapezoid.lean`** — Gekoppelte Möbius–Trapez-Identität mit `N_d = ⌊X/d⌋`, `c_H(1) = 1`, `c_H(n) = 0` für `1 < n ≤ H`, exakte Hauptsumme `1 + ∑_{H < n ≤ X} c_H(n) n^{-s}` mit expliziten Randtermen und unbedingter Restschranke.
8. **`DirectedArithmeticRemainder.lean`** — Stetiger Bernoulli-2-Kern `B₂({y})/2`, skalierungsinvariante Transformation `u = dx` mit gemeinsamem Restkern `K_H(u) = ∑_{d ≤ H} μ(d) d B₂({u/d})/2`, exakter Möbius-Vorzeichenwechsel `μ(2d) = −μ(d)` für ungerades `d` sowie exakte `(d, 2d)`-Randauslöschung der `−1/2`-Terme und vorzeichenbehaftete `(d, 2d)`-Kernpaarung.

## Verbindung zu bestehenden RH-Modulen in `error-wtf/beweise`

- `eigen/riemann/replay/src/ThetaJacobiInversion.lean` — Jacobi-Inversion & Poisson-Symmetrie
- `eigen/riemann/replay/src/ThetaZetaMellin.lean` — Mellin-Darstellung von `ξ`
- `forschung/riemann/prim-inversion/VaughanIdentity.lean` — Vaughan-Zerlegung
- `forschung/riemann/prim-inversion/DirectedCorrelationAndTorus.lean` — Gerichtete Korrelation & Torus
- `forschung/riemann/prim-inversion/NearFrequencyAndEulerGap.lean` — Nahfrequenz & Euler-Lücke
- `forschung/riemann/prim-inversion/SignedNearFrequencyProducer.lean` — Vorzeichenbehafteter Producer
- `forschung/riemann/ptatg/PrimeTorusTensor.lean` — Primzahlphasentorus (PTATG)
- `forschung/riemann/ptatg/MoebiusProducerReductionErratum.lean` — Möbius-Reduktion (Erratum)
- `forschung/abdeckung/dossiers/beweisversuche/RH_A11/A11DirectClosure.lean` — Bedingter A11-DIRECT-Consumer
- `forschung/abdeckung/dossiers/beweisversuche/RH_A11/ElemArithmeticReduction.lean` — Elementare Reduktion
- `forschung/abdeckung/dossiers/beweisversuche/RH_A11/ElemVaughanKernel.lean` — Elementarer Vaughan-Kern

## Reproduktion

```bash
./docs/rh-green-v6/verify.sh
```
