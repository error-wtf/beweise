# Prüfumfang, Axiomaudit und Reproduktion (Revision 5)

Stand: 26. Dezember 2026. Grundlage sind [Revision 4](../rh-green-v4/README.md) (`docs/rh-green-v4/`, unverändert erhalten) und die vollständige Weiterentwicklung aller sechs Lean-Module samt Rouché-Vielfachheit-1, unbedingter Trapez-Fortsetzung, Möbius-Vorkonditionierung, reeller Laguerre-Verletzung und asymptotischer Dichotomie.

Interne Prüfung — **kein** externer Peer-Review-Status, **kein** RH-/PNT-/Mertens-Beweis.

## Umgebung

- Lean `4.35.0-rc4`
- Mathlib `2da3ab0a20dc0c66f56a557e37df39f7d36cb953`
- `python-flint 0.9.0`, `SymPy 1.14.0`, `mpmath 1.4.1`

## Prüfergebnisse

| ID | Status | Priorität | Evidenz | Befund & Grenzen |
|---|---|---|---|---|
| V5-01 | PASS | P0 | L1 | Alle 6 Module (`GreenOrientationNoGo`, `DoubleExponentialCountermodel`, `CountermodelSchurPositivity`, `GaussianCoshCountermodel`, `FourierPerturbationStability`, `ArithmeticThetaSeparation`) + `CheckV5.lean` (`4.121` Zeilen) kompilieren mit `-DwarningAsError=true`, `0` `sorry`, `0` Warnungen. |
| V5-02 | PASS | P0 | L1 | `CheckV5.lean` prüft `65` öffentliche Theoreme und emittiert `300` `DEPS`-Zeilen (`lean.txt`). Einzige transitive Axiome: `propext`, `Classical.choice`, `Quot.sound` (`0` Projektaxiome, `0` `sorryAx`). |
| V5-03 | PASS | P0 | L1 | `rouche_unique_simple_zero` beweist das Argumentprinzip und Eindeutigkeit mit Vielfachheit `1` direkt aus `circleIntegral`, `logDeriv`, `dslope` und `analyticOrderNatAt`. |
| V5-04 | PASS | P0 | L1 | `extended_green_nogo_theorem` schließt alle Eigenschaften für `0 < b < 1/2`, `0 < d ≤ 10^(-51) · r · (2b − r)` (inkl. `d ≤ 1/4`, `P ≥ 19`, `P < 22`, `T > 27t`, `G_β > 0` mit `A = 10, L = 1`, Randflüssen `→ 0` und eindeutiger einfacher nichtreeller Nullstelle im Streifen `0 < Im z < 1/2`). |
| V5-05 | PASS | P1 | L1 | `laguerre_F0_at_20pi_neg` und `laguerre_violation_persists_small_delta` widerlegen `F_{b,0}` und hinreichend kleine `d > 0` bereits rein reell bei `α = 20π` (notwendige Bedingung, kein RH-Beweis). |
| V5-06 | PASS | P0 | L1 | `riemannZeta_eq_Z_N_add_trapRem` beweist die unbedingte analytische Fortsetzung `ζ(s) = Z_N(s) + trapRem_N(s)` für alle `0 < Re(s), s ≠ 1` (inkl. korrigiertem FTC-Vorzeichen `+ s(s+1) ∫ trapKern · x^(-s-2)`). |
| V5-07 | PASS | P1 | L1 | `check_v5.py` zertifiziert ohne Zeta-Bibliothek: `56` positive rationale Bernstein-Koeffizienten, `100` Rev-4-Boxen (`Re Z_256 > 25/12`), `20` `N=32`-Boxen (`min margin ≥ 1.629596`), `4` Möbius-Vorzeichenwechsel (`H = 1` FAIL → `H = 8` PASS bei `t = 33.3, 47.3, 61.3, 75.3`), und `4` negative Laguerre-Gegenmodelle. `mpmath.zeta` wird ausschließlich im getrennt markierten Vergleichseintrag `laguerre_riemann_diagnostic` verwendet. |
| V5-08 | PASS | P1 | L1 | `ratio_dichotomy_lt_two_pi`, `ratio_dichotomy_ge_two_pi` und `no_countermodel_comparable_to_thetaR` schließen jede Parameterwahl `(b, d)` (`d ≥ 0`) asymptotisch gegen `θ_R` aus (selbst bei `d = 2π` durch `−10t²`). |
| V5-09 | OPEN | P0 | L0 | Unbedingter arithmetischer RH-Producer (`elemT` / `A11-DIRECT`), gleichmäßige Kontrolle von `M_H ζ` nahe `σ = 1/2`, sowie ein hinreichendes globales Positivitätskriterium für `θ_R` bleiben **offen**. |
| V5-10 | PARTIAL | P1 | L1 | Lokale Lean-4.35.0-rc4-Prüfung und deterministischer Replay abgeschlossen; unabhängiger externer Nanoda-Replay von Revision 5 steht noch aus. |

## Korrigierte Entwurfsfehler vor dem finalen Freeze

1. In `ArithmeticThetaSeparation.lean` wurde ein echter Vorzeichenfehler in der Stammfunktion `G` der Trapez-Identität vom Lean-Compiler aufgedeckt (`+ s(s+1) ∫ trapKern · x^(-s-2)` statt `−`).
2. `P_fn_lt_22` entfernte eine unbenutzte Voraussetzung `hd0`.
3. `finite_zeros_closedBall` wurde direkt über `IsCompact.elim_finite_subcover` und `analyticOrderAt` bewiesen.
4. `extended_green_nogo_theorem` erhielt einen expliziten `calc`-Beweis für `4 · 10^(-51) < 10^(-44)/12800`.
