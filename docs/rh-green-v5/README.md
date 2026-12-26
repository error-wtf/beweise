# RH — Green No-Go Revision 5 & Arithmetic Structural Closure

Stand: 26. Dezember 2026.

Dieses Verzeichnis erweitert [Revision 4](../rh-green-v4/README.md) (`docs/rh-green-v4/`, unverändert erhalten) um die vollständige, unbedingte Lean-4-Formalisierung aller sechs Kernmodule (`4.121` Zeilen inkl. `CheckV5.lean`, `0` `sorry`, `0` Warnungen unter `-DwarningAsError=true`, ausschließlich die Standardaxiome `[propext, Classical.choice, Quot.sound]`) sowie um deterministisch reproduzierbare SymPy-/Arb-Zertifikate (`certificate_v5.json`).

> **Epistemischer Status (strikte Integrität):**
> Revision 5 **beweist nicht** die Riemannsche Vermutung (RH), **nicht** den Primzahlsatz (PNT), **nicht** Mertens-Schranken und **nicht** den unbedingten arithmetischen Producer `elemT` / `A11-DIRECT`. Sämtliche globalen Aussagen bleiben ausdrücklich **OFFEN**.
> Bewiesen sind hier:
> 1. die vollständige formale Schließung des erweiterten Green-No-Go-Theorems (inkl. doppelt exponentiellem Abfall, `H₊`/`H₋`-Positivität für alle `t > 0`, Rouché-Eindeutigkeit mit Vielfachheit 1 und reeller Laguerre-Verletzung),
> 2. die unbedingte Trapez-Fortsetzung `ζ(s) = Z_N(s) + trapRem_N(s)` für alle `0 < Re(s), s ≠ 1` samt allgemeiner Möbius-vorkonditionierter Ausschlussregel,
> 3. die vollständige asymptotische Dichotomie zwischen beiden Gegenmodellfamilien und dem Riemannschen Theta-Profil `θ_R`.

## Enthaltene Module

| Datei | Namespace | Inhalt |
|---|---|---|
| `GreenOrientationNoGo.lean` | `GreenV5.Orientation` | Reflexions-Kettenregel, FTC-Energiebilanzen `E₋ = E₊` statt `E₋ = −E₊`, verschwindende Randflüsse, 2×2-Hermitesche-Positivdefinitheit iff Schur-Komplement `> 0` (`right_matrix_posDef`, `left_matrix_posDef`). |
| `DoubleExponentialCountermodel.lean` | `GreenV5.DoubleExp` | `θ_{b,d}(t) = exp(-10 t² - d cosh(2t))(1 + c_b cosh t)`: Geradheit, Positivität, `C^∞`, zweiseitiger doppelt exponentieller Abfall, exakte `L'…L''''`-Schranken (`0 ≤ L'' ≤ 1`, `|L''''| ≤ 4`, `|L'''| ≤ 4|t|`, `0 ≤ L' ≤ t`), strikte Konvexität von `Φ`, `P ≥ 19`, `P < 22` auf `[0, 1/2]` für `d ≤ 1/4`, `T > 27t` für alle `t > 0`, Momentenintegrabilität. |
| `CountermodelSchurPositivity.lean` | `GreenV5.Schur` | Exaktes rationales Bernstein-Zertifikat (`56` Koeffizienten auf `8` Achteln von `[0, 1]`) für die Originalkorrektur `A = 10, L = 1`, `G_β(t) > 0` und strikte 2×2-Hermitesche Positivdefinitheit **beider** Matrizen `H₊(t)` und `H₋(t)` auf ganz `t > 0`, `0 ≤ d ≤ 1/4`, `0 < β ≤ 1/2`. |
| `GaussianCoshCountermodel.lean` | `GreenV5.GaussianCosh` | Geschlossene komplexe Fourier-Transformierte von `θ_{b,0}` via `integral_cexp_quadratic`, Ganzheit, exakte Nullstellenmenge `{(2k+1)·20π ± ib}`, Einfachheit bei `α₀ = 20π + ib`, explizite Kreisschranke `margin b` auf `sphere (alpha0 b) (radius b)`, sowie reelle Laguerre-Verletzung `(F_{b,0}'(20π))² − F_{b,0}(20π) F_{b,0}''(20π) < 0` für alle `0 < b < 1/2`. |
| `FourierPerturbationStability.lean` | `GreenV5.Perturbation` | Ganzheit von `F_{b,d}`, Streifen-Störschranke `‖F_{b,d} − F_{b,0}‖ ≤ d · K_B` mit `K_B ≤ 4√(π/10)exp((B+3)²/40)` und `K_{1/2} < 4`, lokal gleichmäßige Konvergenz, vollständiger Argumentprinzip-/Rouché-Beweis (`rouche_unique_simple_zero`, Vielfachheit 1), End-to-End-Hauptsatz `extended_green_nogo_theorem`, sowie `laguerre_violation_persists_small_delta`. |
| `ArithmeticThetaSeparation.lean` | `GreenV5.Arithmetic` | Unbedingte Trapez-Identität & analytische Fortsetzung `riemannZeta s = Z_N N s + trapRem N s` mit `‖ζ(s) − Z_N(s)‖ ≤ D_N(s)` auf ganz `{0 < Re(s), s ≠ 1}`, endliche Möbius-Auslöschung `c_{H,N}(k) = 0` (`1 < k ≤ min(H, N)`), vorkonditionierte Ausschlussregel `zeta_ne_zero_of_moebius_trapezoid`, vollständige Dichotomie `θ_{b,d}/θ_R → +∞` (`0 ≤ d < 2π`) bzw. `→ 0` (`d ≥ 2π`, auch bei `d = 2π` durch `−10t²`), Vaughan-Identität. |
| `CheckV5.lean` | — | `#check`, `#print axioms` (`65` öffentliche Theoreme, ausschließlich Standardaxiome) und `300` `DEPS`-Zeilen (`lean.txt`). |

## Endliche Zertifikate (`check_v5.py` → `certificate_v5.json`)

- **Bernstein-Zertifikat:** Alle `56` exakten rationalen Koeffizienten von `H(x, 1/4)` auf den `8` Teilintervallen `[j/8, (j+1)/8]` sind strikt positiv (Minimum: `2893/24576 ≈ 0.117716` auf `[2/8, 3/8]`); `0` Nullstellen auf `[0, 1]`.
- **Revision-4-Reproduktion (`N = 256`):** Alle `100` Arb-Boxen (`256` Bit) über `[1/2, 1] × [20π ± 1/1000]` erfüllen `Re Z_256(s) > 25/12`.
- **Minimales Fenster (`N = 32`):** Alle `20` Arb-Boxen über `[1/2, 1] × [20π ± 1/1000]` erfüllen `Re Z_32(s) − D_32(s) ≥ 1.629596 > 0`.
- **Möbius-Vorkonditionierung (ohne Zeta-Bibliotheksroutine):**
  Bei `σ = 0.55` und `t ∈ {33.3, 47.3, 61.3, 75.3}` gilt jeweils `Re Z_256 < 0` (`H = 1` scheitert strikt), während `H = 8` durch Phasenrotation strikt besteht (`Re(M_8 Z_256) > |M_8| D_256`, Margen `+0.346`, `+1.453`, `+1.188`, `+0.958`).
  Nahe der ersten Nullstelle `σ = 0.55, t = 14.1347` steigt die zertifizierte Marge von `+0.0354` (`H = 1`) auf `+0.2372` (`H = 256`), während `|M_H Z_256 − 1|` von `0.9616` auf `0.7430` sinkt.
  *(Wichtige Grenze: Das gleichmäßige Verhalten für alle `t` und `σ → 1/2⁺` ist damit NICHT bewiesen — es bleibt an den offenen `elemT`/`A11-DIRECT`-Producer gebunden.)*
- **Reelle Laguerre-Ungleichung bei `α = 20π`:**
  Für alle geprüften Gegenmodelle `b ∈ {0.05, 0.10, 0.25, 0.45}` ist `L(F_{b,0})(20π) < 0` (256-Bit-Arb, z. B. `b = 0.25`: `−1.150e−93 ± 3.26e−165`).
  Als separat ausgewiesener Diagnosevergleich (`mpmath.zeta`, 80 Stellen) gilt für `F_R(α) = ξ(1/2 + iα)/2`: `L(F_R)(20π) ≈ +1.011e−36 > 0`.
  *(Wichtige Grenze: `L(F) ≥ 0` ist nur notwendig, nicht hinreichend für RH.)*
- **Asymptotische Dichotomie (`b = 0.25`):**
  Für `d ∈ {0, 1e-4, 0.25}` wächst `log₁₀(θ_{b,d}(t)/θ_R(t))` bei `t = 2.5` auf `+162` bis `+170` (`→ +∞`); bereits am kritischen Abgleich `d = 2π` fällt es auf `−32.49` (`→ 0` wegen `−10t²`); bei `d = 7.0` auf `−55.59`.

## Reproduktion

In einer Umgebung mit Lean `4.35.0-rc4`, Mathlib `2da3ab0a20dc0c66f56a557e37df39f7d36cb953` im `LEAN_PATH` sowie Python mit `python-flint 0.9.0`, `SymPy 1.14.0` und `mpmath 1.4.1`:

```bash
LEAN_BIN=lean PYTHON=python3 ./verify.sh
```

Das Skript prüft:
1. `sha256sum -c INPUTS.sha256`
2. Kompilierung aller sechs Module mit `-DwarningAsError=true`
3. `CheckV5.lean` inkl. sortiertem `diff -u` gegen `lean.txt`
4. Deterministischen Replay von `check_v5.py` inkl. Byte-Identität (`cmp`) gegen `certificate_v5.json`

## Was ausdrücklich offen bleibt

- Unbedingter arithmetischer RH-Producer (`elemT` / `rh-producer`) und Schließung von `A11-DIRECT`
- Gleichmäßige Kontrolle von `M_H(s) · ζ(s)` für `σ → 1/2⁺` und alle `t` (äquivalent zu starken Mertens-/Summationsschranken)
- Eine hinreichende globale Bedingung, welche die tatsächliche arithmetische Theta-Reihe `θ_R` von jeder nicht-arithmetischen Vergleichsklasse trennt und reelle Nullstellen erzwingt
- Externe Begutachtung / Nanoda-Kernel-Replay für `docs/rh-green-v5/` (bisher nur vollständige lokale Lean-4.35.0-rc4-Kompilierung)
