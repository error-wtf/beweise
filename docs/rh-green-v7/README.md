# RH Revision 7 — Arithmetische Krümmung, A11-Randreduktion, Primzahlkanäle & Direkte Theta-Möbius-Inversion

## Überblick

Revision 7 verbindet die Ergebnisse aus Revision 6 (`beweise@be9a340`) mit der arithmetischen Struktur von `A11-DIRECT` und der direkten Möbius-Inversion der vollständigen Riemannschen Theta-Funktion (`GreenV5.Arithmetic.thetaR`).

Alle sechs Lean-4-Module kompilieren unter `Lean 4.35.0-rc4` mit `-DwarningAsError=true`, **0 `sorry`**, **85 auditierten Theoremen** (`CheckV7.lean` → `lean.txt`), ausschließlich Standardaxiomen (`[propext, Classical.choice, Quot.sound]`) und werden durch `leanchecker` unabhängig geprüft.

## Module

| Modul | Namespace | Theoreme | Inhalt |
|---|---|---:|---|
| `CoupledKernelCurvature.lean` | `GreenV7.Curvature` | 20 | Kern `k(x) = {x}(1-{x})/2 = 1/12 - B₂({x})/2`, exakte Positivteil-Zerlegung von `K_H(u)`, einseitige Ableitungen, Sprunghöhen `c_H(n)` und `KHDeriv_seam_eq` |
| `TruncatedMoebiusDivisorSeam.lean` | `GreenV7.A11Seam` | 12 | Möbius-Naht (`c_H(1)=1`, `0` auf `[2,H]`, `-μ(n)` auf `(H,2H+2)`), `elemW_haar_moment_zero`, exakte Auslöschung der Hintergrundkrümmung, `elemT_eq_deriv_boundary_integral`, `JH`, `integral_KHDeriv_div_sq`, `elemT_eq_potential_boundary_integral` und `|T_*(X) - T_*(⌊X⌋)| ≤ 8/⌊X⌋` |
| `PeriodicBernoulliPrimitive.lean` | `GreenV7.CenteredRem` | 9 | Periodische Stammfunktion `P(x) = -{x}(1-{x})(1-2{x})/12`, `|P| ≤ 1/48`, `Q_H(u)`, `|Q_H(u)| ≤ H³/48`, zentrierte Restgliedschranke mit Gewinnfaktor `O(H/X)` für `X ≫ H` |
| `PrimeChannelAndGcdCorrelation.lean` | `GreenV7.Channels` | 16 | Dyadische Paarung, Primzahlkanäle `D_p(x) ≤ 0`, kommutierende Operatoren, Raabe-Identitäten, exakte GCD-Korrelationen (`gcd²/(12de)` und `gcd⁴/(720d²e²)`), Jordan-`J₂`-Gram-Faktorisierung, `RMS(K_H') = Θ(√H)` und `non_localization_lower_bound` |
| `SmoothTwoMomentProducer.lean` | `GreenV7.SmoothProducer` | 15 | Kardinaler kubischer B-Spline `bspline3` (Norm `= 1`), strikte Einbettung in `(6/5, 15/8)`, zwei verschwindende Momente, `mellinW_ne_zero` auf `0 < Re s < 1`, Cauchy–Schwarz-Brücke `Bw_abs_le_of_local_L2` und umgekehrte Mertens→`L²`-Richtung |
| `DirectThetaMoebiusInversion.lean` | `GreenV7.ThetaInversion` | 13 | Elementarer Theta-Generator `h(t)`, exakte Darstellung `θ_R(t) = ∑ n^{-1/2} h(t + log n)`, exakte Möbius-Inversion, Gamma-Transformierte und Nullstellenfreiheit auf `1/2 < Re s < 1`, endliche Fourier-Identität, Boundary-Layer-Reskalierung, Negativkontrolle und linker Fernbereichs-Abfall |

## Reproduzierbare Prüfung

```bash
./docs/rh-green-v7/verify.sh
```

Erzeugte Belege: `CheckV7.lean`, `lean.txt`, `check_v7.py`, `certificate_v7.json`, `INPUTS.sha256`.
Hinweis: `nanoda` ist in der lokalen Umgebung nicht installiert; der unabhängige Kernel-Replay erfolgt über `leanchecker`.

## Wissenschaftliche Integrität & offene Probleme

- **Bereits bewiesen (Literatur):** Der klassische Primzahlsatz (PNT, 1896).
- **Unbedingt in Rev 7 bewiesen:** Alle oben gelisteten algebraischen, analytischen, kommutativen, `L²`-Korrelations- und Reduktionsidentitäten.
- **Weiterhin OFFEN (nicht bewiesen, keine versteckte RH-Annahme, kein Fitting):**
  - Elementarer A11-Producer: `T_*(X) ≥ -C_ε X^{-1/2+ε}`
  - Glatter Zwei-Moment-Producer: `B_w(X) ≥ -C_ε X^{1/2+ε}` bzw. lokales `L²`-Fenster `∫_{AX}^{CX} |K_{⌊X⌋}'(u)|² du ≪_ε X^{2+2ε}`
  - Zentrale Boundary-Layer-Auslöschung: `∫_{-L_H}^{L_H} B_H(u) e^{iαu} du = o(H^σ)`
  - Gleichmäßige Mertens-Potenzschranken
  - Die **Riemannsche Vermutung (RH)** selbst (`casu_casu_riemann_hypothesis` bleibt offen).
