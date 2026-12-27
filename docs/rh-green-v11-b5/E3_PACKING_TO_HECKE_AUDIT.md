# E3 Audit: Von `IsFrobPacking` und Jet-Spaltung zur Hecke-Höhe

> **Zweck:** Exakte, zeilenreferenzierte Quellenrückverfolgung des E3-Pfades in der gepinnten externen Referenz `grh-compact@72fead1` (`grh-compact/src/New/...`) und strikte Abgrenzung zwischen dem in B5 eigenständig (Mathlib-only) formalisierten algebraischen Kern und den für einen eigenständigen RH-Beweis weiterhin **streng offenen** globalen Bausteinen.
>
> **Wichtig:** Kein privater Pfad, kein zirkulärer Import, keine Vermischung von eigenständiger Forschung und dem bereits abgeschlossenen Hybridpfad (`docs/rh-green-v11-b4/hybrid/`, Commit `55e7c15`).

---

## 1. End-to-End-Abhängigkeitskette in `grh-compact@72fead1`

| Schritt | Referenzdatei & Zeilen | Lemma / Definition | Mathematische Rolle |
|---|---|---|---|
| 1 | `grh-compact/src/New/Curve/ThetaProducts.lean:86-92` | `thetaProducts_normal_form` | Liefert für nicht-gespaltene Primzahlen `χ_K(d, p) ≠ 1` die Normalform `Θ(ϖ z) = exp(κ Ψ(z)) · V(z)` mit `‖ϖ‖ = p^{-ρ_p}`, `‖κ‖ = p^{1 - 1/(p-1)}`, `Ψ(0) = 0` sowie für inerte Primzahlen (`χ_K(d, p) = -1`, `r = 1`) die exakte Trägermenge von `∂_x Ψ̄`: `coeff d (pderiv x (Ψ.map residue)) ≠ 0 ↔ ∃ j y, Odd j ∧ (-p^j · y.1, y.2) = x ∧ d = .single y (p^j)`. |
| 2a | `grh-compact/src/New/Curve/DepthPairs.lean:14-16` | `IsFrobPacking` | Kombinatorische Packungsbedingung mit Partnerabbildung `pr j σ = (-p^j) σ`: aktive Stellen haben `Odd (i σ)` und `χ_K(d, p) = -1`; keine Kollision durch kleineres ungerades `j < i σ`; Kapazität `p^{i t} y_t + ∑_{pr (i σ) σ = t} y_σ ≤ n_t`. |
| 2b | `grh-compact/src/New/Curve/DepthPairs.lean:29` | `Data.depthLossInt` | Verlustfaktor `A_c(n)^2 = ((n - c + 1).ascFactorial c)^2` mit `c = ⌈60 b / k⌉₊`. |
| 2c | `grh-compact/src/New/Curve/DepthPairs.lean:34-59` | `Data.exists_isFrobPacking` (Großprimzahl-Fall `k < p`) | Erzwingt `χ_K(d, p) = -1` (da verzweigtes `d ≤ k` ausgeschlossen ist), setzt `i = 1`, `y_σ = min(⌊(n_σ - c)/p⌋, n_{(-p)σ})`, beweist `IsFrobPacking` und `∑ (v_p(n_σ!) - y_σ) ≤ F(p) + ∑ v_p(depthLossInt (n_σ))`. |
| 2d | `grh-compact/src/New/Curve/DepthPairs.lean:60-92` | `Data.exists_isFrobPacking` (Kleinprimzahl-Fall `p ≤ k`) | Verwendet **höhere ungerade Frobenius-Ordnungen** `e < s`, die **Drei-Term-Ausschlussbedingung** `D.three_term` (Zeilen 61–65) sowie `two_pow_le_of_pow_eq_one`, um Kollisionsfreiheit unter dicken Stellen (`D.thick`) und die schwächere Schranke `∑ ((1/(p-1) - ρ_p) n_σ + 4 b_2 - y_σ) ≤ L` (Zeilen 38, 76–92) zu zeigen. |
| 3 | `grh-compact/src/New/Curve/DepthPairs.lean:101-146` | `exists_hasLargeSplit_of_pairs` | Iteriert `R := Ψ.pderiv t * Q + C(κ⁻¹) * (Q.pderiv t + Q * G)` mit `G = (V.pderiv t) / V` (Einheit aus `constantCoeff Θ = 1`, `constantCoeff Ψ = 0`, Zeilen 132–133), beweist `IsLowestTerm` unter der gewichteten Monomordnung `if y σ = 0 then p^{sup i} else 1` (Zeilen 111–116, 142–146), spaltet `Q * F` mittels `F⁻¹ * F = 1` (Zeilen 117–120) und skaliert zurück auf `Θ` (Zeilen 123–127) → `HasLargeSplit N 6 b (...)`. |
| 4 | `grh-compact/src/New/Rows/GluedFormTheta.lean:33-144` | `Data.depth_indicator_jet` | Konstruiert globalen Nenner `Q = gProd^{2(f·12)} · ∏ σ, depthLossInt (m_σ)` (Zeilen 41–48), beweist `IsCarriedBy N 1 Θ` (Zeile 61) via `exists_monomial_max_norm_coeff` und `IsCarriedBy N 5 Θ⁻¹` (Zeilen 62–76) via `ℤ_[p]`-Vier-Quadrate-Darstellung von `-2`, kombiniert `HasLargeSplit N 6 b` mit dem Komplement auf `12` Kopien (Zeilen 82–115, im Kleinprimzahl-Fall mit `padicValNat_factorial_mem_Icc`) und überträgt den Koeffizienten über `exists_isTightFrame` / `exists_finitePart_of_isTightFrame` auf ein Indikator-Datum (`modDatum`) mit Norm `≥ p^{-F(p)}`. |
| 5 | `grh-compact/src/New/Columns/LocalStatement.lean:50-120` | `Data.IsGoodDatum.exists_hecke_transfer`, `mem_raises` | Transportiert skalierte Hecke-Operatoren `T_{l,i}` an markierten Primstellen `Λ` durch die Kette von `j+1` Theta-Lifts (`hecke_transfer_of_pairing`, Zeile 85) und kontrolliert den Anstieg der lokalen Gauges durch `Data.liftLoss Λ j` (Zeilen 42–43, 106–120). |
| 6 | `grh-compact/src/New/Rows/HeckeValueHeight.lean:87-146` | `exists_test_form_inner_kernelForm` | Konstruiert mit `xiSum` (Zeilen 60–62) eine integrale Testform `Ξ` (`X.auxPair.IsTestForm l Ξ`), deren Paarung mit `X.kernelForm` die drei Normen `intAlgPart` sowie `modKernel` des Indikator-Datums reproduziert. |
| 7 | `grh-compact/src/New/Rows/HeckeValueHeight.lean:154-237` | `heightLe_inv_ratio`, `heightLe_inv_heckeValueProd_div` | Verbindet `Data.depth_indicator_jet` (Zeile 161), `exists_twisted_classSum_ge` (Zeilen 28–45, 200), `exists_factorisation_le` (Zeilen 52–56, 203) und `exists_test_form_inner_kernelForm` (Zeile 204) zu `HeightLe (6 B₀ - dirCost) (fun ι => (p.ratio ((θ ι).powTwist j))⁻¹)` und durch Produktbildung zu `HeightLe (10 m x^999 + k (6 B₀ - dirCost))`. |
| 8 | `grh-compact/src/New/Rows/LiftVolumeHeight.lean:76-127` | `norm_det_compressedGramOp_arch_le`, `heightLe_liftVolume_ratio` | Kombiniert `exists_comparison_forms`, archimedische Spektralschranke (`compressedGramOp`, Zeilen 76–95) und `heightLe_inv_heckeValueProd_div` (Zeile 121) zur Ein-Lift-Höhenschranke `HeightLe (rowDim * (k * (logB * B₀ - dirCost))) (liftVolume 1 j / liftVolume (θ ι) j)`. |

---

## 2. Präzision zum Kleinprimzahl-Fall (`p ≤ k`) und Fehlerbudget `c`

Im Großprimzahl-Fall (`k < p`, `DepthPairs.lean:46-59`) reicht der erste Frobenius-Exponent `i = 1` aus, da `(n_σ - c) / p ≤ c` direkt aus `(hn σ).2`, `nominalWeight_add_le` und `k < p` folgt (`DepthPairs.lean:48-49`). Dabei ist `c = ⌈60 b / k⌉₊` (Zeile 29).

Im **Kleinprimzahl-Fall** (`p ≤ k`, `DepthPairs.lean:60-92`) versagt `i = 1`:
- Es treten **höhere ungerade Exponenten** `e < s` auf, beschränkt auf dicke Stellen `s, (-p)^e s ∈ D.thick` und `p ≠ P.d` (Zeile 66).
- Eindeutigkeit und Kollisionsfreiheit (`hy` in Zeile 72, Kapazität in Zeilen 73–75) erfordern **D.three_term** sowie `two_pow_le_of_pow_eq_one` (Zeilen 61–65), d. h. zahlentheoretische Voraussetzungen an die zulässigen Parameter `P, D`.
- Die untere Abschätzung nutzt eine geometrische Reihe `hasSum_geometric_two' (c / p)` (Zeile 80) und `hθ` (Zeilen 76–77), um die Abweichung `(1/(p-1) - ρ_p) n_σ + 4 b_2 - y_σ` gegen `F(p) + ∑ v_p(depthLossInt (n_σ))` zu kontrollieren.
- `GluedFormTheta.lean:111-115` schließt diesen Fall dann über `padicValNat_factorial_mem_Icc` mit `b_2 * 2` ab.

---

## 3. Abgrenzung: Was B5 beweist vs. was für einen eigenständigen RH-Beweis streng offen bleibt

| Baustein | Status in B5 (`GreenV11.B5.*`) | Status für eigenständige RH |
|---|---|---|
| `IsFrobPacking`, `depthLossInt = A_c(n)^2`, `c! ∣ A_c(n)`, `n! ∣ (n-c)! A_c(n)` | **Formal bewiesen** (`FrobPackingLargePrime.lean`) | Kern vorhanden |
| Legendre-Rekursion & Schranke `v_p(n!) ≤ ⌊(n-c)/p⌋ + v_p(A_c(n)^2)` | **Formal bewiesen** (`FrobPackingLargePrime.lean`) | Kern vorhanden |
| Deterministische Großprimzahl-Packung `i = 1`, `y_σ = min(⌊(n_σ - c)/p⌋, n_{π(σ)})` (Kapazität, Kollisionsfreiheit, Einzelstellen- & Gesamtsumme gegen inertes Budget) | **Formal bewiesen** (`FrobPackingLargePrime.lean`) | Parameterableitung `(n_σ - c)/p ≤ c` und `n_σ - c ≤ w_σ` aus `D.le_of_hasLogBound` noch **OFFEN** |
| `valRing`, `IsIntegralMV`, `inv_integral_of_const_eq_one` (`V(0) = 1`) | **Formal bewiesen** (`FrobDiffOperator.lean`) | Kern vorhanden |
| `logDerivOp`, `pderiv_mul_eq_kappa_smul`, `logDerivOp_integral`, `redMV_logDerivOp`, `iterDeriv`, `coeff_iterDeriv`, `exists_integral_Q_iterDeriv` | **Formal bewiesen** (`FrobDiffOperator.lean`) | Kern vorhanden |
| Gewichtete Monomordnung `weightOf`, `IsLowestTerm`, `isLowestTerm_pderiv_of_packing`, `val_coeff_Q_eq_zero_of_packing` | **Formal bewiesen** (`FrobDiffOperator.lean`) | Einbettung der konkreten CM-Normalform `thetaProducts_normal_form` noch **OFFEN** |
| Mehrdimensionale Koeffizientenspaltung `exists_coeff_split_F` und Rückskalierung `exists_coeff_split_unscaled` | **Formal bewiesen** (`FrobDiffOperator.lean`) | Kern vorhanden |
| Kleinprimzahl-Fall (`p ≤ k`) mit höheren ungeraden Exponenten & `D.three_term` | **NICHT formalisiert** | **STRENG OFFEN** |
| `thetaProducts_normal_form` (CM-Theta-Normalform inkl. `IsIntegralOnNullCone`) | **NICHT formalisiert** | **STRENG OFFEN** |
| Globales `IsCarriedBy N 1 Θ`, `IsCarriedBy N 5 Θ⁻¹` (`ℤ_[p]`-Vier-Quadrate), `HasLargeSplit N 12 a` | **NICHT formalisiert** | **STRENG OFFEN** |
| `Data.depth_indicator_jet` (Übertragung per tight frame auf `modDatum` & globaler Nenner `Q`) | **NICHT formalisiert** | **STRENG OFFEN** |
| `exists_hecke_transfer`, `mem_raises`, `AuxPair.IsTestForm`, `IsGlued`, `exists_test_form_inner_kernelForm` | **NICHT formalisiert** | **STRENG OFFEN** |
| `heightLe_inv_ratio` (`HeightLe (6 B₀ - dirCost)`), `heightLe_inv_heckeValueProd_div`, `heightLe_liftVolume_ratio` | **NICHT formalisiert** | **STRENG OFFEN** |
| Eigenständiger Beweis von `RiemannHypothesis` | **NICHT bewiesen** | **STRENG OFFEN** |

---

## 4. Kurzfazit

B5 schließt den **lokalen algebraisch-kombinatorischen Kern** von `DepthPairs.lean` vollständig und ohne `sorry` oder Zusatzaxiome:
1. Großprimzahl-`IsFrobPacking` + exakte Fakultätsverlust- und Inert-Budget-Schranken (`FrobPackingLargePrime.lean`).
2. Mehrdimensionaler logarithmischer Differentialoperator, Reduktion modulo Maximalideal, gewichtete Monomordnung, Nichtverschwinden von `[X^α] Q_τ` ohne angenommene Auslöschungsfreiheit sowie exakte Koeffizientenspaltung für `F` und unskaliertes `Θ` (`FrobDiffOperator.lean`).

Die nächste echte Lücke für einen eigenständigen E3-Abschluss liegt nicht mehr in lokalen Potenzreihen-Identitäten, sondern in der **arithmetisch-geometrischen Realisierung**: `thetaProducts_normal_form`, der Kleinprimzahl-Fall (`D.three_term`), die `IsCarriedBy`-Konstruktion auf 12 Kopien inkl. Tight-Frame-Abstieg (`depth_indicator_jet`) sowie die Hecke-/Vergleichsformen (`AuxPair.IsTestForm`, `IsGlued`, `heightLe_inv_ratio`, `heightLe_liftVolume_ratio`).
