# Quellenaudit B4: Einheitenbedingung von `V`, mehrdimensionale Frobenius-Paarungen & `PrimeError`-Schnittstelle (`72fead1`)

Referenz-Commit (read-only verifiziert): `72fead102f663d5c7a407964a13dc0cf9d977207` (`grh-compact/`).

## 1. Einheitenbedingung des integralen Faktors `V`

- **`src/New/Curve/FormalParameter.lean:132-140` (`CMLattice.exists_formal_parameter`):**
  Für nicht-zerfallendes `p ≥ 13` liefert der Satz
  `rescale ϖ (taylorVia ιₚ (C.twistedTranslate 1 y C.θ)) = rescale N (expSubst (κ • ψ) * seriesToCp V)`
  mit `‖u₁‖ = 1` (für inertes `p`, `e = 2`, `u₀ = 0`) und `‖κ‖ = p^{1 - 1/(p-1)}` (also `ν_p(κ) = -1 + 1/(p-1)`).
  **Entscheidende Präzisierung:** An dieser Stelle wird für `V : (valRingCp p)⟦X⟧` **ausschließlich Integralität** bewiesen — **nicht** `V(0) ≠ 0` und **nicht** `ν_p(V(0)) = 0`!
- **`src/New/Curve/DepthPairs.lean:104, 132-133` (`exists_hasLargeSplit_of_pairs`):**
  Die Einheiteneigenschaft von `V(0)` (`j = 0`) folgt erst unter der **expliziten Normalisierungshypothese** `h1 : constantCoeff Θ = 1` zusammen mit `Ψ0 : Ψ.constantCoeff = 0`:
  `V.isUnit_iff_constantCoeff.2 (by simpa [h1, Ψ0] using congr(‖coeff 0 $H‖).symm)`.
- **Folgerung für unser B4-Modul `ThetaJetCoefficients.lean`:**
  Die Bedingung `v(coeff j V) = 0` steht deshalb ausdrücklich als Hypothese in `theta_coeff_val_eq`, `theta_full_factor_coeff_val_eq` und `theta_jet_val_eq`. Die Negativkontrolle `V_bad = 3 + 3X` in `verify_b4.py` zeigt exakt den Shift `+1` in jeder Bewertung `j + k(p+1)` — die Einheitenbedingung ist nicht entfernbar.
- **Unbehandelte Fälle:** Verschwindende führende Koeffizienten (`v(coeff j V) > 0`) und nichtintegrale Skalierungen müssen durch explizites Abspalten der minimalen Bewertung bzw. `PowerSeries.rescale ϖ` (`theta_unscaled_jet_val_eq`) behandelt werden.

## 2. Mehrdimensionale Frobenius-Paarungen & Nichtverschwindensbedingung

Im eindimensionalen Satz (`ThetaJetCoefficients.lean`) verhindert die strikte Monotonie `a_{k+1} < a_k` (nur für **ungerade** Primzahlen `p > 2`; Gegenbeispiel `p = 2`: `a_1 = a_0 = 0`) jede Auslöschung zwischen Exponentialordnungen.

In mehreren Variablen können dagegen mehrere Paarungsterme dieselbe minimale Bewertung besitzen. In `grh-compact@72fead1` verläuft die tatsächliche Lösung über fünf Module:

| Modul & Zeile | Zentrales Resultat | Mechanismus gegen Auslöschung / Kostenkontrolle |
| --- | --- | --- |
| `src/New/Curve/DepthPairs.lean:14, 34, 101` | `IsFrobPacking`, `Data.exists_isFrobPacking`, `exists_hasLargeSplit_of_pairs` | Eindeutigkeitsbedingung `A.2.1` (`pr j t ≠ pr (i σ) σ` für ungerades `j < i σ` bei `y σ, y t ≠ 0`). Schrittweise Ableitung `R = Ψ.pderiv (t σ) * Q + κ⁻¹ * (Q.pderiv (t σ) + Q * G)`; wegen `‖κ⁻¹‖ < 1` überlebt mod `𝔪` nur der erste Term, und die Gewichtung `if y ·.1 = 0 then p ^ iSup i else 1` erhält `IsLowestTerm` mit eindeutigem Leitterm. Multiplikation mit `Θ⁻¹` (5 Kopien) liefert `HasLargeSplit N 6 b (...)`. |
| `src/New/Curve/JetDivisibility.lean:24, 65` | `exists_null_coupling_frames`, `norm_schurJet_le` | Konstruiert Tilting-Matrizen `M_{σ,h} ∈ M_h(𝔬)`, deren Determinantenprodukt durch `‖θ‖ ^ ∑ couplingCount` beschränkt ist und die alle nicht ausgenommenen Frobenius-Paarungen mod `(p, θ)` annullieren. |
| `src/New/Rows/GluedFormTheta.lean:33, 91, 236, 343` | `Data.depth_indicator_jet`, `DividedSplitting.IsGlued`, `DividedSplitting.theta_productForm` | Kombiniert `IsFrobPacking`, `exists_hasLargeSplit_of_pairs`, `katz_divisibility_limit` und `IsCarriedBy N 5 Θ⁻¹` zu einer unteren Jet-Schranke `p ^ (-D.forcedPart p)` auf `Hom(I_1, I_12)`; verklebt die Gitter über `IsGlued` für die Vergleichsformen. |
| `src/New/Columns/LocalStatement.lean:50, 106, 148, 184` | `exists_hecke_transfer`, `mem_raises`, `exists_move_markOperator`, `gaugeLe_markOperator_pow` | Transportiert skalierte Hecke-Operatoren durch die Lift-Kette; der Indexverlust wird über `liftLoss`, `deltaP` und `markExponent` kontrolliert. |
| `src/New/Rows/HeckeValueHeight.lean:87, 154, 223` | `exists_test_form_inner_kernelForm`, `heightLe_inv_ratio`, `heightLe_inv_heckeValueProd_div` | Paart Testformen (`AuxPair.IsTestForm`) mit `kernelForm` (und `depth_indicator_jet`), überführt `l.1 ^ (-D.forcedPart l.1)` (Z. 170) in `HeightLe (6 B₀ - dirCost) (ρ⁻¹)` und per Produktbildung in `heightLe_liftVolume_ratio`. |

## 3. Exakte Schnittstelle von `PrimeError.lean` & `Main.lean`

- `src/New/Endgame/PrimeError.lean:25, 29, 33, 38`:
  - `lambdaClass d M ν := @residueClass M 1 ν * (1 - chiK d ν)`
  - `lambdaSum r y := (∑ k ∈ Icc 1 ⌊y⌋₊, lambdaClass d M k / k * k ^ r) / y ^ r`
  - `logDerivMean d M s := (∑ ξ, (logDeriv (entireL (quadTwist ξ d)) s - logDeriv (@entireL M _ ξ) s) - 1) / φ M`
  - `primeError d M x := lambdaSum d M 0 x - lambdaSum d M 1 x - x.log / φ M - (logDerivMean d M 1).re`
- `src/New/Data/Different.lean:23-28`: `structure Parameters` verlangt `18480 ∣ N₀`, `d.Prime`, `N₀ ∣ 2 * (d + 1)`, `¬ N₀ ∣ d + 1`.
  Für `N₀ = 18480` und `d ≡ 9239 [MOD 18480]` gilt `d + 1 = 9240 + 18480 k`, `2(d + 1) = 18480(1 + 2k)`, `9239² ≡ 1 (mod 18480)` und `d ≡ 7 (mod 8)`.
- `src/New/Main.lean:149`: `eventually_primeError_le_rpow (P : Parameters) {ε : ℝ} (h : 0 < ε / 6 ∧ ε < 1 / 100)` liefert `∀ᶠ x in atTop, primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1)`. Mit `η = min (ε / 16) (1 / 200)` folgt `R_{d,18480}(x) ≤ x ^ (-1/2 + ε)` für jedes `ε > 0`.
- `src/New/Endgame/OneSidedCriterion.lean:28`: `entireL_ne_zero_of_primeError_le` nutzt den Landau-Mechanismus direkt aus `eventually_primeError_le_rpow`, ohne `New.grh` aufzurufen.

## 4. Strikte Trennung: Offen vs. Hybrid vs. Eigenständig

- **Eigenständig formalisiert (B4, Mathlib-only, `v4.35.0-rc4`):** 1D-Theta-Koeffizientensatz `j + k(p+1)` (`p > 2`), `p = 2`-Gegenbeispiel, formale Exponentialmultiplikativität, integrale Faktorisierung `U = V exp(κπ R)`, Jet-Identität und Reskalierung `Θ(X) = θ(ϖX)`.
- **Hybridpfad (`grh-compact@72fead1`, `v4.35.0`):** nutzt `eventually_primeError_le_rpow` → `entireL_ne_zero_of_primeError_le` (nicht `New.grh` / `riemannHypothesis`). Ersetzt **keinen** eigenständigen RH-Beweis.
- **Weiterhin streng offen (eigenständig):** Einheiten-/Nichtverschwindensbeweis für konkrete unnormierte CM-Theta-Faktoren, mehrdimensionale `IsFrobPacking`-Paarungen, `exists_null_coupling_frames`, `IsGlued`, Hecke-Transfer, `AuxPair.IsTestForm`, `HeightLe (6 B₀ - dirCost)`, `heightLe_liftVolume_ratio` sowie **`RiemannHypothesis`**.
