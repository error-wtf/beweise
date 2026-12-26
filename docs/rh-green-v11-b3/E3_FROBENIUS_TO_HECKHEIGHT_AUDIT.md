# Quellenaudit: CM-Frobenius-Kette bis Hecke-Höhe & beide Hybrid-Editionen (`72fead1`)

**Referenz-Commit (read-only verifiziert):** `72fead102f663d5c7a407964a13dc0cf9d977207`  
**Beide Editionen lokal vorhanden** (getrennt von lokalem `v4.35.0-rc4`):
- `grh/` — Toolchain `leanprover/lean4:v4.35.0`, **keine** `.lake/build/lib/lean`-Oleans vorhanden.
- `grh-compact/` — Toolchain `leanprover/lean4:v4.35.0`, **keine** `.lake/build/lib/lean`-Oleans vorhanden.

*(Hinweis zur früheren B2-Notiz: in `grh-compact/` heißt der Satz tatsächlich `eventually_primeError_le_rpow`, während die lesbare Fassung `grh/` zusätzlich lokal existiert und dort `eventually_primeRemainder_le_rpow` heißt. Beide Editionen sind am selben Commit `72fead1` gepinnt.)*

---

## 1. Vollständige E3-Kette in `grh-compact@72fead1`

| Stufe | Datei & Zeile | Theorem / Definition | Funktion in der Beweiskette |
| --- | --- | --- | --- |
| **1. Normalform** | `src/New/Curve/FormalParameter.lean:27, 132` | `CMLattice.jet_theta_prod_integral`, `CMLattice.exists_formal_parameter` | Liefert bei nicht-zerfallenden Primzahlen den formalen Parameter (`S - S^{p^2} = X` mod `𝔪`) und die Drei-Term-Normalform von `log θ` sowie Integralität von skalierten Theta-Produkt-Jets. |
| **2. Katz-Schärfe** | `src/New/Curve/KatzDivisibility.lean:15` | `CMLattice.katz_divisibility_limit` | Zeigt für `d ≡ 7 mod 8` und alle Primzahlen `p`: `∃ f ∈ 𝔬[[φ]]` mit `p^{(ρ_p - 1/(p-1)) n} ≤ ‖n! f.coeff n‖`. |
| **3. Lokales Budget** | `src/New/Curve/LiveSum.lean:19, 24` & `src/New/Data/AdmissibleData.lean:138, 151` | `Data.localAsk`, `Data.forcedPart`, `Data.primeSum`, `Data.dirCost` | Definiert `F(p) = ∑_σ localAsk_p(w(σ), σ)` mit Faktor `(1 - chiK P.d p)/2` über `e ≥ 1` (`Odd e ∨ p = d`) und `dirCost = ∑_σ (jetSize(w₀(σ)) - primeSum(w(σ), σ))`. |
| **4. Frobenius-Paarung** | `src/New/Curve/DepthPairs.lean:14, 34, 101` | `IsFrobPacking`, `Data.exists_isFrobPacking`, `exists_hasLargeSplit_of_pairs` | Konstruiert zulässige Frobenius-Paarungen (`σ* = -p^{i_σ} σ`, ungerade `i_σ`, inertes `p`) und gewinnt daraus `HasLargeSplit` auf 6 Kopien (`Θ` auf 1, `Θ⁻¹` auf 5). |
| **5. Schur-Jet-Schranke** | `src/New/Curve/JetDivisibility.lean:24, 65` | `exists_null_coupling_frames`, `norm_schurJet_le` | Tötet Frobenius-Paarungen durch Tilting-Matrizen `M_{σ,h}` mit kontrollierten Determinantenkosten (`couplingCount`) und liefert untere Bewertungsschranken für Schur-Jets auf `IsIntegralOnNullCone`. |
| **6. Ketten-Divisibilität & Hecke-Transfer** | `src/New/Columns/LocalStatement.lean:50, 106, 148, 184` | `exists_hecke_transfer`, `mem_raises`, `exists_move_markOperator`, `gaugeLe_markOperator_pow` | Transportiert skalierte Hecke-Operatoren durch die Lift-Kette und kontrolliert den Indexverlust (`liftLoss`, `deltaP`, `markExponent`) an inerten Primzahlen. |
| **7. Rank-1-Hecke-Höhe** | `src/New/Rows/HeckeValueHeight.lean:87, 154, 223` | `exists_test_form_inner_kernelForm`, `heightLe_inv_ratio`, `heightLe_inv_heckeValueProd_div` | Erzeugt über Testformen `AuxPair.IsTestForm` den Faktor `l ^ (-D.forcedPart l)` (Z. 170) und überführt ihn in `HeightLe (6 B₀ - dirCost) (ρ_p⁻¹)` bzw. das Produkt `heightLe_inv_heckeValueProd_div`. |
| **8. Ein-Lift-Volumenhöhe** | `src/New/Rows/LiftVolumeHeight.lean:50, 76, 103` | `norm_det_compressedGramOp_padic_le`, `norm_det_compressedGramOp_arch_le`, `heightLe_liftVolume_ratio` | Kombiniert `compressedGramOp` (Vergleichsformen + `DenominatorLe`) mit `heightLe_inv_heckeValueProd_div` zu `HeightLe (D·k·(B₀ log b - dirCost)) (λ_j(1)/λ_j(θ(ι)^j))`. |
| **9. Kettenhöhe & Satz C** | `src/New/Rows/RowVolume.lean:37` & `src/New/Endgame/LongForms.lean:19, 39, 63` | `Data.volume_iota_eq_prod_liftVolume`, `heightLe_volume_ratio_sq`, `heightLe_volume_rows`, `integral_forms_long` | Setzt E1, E2 (`FitTwistsExist.lean:24`) und E3 zusammen zu `D(h_main - 3 f a log⁴ b) ≤ V + 2δ`. |

**Ehrliche Abgrenzung:** Im Rahmen von B3 sind in Lean (eigenständig, Mathlib-only) formalisiert:
- die charakteristik-`p`-Frobenius-Reihe `S = ∑ X^{p^{2j}}` (Existenz, Eindeutigkeit, ungerade Kopplungen in `S^p · S`, Legendre-Formel und Grad-`(p+1)`-Bewertung des Exponentialfaktors `E(X)`),
- die exakte `localAsk`/`forcedPart`-Identität mit `Λ(n)(1 - χ_d(n))`, die zweistufige Übergangszählung `C_T` und ihre endliche abelsche Fourier-Darstellung.

**NICHT** eigenständig formalisiert (weiterhin **streng offen**):
- Konstruktion eigener CM-Theta-Reihen / Vergleichsformen `AuxPair.IsTestForm`,
- Auslöschungskontrolle der vollständigen Theta-Jets (jenseits des Exponentialfaktors `E(X)`),
- `IsFrobPacking` / `exists_null_coupling_frames` / Hecke-Transfer für eine eigene Konstruktion,
- `HeightLe (6 B₀ - dirCost) (ρ⁻¹)`, `heightLe_liftVolume_ratio` sowie `RiemannHypothesis`.

---

## 2. Vergleich beider lokaler Hybrid-Editionen (`72fead1`, beide `v4.35.0`)

| Eigenschaft | `grh/` (lesbare Fassung) | `grh-compact/` (kompakte Fassung) |
| --- | --- | --- |
| Datei | `src/New/Reduction/OneSidedBound.lean:200` | `src/New/Main.lean:149` |
| Theoremname | `eventually_primeRemainder_le_rpow` | `eventually_primeError_le_rpow` |
| Parameter | `{q₀ : ℕ} [NeZero q₀] (18480 ∣ q₀) {d : ℕ} [Fact d.Prime] (d ≡ q₀/2 - 1 [MOD q₀]) {ε : ℝ} (0 < ε)` | `(P : Parameters) {ε : ℝ} (0 < ε / 6 ∧ ε < 1 / 100)` |
| Schranke | `primeRemainder d q₀ y ≤ y ^ (-1 / 2 + ε)` | `primeError P.d P.N₀ x ≤ x ^ (8 * ε + 2⁻¹ - 1)` |
| RH-Hypothese im Typ | Keine | Keine |
| Lokale `.olean`-Artefakte | Keine (`.lake/build/lib/lean` fehlt) | Keine (`.lake/build/lib/lean` fehlt) |
| Toolchain lokal installiert | `leanprover/lean4:v4.35.0` vorhanden | `leanprover/lean4:v4.35.0` vorhanden |
| Build in diesem Lauf | **NOT RUN** (mehrstündiger Vollbuild von `grh`/`grh-compact` wurde nicht gestartet) | **NOT RUN** |

*(Mit `η = min (ε / 16) (1 / 200)` folgt in `grh-compact/` aus `8 η ≤ ε` die gewünschte Schranke `x ^ (-1/2 + ε)`.)*
