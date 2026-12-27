# B6 Audit: Vollständige Frobenius-Packung, Fünf-Kopien-Inversion, Hybrid-Provenienz & Suite-Brücke

> **Zweck:** Dokumentiert (1) die exakten Zeilenreferenzen von B6 gegen `grh-compact@72fead1`, (2) die präzisierte Provenienz des bereits abgeschlossenen Hybridbeweises (`55e7c15`), (3) die exakte Operator- und Siebbrücke zur ursprünglichen `Riemann-Zeta-Zero-Finding-Suite` (`2ec72af`) inkl. Orientierungskorrektur sowie (4) die strikte Grenze zwischen Bewiesenem und für eigenständige RH weiterhin **streng Offenem**.
>
> **Wichtig:** Keine privaten Pfade, keine Vermischung von eigenständigem Pfad und Hybridpfad, `MODEL_REVIEW = NOT_REVIEWED`.

---

## 1. Präzisierte Provenienz des Hybridabschlusses (`55e7c15`)

Der formale Hybridabschluss unter `docs/rh-green-v11-b4/hybrid/HybridAdapter18480.lean` (`origin/research/rh-green-v11-b4-theta-jets`, Commit `55e7c15`) importiert `New.Main` aus `grh-compact@72fead1` (`leanprover/lean4:v4.35.0`, `9839` Jobs, `207.729` transitiv untersuchte Konstanten, `BAD=0`).

- **Präzisierung (nicht unser A11-Consumer):** `HybridAdapter18480.lean` verwendet für den einseitigen Nullstellenausschluss **ausdrücklich** den externen analytischen Satz `entireL_ne_zero_of_primeError_le` (Zeilen 19, 111) zusammen mit dem externen arithmetischen Producer `eventually_primeError_le_rpow` (Zeilen 17, 102) und der Funktionalgleichung von `ζ` — **nicht** unseren früheren eigenständigen A11-Consumer.
- **Nicht aufgerufen:** `New.grh`, `New.zeros_on_line`, `New.zeta_zeros_on_line`, `riemannHypothesis`, `Challenge`.
- **Eigenständiger Pfad:** B1–B6 importieren nichts aus `grh-compact` und bleiben reine Mathlib-only-Module (`v4.35.0-rc4`).

---

## 2. Exakte Zeilenreferenzen in `grh-compact@72fead1`

| B6-Baustein | Referenzdatei & Zeilen | Referenz-Deklaration | Abdeckung in B6 |
|---|---|---|---|
| Drei-Term-Bedingung `(3T)` & Parameter | `grh-compact/src/New/Data/AdmissibleData.lean:25-37, 101-139` | `Data.s_le`, `Data.scale`, `Data.three_term`, `Data.a`, `Data.b₁`, `Data.b₂`, `Data.nominalWeight`, `Data.primeSum` | `IsThreeTerm`, `frobEdge_no_two_out/in`, `frobEdge_no_consecutive`, `frobEdge_no_odd_self_loop`, `smallPrime_budget_of_scales`, `largePrime_conditions_of_scales` |
| Kleinprimzahl-Packung `p ≤ k` | `grh-compact/src/New/Curve/DepthPairs.lean:34-38, 60-92` | `Data.exists_isFrobPacking` (Zweig `.inr`) | `smallPrime_isFrobPacking`, `overlap_decomp_eq`, `tail_geom_le`, `smallPrime_place_bound` (B6.1), `div_le_padicValNat_ascFactorial`, `error_le_padicValNat_depthLossInt`, `smallPrime_sum_le_budget` (B6.2) |
| Gewicht `ρ_p` (inert vs. verzweigt) | `grh-compact/src/Lib/General/NumberTheory/QuadFieldSplitting.lean:62-67` | `primeNorm`, `nonsplitWeight` (`1/(p^2-1)` inert, `1/(2(p-1))` verzweigt `p = d`) | `inert_alpha_eq_tsum`, `ramified_alpha_eq_tsum`, `ramified_neg_pow_ne_one_mod` |
| `p`-adische CM-Logarithmus-Struktur | `grh-compact/src/Lib/CM/KroneckerLimit/LogTheta.lean:144-149` | `CMLattice.exists_log_theta` | Algebraische Identität `five_copy_theta_inversion` & `five_copy_theta_product_inversion` + `exists_four_squares_eq_neg_two_padicInt` (die tatsächliche `𝒪[[φ]]`-Integralität von `E_a` selbst bleibt **OFFEN**) |
| `HasLargeSplit` / `IsCarriedBy` | `grh-compact/src/Lib/General/LinearAlgebra/PartialDerivComm.lean:78-79`, `grh-compact/src/Lib/General/Algebra/DepthBounds.lean:26-31` | `HasLargeSplit`, `IsCarriedBy`, `IsCarriedBy.mul` | `HasLargeSplit.mono`, `HasLargeSplit.mul`, `IsCarriedBy.mul`, `five_copy_isCarriedBy`, `six_plus_six_split` |
| `1 + 5 = 6`, `6 + 6 = 12` | `grh-compact/src/New/Rows/GluedFormTheta.lean:33-115` | `Data.depth_indicator_jet` | Nur die Faltungskombinatorik (`5` Kopien + `1 + 5 = 6`, `6 + 6 = 12`); **nicht** der Tight-Frame-Abstieg oder globale Nenner `t` |

---

## 3. Provenienz- & Operatorbrücke zu `Riemann-Zeta-Zero-Finding-Suite` (`2ec72af`)

- **Dokumentierte Entwicklungslinie:** `Riemann-Zeta-Zero-Finding-Suite` (angelegt 10. Oktober 2025, `main`-Stand `2ec72af` vom 7. August 2026) enthielt bereits den positiven Primzahl-Verschiebungskern `prime_shift_kernel.py` (`2I - T_a - T_a^* = (I - T_a)^*(I - T_a)`) und die Siebarchitektur `sieve_from_zeros_psi_rigorous.py`.
- **Formalisierte Operatorbrücke in `ThetaFiveCopyCarry.lean`:**
  1. `shiftEnergy_eq_norm_sq`: `⟪f, 2 f - U f - U* f⟫_ℂ = ‖f - U f‖²` für jede lineare Isometrie `U`.
  2. `transitionCount_eq_half_energy`: `C_T(g) = (1/2) ∑_σ (1_T(σ) - 1_T(g σ))²`.
  3. `arithmeticEnergy_spectral_diag`: `∑_{i ∈ S} a_i C_T(g_i) = (1 / (2|G|)) ∑_ϑ λ_ϑ |f̂(ϑ)|²` mit `λ_ϑ = 2 ∑_{i ∈ S} a_i (1 - Re ϑ(g_i)) ≥ 0` und `λ_0 = 0`.
  4. `sieve_integral_eq_sum`: `∫_1^x (∑_{n ≤ t} c(n)) / t² dt = ∑_{n ≤ x} c(n) (1/n - 1/x)` — verbindet `ψ_{d,Q}` direkt mit `R_{d,Q}(x)`.
- **Unverzichtbare Korrektur im Ursprungskandidaten (`docs/RH_PROOF_CANDIDATE_COMPLETE.md`, §§5–6):**
  - Dort steht der orientierungsfehlerhafte Ausdruck `M_-(0) - M_+(0) = E_- + E_+` (bzw. `0 = E_- + E_+ > 0`).
  - In den tatsächlich verwendeten nach außen gerichteten Koordinaten lautet die Bilanz **`M_-(0) - M_+(0) = E_+ - E_-`**, sodass der damalige globale RH-Abschluss **ungültig** ist. (Die symmetrische Energie unterscheidet zudem nicht zwischen `g` und `g⁻¹`; die gerichtete Nichtkollision aus B5/B6 bleibt daher notwendig.)
- **Wichtig zur Antizirkularität:** Eine Primzahlrekonstruktion aus ausschließlich auf der kritischen Geraden gefundenen Nullstellen ist kein unabhängiger RH-Nachweis; das direkte Primzahlsieb bleibt strikt als Kontrollroute getrennt.

---

## 4. Ehrliche Abgrenzung: Was B6 schließt vs. was streng offen bleibt

| Baustein | Status in B6 (`GreenV11.B6.*`) | Status für eigenständige RH |
|---|---|---|
| `(3T)`-Matching (ausgehend, eingehend, konsekutiv, ungerade Selbstkopplung) | **Formal bewiesen** (`FrobPackingSmallPrime.lean`) | Kern geschlossen |
| Deterministische Kleinprimzahl-Packung `y_σ = ⌊n_σ / p^{i_σ}⌋` + Kapazität & Kollisionsfreiheit | **Formal bewiesen** (`FrobPackingSmallPrime.lean`) | Kern geschlossen |
| Exakte Überlappungszerlegung, Schwanz `2u·2^{-s}`, verzweigter Fall `-d^e ≢ 1 [MOD Q]`, (B6.1) & (B6.2) | **Formal bewiesen** (`FrobPackingSmallPrime.lean`) | Kern geschlossen |
| Explizite Parameter-Skalenungleichungen für Kleinprimzahl- & Großprimzahl-Fall (`smallPrime_budget_of_scales`, `largePrime_conditions_of_scales`) | **Formal bewiesen** (`FrobPackingSmallPrime.lean`) | Ableitung der konkreten Schwellen `x₀` aus `Data.scale` für festes `Q, d` und `N₁ = O_Q(x^{11} log x)` explizit als Endbedingung ausgewiesen |
| `p`-adische Vier-Quadrate-Darstellung `∑_{j=0}^3 a_j^2 = -2` in `ℤ_[p]` | **Formal bewiesen** (`ThetaFiveCopyCarry.lean`) | Vollständig geschlossen (inkl. `p = 2`) |
| Algebraische Fünf-Kopien-Inversion & `HasLargeSplit` / `IsCarriedBy`-Faltung (`1 + 5 = 6`, `6 + 6 = 12`) | **Formal bewiesen** (`ThetaFiveCopyCarry.lean`) | Algebraischer Kern geschlossen |
| Operatorbrücke (`shiftEnergy_eq_norm_sq`, `transitionCount_eq_half_energy`, `arithmeticEnergy_spectral_diag`, `sieve_integral_eq_sum`) | **Formal bewiesen** (`ThetaFiveCopyCarry.lean`) | Brücke geschlossen |
| `CMLattice.exists_log_theta` in **`𝒪[[φ]]`** (Integralität von `E_a = exp(a²L) θ(aX)` im CM-Formalparameter-Ring) | **NICHT formalisiert** | **STRENG OFFEN** |
| `thetaProducts_normal_form` inkl. `IsIntegralOnNullCone` | **NICHT formalisiert** | **STRENG OFFEN** |
| Konkreter Nachweis von `IsCarriedBy N 1 (E_inv * θ)` und `IsCarriedBy N 1 (θ(a_j X))` auf CM-Theta-Produkten + zweiter Sechserblock (Katz-Divisibilität, Tight Frame, gemeinsamer Nenner `t` in `Data.depth_indicator_jet`) | **NICHT formalisiert** | **STRENG OFFEN** |
| `AuxPair.IsTestForm`, `IsGlued`, `exists_hecke_transfer`, `heightLe_inv_ratio`, `heightLe_inv_heckeValueProd_div`, `heightLe_liftVolume_ratio` | **NICHT formalisiert** | **STRENG OFFEN** |
| Eigenständiger Beweis von `RiemannHypothesis` | **NICHT bewiesen** | **STRENG OFFEN** |
