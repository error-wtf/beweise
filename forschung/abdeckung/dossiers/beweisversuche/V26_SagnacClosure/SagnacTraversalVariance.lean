import Mathlib

/-!
# SagnacTraversalVariance — Gewichteter Varianzsatz für nichtuniforme Sagnac-Profile (V26)

Dieses Modul beweist unbedingt (0 `sorry`, nur Standardaxiome) den zentralen
**Sagnac-Varianzsatz** sowohl für endliche Segmentfolgen als auch für allgemeine
endliche Maßräume (stationäres Geschwindigkeitsprofil `β(s)` mit `|β(s)| < 1`):

## Teil 1: Endliche Segmentfolgen
Für `s : Finset ι`, `ℓ : ι → ℝ` (`ℓ i > 0`), `β : ι → ℝ` (`|β i| < 1`), `c > 0`:
- `weight β = (1 - β²)⁻¹`
- `tPlus = ∑ i ∈ s, ℓ i / (c * (1 - β i))`
- `tMinus = ∑ i ∈ s, ℓ i / (c * (1 + β i))`
- `L = ∑ i ∈ s, ℓ i`
- `tHarmonic = 2 * tPlus * tMinus / (tPlus + tMinus)`
- `betaEff = (tPlus - tMinus) / (tPlus + tMinus)`
1. `betaEff_eq_weighted_avg`: `betaEff = (∑ ℓᵢ wᵢ βᵢ) / (∑ ℓᵢ wᵢ)`.
2. `effective_unit_circle`: `betaEff² + (2 √(tPlus * tMinus) / (tPlus + tMinus))² = 1`.
3. `harmonic_time_sub_rest_eq_variance`:
   `tHarmonic - L / c = (1 / c) * ∑ i ∈ s, ℓ i * weight (β i) * (β i - betaEff)²`.
4. `harmonic_time_ge_rest`: `L / c ≤ tHarmonic`.
5. `harmonic_time_eq_rest_iff_const`:
   `tHarmonic = L / c ↔ ∀ i ∈ s, β i = betaEff` (bzw. alle `β i` paarweise gleich).
6. `two_seg_zero_beta_eff_counterexample`: zwei gleich lange Segmente mit `+b` und `-b`
   (`0 < |b| < 1`) liefern `betaEff = 0`, `D_eff = 1`, aber `tHarmonic = (L / c) / (1 - b²) > L / c`.
7. `distinct_profiles_same_traversal_times`: zwei verschiedene Profile (z. B. `[b, -b]` vs. `[-b, b]`)
   besitzen identische Gesamtlaufzeiten `(tPlus, tMinus)`.

## Teil 2: Allgemeine endliche Maßräume (Integralformalismus)
Für `(X, μ)` mit `IsFiniteMeasure μ`, `β : X → ℝ` mit `|β x| < 1` und
`Integrable (fun x => weight (β x)) μ` (`c > 0`, `L = μ.real univ`):
1. `integral_betaEff_eq_weighted_avg`.
2. `integral_harmonic_time_sub_rest_eq_variance`.
3. `integral_harmonic_time_ge_rest`.
4. `integral_harmonic_time_eq_rest_iff_ae_const`.

Hinweis: Dies behandelt ausschließlich **stationäre** Profile `β(s)`, bei denen Hin- und
Rückweg dieselben lokalen Gewichte `w(s)` durchlaufen. Zeitabhängige Rotationsprofile
sind damit ausdrücklich nicht abgedeckt.
-/

set_option autoImplicit false
open BigOperators MeasureTheory Real

namespace SSZ.V26

/-! ## Gemeinsame Hilfsdefinitionen -/

noncomputable def weight (b : ℝ) : ℝ := (1 - b ^ 2)⁻¹

theorem one_sub_sq_pos {b : ℝ} (hb : |b| < 1) : 0 < 1 - b ^ 2 := by
  have h1 := (abs_lt.mp hb).1
  have h2 := (abs_lt.mp hb).2
  nlinarith

theorem weight_pos {b : ℝ} (hb : |b| < 1) : 0 < weight b :=
  inv_pos.mpr (one_sub_sq_pos hb)

theorem weight_ge_one {b : ℝ} (hb : |b| < 1) : 1 ≤ weight b := by
  unfold weight
  rw [one_le_inv₀ (one_sub_sq_pos hb)]
  nlinarith [sq_nonneg b]

theorem sum_recip_eq {b : ℝ} (hb : |b| < 1) :
    (1 - b)⁻¹ + (1 + b)⁻¹ = 2 * weight b := by
  have h1 : 1 - b ≠ 0 := by linarith [(abs_lt.mp hb).2]
  have h2 : 1 + b ≠ 0 := by linarith [(abs_lt.mp hb).1]
  have h3 : 1 - b ^ 2 ≠ 0 := (one_sub_sq_pos hb).ne'
  unfold weight
  field_simp [h1, h2, h3]
  ring

theorem diff_recip_eq {b : ℝ} (hb : |b| < 1) :
    (1 - b)⁻¹ - (1 + b)⁻¹ = 2 * weight b * b := by
  have h1 : 1 - b ≠ 0 := by linarith [(abs_lt.mp hb).2]
  have h2 : 1 + b ≠ 0 := by linarith [(abs_lt.mp hb).1]
  have h3 : 1 - b ^ 2 ≠ 0 := (one_sub_sq_pos hb).ne'
  unfold weight
  field_simp [h1, h2, h3]
  ring

theorem weight_mul_one_sub_sq {b : ℝ} (hb : |b| < 1) :
    weight b * (1 - b ^ 2) = 1 :=
  inv_mul_cancel₀ (one_sub_sq_pos hb).ne'

/-! ## Teil 1: Endliche Segmentfolgen -/

section Finite

variable {ι : Type*} (s : Finset ι) (ℓ β : ι → ℝ) (c : ℝ)

noncomputable def segLength : ℝ := ∑ i ∈ s, ℓ i

noncomputable def segTPlus : ℝ := ∑ i ∈ s, ℓ i / (c * (1 - β i))

noncomputable def segTMinus : ℝ := ∑ i ∈ s, ℓ i / (c * (1 + β i))

noncomputable def segW : ℝ := ∑ i ∈ s, ℓ i * weight (β i)

noncomputable def segWB : ℝ := ∑ i ∈ s, ℓ i * weight (β i) * β i

noncomputable def segTHarmonic : ℝ :=
  2 * segTPlus s ℓ β c * segTMinus s ℓ β c / (segTPlus s ℓ β c + segTMinus s ℓ β c)

noncomputable def segBetaEff : ℝ :=
  (segTPlus s ℓ β c - segTMinus s ℓ β c) / (segTPlus s ℓ β c + segTMinus s ℓ β c)

noncomputable def segDEff : ℝ :=
  2 * √(segTPlus s ℓ β c * segTMinus s ℓ β c) / (segTPlus s ℓ β c + segTMinus s ℓ β c)

theorem segTPlus_add_segTMinus (hc : c ≠ 0) (hβ : ∀ i ∈ s, |β i| < 1) :
    segTPlus s ℓ β c + segTMinus s ℓ β c = (2 / c) * segW s ℓ β := by
  unfold segTPlus segTMinus segW
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hr := sum_recip_eq (hβ i hi)
  calc ℓ i / (c * (1 - β i)) + ℓ i / (c * (1 + β i))
      = (ℓ i / c) * ((1 - β i)⁻¹ + (1 + β i)⁻¹) := by field_simp [hc]
    _ = (ℓ i / c) * (2 * weight (β i)) := by rw [hr]
    _ = (2 / c) * (ℓ i * weight (β i)) := by ring

theorem segTPlus_sub_segTMinus (hc : c ≠ 0) (hβ : ∀ i ∈ s, |β i| < 1) :
    segTPlus s ℓ β c - segTMinus s ℓ β c = (2 / c) * segWB s ℓ β := by
  unfold segTPlus segTMinus segWB
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hr := diff_recip_eq (hβ i hi)
  calc ℓ i / (c * (1 - β i)) - ℓ i / (c * (1 + β i))
      = (ℓ i / c) * ((1 - β i)⁻¹ - (1 + β i)⁻¹) := by field_simp [hc]
    _ = (ℓ i / c) * (2 * weight (β i) * β i) := by rw [hr]
    _ = (2 / c) * (ℓ i * weight (β i) * β i) := by ring

theorem segTPlus_pos (hs : s.Nonempty) (hc : 0 < c)
    (hℓ : ∀ i ∈ s, 0 < ℓ i) (hβ : ∀ i ∈ s, |β i| < 1) :
    0 < segTPlus s ℓ β c := by
  unfold segTPlus
  refine Finset.sum_pos (fun i hi => ?_) hs
  have h1 : 0 < 1 - β i := by linarith [(abs_lt.mp (hβ i hi)).2]
  exact div_pos (hℓ i hi) (mul_pos hc h1)

theorem segTMinus_pos (hs : s.Nonempty) (hc : 0 < c)
    (hℓ : ∀ i ∈ s, 0 < ℓ i) (hβ : ∀ i ∈ s, |β i| < 1) :
    0 < segTMinus s ℓ β c := by
  unfold segTMinus
  refine Finset.sum_pos (fun i hi => ?_) hs
  have h1 : 0 < 1 + β i := by linarith [(abs_lt.mp (hβ i hi)).1]
  exact div_pos (hℓ i hi) (mul_pos hc h1)

theorem segW_pos (hs : s.Nonempty)
    (hℓ : ∀ i ∈ s, 0 < ℓ i) (hβ : ∀ i ∈ s, |β i| < 1) :
    0 < segW s ℓ β := by
  unfold segW
  exact Finset.sum_pos (fun i hi => mul_pos (hℓ i hi) (weight_pos (hβ i hi))) hs

/-- Effektive Geschwindigkeit als `w`-gewichteter Mittelwert der lokalen `β i`. -/
theorem betaEff_eq_weighted_avg (hc : 0 < c) (hβ : ∀ i ∈ s, |β i| < 1) :
    segBetaEff s ℓ β c = segWB s ℓ β / segW s ℓ β := by
  unfold segBetaEff
  rw [segTPlus_sub_segTMinus s ℓ β c hc.ne' hβ, segTPlus_add_segTMinus s ℓ β c hc.ne' hβ]
  have h2c : (2 / c : ℝ) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ h2c]

/-- Der Einheitskreis gilt weiterhin exakt für das effektive Paar `(β_eff, D_eff)`. -/
theorem effective_unit_circle (hs : s.Nonempty) (hc : 0 < c)
    (hℓ : ∀ i ∈ s, 0 < ℓ i) (hβ : ∀ i ∈ s, |β i| < 1) :
    (segBetaEff s ℓ β c) ^ 2 + (segDEff s ℓ β c) ^ 2 = 1 := by
  have hp : 0 < segTPlus s ℓ β c := segTPlus_pos s ℓ β c hs hc hℓ hβ
  have hm : 0 < segTMinus s ℓ β c := segTMinus_pos s ℓ β c hs hc hℓ hβ
  unfold segBetaEff segDEff
  rw [div_pow, div_pow, ← add_div, mul_pow, Real.sq_sqrt (mul_pos hp hm).le]
  apply (div_eq_iff (by positivity)).mpr
  ring

/-- Harmonische Laufzeitskala in Abhängigkeit von `segW` und `segBetaEff`. -/
theorem segTHarmonic_eq_W_mul (hs : s.Nonempty) (hc : 0 < c)
    (hℓ : ∀ i ∈ s, 0 < ℓ i) (hβ : ∀ i ∈ s, |β i| < 1) :
    segTHarmonic s ℓ β c = (1 / c) * segW s ℓ β * (1 - (segBetaEff s ℓ β c) ^ 2) := by
  have hp : 0 < segTPlus s ℓ β c := segTPlus_pos s ℓ β c hs hc hℓ hβ
  have hm : 0 < segTMinus s ℓ β c := segTMinus_pos s ℓ β c hs hc hℓ hβ
  have hsum_pos : 0 < segTPlus s ℓ β c + segTMinus s ℓ β c := add_pos hp hm
  have hstep : 1 - (segBetaEff s ℓ β c) ^ 2 =
      4 * segTPlus s ℓ β c * segTMinus s ℓ β c / (segTPlus s ℓ β c + segTMinus s ℓ β c) ^ 2 := by
    unfold segBetaEff
    rw [div_pow]
    field_simp [hsum_pos.ne']
    ring
  rw [hstep]
  have hadd := segTPlus_add_segTMinus s ℓ β c hc.ne' hβ
  unfold segTHarmonic
  have hW_pos : 0 < segW s ℓ β := segW_pos s ℓ β hs hℓ hβ
  have hsub : segW s ℓ β = (c / 2) * (segTPlus s ℓ β c + segTMinus s ℓ β c) := by
    rw [hadd]; field_simp [hc.ne']
  rw [hsub]
  field_simp [hc.ne', hsum_pos.ne']
  ring

/-- **Zentraler Sagnac-Varianzsatz (endlich):**
    `T_H - L / c = (1 / c) * ∑ᵢ ℓᵢ wᵢ (βᵢ - β_eff)²`. -/
theorem harmonic_time_sub_rest_eq_variance (hs : s.Nonempty) (hc : 0 < c)
    (hℓ : ∀ i ∈ s, 0 < ℓ i) (hβ : ∀ i ∈ s, |β i| < 1) :
    segTHarmonic s ℓ β c - segLength s ℓ / c =
      (1 / c) * ∑ i ∈ s, ℓ i * weight (β i) * (β i - segBetaEff s ℓ β c) ^ 2 := by
  have hW_pos : 0 < segW s ℓ β := segW_pos s ℓ β hs hℓ hβ
  have hTH := segTHarmonic_eq_W_mul s ℓ β c hs hc hℓ hβ
  have hL : segLength s ℓ = ∑ i ∈ s, ℓ i * weight (β i) * (1 - (β i) ^ 2) := by
    unfold segLength
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_assoc, weight_mul_one_sub_sq (hβ i hi), mul_one]
  set b0 := segBetaEff s ℓ β c
  have hb0_mul : segW s ℓ β * b0 = segWB s ℓ β := by
    change segW s ℓ β * segBetaEff s ℓ β c = segWB s ℓ β
    rw [betaEff_eq_weighted_avg s ℓ β c hc hβ]
    exact mul_div_cancel₀ _ hW_pos.ne'
  have hvar : ∑ i ∈ s, ℓ i * weight (β i) * (β i - b0) ^ 2 =
      ∑ i ∈ s, ℓ i * weight (β i) * (β i) ^ 2 - segW s ℓ β * b0 ^ 2 := by
    have hexp : ∑ i ∈ s, ℓ i * weight (β i) * (β i - b0) ^ 2 =
        ∑ i ∈ s, (ℓ i * weight (β i) * (β i) ^ 2 -
          2 * b0 * (ℓ i * weight (β i) * β i) + b0 ^ 2 * (ℓ i * weight (β i))) := by
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum]
    change _ - 2 * b0 * segWB s ℓ β + b0 ^ 2 * segW s ℓ β = _
    rw [← hb0_mul]
    ring
  have hL_split : segLength s ℓ = segW s ℓ β - ∑ i ∈ s, ℓ i * weight (β i) * (β i) ^ 2 := by
    rw [hL]
    have : ∑ i ∈ s, ℓ i * weight (β i) * (1 - (β i) ^ 2) =
        ∑ i ∈ s, (ℓ i * weight (β i) - ℓ i * weight (β i) * (β i) ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [this, Finset.sum_sub_distrib]
    rfl
  rw [hTH, hL_split, hvar]
  ring

/-- `L / c ≤ T_H` für jedes stationäre Segmentprofil. -/
theorem harmonic_time_ge_rest (hs : s.Nonempty) (hc : 0 < c)
    (hℓ : ∀ i ∈ s, 0 < ℓ i) (hβ : ∀ i ∈ s, |β i| < 1) :
    segLength s ℓ / c ≤ segTHarmonic s ℓ β c := by
  have hdiff := harmonic_time_sub_rest_eq_variance s ℓ β c hs hc hℓ hβ
  have hnn : 0 ≤ (1 / c) * ∑ i ∈ s, ℓ i * weight (β i) * (β i - segBetaEff s ℓ β c) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i hi =>
      mul_nonneg (mul_nonneg (hℓ i hi).le (weight_pos (hβ i hi)).le) (sq_nonneg _))
  linarith

/-- Gleichheit `T_H = L / c` gilt genau dann, wenn alle lokalen `β i` gleich `β_eff` sind. -/
theorem harmonic_time_eq_rest_iff_const (hs : s.Nonempty) (hc : 0 < c)
    (hℓ : ∀ i ∈ s, 0 < ℓ i) (hβ : ∀ i ∈ s, |β i| < 1) :
    segTHarmonic s ℓ β c = segLength s ℓ / c ↔
      ∀ i ∈ s, β i = segBetaEff s ℓ β c := by
  have hdiff := harmonic_time_sub_rest_eq_variance s ℓ β c hs hc hℓ hβ
  have hiff : segTHarmonic s ℓ β c = segLength s ℓ / c ↔
      ∑ i ∈ s, ℓ i * weight (β i) * (β i - segBetaEff s ℓ β c) ^ 2 = 0 := by
    constructor
    · intro h
      have h0 : (1 / c) * ∑ i ∈ s, ℓ i * weight (β i) * (β i - segBetaEff s ℓ β c) ^ 2 = 0 := by
        linarith
      exact (mul_eq_zero.mp h0).resolve_left (by positivity)
    · intro h
      linarith [hdiff, mul_eq_zero_of_right (1 / c) h]
  rw [hiff, Finset.sum_eq_zero_iff_of_nonneg (fun i hi =>
    mul_nonneg (mul_nonneg (hℓ i hi).le (weight_pos (hβ i hi)).le) (sq_nonneg _))]
  constructor
  · intro h i hi
    have hi0 := h i hi
    have hw : 0 < ℓ i * weight (β i) := mul_pos (hℓ i hi) (weight_pos (hβ i hi))
    have hsq0 : (β i - segBetaEff s ℓ β c) ^ 2 = 0 := (mul_eq_zero.mp hi0).resolve_left hw.ne'
    linarith [sq_eq_zero_iff.mp hsq0]
  · intro h i hi
    rw [h i hi, sub_self]
    ring

/-- **Gegenbeispiel (effektive Nullbewegung ≠ unveränderte Laufzeitskala):**
    Zwei gleich lange Segmente `ℓ = (1, 1)` mit `β = (b, -b)` (`0 < |b| < 1`)
    haben `β_eff = 0`, `D_eff = 1`, aber `T_H = (L / c) / (1 - b²) > L / c`. -/
theorem two_seg_zero_beta_eff_counterexample {b : ℝ} (hb : |b| < 1) (hb_ne : b ≠ 0)
    (hc : 0 < c) :
    let β2 : Fin 2 → ℝ := fun i => if i = 0 then b else -b
    let ℓ2 : Fin 2 → ℝ := fun _ => 1
    segBetaEff Finset.univ ℓ2 β2 c = 0 ∧
    segDEff Finset.univ ℓ2 β2 c = 1 ∧
    segTHarmonic Finset.univ ℓ2 β2 c = (segLength Finset.univ ℓ2 / c) / (1 - b ^ 2) ∧
    segLength Finset.univ ℓ2 / c < segTHarmonic Finset.univ ℓ2 β2 c := by
  dsimp only
  have hβ2 : ∀ i ∈ (Finset.univ : Finset (Fin 2)), |(if i = 0 then b else -b)| < 1 := by
    intro i _; fin_cases i <;> simp [hb]
  have hℓ2 : ∀ i ∈ (Finset.univ : Finset (Fin 2)), (0 : ℝ) < 1 := fun _ _ => one_pos
  have h1 : 1 - b ≠ 0 := by linarith [(abs_lt.mp hb).2]
  have h2 : 1 + b ≠ 0 := by linarith [(abs_lt.mp hb).1]
  have hsq : 0 < 1 - b ^ 2 := one_sub_sq_pos hb
  have htp : segTPlus Finset.univ (fun _ : Fin 2 => (1 : ℝ)) (fun i : Fin 2 => if i = 0 then b else -b) c =
      2 / (c * (1 - b ^ 2)) := by
    unfold segTPlus
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, sub_neg_eq_add]
    field_simp [hc.ne', h1, h2, hsq.ne']
    ring
  have htm : segTMinus Finset.univ (fun _ : Fin 2 => (1 : ℝ)) (fun i : Fin 2 => if i = 0 then b else -b) c =
      2 / (c * (1 - b ^ 2)) := by
    unfold segTMinus
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, ← sub_eq_add_neg]
    field_simp [hc.ne', h1, h2, hsq.ne']
    ring
  have hL : segLength Finset.univ (fun _ : Fin 2 => (1 : ℝ)) = 2 := by
    unfold segLength; rw [Fin.sum_univ_two]; norm_num
  have hbe : segBetaEff Finset.univ (fun _ : Fin 2 => (1 : ℝ)) (fun i : Fin 2 => if i = 0 then b else -b) c = 0 := by
    unfold segBetaEff; rw [htp, htm]; simp
  have hde : segDEff Finset.univ (fun _ : Fin 2 => (1 : ℝ)) (fun i : Fin 2 => if i = 0 then b else -b) c = 1 := by
    unfold segDEff; rw [htp, htm]
    have hpos : 0 < 2 / (c * (1 - b ^ 2)) := by positivity
    rw [← sq, Real.sqrt_sq hpos.le]
    field_simp [hpos.ne']; ring
  have hth : segTHarmonic Finset.univ (fun _ : Fin 2 => (1 : ℝ)) (fun i : Fin 2 => if i = 0 then b else -b) c =
      (segLength Finset.univ (fun _ : Fin 2 => (1 : ℝ)) / c) / (1 - b ^ 2) := by
    unfold segTHarmonic; rw [htp, htm, hL]
    field_simp [hc.ne', hsq.ne']
    ring
  refine ⟨hbe, hde, hth, ?_⟩
  rw [hth, hL]
  have hlt1 : 1 - b ^ 2 < 1 := by nlinarith [sq_pos_of_ne_zero hb_ne]
  rw [lt_div_iff₀ hsq]
  nlinarith [div_pos (by norm_num : (0 : ℝ) < 2) hc]

/-- **Nicht-Eindeutigkeit:** Zwei verschiedene Profile (`(b, -b)` vs. `(-b, b)`)
    erzeugen exakt dieselben beiden Gesamtlaufzeiten `(tPlus, tMinus)`. -/
theorem distinct_profiles_same_traversal_times {b : ℝ} (hb : b ≠ 0) :
    let βA : Fin 2 → ℝ := fun i => if i = 0 then b else -b
    let βB : Fin 2 → ℝ := fun i => if i = 0 then -b else b
    let ℓ2 : Fin 2 → ℝ := fun _ => 1
    βA ≠ βB ∧
    segTPlus Finset.univ ℓ2 βA c = segTPlus Finset.univ ℓ2 βB c ∧
    segTMinus Finset.univ ℓ2 βA c = segTMinus Finset.univ ℓ2 βB c := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
    exact hb (by linarith)
  · unfold segTPlus; rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [add_comm]
  · unfold segTMinus; rw [Fin.sum_univ_two, Fin.sum_univ_two]; simp [add_comm]

end Finite

/-! ## Teil 2: Allgemeine endliche Maßräume (Integralformalismus) -/

section Integral

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  (β : X → ℝ) (c : ℝ)

noncomputable def intTPlus : ℝ := ∫ x, (c * (1 - β x))⁻¹ ∂μ
noncomputable def intTMinus : ℝ := ∫ x, (c * (1 + β x))⁻¹ ∂μ
noncomputable def intW : ℝ := ∫ x, weight (β x) ∂μ
noncomputable def intWB : ℝ := ∫ x, weight (β x) * β x ∂μ
noncomputable def intTHarmonic : ℝ :=
  2 * intTPlus μ β c * intTMinus μ β c / (intTPlus μ β c + intTMinus μ β c)
noncomputable def intBetaEff : ℝ :=
  (intTPlus μ β c - intTMinus μ β c) / (intTPlus μ β c + intTMinus μ β c)

omit [IsFiniteMeasure μ] in
private lemma integrable_inv_sub (hc : 0 < c)
    (hm : AEStronglyMeasurable β μ) (hβ : ∀ x, |β x| < 1)
    (hw : Integrable (fun x => weight (β x)) μ) :
    Integrable (fun x => (c * (1 - β x))⁻¹) μ := by
  have hm_inv : AEStronglyMeasurable (fun x => (c * (1 - β x))⁻¹) μ :=
    (((aestronglyMeasurable_const.sub hm).const_mul c).aemeasurable.inv).aestronglyMeasurable
  refine (hw.const_mul (2 / c)).mono' hm_inv (Filter.Eventually.of_forall fun x => ?_)
  have h1 : 0 < 1 - β x := by linarith [(abs_lt.mp (hβ x)).2]
  have h2 : 0 < 1 + β x := by linarith [(abs_lt.mp (hβ x)).1]
  have hpos : 0 < (c * (1 - β x))⁻¹ := by positivity
  rw [Real.norm_of_nonneg hpos.le]
  have hsum := sum_recip_eq (hβ x)
  have hle : (1 - β x)⁻¹ ≤ 2 * weight (β x) := by
    have : 0 < (1 + β x)⁻¹ := inv_pos.mpr h2
    linarith
  calc (c * (1 - β x))⁻¹
      = (1 / c) * (1 - β x)⁻¹ := by rw [mul_inv_rev]; ring
    _ ≤ (1 / c) * (2 * weight (β x)) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (2 / c) * weight (β x) := by ring

omit [IsFiniteMeasure μ] in
private lemma integrable_inv_add (hc : 0 < c)
    (hm : AEStronglyMeasurable β μ) (hβ : ∀ x, |β x| < 1)
    (hw : Integrable (fun x => weight (β x)) μ) :
    Integrable (fun x => (c * (1 + β x))⁻¹) μ := by
  have hm_inv : AEStronglyMeasurable (fun x => (c * (1 + β x))⁻¹) μ :=
    (((aestronglyMeasurable_const.add hm).const_mul c).aemeasurable.inv).aestronglyMeasurable
  refine (hw.const_mul (2 / c)).mono' hm_inv (Filter.Eventually.of_forall fun x => ?_)
  have h1 : 0 < 1 - β x := by linarith [(abs_lt.mp (hβ x)).2]
  have h2 : 0 < 1 + β x := by linarith [(abs_lt.mp (hβ x)).1]
  have hpos : 0 < (c * (1 + β x))⁻¹ := by positivity
  rw [Real.norm_of_nonneg hpos.le]
  have hsum := sum_recip_eq (hβ x)
  have hle : (1 + β x)⁻¹ ≤ 2 * weight (β x) := by
    have : 0 < (1 - β x)⁻¹ := inv_pos.mpr h1
    linarith
  calc (c * (1 + β x))⁻¹
      = (1 / c) * (1 + β x)⁻¹ := by rw [mul_inv_rev]; ring
    _ ≤ (1 / c) * (2 * weight (β x)) := mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (2 / c) * weight (β x) := by ring

omit [IsFiniteMeasure μ] in
private lemma integrable_weight_mul_beta (hm : AEStronglyMeasurable β μ)
    (hβ : ∀ x, |β x| < 1) (hw : Integrable (fun x => weight (β x)) μ) :
    Integrable (fun x => weight (β x) * β x) μ := by
  refine hw.mono' (hw.aestronglyMeasurable.mul hm) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (weight_pos (hβ x))]
  nlinarith [(hβ x).le, weight_pos (hβ x)]

omit [IsFiniteMeasure μ] in
private lemma integrable_weight_mul_sq (hm : AEStronglyMeasurable β μ)
    (hβ : ∀ x, |β x| < 1) (hw : Integrable (fun x => weight (β x)) μ) :
    Integrable (fun x => weight (β x) * (β x) ^ 2) μ := by
  refine hw.mono' (hw.aestronglyMeasurable.mul (hm.pow 2)) (Filter.Eventually.of_forall fun x => ?_)
  have hnn : 0 ≤ weight (β x) * (β x) ^ 2 := mul_nonneg (weight_pos (hβ x)).le (sq_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  have hsq : (β x) ^ 2 ≤ 1 := by nlinarith [one_sub_sq_pos (hβ x)]
  nlinarith [weight_pos (hβ x)]

omit [IsFiniteMeasure μ] in
theorem intTPlus_add_intTMinus (hc : 0 < c)
    (hm : AEStronglyMeasurable β μ) (hβ : ∀ x, |β x| < 1)
    (hw : Integrable (fun x => weight (β x)) μ) :
    intTPlus μ β c + intTMinus μ β c = (2 / c) * intW μ β := by
  unfold intTPlus intTMinus intW
  rw [← integral_add (integrable_inv_sub μ β c hc hm hβ hw)
    (integrable_inv_add μ β c hc hm hβ hw), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hr := sum_recip_eq (hβ x)
  calc (c * (1 - β x))⁻¹ + (c * (1 + β x))⁻¹
      = (1 / c) * ((1 - β x)⁻¹ + (1 + β x)⁻¹) := by rw [mul_inv_rev, mul_inv_rev]; ring
    _ = (1 / c) * (2 * weight (β x)) := by rw [hr]
    _ = (2 / c) * weight (β x) := by ring

omit [IsFiniteMeasure μ] in
theorem intTPlus_sub_intTMinus (hc : 0 < c)
    (hm : AEStronglyMeasurable β μ) (hβ : ∀ x, |β x| < 1)
    (hw : Integrable (fun x => weight (β x)) μ) :
    intTPlus μ β c - intTMinus μ β c = (2 / c) * intWB μ β := by
  unfold intTPlus intTMinus intWB
  rw [← integral_sub (integrable_inv_sub μ β c hc hm hβ hw)
    (integrable_inv_add μ β c hc hm hβ hw), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hr := diff_recip_eq (hβ x)
  calc (c * (1 - β x))⁻¹ - (c * (1 + β x))⁻¹
      = (1 / c) * ((1 - β x)⁻¹ - (1 + β x)⁻¹) := by rw [mul_inv_rev, mul_inv_rev]; ring
    _ = (1 / c) * (2 * weight (β x) * β x) := by rw [hr]
    _ = (2 / c) * (weight (β x) * β x) := by ring

theorem intW_pos (hμ : μ Set.univ ≠ 0)
    (hβ : ∀ x, |β x| < 1) (hw : Integrable (fun x => weight (β x)) μ) :
    0 < intW μ β := by
  have hge : μ.real Set.univ ≤ intW μ β := by
    have h1 : Integrable (fun _ : X => (1 : ℝ)) μ := integrable_const 1
    have hmono := integral_mono h1 hw (fun x => weight_ge_one (hβ x))
    simpa [intW, integral_const] using hmono
  have hpos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos hμ (measure_ne_top μ Set.univ)
  exact lt_of_lt_of_le hpos hge

omit [IsFiniteMeasure μ] in
theorem integral_betaEff_eq_weighted_avg (hc : 0 < c)
    (hm : AEStronglyMeasurable β μ) (hβ : ∀ x, |β x| < 1)
    (hw : Integrable (fun x => weight (β x)) μ) :
    intBetaEff μ β c = intWB μ β / intW μ β := by
  unfold intBetaEff
  rw [intTPlus_sub_intTMinus μ β c hc hm hβ hw, intTPlus_add_intTMinus μ β c hc hm hβ hw]
  have h2c : (2 / c : ℝ) ≠ 0 := by positivity
  rw [mul_div_mul_left _ _ h2c]

/-- **Zentraler Sagnac-Varianzsatz (Integralformalismus):**
    `T_H - μ.real(univ) / c = (1 / c) * ∫ w(β(x)) * (β(x) - β_eff)² dμ(x)`. -/
theorem integral_harmonic_time_sub_rest_eq_variance (hμ : μ Set.univ ≠ 0) (hc : 0 < c)
    (hm : AEStronglyMeasurable β μ) (hβ : ∀ x, |β x| < 1)
    (hw : Integrable (fun x => weight (β x)) μ) :
    intTHarmonic μ β c - μ.real Set.univ / c =
      (1 / c) * ∫ x, weight (β x) * (β x - intBetaEff μ β c) ^ 2 ∂μ := by
  have hW_pos : 0 < intW μ β := intW_pos μ β hμ hβ hw
  have hadd := intTPlus_add_intTMinus μ β c hc hm hβ hw
  have hsum_pos : 0 < intTPlus μ β c + intTMinus μ β c := by rw [hadd]; positivity
  have hTH : intTHarmonic μ β c = (1 / c) * intW μ β * (1 - (intBetaEff μ β c) ^ 2) := by
    have hstep : 1 - (intBetaEff μ β c) ^ 2 =
        4 * intTPlus μ β c * intTMinus μ β c / (intTPlus μ β c + intTMinus μ β c) ^ 2 := by
      unfold intBetaEff; rw [div_pow]; field_simp [hsum_pos.ne']; ring
    rw [hstep]
    unfold intTHarmonic
    have hsub : intW μ β = (c / 2) * (intTPlus μ β c + intTMinus μ β c) := by
      rw [hadd]; field_simp [hc.ne']
    rw [hsub]
    field_simp [hc.ne', hsum_pos.ne']
    ring
  have hi_wb := integrable_weight_mul_beta μ β hm hβ hw
  have hi_wbsq := integrable_weight_mul_sq μ β hm hβ hw
  have hL : μ.real Set.univ = intW μ β - ∫ x, weight (β x) * (β x) ^ 2 ∂μ := by
    have h1 : μ.real Set.univ = ∫ x, (weight (β x) - weight (β x) * (β x) ^ 2) ∂μ := by
      calc μ.real Set.univ = ∫ _x, (1 : ℝ) ∂μ := by simp [integral_const]
        _ = ∫ x, (weight (β x) - weight (β x) * (β x) ^ 2) ∂μ := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
            have := weight_mul_one_sub_sq (hβ x)
            linarith
    rw [h1, integral_sub hw hi_wbsq]
    rfl
  set b0 := intBetaEff μ β c
  have hb0_mul : intW μ β * b0 = intWB μ β := by
    change intW μ β * intBetaEff μ β c = intWB μ β
    rw [integral_betaEff_eq_weighted_avg μ β c hc hm hβ hw]
    exact mul_div_cancel₀ _ hW_pos.ne'
  have hvar : ∫ x, weight (β x) * (β x - b0) ^ 2 ∂μ =
      (∫ x, weight (β x) * (β x) ^ 2 ∂μ) - intW μ β * b0 ^ 2 := by
    have heq : (fun x => weight (β x) * (β x - b0) ^ 2) =
        fun x => (weight (β x) * (β x) ^ 2 - 2 * b0 * (weight (β x) * β x)) +
          b0 ^ 2 * weight (β x) := by funext x; ring
    have hi_mid : Integrable (fun x => weight (β x) * (β x) ^ 2 - 2 * b0 * (weight (β x) * β x)) μ :=
      hi_wbsq.sub (hi_wb.const_mul (2 * b0))
    rw [heq, integral_add hi_mid (hw.const_mul (b0 ^ 2)),
      integral_sub hi_wbsq (hi_wb.const_mul (2 * b0)), integral_const_mul, integral_const_mul]
    change _ - 2 * b0 * intWB μ β + b0 ^ 2 * intW μ β = _
    rw [← hb0_mul]
    ring
  rw [hTH, hL, hvar]
  ring

theorem integral_harmonic_time_ge_rest (hμ : μ Set.univ ≠ 0) (hc : 0 < c)
    (hm : AEStronglyMeasurable β μ) (hβ : ∀ x, |β x| < 1)
    (hw : Integrable (fun x => weight (β x)) μ) :
    μ.real Set.univ / c ≤ intTHarmonic μ β c := by
  have hdiff := integral_harmonic_time_sub_rest_eq_variance μ β c hμ hc hm hβ hw
  have hnn : 0 ≤ (1 / c) * ∫ x, weight (β x) * (β x - intBetaEff μ β c) ^ 2 ∂μ :=
    mul_nonneg (by positivity) (integral_nonneg fun x =>
      mul_nonneg (weight_pos (hβ x)).le (sq_nonneg _))
  linarith

/-- Gleichheitscharakterisierung fast überall: `T_H = μ.real(univ)/c ↔ β =ᵐ[μ] β_eff`. -/
theorem integral_harmonic_time_eq_rest_iff_ae_const (hμ : μ Set.univ ≠ 0) (hc : 0 < c)
    (hm : AEStronglyMeasurable β μ) (hβ : ∀ x, |β x| < 1)
    (hw : Integrable (fun x => weight (β x)) μ) :
    intTHarmonic μ β c = μ.real Set.univ / c ↔
      β =ᵐ[μ] fun _ => intBetaEff μ β c := by
  set b0 := intBetaEff μ β c
  have hdiff := integral_harmonic_time_sub_rest_eq_variance μ β c hμ hc hm hβ hw
  have hi_var : Integrable (fun x => weight (β x) * (β x - b0) ^ 2) μ := by
    have hi_wb := integrable_weight_mul_beta μ β hm hβ hw
    have hi_wbsq := integrable_weight_mul_sq μ β hm hβ hw
    have heq : (fun x => weight (β x) * (β x - b0) ^ 2) =
        fun x => (weight (β x) * (β x) ^ 2 - 2 * b0 * (weight (β x) * β x)) +
          b0 ^ 2 * weight (β x) := by funext x; ring
    rw [heq]
    exact (hi_wbsq.sub (hi_wb.const_mul (2 * b0))).add (hw.const_mul (b0 ^ 2))
  have hiff0 : intTHarmonic μ β c = μ.real Set.univ / c ↔
      ∫ x, weight (β x) * (β x - b0) ^ 2 ∂μ = 0 := by
    constructor
    · intro h
      have h0 : (1 / c) * ∫ x, weight (β x) * (β x - b0) ^ 2 ∂μ = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left (by positivity)
    · intro h
      linarith [hdiff, mul_eq_zero_of_right (1 / c) h]
  rw [hiff0, integral_eq_zero_iff_of_nonneg
    (fun x => mul_nonneg (weight_pos (hβ x)).le (sq_nonneg _)) hi_var]
  constructor
  · intro hae
    filter_upwards [hae] with x hx
    change weight (β x) * (β x - b0) ^ 2 = 0 at hx
    have hsq0 : (β x - b0) ^ 2 = 0 := (mul_eq_zero.mp hx).resolve_left (weight_pos (hβ x)).ne'
    linarith [sq_eq_zero_iff.mp hsq0]
  · intro hae
    filter_upwards [hae] with x hx
    change weight (β x) * (β x - b0) ^ 2 = 0
    rw [hx, sub_self]
    ring

end Integral

end SSZ.V26
