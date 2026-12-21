import SagnacTraversalVariance

/-!
# DualEulerReconstruction — Zwei unabhängige Rekonstruktionswege & radialer Varianzdefekt (V26)

Formalisiert die zwei unabhängigen Rekonstruktionen aus `t.pdf`:
- **Verhältnisrekonstruktion:** `D_rel = 2 * √(a * b) / (a + b)`
- **Summenrekonstruktion:** `D_sum = √(2 * T₀ / (a + b))` (mit unabhängig gegebenem `T₀ > 0`)
- **Varianzdefekt:** `V = D_rel² - D_sum² = 2 * (T_H - T₀) / (a + b)`
- **Komplexe Dual-Euler-Koordinaten:** `z_rel = β + i D_rel`, `z_sum = β + i D_sum`

Alle Sätze sind ohne `sorry` und ausschließlich auf `[propext, Classical.choice, Quot.sound]` bewiesen.
-/

set_option autoImplicit false
open BigOperators Real Complex

namespace SSZ.V26.Dual

open SSZ.V26

noncomputable def sumS (a b : ℝ) : ℝ := a + b
noncomputable def betaD (a b : ℝ) : ℝ := (a - b) / sumS a b
noncomputable def dRel (a b : ℝ) : ℝ := 2 * √(a * b) / sumS a b
noncomputable def dSum (a b T0 : ℝ) : ℝ := √(2 * T0 / sumS a b)
noncomputable def tHarm (a b : ℝ) : ℝ := 2 * a * b / sumS a b
noncomputable def defectV (a b T0 : ℝ) : ℝ := dRel a b ^ 2 - dSum a b T0 ^ 2
noncomputable def zRel (a b : ℝ) : ℂ := ⟨betaD a b, dRel a b⟩
noncomputable def zSum (a b T0 : ℝ) : ℂ := ⟨betaD a b, dSum a b T0⟩

theorem betaD_sq_add_dRel_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaD a b ^ 2 + dRel a b ^ 2 = 1 := by
  unfold betaD dRel sumS
  rw [div_pow, div_pow, ← add_div, mul_pow, Real.sq_sqrt (mul_pos ha hb).le]
  apply (div_eq_iff (by positivity)).mpr
  ring

theorem dSum_sq {a b T0 : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T0) :
    dSum a b T0 ^ 2 = 2 * T0 / sumS a b := by
  unfold dSum sumS
  exact Real.sq_sqrt (by positivity)

theorem defectV_eq_harmonic_diff {a b T0 : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T0) :
    defectV a b T0 = 2 * (tHarm a b - T0) / sumS a b := by
  unfold defectV dRel tHarm
  rw [dSum_sq ha hb hT, div_pow, mul_pow, Real.sq_sqrt (mul_pos ha hb).le]
  have hS : 0 < sumS a b := by unfold sumS; linarith
  field_simp [hS.ne']

theorem betaD_sq_add_dSum_sq {a b T0 : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaD a b ^ 2 + dSum a b T0 ^ 2 = 1 - defectV a b T0 := by
  unfold defectV
  linarith [betaD_sq_add_dRel_sq ha hb]

theorem dRel_eq_dSum_iff_tHarm_eq {a b T0 : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T0) :
    dRel a b = dSum a b T0 ↔ tHarm a b = T0 := by
  have hS : 0 < sumS a b := by unfold sumS; linarith
  have hnn1 : 0 ≤ dRel a b := by unfold dRel; positivity
  have hnn2 : 0 ≤ dSum a b T0 := by unfold dSum; positivity
  have hsq : dRel a b = dSum a b T0 ↔ dRel a b ^ 2 = dSum a b T0 ^ 2 := by
    constructor
    · intro h; rw [h]
    · intro h; nlinarith
  rw [hsq, ← sub_eq_zero]
  change defectV a b T0 = 0 ↔ tHarm a b = T0
  rw [defectV_eq_harmonic_diff ha hb hT, div_eq_zero_iff]
  simp only [hS.ne', or_false]
  constructor <;> intro h <;> linarith

theorem zRel_normSq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Complex.normSq (zRel a b) = 1 := by
  rw [Complex.normSq_apply]
  change betaD a b * betaD a b + dRel a b * dRel a b = 1
  simpa [sq] using betaD_sq_add_dRel_sq ha hb

theorem zSum_normSq {a b T0 : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Complex.normSq (zSum a b T0) = 1 - defectV a b T0 := by
  rw [Complex.normSq_apply]
  change betaD a b * betaD a b + dSum a b T0 * dSum a b T0 = 1 - defectV a b T0
  simpa [sq] using betaD_sq_add_dSum_sq ha hb

theorem zRel_eq_zSum_iff_tHarm_eq {a b T0 : ℝ} (ha : 0 < a) (hb : 0 < b) (hT : 0 < T0) :
    zRel a b = zSum a b T0 ↔ tHarm a b = T0 := by
  rw [← dRel_eq_dSum_iff_tHarm_eq ha hb hT]
  constructor
  · intro h; exact congrArg Complex.im h
  · intro h; apply Complex.ext <;> simp [zRel, zSum, h]

/-- **Anti-Zirkularitäts-Gegenbeispiel:** Für beliebige Laufzeiten außerhalb des
    stationären Sagnac-Modells kann `V < 0` sein (hier `a = b = 1`, `T₀ = 2 ⇒ V = -1`). -/
theorem defectV_neg_counterexample :
    defectV 1 1 2 = -1 ∧ defectV 1 1 2 < 0 := by
  have h := defectV_eq_harmonic_diff (a := 1) (b := 1) (T0 := 2) one_pos one_pos (by norm_num)
  unfold tHarm sumS at h
  norm_num at h
  exact ⟨h, by linarith⟩

/-- **Exakte Brücke zum Sagnac-Varianzsatz:**
    Für jedes endliche stationäre Segmentprofil gilt
    `V = (∑ ℓᵢ wᵢ (βᵢ - β_eff)²) / (∑ ℓᵢ wᵢ)`. -/
theorem seg_defectV_eq_normalized_variance {ι : Type*} (s : Finset ι) (ℓ β : ι → ℝ) {c : ℝ}
    (hs : s.Nonempty) (hc : 0 < c) (hℓ : ∀ i ∈ s, 0 < ℓ i) (hβ : ∀ i ∈ s, |β i| < 1) :
    defectV (segTPlus s ℓ β c) (segTMinus s ℓ β c) (segLength s ℓ / c) =
      (∑ i ∈ s, ℓ i * weight (β i) * (β i - segBetaEff s ℓ β c) ^ 2) / segW s ℓ β := by
  have hp : 0 < segTPlus s ℓ β c := segTPlus_pos s ℓ β c hs hc hℓ hβ
  have hm : 0 < segTMinus s ℓ β c := segTMinus_pos s ℓ β c hs hc hℓ hβ
  have hL_pos : 0 < segLength s ℓ := Finset.sum_pos hℓ hs
  have hT0_pos : 0 < segLength s ℓ / c := div_pos hL_pos hc
  have hW_pos : 0 < segW s ℓ β := segW_pos s ℓ β hs hℓ hβ
  rw [defectV_eq_harmonic_diff hp hm hT0_pos]
  change 2 * (segTHarmonic s ℓ β c - segLength s ℓ / c) /
      (segTPlus s ℓ β c + segTMinus s ℓ β c) = _
  rw [harmonic_time_sub_rest_eq_variance s ℓ β c hs hc hℓ hβ,
    segTPlus_add_segTMinus s ℓ β c hc.ne' hβ]
  field_simp [hc.ne', hW_pos.ne']

theorem seg_defectV_nonneg {ι : Type*} (s : Finset ι) (ℓ β : ι → ℝ) {c : ℝ}
    (hs : s.Nonempty) (hc : 0 < c) (hℓ : ∀ i ∈ s, 0 < ℓ i) (hβ : ∀ i ∈ s, |β i| < 1) :
    0 ≤ defectV (segTPlus s ℓ β c) (segTMinus s ℓ β c) (segLength s ℓ / c) := by
  rw [seg_defectV_eq_normalized_variance s ℓ β hs hc hℓ hβ]
  exact div_nonneg (Finset.sum_nonneg fun i hi =>
    mul_nonneg (mul_nonneg (hℓ i hi).le (weight_pos (hβ i hi)).le) (sq_nonneg _))
    (segW_pos s ℓ β hs hℓ hβ).le

theorem seg_defectV_lt_one {ι : Type*} (s : Finset ι) (ℓ β : ι → ℝ) {c : ℝ}
    (hs : s.Nonempty) (hc : 0 < c) (hℓ : ∀ i ∈ s, 0 < ℓ i) (hβ : ∀ i ∈ s, |β i| < 1) :
    defectV (segTPlus s ℓ β c) (segTMinus s ℓ β c) (segLength s ℓ / c) < 1 := by
  have hp : 0 < segTPlus s ℓ β c := segTPlus_pos s ℓ β c hs hc hℓ hβ
  have hm : 0 < segTMinus s ℓ β c := segTMinus_pos s ℓ β c hs hc hℓ hβ
  have hL_pos : 0 < segLength s ℓ := Finset.sum_pos hℓ hs
  have hT0_pos : 0 < segLength s ℓ / c := div_pos hL_pos hc
  have hsum := betaD_sq_add_dSum_sq (T0 := segLength s ℓ / c) hp hm
  have hd_pos : 0 < dSum (segTPlus s ℓ β c) (segTMinus s ℓ β c) (segLength s ℓ / c) ^ 2 := by
    rw [dSum_sq hp hm hT0_pos]
    unfold sumS; positivity
  nlinarith [sq_nonneg (betaD (segTPlus s ℓ β c) (segTMinus s ℓ β c))]

theorem seg_dSum_le_dRel {ι : Type*} (s : Finset ι) (ℓ β : ι → ℝ) {c : ℝ}
    (hs : s.Nonempty) (hc : 0 < c) (hℓ : ∀ i ∈ s, 0 < ℓ i) (hβ : ∀ i ∈ s, |β i| < 1) :
    dSum (segTPlus s ℓ β c) (segTMinus s ℓ β c) (segLength s ℓ / c) ≤
      dRel (segTPlus s ℓ β c) (segTMinus s ℓ β c) := by
  have hnn : 0 ≤ defectV (segTPlus s ℓ β c) (segTMinus s ℓ β c) (segLength s ℓ / c) :=
    seg_defectV_nonneg s ℓ β hs hc hℓ hβ
  have hp : 0 < segTPlus s ℓ β c := segTPlus_pos s ℓ β c hs hc hℓ hβ
  have hm : 0 < segTMinus s ℓ β c := segTMinus_pos s ℓ β c hs hc hℓ hβ
  have hrel_nn : 0 ≤ dRel (segTPlus s ℓ β c) (segTMinus s ℓ β c) := by
    unfold dRel sumS; positivity
  have hsq : dSum (segTPlus s ℓ β c) (segTMinus s ℓ β c) (segLength s ℓ / c) ^ 2 ≤
      dRel (segTPlus s ℓ β c) (segTMinus s ℓ β c) ^ 2 := by
    unfold defectV at hnn; linarith
  exact le_of_sq_le_sq hsq hrel_nn

end SSZ.V26.Dual
