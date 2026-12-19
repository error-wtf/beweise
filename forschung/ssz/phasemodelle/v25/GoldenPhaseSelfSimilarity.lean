import RelativePhaseLattice

/-!
# Goldene Selbstähnlichkeit der Fünfwelleninterferenz (Teil 5)

Fünf Wellenrichtungen im Winkelabstand 72°, `k_j = (cos 2πj/5, sin 2πj/5)`, und die lineare Phasenabbildung
`Θ(x)_j = k_j · x`. Es gilt:

* `k_{j−1} + k_{j+1} = φ⁻¹ k_j`, also `B Θ(x) = φ Θ(x)` und `B² Θ(x) = Θ(φ² x)`;
* die komplementäre Ebene (Winkel 144°) ist Eigenraum zum Eigenwert **−φ⁻¹** (Kontraktion mit Vorzeichenwechsel;
  erst für `B²` ist der Faktor `φ⁻²`), und sie steht senkrecht auf dem Bild von `Θ`;
* `H` zerlegt sich in expandierende und kontrahierende Richtung (Projektoren aus `B`);
* konstante Phasenverschiebungen werden durch affine Konjugation erfasst.

Das ist bewiesene algebraische Struktur. Welche dieser Ebenen Carmens innerer und äußerer Segmentierung
entsprechen, ist eine separate physikalische Hypothese (Teil 6) und hier nicht behauptet.
-/

open Matrix Real

-- Notation `φ` = `Real.goldenRatio` (Mathlib-Scope `goldenRatio`; `open Real` allein aktiviert sie nicht).
open scoped goldenRatio

set_option autoImplicit false

namespace CarmenCore.V25

/-- Wellenrichtung `k_j = (cos 2πj/5, sin 2πj/5)`. -/
noncomputable def waveDir (j : Fin 5) : Fin 2 → ℝ :=
  ![Real.cos (2 * Real.pi * (j : ℕ) / 5), Real.sin (2 * Real.pi * (j : ℕ) / 5)]

/-- Phasenabbildung `Θ(x)_j = k_j · x`. -/
noncomputable def phaseMap (x : Fin 2 → ℝ) : Fin 5 → ℝ := fun j => waveDir j ⬝ᵥ x

/-- `φ⁻¹ = φ − 1`. -/
private theorem inv_golden_ratio_aux : ((φ : ℝ))⁻¹ = (φ : ℝ) - 1 := by
  have h1 : ((φ : ℝ)) * ((φ : ℝ) - 1) = 1 := by
    rw [show ((φ : ℝ)) * ((φ : ℝ) - 1) = (φ : ℝ) ^ 2 - (φ : ℝ) by ring, Real.goldenRatio_sq]
    ring
  exact inv_eq_of_mul_eq_one_right h1

/-- `φ = (1 + √5)/2` (Definitionsungleichung; `Real.goldenRatio` ist ein `abbrev`). -/
private theorem phi_eq : (φ : ℝ) = (1 + Real.sqrt 5) / 2 := rfl

/-- `(√5)² = 5`. -/
private theorem sq5 : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)

/-- `φ⁻¹·φ⁻¹ = 1 − φ⁻¹` (folgt aus `φ² = φ + 1`). -/
private theorem phi_inv_mul : ((φ : ℝ)⁻¹) * ((φ : ℝ)⁻¹) = 1 - (φ : ℝ)⁻¹ := by
  rw [inv_golden_ratio_aux]
  linear_combination Real.goldenRatio_sq

/-- `cos(2π/5) = (√5 − 1)/4`. -/
private theorem cos_2pi_5_aux : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  have h : Real.cos (2 * Real.pi / 5) = 2 * Real.cos (Real.pi / 5) ^ 2 - 1 := by
    rw [show (2 * Real.pi / 5 : ℝ) = 2 * (Real.pi / 5) by ring, Real.cos_two_mul]
  rw [h, Real.cos_pi_div_five]
  ring_nf
  linarith [sq5]

/-- `cos(4π/5) = −(1 + √5)/4`. -/
private theorem cos_4pi_5_aux : Real.cos (4 * Real.pi / 5) = -((1 + Real.sqrt 5) / 4) := by
  have h : Real.cos (4 * Real.pi / 5) = 2 * Real.cos (2 * Real.pi / 5) ^ 2 - 1 := by
    rw [show (4 * Real.pi / 5 : ℝ) = 2 * (2 * Real.pi / 5) by ring, Real.cos_two_mul]
  rw [h, cos_2pi_5_aux]
  ring_nf
  linarith [sq5]

/-- Kosinus in der `2π·3/5`-Form (Wertform). -/
private theorem cos_4pi_5_value_k3_aux : Real.cos (2 * Real.pi * 3 / 5) = -((1 + Real.sqrt 5) / 4) := by
  rw [show (2 * Real.pi * 3 / 5 : ℝ) = 6 * Real.pi / 5 by ring,
    show (6 * Real.pi / 5 : ℝ) = -(4 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.cos_neg]
  exact cos_4pi_5_aux

/-- `2 cos(2π/5) = φ⁻¹`. -/
theorem two_cos_two_pi_div_five : 2 * Real.cos (2 * Real.pi / 5) = ((φ : ℝ)⁻¹) := by
  rw [cos_2pi_5_aux, inv_golden_ratio_aux, phi_eq]
  ring

/-- `2 cos(4π/5) = −φ`. -/
theorem two_cos_four_pi_div_five : 2 * Real.cos (4 * Real.pi / 5) = -φ := by
  rw [cos_4pi_5_aux, phi_eq]
  ring

/-- Kosinus am achten Fünftel-Umfang. -/
private theorem cos_8pi_5_aux : Real.cos (2 * Real.pi * 4 / 5) = Real.cos (2 * Real.pi / 5) := by
  rw [show (2 * Real.pi * 4 / 5 : ℝ) = -(2 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.cos_neg]

/-- Sinus am achten Fünftel-Umfang. -/
private theorem sin_8pi_5_aux : Real.sin (2 * Real.pi * 4 / 5) = -Real.sin (2 * Real.pi / 5) := by
  rw [show (2 * Real.pi * 4 / 5 : ℝ) = -(2 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, Real.sin_neg]

/-- Sinus am sechsten Fünftel-Umfang. -/
private theorem sin_6pi_5_aux : Real.sin (2 * Real.pi * 3 / 5) = -Real.sin (4 * Real.pi / 5) := by
  rw [show (2 * Real.pi * 3 / 5 : ℝ) = -(4 * Real.pi / 5) + (1 : ℤ) * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, Real.sin_neg]

/-- Kosinus in der `2π·1/5`-Form. -/
private theorem cos_2pi_5_k1_aux : Real.cos (2 * Real.pi * 1 / 5) = (Real.sqrt 5 - 1) / 4 := by
  rw [show (2 * Real.pi * 1 / 5 : ℝ) = 2 * Real.pi / 5 by ring]
  exact cos_2pi_5_aux

/-- Kosinus in der `2π·2/5`-Form. -/
private theorem cos_4pi_5_k2_aux : Real.cos (2 * Real.pi * 2 / 5) = -((1 + Real.sqrt 5) / 4) := by
  rw [show (2 * Real.pi * 2 / 5 : ℝ) = 4 * Real.pi / 5 by ring]
  exact cos_4pi_5_aux

/-- Sinus in der `2π·2/5`-Form. -/
private theorem sin_4pi_5_k2_aux : Real.sin (2 * Real.pi * 2 / 5) = Real.sin (4 * Real.pi / 5) := by
  rw [show (2 * Real.pi * 2 / 5 : ℝ) = 4 * Real.pi / 5 by ring]

/-- Doppelwinkel für den Sinus bei `4π/5`. -/
private theorem sin_4pi_5_double_aux :
    Real.sin (4 * Real.pi / 5) = 2 * Real.sin (2 * Real.pi / 5) * Real.cos (2 * Real.pi / 5) := by
  rw [show (4 * Real.pi / 5 : ℝ) = 2 * (2 * Real.pi / 5) by ring, Real.sin_two_mul]

/-- `sin(4π/5) = φ⁻¹ · sin(2π/5)`. -/
private theorem sin_4pi_5_invphi_aux :
    Real.sin (4 * Real.pi / 5) = ((φ : ℝ)⁻¹) * Real.sin (2 * Real.pi / 5) := by
  rw [sin_4pi_5_double_aux, ← two_cos_two_pi_div_five]
  ring

/-- Kosinus-Komponente von `waveDir`. -/
private theorem waveDir_cos_aux (j : Fin 5) : waveDir j 0 = Real.cos (2 * Real.pi * (j : ℕ) / 5) := rfl

/-- Sinus-Komponente von `waveDir`. -/
private theorem waveDir_sin_aux (j : Fin 5) : waveDir j 1 = Real.sin (2 * Real.pi * (j : ℕ) / 5) := rfl

/-- Kosinus-Nachbarrelation für `waveDir` -/
private theorem waveDir_cos_recurrence_aux (j : Fin 5) :
    Real.cos (2 * Real.pi * ((j - 1 : Fin 5) : ℕ) / 5)
        + Real.cos (2 * Real.pi * ((j + 1 : Fin 5) : ℕ) / 5)
      = ((φ : ℝ)⁻¹) * Real.cos (2 * Real.pi * (j : ℕ) / 5) := by
  have h1 : ((j - 1 : Fin 5) : ℕ) = ((j : ℕ) + 4) % 5 := by omega
  have h2 : ((j + 1 : Fin 5) : ℕ) = ((j : ℕ) + 1) % 5 := by omega
  rw [h1, h2]
  rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2 ∨ (j : ℕ) = 3 ∨ (j : ℕ) = 4) with
    h | h | h | h | h
  · rw [h]
    have w4 : ((((0 : ℕ) + 4) % 5 : ℕ) : ℝ) = 4 := by norm_num
    have w1 : ((((0 : ℕ) + 1) % 5 : ℕ) : ℝ) = 1 := by norm_num
    have w0 : (((0 : ℕ) : ℝ)) = 0 := by norm_num
    rw [w4, w1, w0, cos_8pi_5_aux, cos_2pi_5_k1_aux, cos_2pi_5_aux, inv_golden_ratio_aux,
      phi_eq]
    rw [show (2 * Real.pi * 0 / 5 : ℝ) = 0 by ring, Real.cos_zero]
    ring_nf
  · rw [h]
    have w0 : ((((1 : ℕ) + 4) % 5 : ℕ) : ℝ) = 0 := by norm_num
    have w2 : ((((1 : ℕ) + 1) % 5 : ℕ) : ℝ) = 2 := by norm_num
    have w1 : (((1 : ℕ) : ℝ)) = 1 := by norm_num
    rw [w0, w2, w1, cos_4pi_5_k2_aux, cos_2pi_5_k1_aux, inv_golden_ratio_aux, phi_eq]
    norm_num [Real.cos_zero]
    ring_nf
    linarith [sq5]
  · rw [h]
    have w1 : ((((2 : ℕ) + 4) % 5 : ℕ) : ℝ) = 1 := by norm_num
    have w3 : ((((2 : ℕ) + 1) % 5 : ℕ) : ℝ) = 3 := by norm_num
    have w2 : (((2 : ℕ) : ℝ)) = 2 := by norm_num
    rw [w1, w3, w2, cos_2pi_5_k1_aux, cos_4pi_5_value_k3_aux, cos_4pi_5_k2_aux,
      inv_golden_ratio_aux, phi_eq]
    ring_nf
    linarith [sq5]
  · rw [h]
    have w2 : ((((3 : ℕ) + 4) % 5 : ℕ) : ℝ) = 2 := by norm_num
    have w4 : ((((3 : ℕ) + 1) % 5 : ℕ) : ℝ) = 4 := by norm_num
    have w3 : (((3 : ℕ) : ℝ)) = 3 := by norm_num
    rw [w2, w4, w3, cos_4pi_5_k2_aux, cos_8pi_5_aux, cos_2pi_5_aux, cos_4pi_5_value_k3_aux,
      inv_golden_ratio_aux, phi_eq]
    ring_nf
    linarith [sq5]
  · rw [h]
    have w3 : ((((4 : ℕ) + 4) % 5 : ℕ) : ℝ) = 3 := by norm_num
    have w0 : ((((4 : ℕ) + 1) % 5 : ℕ) : ℝ) = 0 := by norm_num
    have w4 : (((4 : ℕ) : ℝ)) = 4 := by norm_num
    rw [w3, w0, w4, cos_4pi_5_value_k3_aux, cos_8pi_5_aux, cos_2pi_5_aux, inv_golden_ratio_aux,
      phi_eq]
    norm_num [Real.cos_zero]
    ring_nf
    linarith [sq5]

/-- Sinus-Nachbarrelation für `waveDir` -/
private theorem waveDir_sin_recurrence_aux (j : Fin 5) :
    Real.sin (2 * Real.pi * ((j - 1 : Fin 5) : ℕ) / 5)
        + Real.sin (2 * Real.pi * ((j + 1 : Fin 5) : ℕ) / 5)
      = ((φ : ℝ)⁻¹) * Real.sin (2 * Real.pi * (j : ℕ) / 5) := by
  have h1 : ((j - 1 : Fin 5) : ℕ) = ((j : ℕ) + 4) % 5 := by omega
  have h2 : ((j + 1 : Fin 5) : ℕ) = ((j : ℕ) + 1) % 5 := by omega
  rw [h1, h2]
  rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2 ∨ (j : ℕ) = 3 ∨ (j : ℕ) = 4) with
    h | h | h | h | h
  · rw [h]
    have w4 : ((((0 : ℕ) + 4) % 5 : ℕ) : ℝ) = 4 := by norm_num
    have w1 : ((((0 : ℕ) + 1) % 5 : ℕ) : ℝ) = 1 := by norm_num
    have w0 : (((0 : ℕ) : ℝ)) = 0 := by norm_num
    rw [w4, w1, w0, sin_8pi_5_aux,
      show (2 * Real.pi * 1 / 5 : ℝ) = 2 * Real.pi / 5 by ring]
    norm_num [Real.sin_zero]
  · rw [h]
    have w0 : ((((1 : ℕ) + 4) % 5 : ℕ) : ℝ) = 0 := by norm_num
    have w2 : ((((1 : ℕ) + 1) % 5 : ℕ) : ℝ) = 2 := by norm_num
    have w1 : (((1 : ℕ) : ℝ)) = 1 := by norm_num
    rw [w0, w2, w1, sin_4pi_5_k2_aux, sin_4pi_5_invphi_aux,
      show (2 * Real.pi * 1 / 5 : ℝ) = 2 * Real.pi / 5 by ring]
    norm_num [Real.sin_zero]
  · rw [h]
    have w1 : ((((2 : ℕ) + 4) % 5 : ℕ) : ℝ) = 1 := by norm_num
    have w3 : ((((2 : ℕ) + 1) % 5 : ℕ) : ℝ) = 3 := by norm_num
    have w2 : (((2 : ℕ) : ℝ)) = 2 := by norm_num
    rw [w1, w3, w2, show (2 * Real.pi * 1 / 5 : ℝ) = 2 * Real.pi / 5 by ring, sin_6pi_5_aux,
      sin_4pi_5_k2_aux, sin_4pi_5_invphi_aux, ← mul_assoc, phi_inv_mul, inv_golden_ratio_aux]
    ring
  · rw [h]
    have w2 : ((((3 : ℕ) + 4) % 5 : ℕ) : ℝ) = 2 := by norm_num
    have w4 : ((((3 : ℕ) + 1) % 5 : ℕ) : ℝ) = 4 := by norm_num
    have w3 : (((3 : ℕ) : ℝ)) = 3 := by norm_num
    rw [w2, w4, w3, sin_4pi_5_k2_aux, sin_6pi_5_aux, sin_8pi_5_aux, sin_4pi_5_invphi_aux,
      mul_neg, ← mul_assoc, phi_inv_mul, inv_golden_ratio_aux]
    ring
  · rw [h]
    have w3 : ((((4 : ℕ) + 4) % 5 : ℕ) : ℝ) = 3 := by norm_num
    have w0 : ((((4 : ℕ) + 1) % 5 : ℕ) : ℝ) = 0 := by norm_num
    have w4 : (((4 : ℕ) : ℝ)) = 4 := by norm_num
    rw [w3, w0, w4, sin_6pi_5_aux, sin_8pi_5_aux, sin_4pi_5_invphi_aux, mul_neg,
      inv_golden_ratio_aux]
    norm_num [Real.sin_zero]

/-- Nachbarrelation der fünf Wellenrichtungen. -/
theorem waveDir_recurrence (j : Fin 5) : waveDir (j - 1) + waveDir (j + 1) = ((φ : ℝ)⁻¹) • waveDir j := by
  funext i
  fin_cases i
  · show waveDir (j - 1) 0 + waveDir (j + 1) 0 = ((φ : ℝ)⁻¹ • waveDir j) 0
    rw [waveDir_cos_aux, waveDir_cos_aux, Pi.smul_apply, smul_eq_mul, waveDir_cos_aux]
    exact waveDir_cos_recurrence_aux j
  · show waveDir (j - 1) 1 + waveDir (j + 1) 1 = ((φ : ℝ)⁻¹ • waveDir j) 1
    rw [waveDir_sin_aux, waveDir_sin_aux, Pi.smul_apply, smul_eq_mul, waveDir_sin_aux]
    exact waveDir_sin_recurrence_aux j

/-- Komponentenform der Phasenabbildung. -/
private theorem phaseMap_component_aux (x : Fin 2 → ℝ) (j : Fin 5) :
    phaseMap x j = Real.cos (2 * Real.pi * (j : ℕ) / 5) * x 0
      + Real.sin (2 * Real.pi * (j : ℕ) / 5) * x 1 := by
  simp [phaseMap, dotProduct, waveDir]

/-- Koercionssätze für die Fünf-Indizes (_TERMform `Nat.cast ℝ (Fin.val …)`). -/
private theorem cval0 : (((0 : Fin 5) : ℕ) : ℝ) = 0 := by norm_num
private theorem cval1 : (((1 : Fin 5) : ℕ) : ℝ) = 1 := by norm_num
private theorem cval2 : (((2 : Fin 5) : ℕ) : ℝ) = 2 := by norm_num
private theorem cval3 : (((3 : Fin 5) : ℕ) : ℝ) = 3 := by norm_num
private theorem cval4 : (((4 : Fin 5) : ℕ) : ℝ) = 4 := by norm_num

/-- Punktweise Komponenten von `phaseMap`. -/
private theorem phaseMap_comp0 (x : Fin 2 → ℝ) : phaseMap x 0 = x 0 := by
  rw [phaseMap_component_aux x (0 : Fin 5), cval0]
  norm_num [Real.cos_zero, Real.sin_zero]

private theorem phaseMap_comp1 (x : Fin 2 → ℝ) : phaseMap x 1 =
    ((Real.sqrt 5 - 1) / 4) * x 0 + Real.sin (2 * Real.pi / 5) * x 1 := by
  rw [phaseMap_component_aux x (1 : Fin 5), cval1, cos_2pi_5_k1_aux,
    show (2 * Real.pi * 1 / 5 : ℝ) = 2 * Real.pi / 5 by ring]

private theorem phaseMap_comp2 (x : Fin 2 → ℝ) : phaseMap x 2 =
    -((1 + Real.sqrt 5) / 4) * x 0 + Real.sin (4 * Real.pi / 5) * x 1 := by
  rw [phaseMap_component_aux x (2 : Fin 5), cval2, cos_4pi_5_k2_aux, sin_4pi_5_k2_aux]

private theorem phaseMap_comp3 (x : Fin 2 → ℝ) : phaseMap x 3 =
    -((1 + Real.sqrt 5) / 4) * x 0 - Real.sin (4 * Real.pi / 5) * x 1 := by
  rw [phaseMap_component_aux x (3 : Fin 5), cval3, cos_4pi_5_value_k3_aux, sin_6pi_5_aux]
  ring

private theorem phaseMap_comp4 (x : Fin 2 → ℝ) : phaseMap x 4 =
    ((Real.sqrt 5 - 1) / 4) * x 0 - Real.sin (2 * Real.pi / 5) * x 1 := by
  rw [phaseMap_component_aux x (4 : Fin 5), cval4, cos_8pi_5_aux, cos_2pi_5_aux, sin_8pi_5_aux]
  ring

theorem phaseMap_sum (x : Fin 2 → ℝ) : ∑ j, phaseMap x j = 0 := by
  simp only [Fin.sum_univ_five, phaseMap_comp0, phaseMap_comp1, phaseMap_comp2, phaseMap_comp3,
    phaseMap_comp4]
  ring

theorem phaseMap_linear (a : ℝ) (x y : Fin 2 → ℝ) : phaseMap (a • x + y) = a • phaseMap x + phaseMap y := by
  funext j
  simp only [phaseMap_component_aux, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Homogenität der Phasenabbildung. -/
private theorem phaseMap_smul_aux (a : ℝ) (x : Fin 2 → ℝ) : phaseMap (a • x) = a • phaseMap x := by
  have h0 : phaseMap 0 = 0 := by
    funext j
    simp [phaseMap_component_aux]
  rw [← add_zero (a • x), phaseMap_linear a x 0, h0, add_zero]

theorem phaseMap_injective : Function.Injective phaseMap := by
  intro x y hxy
  have hs : (0:ℝ) < Real.sin (2 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have h0 : x 0 = y 0 := by
    have hq := congrFun hxy 0
    rw [phaseMap_component_aux, phaseMap_component_aux, cval0] at hq
    norm_num [Real.cos_zero, Real.sin_zero] at hq
    exact hq
  have h1 : x 1 = y 1 := by
    have hq := congrFun hxy 1
    rw [phaseMap_component_aux, phaseMap_component_aux, h0, cval1,
      show (2 * Real.pi * 1 / 5 : ℝ) = 2 * Real.pi / 5 by ring] at hq
    exact mul_left_cancel₀ (ne_of_gt hs) (add_left_cancel hq)
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- Eintragsformel für `goldBR`. -/
private theorem goldBR_apply_eq (m j : Fin 5) :
    goldBR m j = if j = m - 1 ∨ j = m ∨ j = m + 1 then 1 else 0 := by
  fin_cases m <;> fin_cases j <;> simp (decide := true) [goldBR, goldB]

/-- Eintragformel für `goldBR *ᵥ`. -/
private theorem goldBR_mulVec_aux (y : Fin 5 → ℝ) (i : Fin 5) :
    (goldBR *ᵥ y) i = y i + y (i + 1) + y (i - 1) := by
  have d1 : (i - 1 : Fin 5) ≠ i := by
    intro h
    omega
  have d2 : (i : Fin 5) ≠ i + 1 := by
    intro h
    omega
  have d3 : (i - 1 : Fin 5) ≠ i + 1 := by
    intro h
    omega
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∀ j : Fin 5, goldBR i j * y j
      = (if j = i - 1 then y j else (0:ℝ)) + (if j = i then y j else (0:ℝ))
        + (if j = i + 1 then y j else (0:ℝ)) := by
    intro j
    rw [goldBR_apply_eq i j]
    by_cases e1 : j = i - 1 <;> by_cases e2 : j = i <;> by_cases e3 : j = i + 1 <;>
      simp [e1, e2, e3, d1, d2, d3, Ne.symm d1, Ne.symm d2, Ne.symm d3]
  rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp
  abel

/-- Das Bild von `Θ` ist Eigenraum des goldenen Operators zum Eigenwert φ. -/
theorem goldB_phaseMap (x : Fin 2 → ℝ) : goldBR *ᵥ phaseMap x = (φ : ℝ) • phaseMap x := by
  have hrec : ∀ m : Fin 5, phaseMap x (m - 1) + phaseMap x (m + 1) = ((φ : ℝ)⁻¹) * phaseMap x m := by
    intro m
    have h : (waveDir (m - 1) + waveDir (m + 1)) ⬝ᵥ x =
        (((φ : ℝ)⁻¹) • waveDir m) ⬝ᵥ x := congrArg (fun v => v ⬝ᵥ x) (waveDir_recurrence m)
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at h
    exact h
  have h1 : ((1:ℝ) + (φ : ℝ)⁻¹) = (φ : ℝ) := by rw [inv_golden_ratio_aux]; ring
  funext i
  rw [goldBR_mulVec_aux, Pi.smul_apply, smul_eq_mul, add_assoc,
    add_comm (phaseMap x (i + 1)) (phaseMap x (i - 1)), hrec i]
  linear_combination (phaseMap x i) * h1

theorem goldB_sq_phaseMap (x : Fin 2 → ℝ) : goldBR *ᵥ (goldBR *ᵥ phaseMap x) = phaseMap (((φ : ℝ) ^ 2) • x) := by
  rw [goldB_phaseMap x, Matrix.mulVec_smul, goldB_phaseMap x, smul_smul, phaseMap_smul_aux,
    pow_two]

/-- Goldene Selbstähnlichkeit: `Bⁿ Θ(x) = Θ(φⁿ x)`. -/
theorem goldB_iterate_phaseMap (n : ℕ) (x : Fin 2 → ℝ) : (goldBR ^ n) *ᵥ phaseMap x = phaseMap (((φ : ℝ) ^ n) • x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← Matrix.mulVec_mulVec, goldB_phaseMap, ← phaseMap_smul_aux, ih (φ • x),
      smul_smul, ← pow_succ]

/-- Komplementäre Richtung (Winkel 144°). -/
noncomputable def waveDir2 (j : Fin 5) : Fin 2 → ℝ :=
  ![Real.cos (4 * Real.pi * (j : ℕ) / 5), Real.sin (4 * Real.pi * (j : ℕ) / 5)]

noncomputable def phaseMap2 (x : Fin 2 → ℝ) : Fin 5 → ℝ := fun j => waveDir2 j ⬝ᵥ x

/-- Kosinus-Komponente von `waveDir2`. -/
private theorem waveDir2_cos_aux (j : Fin 5) : waveDir2 j 0 = Real.cos (4 * Real.pi * (j : ℕ) / 5) := rfl

/-- Sinus-Komponente von `waveDir2`. -/
private theorem waveDir2_sin_aux (j : Fin 5) : waveDir2 j 1 = Real.sin (4 * Real.pi * (j : ℕ) / 5) := rfl

/-- Kosinus am zwölften Fünftel-Umfang. -/
private theorem cos_12pi_5_aux : Real.cos (4 * Real.pi * 3 / 5) = Real.cos (2 * Real.pi / 5) := by
  rw [show (4 * Real.pi * 3 / 5 : ℝ) = 2 * Real.pi / 5 + (1 : ℤ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi]

/-- Sinus am zwölften Fünftel-Umfang. -/
private theorem sin_12pi_5_aux : Real.sin (4 * Real.pi * 3 / 5) = Real.sin (2 * Real.pi / 5) := by
  rw [show (4 * Real.pi * 3 / 5 : ℝ) = 2 * Real.pi / 5 + (1 : ℤ) * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi]

/-- Kosinus am sechzehnten Fünftel-Umfang. -/
private theorem cos_16pi_5_aux : Real.cos (4 * Real.pi * 4 / 5) = Real.cos (4 * Real.pi / 5) := by
  rw [show (4 * Real.pi * 4 / 5 : ℝ) = -(4 * Real.pi / 5) + (2 : ℤ) * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.cos_neg]

/-- Sinus am sechzehnten Fünftel-Umfang. -/
private theorem sin_16pi_5_aux : Real.sin (4 * Real.pi * 4 / 5) = -Real.sin (4 * Real.pi / 5) := by
  rw [show (4 * Real.pi * 4 / 5 : ℝ) = -(4 * Real.pi / 5) + (2 : ℤ) * (2 * Real.pi) by ring,
    Real.sin_add_int_mul_two_pi, Real.sin_neg]

/-- Kosinus am achten Fünftel-Umfang in `4π·2/5`-Form. -/
private theorem cos_8pi_5_k2 : Real.cos (4 * Real.pi * 2 / 5) = Real.cos (2 * Real.pi / 5) := by
  rw [show (4 * Real.pi * 2 / 5 : ℝ) = 2 * Real.pi * 4 / 5 by ring]
  exact cos_8pi_5_aux

/-- Sinus am achten Fünftel-Umfang in `4π·2/5`-Form. -/
private theorem sin_8pi_5_k2 : Real.sin (4 * Real.pi * 2 / 5) = -Real.sin (2 * Real.pi / 5) := by
  rw [show (4 * Real.pi * 2 / 5 : ℝ) = 2 * Real.pi * 4 / 5 by ring]
  exact sin_8pi_5_aux

/-- Kosinus-Nachbarrelation für `waveDir2` -/
private theorem waveDir2_cos_recurrence_aux (j : Fin 5) :
    Real.cos (4 * Real.pi * ((j - 1 : Fin 5) : ℕ) / 5)
        + Real.cos (4 * Real.pi * ((j + 1 : Fin 5) : ℕ) / 5)
      = (-(φ : ℝ)) * Real.cos (4 * Real.pi * (j : ℕ) / 5) := by
  have h1 : ((j - 1 : Fin 5) : ℕ) = ((j : ℕ) + 4) % 5 := by omega
  have h2 : ((j + 1 : Fin 5) : ℕ) = ((j : ℕ) + 1) % 5 := by omega
  rw [h1, h2]
  rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2 ∨ (j : ℕ) = 3 ∨ (j : ℕ) = 4) with
    h | h | h | h | h
  · rw [h]
    have v4 : (((0 : ℕ) + 4) % 5 : ℕ) = 4 := by norm_num
    have v1 : (((0 : ℕ) + 1) % 5 : ℕ) = 1 := by norm_num
    have v0 : ((0 : ℕ) : ℝ) = 0 := by norm_num
    have n4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    have n1 : ((1 : ℕ) : ℝ) = 1 := by norm_num
    rw [v4, n4, v1, n1, v0, cos_16pi_5_aux,
      show (4 * Real.pi * 1 / 5 : ℝ) = 4 * Real.pi / 5 by ring, cos_4pi_5_aux, phi_eq]
    rw [show (4 * Real.pi * 0 / 5 : ℝ) = 0 by ring, Real.cos_zero]
    ring
  · rw [h]
    have v0 : (((1 : ℕ) + 4) % 5 : ℕ) = 0 := by norm_num
    have v2 : (((1 : ℕ) + 1) % 5 : ℕ) = 2 := by norm_num
    have n0 : ((0 : ℕ) : ℝ) = 0 := by norm_num
    have n2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    have n1 : ((1 : ℕ) : ℝ) = 1 := by norm_num
    rw [v0, n0, v2, n2, n1, cos_8pi_5_k2, cos_2pi_5_aux,
      show (4 * Real.pi * 1 / 5 : ℝ) = 4 * Real.pi / 5 by ring, cos_4pi_5_aux, phi_eq]
    rw [show (4 * Real.pi * 0 / 5 : ℝ) = 0 by ring, Real.cos_zero]
    ring_nf
    linarith [sq5]
  · rw [h]
    have v1 : (((2 : ℕ) + 4) % 5 : ℕ) = 1 := by norm_num
    have v3 : (((2 : ℕ) + 1) % 5 : ℕ) = 3 := by norm_num
    have v2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    have n1 : ((1 : ℕ) : ℝ) = 1 := by norm_num
    have n3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [v1, n1, v3, n3, v2, show (4 * Real.pi * 1 / 5 : ℝ) = 4 * Real.pi / 5 by ring,
      cos_4pi_5_aux, cos_12pi_5_aux, cos_2pi_5_aux, cos_8pi_5_k2, cos_2pi_5_aux, phi_eq]
    ring_nf
    linarith [sq5]
  · rw [h]
    have v2 : (((3 : ℕ) + 4) % 5 : ℕ) = 2 := by norm_num
    have v4 : (((3 : ℕ) + 1) % 5 : ℕ) = 4 := by norm_num
    have v3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    have n2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    have n4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [v2, n2, v4, n4, v3, cos_8pi_5_k2, cos_2pi_5_aux, cos_16pi_5_aux, cos_4pi_5_aux,
      cos_12pi_5_aux, cos_2pi_5_aux, phi_eq]
    ring_nf
    linarith [sq5]
  · rw [h]
    have v3 : (((4 : ℕ) + 4) % 5 : ℕ) = 3 := by norm_num
    have v0 : (((4 : ℕ) + 1) % 5 : ℕ) = 0 := by norm_num
    have v4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    have n3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    have n0 : ((0 : ℕ) : ℝ) = 0 := by norm_num
    rw [v3, n3, v0, n0, v4, cos_12pi_5_aux, cos_2pi_5_aux,
      show (4 * Real.pi * 0 / 5 : ℝ) = 0 by ring, Real.cos_zero, cos_16pi_5_aux, cos_4pi_5_aux,
      phi_eq]
    ring_nf
    linarith [sq5]

/-- Sinus-Nachbarrelation für `waveDir2` -/
private theorem waveDir2_sin_recurrence_aux (j : Fin 5) :
    Real.sin (4 * Real.pi * ((j - 1 : Fin 5) : ℕ) / 5)
        + Real.sin (4 * Real.pi * ((j + 1 : Fin 5) : ℕ) / 5)
      = (-(φ : ℝ)) * Real.sin (4 * Real.pi * (j : ℕ) / 5) := by
  have h1 : ((j - 1 : Fin 5) : ℕ) = ((j : ℕ) + 4) % 5 := by omega
  have h2 : ((j + 1 : Fin 5) : ℕ) = ((j : ℕ) + 1) % 5 := by omega
  rw [h1, h2]
  rcases (by omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2 ∨ (j : ℕ) = 3 ∨ (j : ℕ) = 4) with
    h | h | h | h | h
  · rw [h]
    have v4 : (((0 : ℕ) + 4) % 5 : ℕ) = 4 := by norm_num
    have v1 : (((0 : ℕ) + 1) % 5 : ℕ) = 1 := by norm_num
    have v0 : ((0 : ℕ) : ℝ) = 0 := by norm_num
    have n4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    have n1 : ((1 : ℕ) : ℝ) = 1 := by norm_num
    rw [v4, n4, v1, n1, v0, sin_16pi_5_aux,
      show (4 * Real.pi * 1 / 5 : ℝ) = 4 * Real.pi / 5 by ring,
      show (4 * Real.pi * 0 / 5 : ℝ) = 0 by ring, Real.sin_zero]
    ring
  · rw [h]
    have v0 : (((1 : ℕ) + 4) % 5 : ℕ) = 0 := by norm_num
    have v2 : (((1 : ℕ) + 1) % 5 : ℕ) = 2 := by norm_num
    have v1 : ((1 : ℕ) : ℝ) = 1 := by norm_num
    have n0 : ((0 : ℕ) : ℝ) = 0 := by norm_num
    have n2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [v0, n0, v2, n2, v1, sin_8pi_5_k2,
      show (4 * Real.pi * 1 / 5 : ℝ) = 4 * Real.pi / 5 by ring]
    rw [show (4 * Real.pi * 0 / 5 : ℝ) = 0 by ring, Real.sin_zero, sin_4pi_5_invphi_aux,
      neg_mul, ← mul_assoc, mul_inv_cancel₀ Real.goldenRatio_ne_zero, one_mul]
    ring
  · rw [h]
    have v1 : (((2 : ℕ) + 4) % 5 : ℕ) = 1 := by norm_num
    have v3 : (((2 : ℕ) + 1) % 5 : ℕ) = 3 := by norm_num
    have v2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    have n1 : ((1 : ℕ) : ℝ) = 1 := by norm_num
    have n3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    rw [v1, n1, v3, n3, v2, show (4 * Real.pi * 1 / 5 : ℝ) = 4 * Real.pi / 5 by ring,
      sin_4pi_5_invphi_aux, sin_12pi_5_aux, sin_8pi_5_k2, mul_neg, neg_mul, neg_neg,
      inv_golden_ratio_aux]
    ring
  · rw [h]
    have v2 : (((3 : ℕ) + 4) % 5 : ℕ) = 2 := by norm_num
    have v4 : (((3 : ℕ) + 1) % 5 : ℕ) = 4 := by norm_num
    have v3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    have n2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
    have n4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    rw [v2, n2, v4, n4, v3, sin_8pi_5_k2, sin_16pi_5_aux, sin_12pi_5_aux,
      sin_4pi_5_invphi_aux, inv_golden_ratio_aux]
    ring
  · rw [h]
    have v3 : (((4 : ℕ) + 4) % 5 : ℕ) = 3 := by norm_num
    have v0 : (((4 : ℕ) + 1) % 5 : ℕ) = 0 := by norm_num
    have v4 : ((4 : ℕ) : ℝ) = 4 := by norm_num
    have n3 : ((3 : ℕ) : ℝ) = 3 := by norm_num
    have n0 : ((0 : ℕ) : ℝ) = 0 := by norm_num
    rw [v3, n3, v0, n0, v4, sin_12pi_5_aux,
      show (4 * Real.pi * 0 / 5 : ℝ) = 0 by ring, Real.sin_zero, sin_16pi_5_aux,
      sin_4pi_5_invphi_aux, mul_neg, neg_mul, neg_neg, ← mul_assoc,
      mul_inv_cancel₀ Real.goldenRatio_ne_zero, one_mul]
    ring

theorem waveDir2_recurrence (j : Fin 5) : waveDir2 (j - 1) + waveDir2 (j + 1) = (-(φ : ℝ)) • waveDir2 j := by
  funext i
  fin_cases i
  · show waveDir2 (j - 1) 0 + waveDir2 (j + 1) 0 = ((-(φ : ℝ)) • waveDir2 j) 0
    rw [waveDir2_cos_aux, waveDir2_cos_aux, Pi.smul_apply, smul_eq_mul, waveDir2_cos_aux]
    exact waveDir2_cos_recurrence_aux j
  · show waveDir2 (j - 1) 1 + waveDir2 (j + 1) 1 = ((-(φ : ℝ)) • waveDir2 j) 1
    rw [waveDir2_sin_aux, waveDir2_sin_aux, Pi.smul_apply, smul_eq_mul, waveDir2_sin_aux]
    exact waveDir2_sin_recurrence_aux j

/-- Komponentenform der komplementären Phasenabbildung. -/
private theorem phaseMap2_component_aux (x : Fin 2 → ℝ) (j : Fin 5) :
    phaseMap2 x j = Real.cos (4 * Real.pi * (j : ℕ) / 5) * x 0
      + Real.sin (4 * Real.pi * (j : ℕ) / 5) * x 1 := by
  simp [phaseMap2, dotProduct, waveDir2]

/-- Punktweise Komponenten von `phaseMap2`. -/
private theorem phaseMap2_comp0 (x : Fin 2 → ℝ) : phaseMap2 x 0 = x 0 := by
  rw [phaseMap2_component_aux x (0 : Fin 5), cval0]
  norm_num [Real.cos_zero, Real.sin_zero]

private theorem phaseMap2_comp1 (x : Fin 2 → ℝ) : phaseMap2 x 1 =
    -((1 + Real.sqrt 5) / 4) * x 0 + Real.sin (4 * Real.pi / 5) * x 1 := by
  rw [phaseMap2_component_aux x (1 : Fin 5), cval1,
    show (4 * Real.pi * 1 / 5 : ℝ) = 4 * Real.pi / 5 by ring, cos_4pi_5_aux]

private theorem phaseMap2_comp2 (x : Fin 2 → ℝ) : phaseMap2 x 2 =
    ((Real.sqrt 5 - 1) / 4) * x 0 - Real.sin (2 * Real.pi / 5) * x 1 := by
  rw [phaseMap2_component_aux x (2 : Fin 5), cval2, cos_8pi_5_k2, cos_2pi_5_aux, sin_8pi_5_k2]
  ring

private theorem phaseMap2_comp3 (x : Fin 2 → ℝ) : phaseMap2 x 3 =
    ((Real.sqrt 5 - 1) / 4) * x 0 + Real.sin (2 * Real.pi / 5) * x 1 := by
  rw [phaseMap2_component_aux x (3 : Fin 5), cval3, cos_12pi_5_aux, cos_2pi_5_aux,
    sin_12pi_5_aux]

private theorem phaseMap2_comp4 (x : Fin 2 → ℝ) : phaseMap2 x 4 =
    -((1 + Real.sqrt 5) / 4) * x 0 - Real.sin (4 * Real.pi / 5) * x 1 := by
  rw [phaseMap2_component_aux x (4 : Fin 5), cval4, cos_16pi_5_aux, cos_4pi_5_aux, sin_16pi_5_aux]
  ring

theorem phaseMap2_sum (x : Fin 2 → ℝ) : ∑ j, phaseMap2 x j = 0 := by
  simp only [Fin.sum_univ_five, phaseMap2_comp0, phaseMap2_comp1, phaseMap2_comp2,
    phaseMap2_comp3, phaseMap2_comp4]
  ring

theorem phaseMap2_injective : Function.Injective phaseMap2 := by
  intro x y hxy
  have hs : (0:ℝ) < Real.sin (4 * Real.pi / 5) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have h0 : x 0 = y 0 := by
    have hq := congrFun hxy 0
    rw [phaseMap2_component_aux, phaseMap2_component_aux, cval0] at hq
    norm_num [Real.cos_zero, Real.sin_zero] at hq
    exact hq
  have h1 : x 1 = y 1 := by
    have hq := congrFun hxy 1
    rw [phaseMap2_component_aux, phaseMap2_component_aux, h0, cval1,
      show (4 * Real.pi * 1 / 5 : ℝ) = 4 * Real.pi / 5 by ring] at hq
    exact mul_left_cancel₀ (ne_of_gt hs) (add_left_cancel hq)
  funext i
  fin_cases i
  · exact h0
  · exact h1

/-- Die komplementäre Ebene ist Eigenraum zum Eigenwert `−φ⁻¹`. -/
theorem goldB_phaseMap2 (x : Fin 2 → ℝ) : goldBR *ᵥ phaseMap2 x = (-((φ : ℝ)⁻¹)) • phaseMap2 x := by
  have hrec : ∀ m : Fin 5, phaseMap2 x (m - 1) + phaseMap2 x (m + 1) = (-(φ : ℝ)) * phaseMap2 x m := by
    intro m
    have h : (waveDir2 (m - 1) + waveDir2 (m + 1)) ⬝ᵥ x =
        ((-(φ : ℝ)) • waveDir2 m) ⬝ᵥ x := congrArg (fun v => v ⬝ᵥ x) (waveDir2_recurrence m)
    rw [add_dotProduct, smul_dotProduct, smul_eq_mul] at h
    exact h
  funext i
  rw [goldBR_mulVec_aux, Pi.smul_apply, smul_eq_mul, add_assoc,
    add_comm (phaseMap2 x (i + 1)) (phaseMap2 x (i - 1)), hrec i, inv_golden_ratio_aux]
  ring

/-- Beide Ebenen stehen senkrecht aufeinander. -/
theorem phaseMaps_orthogonal (x y : Fin 2 → ℝ) : ∑ j, phaseMap x j * phaseMap2 y j = 0 := by
  simp only [Fin.sum_univ_five, phaseMap_comp0, phaseMap_comp1, phaseMap_comp2, phaseMap_comp3,
    phaseMap_comp4, phaseMap2_comp0, phaseMap2_comp1, phaseMap2_comp2, phaseMap2_comp3,
    phaseMap2_comp4]
  ring_nf
  rw [sq5]
  ring

/-- `goldBR` ist symmetrisch. -/
private theorem goldBR_symm_aux : goldBRᵀ = goldBR := by
  rw [goldBR, ← Matrix.transpose_map, goldB_symm]

/-- Der goldene Operator ist selbstadjungiert bzgl. der euklidischen Paarung. -/
private theorem goldBR_adjoint_aux (v w : Fin 5 → ℝ) :
    ∑ i, (goldBR *ᵥ v) i * w i = ∑ i, v i * (goldBR *ᵥ w) i := by
  have hentry : ∀ a b : Fin 5, goldBR a b = goldBR b a := by
    intro a b
    rw [← Matrix.transpose_apply goldBR b a, goldBR_symm_aux]
  simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [hentry i j]
  ring

/-- Zerlegung von `H` in expandierende und kontrahierende Richtung. -/
theorem H_decomposition (x : Fin 5 → ℝ) (hx : ∑ i, x i = 0) :
    x = (((φ : ℝ) + (φ : ℝ)⁻¹)⁻¹) • (((φ : ℝ)⁻¹) • x + goldBR *ᵥ x) +
        (((φ : ℝ) + (φ : ℝ)⁻¹)⁻¹) • ((φ : ℝ) • x - goldBR *ᵥ x) := by
  have _ := hx
  have hne : ((φ : ℝ) + (φ : ℝ)⁻¹) ≠ 0 := by
    linarith [Real.goldenRatio_pos, inv_pos.mpr Real.goldenRatio_pos]
  have hc1 : 1 = ((φ : ℝ) + (φ : ℝ)⁻¹)⁻¹ * (φ : ℝ)⁻¹ + ((φ : ℝ) + (φ : ℝ)⁻¹)⁻¹ * (φ : ℝ) := by
    rw [← mul_add, add_comm (φ : ℝ)⁻¹ (φ : ℝ), inv_mul_cancel₀ hne]
  rw [← smul_add, add_assoc, add_sub_cancel, smul_add, smul_smul, smul_smul]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination (x i) * hc1

theorem goldB_eigen_plus (x : Fin 5 → ℝ) (hx : ∑ i, x i = 0) :
    goldBR *ᵥ (((φ : ℝ)⁻¹) • x + goldBR *ᵥ x) = (φ : ℝ) • (((φ : ℝ)⁻¹) • x + goldBR *ᵥ x) := by
  have _ := hx
  have h1 : ((1:ℝ) + (φ : ℝ)⁻¹) = (φ : ℝ) := by rw [inv_golden_ratio_aux]; ring
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, goldB_sq_real x hx, smul_add, smul_smul,
    mul_inv_cancel₀ Real.goldenRatio_ne_zero, one_smul]
  funext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  linear_combination ((goldBR *ᵥ x) i) * h1

theorem goldB_eigen_minus (x : Fin 5 → ℝ) (hx : ∑ i, x i = 0) :
    goldBR *ᵥ ((φ : ℝ) • x - goldBR *ᵥ x) = (-((φ : ℝ)⁻¹)) • ((φ : ℝ) • x - goldBR *ᵥ x) := by
  have _ := hx
  have h1 : (φ : ℝ) = 1 + (φ : ℝ)⁻¹ := by rw [inv_golden_ratio_aux]; ring
  rw [Matrix.mulVec_sub, Matrix.mulVec_smul, goldB_sq_real x hx, smul_sub, smul_smul, neg_mul,
    neg_smul, inv_mul_cancel₀ Real.goldenRatio_ne_zero, one_smul]
  funext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
  linear_combination ((goldBR *ᵥ x) i) * h1

theorem H_eigen_orthogonal (x y : Fin 5 → ℝ) (hx : ∑ i, x i = 0) (hy : ∑ i, y i = 0) :
    ∑ i, (((φ : ℝ)⁻¹) • x + goldBR *ᵥ x) i * (φ • y - goldBR *ᵥ y) i = 0 := by
  have hpair := goldBR_adjoint_aux (((φ : ℝ)⁻¹) • x + goldBR *ᵥ x) ((φ : ℝ) • y - goldBR *ᵥ y)
  rw [goldB_eigen_plus x hx, goldB_eigen_minus y hy] at hpair
  have e1 : ∑ i, ((φ : ℝ) • (((φ : ℝ)⁻¹) • x + goldBR *ᵥ x)) i
        * ((φ : ℝ) • y - goldBR *ᵥ y) i
      = (φ : ℝ) * (∑ i, (((φ : ℝ)⁻¹) • x + goldBR *ᵥ x) i * ((φ : ℝ) • y - goldBR *ᵥ y) i) := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  have e2 : ∑ i, (((φ : ℝ)⁻¹) • x + goldBR *ᵥ x) i
        * ((-((φ : ℝ)⁻¹)) • ((φ : ℝ) • y - goldBR *ᵥ y)) i
      = -((φ : ℝ)⁻¹ * (∑ i, (((φ : ℝ)⁻¹) • x + goldBR *ᵥ x) i * ((φ : ℝ) • y - goldBR *ᵥ y) i)) := by
    have hterm : ∀ i : Fin 5, (((φ : ℝ)⁻¹) • x + goldBR *ᵥ x) i
        * ((-((φ : ℝ)⁻¹)) • ((φ : ℝ) • y - goldBR *ᵥ y)) i
        = -((φ : ℝ)⁻¹ * ((((φ : ℝ)⁻¹) • x + goldBR *ᵥ x) i * ((φ : ℝ) • y - goldBR *ᵥ y) i)) := by
      intro i
      rw [Pi.smul_apply, smul_eq_mul, neg_mul, mul_neg,
        mul_comm ((((φ : ℝ)⁻¹) • x + goldBR *ᵥ x) i)
          (((φ : ℝ)⁻¹) * ((((φ : ℝ)) • y - goldBR *ᵥ y) i)),
        mul_assoc, mul_comm ((((φ : ℝ)) • y - goldBR *ᵥ y) i)
          ((((φ : ℝ)⁻¹) • x + goldBR *ᵥ x) i)]
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hterm i), Finset.sum_neg_distrib,
      ← Finset.mul_sum]
  rw [e1, e2] at hpair
  have hsum0 : ((φ : ℝ) + (φ : ℝ)⁻¹) * (∑ i, (((φ : ℝ)⁻¹) • x + goldBR *ᵥ x) i
        * ((φ : ℝ) • y - goldBR *ᵥ y) i) = 0 := by
    rw [add_mul]
    linarith
  rcases mul_eq_zero.mp hsum0 with h0 | h1
  · linarith [Real.goldenRatio_pos, inv_pos.mpr Real.goldenRatio_pos]
  · exact h1

/-- Die Bildräume von `Θ` und `Θ₂` liegen in `H` und sind `B`-invariant. -/
theorem phaseMap_mem_H (x : Fin 2 → ℝ) : ∑ i, phaseMap x i = 0 := phaseMap_sum x

/-- Konstante Phasenverschiebungen `Θ̃ = Θ + c`: die goldene Skalierung wird zur affinen Abbildung
`y ↦ φ y + (1 − φ) c`; `Θ̃` vermittelt sie (affine Konjugation). -/
theorem affine_phase_offsets (c : Fin 5 → ℝ) (x : Fin 2 → ℝ) :
    (fun j => phaseMap ((φ : ℝ) • x) j + c j) = (φ : ℝ) • (fun j => phaseMap x j + c j) + (1 - (φ : ℝ)) • c := by
  funext j
  simp only [phaseMap_smul_aux, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- `B Θ̃(x) − φ Θ̃(x)` hängt nur von der konstanten Verschiebung ab, nicht von `x`. -/
theorem affine_eigen_residual (c : Fin 5 → ℝ) (x : Fin 2 → ℝ) :
    goldBR *ᵥ (fun j => phaseMap x j + c j) - (φ : ℝ) • (fun j => phaseMap x j + c j) = goldBR *ᵥ c - (φ : ℝ) • c := by
  show goldBR *ᵥ (phaseMap x + c) - (φ : ℝ) • (phaseMap x + c) = goldBR *ᵥ c - (φ : ℝ) • c
  rw [Matrix.mulVec_add, smul_add, goldB_phaseMap x]
  simp

end CarmenCore.V25
