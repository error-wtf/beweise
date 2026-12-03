import Mathlib

/-! Algebra of the neutral Maxwell quadratic block after integration by parts.
This is not a formalization of the action variation, gauge quotient or full cone. -/
namespace E067NeutralMaxwell

noncomputable def v1 (r f h : ℝ) := r^2 / 2 * Real.sqrt (h / f)
noncomputable def v9 (f h : ℝ) := 1 / (2 * Real.sqrt (f*h))
noncomputable def v10 (f h : ℝ) := -Real.sqrt (f*h) / 2
noncomputable def b1 (f h φ : ℝ) := Real.sqrt (f*h) * (2-φ) / (4*f)
noncomputable def K (r f h L : ℝ) := -(v1 r f h)^2 / (L*v10 f h)
noncomputable def G (r f h L : ℝ) := (v1 r f h)^2 / (L*v9 f h)

 theorem neutral_pivot (f h φ : ℝ) (hf : 0 < f) (hh : 0 < h) (hφ : φ < 2) :
    4*b1 f h φ*v10 f h = -h*(2-φ)/2 ∧ 4*b1 f h φ*v10 f h < 0 := by
  have hs := Real.sq_sqrt (le_of_lt (mul_pos hf hh))
  have heq : 4*b1 f h φ*v10 f h = -h*(2-φ)/2 := by
    unfold b1 v10
    field_simp [ne_of_gt hf]
    linear_combination -hs
  exact ⟨heq, heq ▸ div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hh)
    (sub_pos.mpr hφ)) (by norm_num)⟩

 theorem auxiliary_reconstruct (L w x y : ℝ) (h : L*w ≠ 0) :
    2*L*w*x + 2*y = 0 ↔ x = -y/(L*w) := by
  constructor
  · intro e
    apply (eq_div_iff h).2
    nlinarith only [e]
  · intro e
    have q := (eq_div_iff h).1 e
    nlinarith only [q]

 theorem auxiliary_value (L w y : ℝ) (_h : L*w ≠ 0) :
    L*w*(-y/(L*w))^2 + 2*y*(-y/(L*w)) = -y^2/(L*w) := by
  field_simp [_h]; ring

 theorem neutral_characteristic_coeffs (r f h L : ℝ)
    (hr : 0 < r) (hf : 0 < f) (hh : 0 < h) (hL : 0 < L) :
    0 < K r f h L ∧ 0 < G r f h L ∧ G r f h L = (f*h)*K r f h L := by
  have hs : 0 < Real.sqrt (f*h) := Real.sqrt_pos.2 (mul_pos hf hh)
  have hs2 := Real.sq_sqrt (le_of_lt (mul_pos hf hh))
  have hv : 0 < v1 r f h := by
    unfold v1
    positivity
  have hK : 0 < K r f h L := by
    unfold K v10
    exact div_pos_of_neg_of_neg (neg_lt_zero.mpr (pow_pos hv 2))
      (mul_neg_of_pos_of_neg hL (div_neg_of_neg_of_pos (neg_lt_zero.mpr hs) (by norm_num)))
  have heq : G r f h L = (f*h)*K r f h L := by
    unfold K G v9 v10
    have hsn := ne_of_gt hs
    conv_rhs => arg 1; rw [← hs2]
    field_simp [ne_of_gt hL, hsn]
  exact ⟨hK, heq.symm ▸ mul_pos (mul_pos hf hh) hK, heq⟩

 theorem signs_witness : ∃ r f h L φ : ℝ, 0 < r ∧ 0 < f ∧ 0 < h ∧ 0 < L ∧ φ < 2 := by
  exact ⟨1, 1, 1, 12, 1, by norm_num⟩

end E067NeutralMaxwell

#print axioms E067NeutralMaxwell.neutral_pivot
#print axioms E067NeutralMaxwell.auxiliary_reconstruct
#print axioms E067NeutralMaxwell.auxiliary_value
#print axioms E067NeutralMaxwell.neutral_characteristic_coeffs
#print axioms E067NeutralMaxwell.signs_witness
