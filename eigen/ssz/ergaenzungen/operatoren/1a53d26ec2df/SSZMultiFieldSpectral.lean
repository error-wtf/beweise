import Mathlib

open scoped Matrix

namespace SSZMultiFieldSpectral

/-- Finite-dimensional real quadratic-form bound. Positivity of the denominator is derived. -/
theorem generalized_rayleigh_quotient {ι : Type*} [Fintype ι] (T S : Matrix ι ι ℝ)
    (x : ι → ℝ) (hS : 0 < x ⬝ᵥ (S *ᵥ x)) (hST : x ⬝ᵥ (S *ᵥ x) ≤ x ⬝ᵥ (T *ᵥ x)) :
    0 < (x ⬝ᵥ (S *ᵥ x)) / (x ⬝ᵥ (T *ᵥ x)) ∧
    (x ⬝ᵥ (S *ᵥ x)) / (x ⬝ᵥ (T *ᵥ x)) ≤ 1 := by
  have hT := lt_of_lt_of_le hS hST
  exact ⟨div_pos hS hT, (div_le_iff₀ hT).mpr (by simpa only [one_mul] using hST)⟩

/-- For a supplied real generalized mode, identify its eigenvalue with the Rayleigh quotient. -/
theorem generalized_mode_bounds {ι : Type*} [Fintype ι] (T S : Matrix ι ι ℝ) (x : ι → ℝ)
    (t : ℝ) (hS : 0 < x ⬝ᵥ (S *ᵥ x)) (hST : x ⬝ᵥ (S *ᵥ x) ≤ x ⬝ᵥ (T *ᵥ x))
    (hx : S *ᵥ x = t • (T *ᵥ x)) :
    t = (x ⬝ᵥ (S *ᵥ x)) / (x ⬝ᵥ (T *ᵥ x)) ∧ 0 < t ∧ t ≤ 1 := by
  have hT := lt_of_lt_of_le hS hST
  have hprod : (x ⬝ᵥ (S *ᵥ x)) = t * (x ⬝ᵥ (T *ᵥ x)) := by
    rw [hx, dotProduct_smul, smul_eq_mul]
  have ht := (div_eq_iff (ne_of_gt hT)).mpr hprod
  exact ⟨ht.symm, ht ▸ generalized_rayleigh_quotient T S x hS hST⟩

end SSZMultiFieldSpectral
