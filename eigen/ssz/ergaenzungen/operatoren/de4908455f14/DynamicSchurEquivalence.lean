import Mathlib

open Matrix
open scoped Matrix

namespace DynamicSchurEquivalence

section Blocks
variable {m n 𝕜 : Type*} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n] [Field 𝕜]

/-- Apply to the four blocks of the evaluated pencil, not to K and G separately. -/
noncomputable def reduced (A : Matrix m m 𝕜) (B : Matrix m n 𝕜) (C : Matrix n m 𝕜)
    (D : Matrix n n 𝕜) := A - B * D⁻¹ * C

theorem matrix_pencil_schur (A : Matrix m m 𝕜) (B : Matrix m n 𝕜) (C : Matrix n m 𝕜)
    (D : Matrix n n 𝕜) (h : D.det ≠ 0) :
    (fromBlocks A B C D).det = D.det * (reduced A B C D).det := by
  let _ : Invertible D := D.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr h)
  simpa only [reduced, invOf_eq_nonsing_inv] using det_fromBlocks₂₂ A B C D

theorem spectral_equivalence_at_regular_pivot (A : Matrix m m 𝕜) (B : Matrix m n 𝕜)
    (C : Matrix n m 𝕜) (D : Matrix n n 𝕜) (h : D.det ≠ 0) :
    (fromBlocks A B C D).det = 0 ↔ (reduced A B C D).det = 0 := by
  rw [matrix_pencil_schur A B C D h, mul_eq_zero]
  simp [h]

omit [DecidableEq m] in
theorem reconstruct_iff (A : Matrix m m 𝕜) (B : Matrix m n 𝕜) (C : Matrix n m 𝕜)
    (D : Matrix n n 𝕜) (hD : D.det ≠ 0) (x : m → 𝕜) (y : n → 𝕜) :
    (A *ᵥ x + B *ᵥ y = 0 ∧ C *ᵥ x + D *ᵥ y = 0) ↔
    (reduced A B C D *ᵥ x = 0 ∧ y = -(D⁻¹ *ᵥ (C *ᵥ x))) := by
  have hd' : IsUnit D.det := isUnit_iff_ne_zero.mpr hD
  have hy : C *ᵥ x + D *ᵥ y = 0 ↔ y = -(D⁻¹ *ᵥ (C *ᵥ x)) := by
    constructor
    · intro h
      have ht := congrArg (fun z => D⁻¹ *ᵥ z) h
      simp only [mulVec_add, mulVec_zero, mulVec_mulVec, nonsing_inv_mul _ hd', one_mulVec] at ht
      calc y = ((D⁻¹ * C) *ᵥ x + y) - ((D⁻¹ * C) *ᵥ x) := by abel
           _ = -(D⁻¹ *ᵥ (C *ᵥ x)) := by rw [ht, zero_sub, mulVec_mulVec]
    · intro h
      rw [h, mulVec_neg, mulVec_mulVec, mul_nonsing_inv _ hd', one_mulVec, add_neg_cancel]
  rw [hy]
  constructor
  · rintro ⟨h, hy⟩
    refine ⟨?_, hy⟩
    rw [hy, mulVec_neg, ← sub_eq_add_neg, mulVec_mulVec, mulVec_mulVec] at h
    simpa only [reduced, sub_mulVec] using h
  · rintro ⟨h, hy⟩
    refine ⟨?_, hy⟩
    rw [hy, mulVec_neg, ← sub_eq_add_neg, mulVec_mulVec, mulVec_mulVec]
    simpa only [reduced, sub_mulVec] using h
end Blocks

noncomputable def K : Matrix (Fin 2) (Fin 2) ℝ := 1
noncomputable def G : Matrix (Fin 2) (Fin 2) ℝ := !![2,1;1,2]
noncomputable def pencil (t : ℝ) := t • K - G
noncomputable def hiddenPencil (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![t-1,0;0,t-2]
noncomputable def scalarSchur (P : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  P 0 0 - P 0 1 * (P 1 1)⁻¹ * P 1 0
noncomputable def pivot (t : ℝ) := pencil t 1 1
noncomputable def separateRoot := scalarSchur G / scalarSchur K

theorem pencil_det (t : ℝ) : (pencil t).det = (t-1)*(t-3) := by
  simp [pencil,K,G,Matrix.det_fin_two]
  ring

theorem static_schur_not_spectral_equiv : separateRoot = 3/2 ∧ (pencil separateRoot).det ≠ 0 := by
  have h : separateRoot = 3/2 := by norm_num [separateRoot, scalarSchur, K, G]
  refine ⟨h, ?_⟩
  rw [pencil_det,h]
  norm_num

theorem scalar_rational_at_regular_pivot (t : ℝ) (h : t ≠ 2) :
    scalarSchur (pencil t) = t - 2 - 1/(t-2) ∧
    (t-2)*scalarSchur (pencil t) = (pencil t).det := by
  have hs : scalarSchur (pencil t) = t - 2 - 1/(t-2) := by
    simp [scalarSchur,pencil,K,G,one_div]
  refine ⟨hs, ?_⟩
  rw [hs,pencil_det]
  field_simp [sub_ne_zero.mpr h]
  ring

theorem singular_not_root : pivot 2 = 0 ∧ (pencil 2).det ≠ 0 := by
  rw [pencil_det]
  norm_num [pivot,pencil,K,G]

theorem singular_hidden_mode : (hiddenPencil 2).det = 0 ∧
    hiddenPencil 2 *ᵥ (![0,1] : Fin 2 → ℝ) = 0 := by
  constructor
  · norm_num [hiddenPencil,det_fin_two]
  · ext i
    fin_cases i <;> norm_num [hiddenPencil,Matrix.mulVec,dotProduct,Fin.sum_univ_two]

end DynamicSchurEquivalence
