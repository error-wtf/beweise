import Mathlib
import RationalProductFormula
import RationalFamilyHeight
import ArithmeticTensorVolume

/-!
# RationalTwistedLattice — Revision 11 (B1): Elementary Arithmetic Lattice Lemma

Formalizes Part IV (and the algebraic connection in Part V) of **Revision 11 — B1**,
mirroring the structure of `New.TwistedLattice.covolume_add_index_nonneg` in the pinned
external reference `lsernau/grh-lean@72fead1`, specialized completely to rational matrices
and prime valuations with finite support:

1. **Block transformation & local determinant divisibility:**
   - Given `W = fromCols Y U : Matrix (Fin D) (Fin n ⊕ Fin n') ℚ`, injective lifts `Θ₁`, `Θ p`,
     denominator clearers `C p : GL_n(ℚ)` and `γ p ∈ ℚ^\times`,
     `B_p := fromCols (Θ p * Y * C p) (γ p • (Θ p * U))`.
   - `det_block_gram_eq`:
     `det (B_pᵀ * B_p) = (det C_p)^2 * γ_p^{2 n'} * det (Wᵀ * G_{Θ_p} * W)`.
   - **`local_gram_valuation_ge`:**
     if all entries of `B_p` lie in `ℤ_{(p)}`, then
     `ν_p(det G₁(W)) ≥ -2 ν_p(det C_p) - 2 n' ν_p(γ_p) + ν_p(Z(Θ₁) / Z(Θ_p))`.
2. **Global lower bound via product formula & signed family height:**
   - **`log_det_gram_lower_bound`:**
     `log det G₁(W) ≥ -2 δ - n' b_denom - b_volume`.
3. **Archimedean upper bound via Schur complement / Fischer inequality:**
   - **`det_gram_le_sub_mul_norm_sq`:**
     `det G₁(W) ≤ det G₁(Y) * ∏_{j : Fin n'} ‖Θ₁ u_j‖²`.
   - **`log_det_gram_upper_bound`:**
     `log det G₁(W) ≤ c + n' b_short`.
4. **Main Rational Lattice Lemma (`covolume_add_index_nonneg`):**
   - **`0 ≤ c + 2 δ + n' (b_short + b_denom) + b_volume`.**
5. **Exact equivalence with prime-valuation volume lower bound & conditional closure step:**
   - `volume_height_le_iff_valuation_sum_ge`:
     `b_volume ≤ D * (b + E - h) ↔ D * (h - b - E) ≤ ∑ᶠ p, ν_p(Z(Θ₁) / Z(Θ_p)) * log p`.
   - `lower_bound_from_volume_height`: explicitly takes `h_volume` as a HYPOTHESIS
     (matching `New.TwistedLattice.covolume_add_index_nonneg` — does NOT claim `h_volume` is proved!).

Zero `sorry`, zero extra axioms, zero external RH imports.
-/

set_option autoImplicit false
open scoped BigOperators Matrix
open Finset Matrix Real

namespace GreenV11.B1.TwistedLattice

open GreenV11.B1.ProductFormula GreenV11.B1.FamilyHeight GreenV11.B1.TensorVolume

/-! ### 1. Local Block Matrix, Determinant Factorization & Valuation Inequality -/

/-- Block-diagonal transformation matrix `diag(C, γ I_{n'})` indexed by `Fin n ⊕ Fin n'`. -/
def blockScale {n n' : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (γ : ℚ) :
    Matrix (Fin n ⊕ Fin n') (Fin n ⊕ Fin n') ℚ :=
  Matrix.fromBlocks C 0 0 (γ • (1 : Matrix (Fin n') (Fin n') ℚ))

theorem det_blockScale {n n' : ℕ} (C : Matrix (Fin n) (Fin n) ℚ) (γ : ℚ) :
    (blockScale (n' := n') C γ).det = C.det * γ ^ n' := by
  unfold blockScale
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]

/-- Block-transformed lift matrix `B_p = (Θ_p Y C_p, γ_p Θ_p U)`. -/
def blockLift {m D n n' : ℕ}
    (Θ : Matrix (Fin m) (Fin D) ℚ)
    (Y : Matrix (Fin D) (Fin n) ℚ)
    (U : Matrix (Fin D) (Fin n') ℚ)
    (C : Matrix (Fin n) (Fin n) ℚ)
    (γ : ℚ) : Matrix (Fin m) (Fin n ⊕ Fin n') ℚ :=
  Matrix.fromCols (Θ * Y * C) (γ • (Θ * U))

theorem blockLift_eq_mul_blockScale {m D n n' : ℕ}
    (Θ : Matrix (Fin m) (Fin D) ℚ)
    (Y : Matrix (Fin D) (Fin n) ℚ)
    (U : Matrix (Fin D) (Fin n') ℚ)
    (C : Matrix (Fin n) (Fin n) ℚ)
    (γ : ℚ) :
    blockLift Θ Y U C γ = Θ * Matrix.fromCols Y U * blockScale C γ := by
  unfold blockLift blockScale
  ext i j
  cases j with
  | inl j₁ =>
    change (Θ * Y * C) i j₁ =
      ∑ k : Fin n ⊕ Fin n', (Θ * Matrix.fromCols Y U) i k *
        Matrix.fromBlocks C 0 0 (γ • (1 : Matrix (Fin n') (Fin n') ℚ)) k (Sum.inl j₁)
    rw [Fintype.sum_sum_type]
    simp [Matrix.mul_apply, Matrix.fromCols_apply_inl, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₂₁]
  | inr j₂ =>
    change γ * (Θ * U) i j₂ =
      ∑ k : Fin n ⊕ Fin n', (Θ * Matrix.fromCols Y U) i k *
        Matrix.fromBlocks C 0 0 (γ • (1 : Matrix (Fin n') (Fin n') ℚ)) k (Sum.inr j₂)
    rw [Fintype.sum_sum_type]
    simp [Matrix.mul_apply, Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₂, Matrix.one_apply, mul_comm]

/-- Exact block Gram determinant identity:
`det (B_pᵀ * B_p) = (det C_p)^2 * γ_p^{2 n'} * det (Wᵀ * G_{Θ_p} * W)`. -/
theorem det_block_gram_eq {m D n n' : ℕ}
    (Θ : Matrix (Fin m) (Fin D) ℚ)
    (Y : Matrix (Fin D) (Fin n) ℚ)
    (U : Matrix (Fin D) (Fin n') ℚ)
    (C : Matrix (Fin n) (Fin n) ℚ)
    (γ : ℚ) :
    (gramMat (blockLift Θ Y U C γ)).det =
      C.det ^ 2 * γ ^ (2 * n') * ((Matrix.fromCols Y U)ᵀ * gramMat Θ * Matrix.fromCols Y U).det := by
  have hrew : gramMat (blockLift Θ Y U C γ) =
      (blockScale C γ)ᵀ * ((Matrix.fromCols Y U)ᵀ * gramMat Θ * Matrix.fromCols Y U) * blockScale C γ := by
    rw [blockLift_eq_mul_blockScale]
    unfold gramMat
    have h1 : (Θ * Matrix.fromCols Y U * blockScale C γ)ᵀ =
        (blockScale C γ)ᵀ * (Θ * Matrix.fromCols Y U)ᵀ :=
      Matrix.transpose_mul _ _
    have h2 : (Θ * Matrix.fromCols Y U)ᵀ = (Matrix.fromCols Y U)ᵀ * Θᵀ :=
      Matrix.transpose_mul _ _
    rw [h1, h2]
    let W : Matrix (Fin D) (Fin n ⊕ Fin n') ℚ := Matrix.fromCols Y U
    let S : Matrix (Fin n ⊕ Fin n') (Fin n ⊕ Fin n') ℚ := blockScale C γ
    change (Sᵀ * (Wᵀ * Θᵀ)) * (Θ * W * S) = Sᵀ * (Wᵀ * (Θᵀ * Θ) * W) * S
    rw [Matrix.mul_assoc Sᵀ (Wᵀ * Θᵀ) (Θ * W * S),
        Matrix.mul_assoc Wᵀ Θᵀ (Θ * W * S),
        Matrix.mul_assoc Θ W S,
        ← Matrix.mul_assoc Θᵀ Θ (W * S),
        ← Matrix.mul_assoc Wᵀ (Θᵀ * Θ) (W * S),
        ← Matrix.mul_assoc (Wᵀ * (Θᵀ * Θ)) W S,
        ← Matrix.mul_assoc Sᵀ (Wᵀ * (Θᵀ * Θ) * W) S]
  rw [hrew, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_blockScale]
  ring

/-- Helper: reindexing columns of `M` by `e : ι ≃ κ` preserves `det (Mᵀ * G * M)`. -/
private theorem det_gram_reindex_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] {D : ℕ}
    (M : Matrix (Fin D) ι ℚ) (G : Matrix (Fin D) (Fin D) ℚ) (e : ι ≃ κ) :
    (Mᵀ * G * M).det = ((M.submatrix id e.symm)ᵀ * G * M.submatrix id e.symm).det := by
  have hsub : (M.submatrix id e.symm)ᵀ * G * M.submatrix id e.symm =
      (Mᵀ * G * M).submatrix e.symm e.symm := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply, id_eq]
  rw [hsub, Matrix.det_submatrix_equiv_self e.symm]

/-- `p`-integrality of `B_p` implies `p`-integrality of every entry of `B_pᵀ * B_p`. -/
theorem isPIntegral_gramMat_entries {p ι κ : ℕ} [Fintype (Fin ι)] (hp : p.Prime)
    {B : Matrix (Fin ι) (Fin κ) ℚ}
    (hB : ∀ i j, IsPIntegral p (B i j)) :
    ∀ j₁ j₂, IsPIntegral p ((gramMat B) j₁ j₂) := fun j₁ j₂ => by
  unfold gramMat
  simp only [Matrix.mul_apply, Matrix.transpose_apply]
  exact isPIntegral_sum hp Finset.univ fun i _ => (hB i j₁).mul hp (hB i j₂)

/-- Basis-independent volume ratio for `W = fromCols Y U` indexed via `e : Fin n ⊕ Fin n' ≃ Fin D`. -/
theorem det_gram_fromCols_ratio {m₁ m₂ D n n' : ℕ}
    (Θ₁ : Matrix (Fin m₁) (Fin D) ℚ)
    (Θ₂ : Matrix (Fin m₂) (Fin D) ℚ)
    (Y : Matrix (Fin D) (Fin n) ℚ)
    (U : Matrix (Fin D) (Fin n') ℚ)
    (e : Fin n ⊕ Fin n' ≃ Fin D)
    (hW : ((Matrix.fromCols Y U).submatrix id e.symm).det ≠ 0)
    (hZ₂ : volumeZ Θ₂ ≠ 0) :
    ((Matrix.fromCols Y U)ᵀ * gramMat Θ₁ * Matrix.fromCols Y U).det /
      ((Matrix.fromCols Y U)ᵀ * gramMat Θ₂ * Matrix.fromCols Y U).det =
      volumeZ Θ₁ / volumeZ Θ₂ := by
  rw [det_gram_reindex_eq (Matrix.fromCols Y U) (gramMat Θ₁) e,
      det_gram_reindex_eq (Matrix.fromCols Y U) (gramMat Θ₂) e]
  exact volume_ratio_eq_Z_ratio Θ₁ Θ₂ hW hZ₂

/-- **Local Valuation Inequality (Revision 11, B1 §9):**
from `p`-integrality of `B_p = (Θ_p Y C_p, γ_p Θ_p U)`,
`ν_p(det G₁(W)) ≥ -2 ν_p(det C_p) - 2 n' ν_p(γ_p) + ν_p(Z(Θ₁) / Z(Θ_p))`. -/
theorem local_gram_valuation_ge {p m₁ m₂ D n n' : ℕ} (hp : p.Prime)
    {Θ₁ : Matrix (Fin m₁) (Fin D) ℚ} {Θ₂ : Matrix (Fin m₂) (Fin D) ℚ}
    {Y : Matrix (Fin D) (Fin n) ℚ} {U : Matrix (Fin D) (Fin n') ℚ}
    {C : Matrix (Fin n) (Fin n) ℚ} {γ : ℚ}
    (e : Fin n ⊕ Fin n' ≃ Fin D)
    (hinj₁ : Function.Injective Θ₁.mulVec)
    (hinj₂ : Function.Injective Θ₂.mulVec)
    (hW : ((Matrix.fromCols Y U).submatrix id e.symm).det ≠ 0)
    (hC : C.det ≠ 0) (hγ : γ ≠ 0)
    (hBp : ∀ i j, IsPIntegral p (blockLift Θ₂ Y U C γ i j)) :
    padicValRat p ((Matrix.fromCols Y U)ᵀ * gramMat Θ₁ * Matrix.fromCols Y U).det ≥
      -2 * padicValRat p C.det - 2 * (n' : ℤ) * padicValRat p γ +
      padicValRat p (volumeZ Θ₁ / volumeZ Θ₂) := by
  have : Fact p.Prime := ⟨hp⟩
  have hG1_pos : 0 < ((Matrix.fromCols Y U)ᵀ * gramMat Θ₁ * Matrix.fromCols Y U).det := by
    rw [det_gram_reindex_eq (Matrix.fromCols Y U) (gramMat Θ₁) e, det_gramMat_basis_change]
    exact mul_pos (sq_pos_of_ne_zero hW) (volumeZ_pos_of_injective hinj₁)
  have hG2_pos : 0 < ((Matrix.fromCols Y U)ᵀ * gramMat Θ₂ * Matrix.fromCols Y U).det := by
    rw [det_gram_reindex_eq (Matrix.fromCols Y U) (gramMat Θ₂) e, det_gramMat_basis_change]
    exact mul_pos (sq_pos_of_ne_zero hW) (volumeZ_pos_of_injective hinj₂)
  have hG1_ne : ((Matrix.fromCols Y U)ᵀ * gramMat Θ₁ * Matrix.fromCols Y U).det ≠ 0 := hG1_pos.ne'
  have hG2_ne : ((Matrix.fromCols Y U)ᵀ * gramMat Θ₂ * Matrix.fromCols Y U).det ≠ 0 := hG2_pos.ne'
  have hBp_det_ne : (gramMat (blockLift Θ₂ Y U C γ)).det ≠ 0 := by
    rw [det_block_gram_eq]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hC) (pow_ne_zero _ hγ)) hG2_ne
  -- p-integrality of det(B_pᵀ B_p)
  have hval_nn : 0 ≤ padicValRat p (gramMat (blockLift Θ₂ Y U C γ)).det := by
    let Bsq : Matrix (Fin D) (Fin D) ℚ := (gramMat (blockLift Θ₂ Y U C γ)).submatrix e.symm e.symm
    have hdetB : Bsq.det = (gramMat (blockLift Θ₂ Y U C γ)).det :=
      Matrix.det_submatrix_equiv_self e.symm _
    have hBint : ∀ i j : Fin D, IsPIntegral p (Bsq i j) := fun i j => by
      dsimp [Bsq, Matrix.submatrix_apply, gramMat]
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      exact isPIntegral_sum hp Finset.univ fun k _ => (hBp k (e.symm i)).mul hp (hBp k (e.symm j))
    rw [← hdetB]
    exact padicValRat_det_nonneg_of_isPIntegral hp hBint (by rwa [hdetB])
  rw [det_block_gram_eq,
    padicValRat.mul (mul_ne_zero (pow_ne_zero 2 hC) (pow_ne_zero _ hγ)) hG2_ne,
    padicValRat.mul (pow_ne_zero 2 hC) (pow_ne_zero _ hγ),
    padicValRat.pow C.det, padicValRat.pow γ] at hval_nn
  have hrel : ((Matrix.fromCols Y U)ᵀ * gramMat Θ₁ * Matrix.fromCols Y U).det =
      (volumeZ Θ₁ / volumeZ Θ₂) * ((Matrix.fromCols Y U)ᵀ * gramMat Θ₂ * Matrix.fromCols Y U).det := by
    have hr := det_gram_fromCols_ratio Θ₁ Θ₂ Y U e hW (volumeZ_ne_zero_of_injective hinj₂)
    field_simp [hG2_ne] at hr ⊢
    linear_combination hr
  have hZratio_ne : volumeZ Θ₁ / volumeZ Θ₂ ≠ 0 :=
    div_ne_zero (volumeZ_ne_zero_of_injective hinj₁) (volumeZ_ne_zero_of_injective hinj₂)
  rw [hrel, padicValRat.mul hZratio_ne hG2_ne]
  push_cast at hval_nn ⊢
  linarith

/-! ### 2. Global Lower Bound via Product Formula & Signed Family Height -/

/-- **Global Lower Determinant Bound (Revision 11, B1 §10):**
`log det G₁(W) ≥ -2 δ - n' b_denom - b_volume`. -/
theorem log_det_gram_lower_bound {m₁ D n n' : ℕ}
    (m_p : Nat.Primes → ℕ)
    (Θ₁ : Matrix (Fin m₁) (Fin D) ℚ)
    (Θ : (p : Nat.Primes) → Matrix (Fin (m_p p)) (Fin D) ℚ)
    (Y : Matrix (Fin D) (Fin n) ℚ)
    (U : Matrix (Fin D) (Fin n') ℚ)
    (C : Nat.Primes → Matrix (Fin n) (Fin n) ℚ)
    (γ : Nat.Primes → ℚ)
    (d_bd : Nat.Primes → ℝ)
    (e : Fin n ⊕ Fin n' ≃ Fin D)
    (hinj₁ : Function.Injective Θ₁.mulVec)
    (hinj_p : ∀ p : Nat.Primes, Function.Injective (Θ p).mulVec)
    (hW : ((Matrix.fromCols Y U).submatrix id e.symm).det ≠ 0)
    (hC : ∀ p : Nat.Primes, (C p).det ≠ 0)
    (hγ : ∀ p : Nat.Primes, γ p ≠ 0)
    (hBp : ∀ p : Nat.Primes, ∀ i j, IsPIntegral p.1 (blockLift (Θ p) Y U (C p) (γ p) i j))
    (hd_nn : ∀ p : Nat.Primes, 0 ≤ d_bd p)
    (hd_le : ∀ p : Nat.Primes, (padicValRat p.1 (C p).det : ℝ) ≤ d_bd p)
    (hd_fin : (Function.support d_bd).Finite)
    (hγ_fin : {p : Nat.Primes | padicValRat p.1 (γ p) ≠ 0}.Finite)
    (hr_fin : {p : Nat.Primes | padicValRat p.1 (volumeZ Θ₁ / volumeZ (Θ p)) ≠ 0}.Finite) :
    -2 * (∑ᶠ p : Nat.Primes, d_bd p * Real.log (p.1 : ℝ)) -
      (n' : ℝ) * familyHeight (fun p => ((γ p) ^ 2)⁻¹) -
      familyHeight (fun p => volumeZ Θ₁ / volumeZ (Θ p)) ≤
    Real.log (((Matrix.fromCols Y U)ᵀ * gramMat Θ₁ * Matrix.fromCols Y U).det : ℝ) := by
  set G1det : ℚ := ((Matrix.fromCols Y U)ᵀ * gramMat Θ₁ * Matrix.fromCols Y U).det
  have hG1_pos : 0 < G1det := by
    change 0 < ((Matrix.fromCols Y U)ᵀ * gramMat Θ₁ * Matrix.fromCols Y U).det
    rw [det_gram_reindex_eq (Matrix.fromCols Y U) (gramMat Θ₁) e, det_gramMat_basis_change]
    exact mul_pos (sq_pos_of_ne_zero hW) (volumeZ_pos_of_injective hinj₁)
  have hG1_ne : G1det ≠ 0 := hG1_pos.ne'
  -- Express b_denom = 2 * ∑ᶠ ν_p(γ_p) log p
  have hb_denom_eq : familyHeight (fun p => ((γ p) ^ 2)⁻¹) =
      2 * ∑ᶠ p : Nat.Primes, (padicValRat p.1 (γ p) : ℝ) * Real.log (p.1 : ℝ) := by
    rw [familyHeight_inv, familyHeight_pow]; unfold familyHeight; push_cast; ring
  -- Take finite prime set P covering all four supports
  have hG1_fin := finite_support_padicValRat G1det
  set P : Finset Nat.Primes := hG1_fin.toFinset ∪ hd_fin.toFinset ∪ hγ_fin.toFinset ∪ hr_fin.toFinset
  have hsum_G1 : Real.log (G1det : ℝ) = ∑ p ∈ P, (padicValRat p.1 G1det : ℝ) * Real.log (p.1 : ℝ) := by
    rw [show (G1det : ℝ) = |(G1det : ℝ)| from (abs_of_pos (by exact_mod_cast hG1_pos)).symm,
      log_abs_rat_eq_finsum_padicValRat hG1_ne]
    exact finsum_eq_sum_of_support_subset _ fun p hp =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        ((Set.Finite.mem_toFinset hG1_fin).mpr fun hz => hp (by simp [hz]))))
  have hsum_δ : (∑ᶠ p : Nat.Primes, d_bd p * Real.log (p.1 : ℝ)) =
      ∑ p ∈ P, d_bd p * Real.log (p.1 : ℝ) :=
    finsum_eq_sum_of_support_subset _ fun p hp =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        ((Set.Finite.mem_toFinset hd_fin).mpr fun hz => hp (by simp [hz]))))
  have hsum_γ : (∑ᶠ p : Nat.Primes, (padicValRat p.1 (γ p) : ℝ) * Real.log (p.1 : ℝ)) =
      ∑ p ∈ P, (padicValRat p.1 (γ p) : ℝ) * Real.log (p.1 : ℝ) :=
    finsum_eq_sum_of_support_subset _ fun p hp =>
      Finset.mem_union_left _ (Finset.mem_union_right _
        ((Set.Finite.mem_toFinset hγ_fin).mpr fun hz => hp (by simp [hz])))
  have hsum_r : familyHeight (fun p => volumeZ Θ₁ / volumeZ (Θ p)) =
      -∑ p ∈ P, (padicValRat p.1 (volumeZ Θ₁ / volumeZ (Θ p)) : ℝ) * Real.log (p.1 : ℝ) := by
    unfold familyHeight; congr 1
    exact finsum_eq_sum_of_support_subset _ fun p hp =>
      Finset.mem_union_right _
        ((Set.Finite.mem_toFinset hr_fin).mpr fun hz => hp (by simp [hz]))
  rw [hb_denom_eq, hsum_G1, hsum_δ, hsum_γ, hsum_r]
  have hcomb :
      -2 * ∑ p ∈ P, d_bd p * Real.log (p.1 : ℝ) -
      (n' : ℝ) * (2 * ∑ p ∈ P, (padicValRat p.1 (γ p) : ℝ) * Real.log (p.1 : ℝ)) -
      -∑ p ∈ P, (padicValRat p.1 (volumeZ Θ₁ / volumeZ (Θ p)) : ℝ) * Real.log (p.1 : ℝ) =
      ∑ p ∈ P, (-2 * d_bd p - 2 * (n' : ℝ) * (padicValRat p.1 (γ p) : ℝ) +
        (padicValRat p.1 (volumeZ Θ₁ / volumeZ (Θ p)) : ℝ)) * Real.log (p.1 : ℝ) := by
    rw [show -2 * ∑ p ∈ P, d_bd p * Real.log (p.1 : ℝ) =
          ∑ p ∈ P, (-2 * d_bd p) * Real.log (p.1 : ℝ) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring]
    rw [show (n' : ℝ) * (2 * ∑ p ∈ P, (padicValRat p.1 (γ p) : ℝ) * Real.log (p.1 : ℝ)) =
          ∑ p ∈ P, (2 * (n' : ℝ) * (padicValRat p.1 (γ p) : ℝ)) * Real.log (p.1 : ℝ) by
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring]
    rw [sub_neg_eq_add, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  rw [hcomb]
  refine Finset.sum_le_sum fun p _ => ?_
  have hlogp_nn : 0 ≤ Real.log (p.1 : ℝ) := Real.log_nonneg (by exact_mod_cast p.2.one_le)
  have hloc := local_gram_valuation_ge p.2 e hinj₁ (hinj_p p) hW (hC p) (hγ p) (hBp p)
  have hlocR : -2 * (padicValRat p.1 (C p).det : ℝ) - 2 * (n' : ℝ) * (padicValRat p.1 (γ p) : ℝ) +
      (padicValRat p.1 (volumeZ Θ₁ / volumeZ (Θ p)) : ℝ) ≤ (padicValRat p.1 G1det : ℝ) := by
    exact_mod_cast hloc
  have hd_p := hd_le p
  have _ := hd_nn p
  exact mul_le_mul_of_nonneg_right (by linarith) hlogp_nn

/-! ### 3. Archimedean Upper Bound via Schur Complement / Fischer Inequality -/

/-- One-step Fischer/Schur-complement bound over `ℝ`:
appending one column `u` to a matrix `A` multiplies `det (Aᵀ * A)` by at most `u ⬝ᵥ u`. -/
private theorem det_gram_snoc_le {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) (u : Fin m → ℝ) :
    ((Matrix.fromCols A (Matrix.of fun i (_ : Fin 1) => u i))ᵀ *
      Matrix.fromCols A (Matrix.of fun i (_ : Fin 1) => u i)).det ≤
    (Aᵀ * A).det * (u ⬝ᵥ u) := by
  let U1 : Matrix (Fin m) (Fin 1) ℝ := Matrix.of fun i _ => u i
  let G : Matrix (Fin k) (Fin k) ℝ := Aᵀ * A
  let b : Matrix (Fin k) (Fin 1) ℝ := Aᵀ * U1
  let d : Matrix (Fin 1) (Fin 1) ℝ := U1ᵀ * U1
  have hblk : (Matrix.fromCols A U1)ᵀ * Matrix.fromCols A U1 = Matrix.fromBlocks G b bᵀ d := by
    ext i j
    cases i <;> cases j <;> simp [G, b, d, Matrix.mul_apply, Matrix.transpose_apply]
  rw [hblk]
  have hG_psd : G.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by unfold G; simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul],
      fun v => ?_⟩
    unfold G; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
    simp only [star_trivial, dotProduct]
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  by_cases hGdet : G.det = 0
  · -- Singular G implies singular block Gram matrix (rank drops)
    have hker : ∃ v : Fin k → ℝ, v ≠ 0 ∧ A.mulVec v = 0 := by
      obtain ⟨v, hv, hGv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hGdet
      refine ⟨v, hv, ?_⟩
      have hsq : ∑ i : Fin m, (A.mulVec v i) ^ 2 = 0 := by
        have h0 : v ⬝ᵥ G.mulVec v = 0 := by rw [hGv, dotProduct_zero]
        unfold G at h0
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h0
        simpa [dotProduct, sq] using h0
      ext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg (A.mulVec v j)).mp hsq i (Finset.mem_univ i)
      exact sq_eq_zero_iff.mp hi
    obtain ⟨v, hv, hAv⟩ := hker
    let w : Fin k ⊕ Fin 1 → ℝ := Sum.elim v (fun _ => 0)
    have hw_ne : w ≠ 0 := fun h0 => hv (funext fun i => congrFun h0 (Sum.inl i))
    have hMw : (Matrix.fromBlocks G b bᵀ d).mulVec w = 0 := by
      rw [← hblk, ← Matrix.mulVec_mulVec]
      have hAw : (Matrix.fromCols A U1).mulVec w = 0 := by
        ext i
        simp only [w, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
          Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, mul_zero, Finset.sum_const_zero, add_zero]
        exact congrFun hAv i
      rw [hAw, Matrix.mulVec_zero]
    have hdet0 : (Matrix.fromBlocks G b bᵀ d).det = 0 := Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, hw_ne, hMw⟩
    rw [hdet0, hGdet, zero_mul]
  · -- Invertible G: G is PosDef, apply Schur complement Matrix.det_fromBlocks₁₁
    have : Invertible G := Matrix.invertibleOfIsUnitDet G (isUnit_iff_ne_zero.mpr hGdet)
    have hschur := Matrix.det_fromBlocks₁₁ G b bᵀ d
    have hinv : ⅟G = G⁻¹ := (Matrix.inv_eq_left_inv (invOf_mul_self G)).symm
    rw [hschur, hinv]
    have hG_pd : G.PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨hG_psd.1, fun v hv => ?_⟩
      have hAv : A.mulVec v ≠ 0 := fun h0 => by
        have hGv : G.mulVec v = 0 := by unfold G; rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
        exact hGdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, hGv⟩)
      unfold G; rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin m, A.mulVec v i₀ ≠ 0 := by
        by_contra h; push Not at h; exact hAv (funext h)
      simp only [star_trivial, dotProduct]
      exact lt_of_lt_of_le (mul_self_pos.mpr hi₀)
        (Finset.single_le_sum (fun i _ => mul_self_nonneg _) (Finset.mem_univ i₀))
    have hGinv_pd : G⁻¹.PosDef := hG_pd.inv
    have hquad_nn : 0 ≤ (bᵀ * G⁻¹ * b) 0 0 := by
      let bv : Fin k → ℝ := fun i => b i 0
      have heq : (bᵀ * G⁻¹ * b) 0 0 = star bv ⬝ᵥ G⁻¹.mulVec bv := by
        simp only [bv, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
          star_trivial, Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
      rw [heq]; exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hGinv_pd.posSemidef).2 bv
    have hd_eq : d 0 0 = u ⬝ᵥ u := by simp [d, U1, Matrix.mul_apply, Matrix.transpose_apply, dotProduct]
    have h1x1 : (d - bᵀ * G⁻¹ * b).det = d 0 0 - (bᵀ * G⁻¹ * b) 0 0 := by
      rw [Matrix.det_fin_one]; simp
    rw [h1x1, hd_eq]
    exact mul_le_mul_of_nonneg_left (by linarith) hG_pd.det_pos.le

/-- **General Fischer/Gram-Schmidt Upper Bound (arbitrary `n'`):**
`det ((Θ₁ * [Y, U])ᵀ * (Θ₁ * [Y, U])) ≤ det ((Θ₁ * Y)ᵀ * (Θ₁ * Y)) * ∏_j ‖Θ₁ u_j‖²`. -/
theorem det_gram_le_sub_mul_norm_sq {m D n : ℕ}
    (Θ₁ : Matrix (Fin m) (Fin D) ℚ)
    (Y : Matrix (Fin D) (Fin n) ℚ) :
    ∀ {n' : ℕ} (U : Matrix (Fin D) (Fin n') ℚ),
      (((Matrix.fromCols Y U)ᵀ * gramMat Θ₁ * Matrix.fromCols Y U).det : ℝ) ≤
      ((Yᵀ * gramMat Θ₁ * Y).det : ℝ) *
        ∏ j : Fin n', ∑ i : Fin m, (((Θ₁ * U) i j : ℚ) : ℝ) ^ 2
  | 0, U => by
    let e : Fin n ⊕ Fin 0 ≃ Fin n := Equiv.sumEmpty (Fin n) (Fin 0)
    have hsub : (Yᵀ * gramMat Θ₁ * Y) =
        ((Matrix.fromCols Y U)ᵀ * gramMat Θ₁ * Matrix.fromCols Y U).submatrix e.symm e.symm := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply]
      rfl
    have hdet : ((Matrix.fromCols Y U)ᵀ * gramMat Θ₁ * Matrix.fromCols Y U).det =
        (Yᵀ * gramMat Θ₁ * Y).det := by
      rw [hsub, Matrix.det_submatrix_equiv_self e.symm]
    rw [hdet]
    simp
  | n' + 1, U => by
    let U' : Matrix (Fin D) (Fin n') ℚ := Matrix.of fun i j => U i j.castSucc
    let ucol : Fin m → ℝ := fun i => (((Θ₁ * U) i (Fin.last n') : ℚ) : ℝ)
    let A : Matrix (Fin m) (Fin (n + n')) ℝ :=
      Matrix.of fun i k =>
        let s : Fin n ⊕ Fin n' := finSumFinEquiv.symm k
        (((Θ₁ * Matrix.fromCols Y U') i s : ℚ) : ℝ)
    let AU_full : Matrix (Fin m) (Fin (n + n') ⊕ Fin 1) ℝ :=
      Matrix.fromCols A (Matrix.of fun i _ => ucol i)
    let e_idx : Fin n ⊕ Fin (n' + 1) ≃ Fin (n + n') ⊕ Fin 1 :=
      { toFun := fun
          | Sum.inl i => Sum.inl (finSumFinEquiv (Sum.inl i))
          | Sum.inr j =>
            if h : j.val < n' then Sum.inl (finSumFinEquiv (Sum.inr ⟨j.val, h⟩))
            else Sum.inr 0
        invFun := fun
          | Sum.inl k =>
            match finSumFinEquiv.symm k with
            | Sum.inl i => Sum.inl i
            | Sum.inr j => Sum.inr j.castSucc
          | Sum.inr _ => Sum.inr (Fin.last n')
        left_inv := fun
          | Sum.inl i => by simp
          | Sum.inr j => by
            by_cases h : j.val < n'
            · simp only [h, ↓reduceDIte, Equiv.symm_apply_apply]; rfl
            · simp only [h, ↓reduceDIte]; congr 1; ext; have := j.isLt; simp; omega
        right_inv := fun
          | Sum.inl k => by
            dsimp only
            cases hk : finSumFinEquiv.symm k with
            | inl i =>
              dsimp only
              exact congrArg Sum.inl ((finSumFinEquiv.symm_apply_eq.mp hk).symm)
            | inr j =>
              dsimp only
              simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte]
              exact congrArg Sum.inl ((finSumFinEquiv.symm_apply_eq.mp hk).symm)
          | Sum.inr r => by
            fin_cases r; simp [Fin.last] }
    have hmatch : ∀ i (s : Fin n ⊕ Fin (n' + 1)),
        AU_full i (e_idx s) = (((Θ₁ * Matrix.fromCols Y U) i s : ℚ) : ℝ) := fun i s => by
      cases s with
      | inl j =>
        simp only [AU_full, A, e_idx, Equiv.coe_fn_mk, Matrix.fromCols_apply_inl,
          Matrix.of_apply, Equiv.symm_apply_apply, Matrix.mul_apply]
      | inr j =>
        by_cases h : j.val < n'
        · simp only [AU_full, A, U', e_idx, h, ↓reduceDIte, Equiv.coe_fn_mk,
            Matrix.fromCols_apply_inl, Matrix.of_apply, Equiv.symm_apply_apply,
            Matrix.fromCols_apply_inr, Matrix.mul_apply]
          rfl
        · have hj : j = Fin.last n' := by ext; have := j.isLt; simp; omega
          subst hj
          simp only [AU_full, ucol, e_idx, Fin.val_last, lt_irrefl, ↓reduceDIte,
            Equiv.coe_fn_mk, Matrix.fromCols_apply_inr, Matrix.of_apply, Matrix.mul_apply]
    have hdet_eq : (((Matrix.fromCols Y U)ᵀ * gramMat Θ₁ * Matrix.fromCols Y U).det : ℝ) =
        (AU_fullᵀ * AU_full).det := by
      have hcast : ((((Matrix.fromCols Y U)ᵀ * gramMat Θ₁ * Matrix.fromCols Y U).det : ℚ) : ℝ) =
          ((((Matrix.fromCols Y U)ᵀ * gramMat Θ₁ * Matrix.fromCols Y U).map (algebraMap ℚ ℝ)).det) :=
        RingHom.map_det (algebraMap ℚ ℝ) _
      rw [hcast]
      have hrew : (Matrix.fromCols Y U)ᵀ * gramMat Θ₁ * Matrix.fromCols Y U =
          (Θ₁ * Matrix.fromCols Y U)ᵀ * (Θ₁ * Matrix.fromCols Y U) := by
        unfold gramMat; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      have hm : (AU_fullᵀ * AU_full).submatrix e_idx e_idx =
          ((Matrix.fromCols Y U)ᵀ * gramMat Θ₁ * Matrix.fromCols Y U).map (algebraMap ℚ ℝ) := by
        rw [hrew]
        ext s₁ s₂
        simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.map_apply, hmatch, map_sum, map_mul, eq_ratCast]
        push_cast; rfl
      rw [← hm, Matrix.det_submatrix_equiv_self e_idx]
    have hdet_A : (Aᵀ * A).det =
        (((Matrix.fromCols Y U')ᵀ * gramMat Θ₁ * Matrix.fromCols Y U').det : ℝ) := by
      have hcast : ((((Matrix.fromCols Y U')ᵀ * gramMat Θ₁ * Matrix.fromCols Y U').det : ℚ) : ℝ) =
          ((((Matrix.fromCols Y U')ᵀ * gramMat Θ₁ * Matrix.fromCols Y U').map (algebraMap ℚ ℝ)).det) :=
        RingHom.map_det (algebraMap ℚ ℝ) _
      rw [hcast]
      have hrew : (Matrix.fromCols Y U')ᵀ * gramMat Θ₁ * Matrix.fromCols Y U' =
          (Θ₁ * Matrix.fromCols Y U')ᵀ * (Θ₁ * Matrix.fromCols Y U') := by
        unfold gramMat; rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      have hm : (Aᵀ * A).submatrix finSumFinEquiv finSumFinEquiv =
          ((Matrix.fromCols Y U')ᵀ * gramMat Θ₁ * Matrix.fromCols Y U').map (algebraMap ℚ ℝ) := by
        rw [hrew]
        ext s₁ s₂
        simp only [A, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, Matrix.map_apply, Equiv.symm_apply_apply, map_sum, map_mul, eq_ratCast]
        push_cast; rfl
      rw [← hm, Matrix.det_submatrix_equiv_self finSumFinEquiv]
    have hstep := det_gram_snoc_le A ucol
    have hdot : ucol ⬝ᵥ ucol = ∑ i : Fin m, (((Θ₁ * U) i (Fin.last n') : ℚ) : ℝ) ^ 2 := by
      simp [ucol, dotProduct, sq]
    rw [hdet_eq]
    calc (AU_fullᵀ * AU_full).det
        ≤ (Aᵀ * A).det * (ucol ⬝ᵥ ucol) := hstep
      _ = (((Matrix.fromCols Y U')ᵀ * gramMat Θ₁ * Matrix.fromCols Y U').det : ℝ) *
            ∑ i : Fin m, (((Θ₁ * U) i (Fin.last n') : ℚ) : ℝ) ^ 2 := by rw [hdet_A, hdot]
      _ ≤ (((Yᵀ * gramMat Θ₁ * Y).det : ℝ) *
            ∏ j : Fin n', ∑ i : Fin m, (((Θ₁ * U') i j : ℚ) : ℝ) ^ 2) *
            ∑ i : Fin m, (((Θ₁ * U) i (Fin.last n') : ℚ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right (det_gram_le_sub_mul_norm_sq Θ₁ Y U')
            (Finset.sum_nonneg fun i _ => sq_nonneg _)
      _ = ((Yᵀ * gramMat Θ₁ * Y).det : ℝ) *
            ∏ j : Fin (n' + 1), ∑ i : Fin m, (((Θ₁ * U) i j : ℚ) : ℝ) ^ 2 := by
          rw [Fin.prod_univ_castSucc, mul_assoc]
          refine congrArg (fun p => _ * (p * _)) (Finset.prod_congr rfl fun j _ => ?_)
          exact Finset.sum_congr rfl fun i _ => by rfl

/-- **Archimedean Upper Bound:**
`log det G₁(Y) ≤ c` and `∀ j, ‖Θ₁ u_j‖² ≤ exp b_short` imply `log det G₁(W) ≤ c + n' b_short`. -/
theorem log_det_gram_upper_bound {m₁ D n n' : ℕ}
    {Θ₁ : Matrix (Fin m₁) (Fin D) ℚ}
    {Y : Matrix (Fin D) (Fin n) ℚ}
    {U : Matrix (Fin D) (Fin n') ℚ}
    {c b_short : ℝ}
    (e : Fin n ⊕ Fin n' ≃ Fin D)
    (hinj₁ : Function.Injective Θ₁.mulVec)
    (hW : ((Matrix.fromCols Y U).submatrix id e.symm).det ≠ 0)
    (hY_pos : 0 < (Yᵀ * gramMat Θ₁ * Y).det)
    (hc : Real.log ((Yᵀ * gramMat Θ₁ * Y).det : ℝ) ≤ c)
    (hshort : ∀ j : Fin n', ∑ i : Fin m₁, (((Θ₁ * U) i j : ℚ) : ℝ) ^ 2 ≤ Real.exp b_short) :
    Real.log (((Matrix.fromCols Y U)ᵀ * gramMat Θ₁ * Matrix.fromCols Y U).det : ℝ) ≤
      c + (n' : ℝ) * b_short := by
  have hG1_pos : 0 < (((Matrix.fromCols Y U)ᵀ * gramMat Θ₁ * Matrix.fromCols Y U).det : ℝ) := by
    exact_mod_cast (by
      rw [det_gram_reindex_eq (Matrix.fromCols Y U) (gramMat Θ₁) e, det_gramMat_basis_change]
      exact mul_pos (sq_pos_of_ne_zero hW) (volumeZ_pos_of_injective hinj₁))
  have hprod_le : ∏ j : Fin n', ∑ i : Fin m₁, (((Θ₁ * U) i j : ℚ) : ℝ) ^ 2 ≤
      Real.exp ((n' : ℝ) * b_short) := by
    calc ∏ j : Fin n', ∑ i : Fin m₁, (((Θ₁ * U) i j : ℚ) : ℝ) ^ 2
        ≤ ∏ _j : Fin n', Real.exp b_short := by
          gcongr with j _
          exact hshort j
      _ = (Real.exp b_short) ^ n' := by simp
      _ = Real.exp ((n' : ℝ) * b_short) := (Real.exp_nat_mul b_short n').symm
  have hY_le_exp : ((Yᵀ * gramMat Θ₁ * Y).det : ℝ) ≤ Real.exp c :=
    calc ((Yᵀ * gramMat Θ₁ * Y).det : ℝ)
        = Real.exp (Real.log ((Yᵀ * gramMat Θ₁ * Y).det : ℝ)) :=
          (Real.exp_log (by exact_mod_cast hY_pos)).symm
      _ ≤ Real.exp c := Real.exp_le_exp.mpr hc
  have hdet_le : (((Matrix.fromCols Y U)ᵀ * gramMat Θ₁ * Matrix.fromCols Y U).det : ℝ) ≤
      Real.exp (c + (n' : ℝ) * b_short) := by
    calc (((Matrix.fromCols Y U)ᵀ * gramMat Θ₁ * Matrix.fromCols Y U).det : ℝ)
        ≤ ((Yᵀ * gramMat Θ₁ * Y).det : ℝ) *
            ∏ j : Fin n', ∑ i : Fin m₁, (((Θ₁ * U) i j : ℚ) : ℝ) ^ 2 :=
          det_gram_le_sub_mul_norm_sq Θ₁ Y U
      _ ≤ Real.exp c * Real.exp ((n' : ℝ) * b_short) :=
          mul_le_mul hY_le_exp hprod_le
            (Finset.prod_nonneg fun j _ => Finset.sum_nonneg fun i _ => sq_nonneg _)
            (Real.exp_nonneg _)
      _ = Real.exp (c + (n' : ℝ) * b_short) := (Real.exp_add c _).symm
  have := Real.log_le_log hG1_pos hdet_le
  rwa [Real.log_exp] at this

/-! ### 4. Main Rational Lattice Lemma (Revision 11, B1 §11) -/

/-- **Rational Twisted Lattice Lemma (`covolume_add_index_nonneg`):**
`0 ≤ c + 2 δ + n' (b_short + b_denom) + b_volume`.

NOTE: Here `b_volume = familyHeight (fun p => Z(Θ₁) / Z(Θ p))` is explicitly computed
from the local lifts — NO volume upper bound `h_volume` is assumed or claimed! -/
theorem covolume_add_index_nonneg {m₁ D n n' : ℕ}
    (m_p : Nat.Primes → ℕ)
    (Θ₁ : Matrix (Fin m₁) (Fin D) ℚ)
    (Θ : (p : Nat.Primes) → Matrix (Fin (m_p p)) (Fin D) ℚ)
    (Y : Matrix (Fin D) (Fin n) ℚ)
    (U : Matrix (Fin D) (Fin n') ℚ)
    (C : Nat.Primes → Matrix (Fin n) (Fin n) ℚ)
    (γ : Nat.Primes → ℚ)
    (d_bd : Nat.Primes → ℝ)
    {c b_short : ℝ}
    (e : Fin n ⊕ Fin n' ≃ Fin D)
    (hinj₁ : Function.Injective Θ₁.mulVec)
    (hinj_p : ∀ p : Nat.Primes, Function.Injective (Θ p).mulVec)
    (hW : ((Matrix.fromCols Y U).submatrix id e.symm).det ≠ 0)
    (hY_pos : 0 < (Yᵀ * gramMat Θ₁ * Y).det)
    (hC : ∀ p : Nat.Primes, (C p).det ≠ 0)
    (hγ : ∀ p : Nat.Primes, γ p ≠ 0)
    (hBp : ∀ p : Nat.Primes, ∀ i j, IsPIntegral p.1 (blockLift (Θ p) Y U (C p) (γ p) i j))
    (hd_nn : ∀ p : Nat.Primes, 0 ≤ d_bd p)
    (hd_le : ∀ p : Nat.Primes, (padicValRat p.1 (C p).det : ℝ) ≤ d_bd p)
    (hd_fin : (Function.support d_bd).Finite)
    (hγ_fin : {p : Nat.Primes | padicValRat p.1 (γ p) ≠ 0}.Finite)
    (hr_fin : {p : Nat.Primes | padicValRat p.1 (volumeZ Θ₁ / volumeZ (Θ p)) ≠ 0}.Finite)
    (hc : Real.log ((Yᵀ * gramMat Θ₁ * Y).det : ℝ) ≤ c)
    (hshort : ∀ j : Fin n', ∑ i : Fin m₁, (((Θ₁ * U) i j : ℚ) : ℝ) ^ 2 ≤ Real.exp b_short) :
    0 ≤ c + 2 * (∑ᶠ p : Nat.Primes, d_bd p * Real.log (p.1 : ℝ)) +
      (n' : ℝ) * (b_short + familyHeight (fun p => ((γ p) ^ 2)⁻¹)) +
      familyHeight (fun p => volumeZ Θ₁ / volumeZ (Θ p)) := by
  have hlo := log_det_gram_lower_bound m_p Θ₁ Θ Y U C γ d_bd e hinj₁ hinj_p hW hC hγ hBp
    hd_nn hd_le hd_fin hγ_fin hr_fin
  have hhi := log_det_gram_upper_bound e hinj₁ hW hY_pos hc hshort
  linarith

/-! ### 5. Exact Equivalence with Prime-Valuation Sum & Conditional Closure Step -/

/-- Exact equivalence (Revision 11, B1 §12):
`b_volume ≤ D * (b + E - h) ↔ D * (h - b - E) ≤ ∑ᶠ p, ν_p(Z(Θ₁) / Z(Θ p)) * log p`. -/
theorem volume_height_le_iff_valuation_sum_ge
    (r_fam : Nat.Primes → ℚ) (D b E h : ℝ) :
    familyHeight r_fam ≤ D * (b + E - h) ↔
      D * (h - b - E) ≤ ∑ᶠ p : Nat.Primes, (padicValRat p.1 (r_fam p) : ℝ) * Real.log (p.1 : ℝ) := by
  unfold familyHeight; constructor <;> intro H <;> linarith

/-- **Conditional algebraic step (matches `LongForms.lean:235-248`):**
GIVEN `h_volume : b_volume ≤ D * (b + E - h)` (HYPOTHESIS, NOT proved here!),
plus `n' * (b_short + b_denom) ≤ D * b` and `b ≤ E`, deduce `D * (h - 3 * E) ≤ c + 2 * δ`. -/
theorem lower_bound_from_volume_height {c δ b_short b_denom b_volume b E h D n' : ℝ}
    (hcov : 0 ≤ c + 2 * δ + n' * (b_short + b_denom) + b_volume)
    (hcomp : n' * (b_short + b_denom) ≤ D * b)
    (h_volume : b_volume ≤ D * (b + E - h))
    (hbE : b ≤ E) (hD_nn : 0 ≤ D) :
    D * (h - 3 * E) ≤ c + 2 * δ := by
  nlinarith

end GreenV11.B1.TwistedLattice
