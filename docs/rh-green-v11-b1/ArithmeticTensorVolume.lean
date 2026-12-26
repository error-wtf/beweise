import Mathlib
import RationalProductFormula

/-!
# ArithmeticTensorVolume — Revision 11 (B1): Rational Lift Operators, Gram Determinants & Kronecker Volume

Formalizes Part III of **Revision 11 — B1**:

1. **Gram matrix and volume determinant:**
   - `gramMat Θ := Θᵀ * Θ`
   - `volumeZ Θ := (gramMat Θ).det : ℚ`
   - **`gramMat_posDef_of_injective`:** injective `Θ` implies positive-definite `gramMat Θ`.
   - **`volumeZ_pos_of_injective`:** injective `Θ` implies `0 < volumeZ Θ`.
2. **Basis change and basis-independent volume ratio:**
   - `det_gramMat_basis_change`: `det (Wᵀ * G_Θ * W) = (det W)^2 * Z(Θ)`.
   - `volume_ratio_eq_Z_ratio`: for invertible `W` and nonzero `Z(Θ₂)`,
     `det (Wᵀ * G_{Θ₁} * W) / det (Wᵀ * G_{Θ₂} * W) = Z(Θ₁) / Z(Θ₂)`.
3. **Kronecker product volume factorization (two factors and arbitrary finite chain):**
   - `gramMat_kronecker`: `(A ⊗ₖ B)ᵀ * (A ⊗ₖ B) = (Aᵀ * A) ⊗ₖ (Bᵀ * B)`.
   - `volumeZ_kronecker`: `Z(A ⊗ₖ B) = Z(A)^{d₂} * Z(B)^{d₁}`.
   - `padicValRat_volumeZ_kronecker`: `ν_p(Z(A ⊗ₖ B)) = d₂ ν_p(Z(A)) + d₁ ν_p(Z(B))`.
   - `chainKron`, `chainDim`, `volumeZ_chainKron`:
     `Z(⨂_{j : Fin r} A_j) = ∏_{j : Fin r} Z(A_j)^{D / d_j}` where `D = ∏_j d_j`.
   - `padicValRat_volumeZ_chainKron`:
     `ν_p(Z(⨂_j A_j)) = ∑_j (D / d_j) ν_p(Z(A_j))`.

Zero `sorry`, zero extra axioms, zero external RH imports.
-/

set_option autoImplicit false
open scoped BigOperators Matrix Kronecker
open Finset Matrix

namespace GreenV11.B1.TensorVolume

/-- Rational Gram matrix `G_Θ = Θᵀ * Θ` of a linear map `Θ : ℚ^κ → ℚ^ι`. -/
def gramMat {ι κ : Type*} [Fintype ι] [Fintype κ] (Θ : Matrix ι κ ℚ) : Matrix κ κ ℚ :=
  Θᵀ * Θ

/-- Rational Gram determinant `Z(Θ) = det (Θᵀ * Θ)`. -/
def volumeZ {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ] (Θ : Matrix ι κ ℚ) : ℚ :=
  (gramMat Θ).det

theorem gramMat_isHermitian {ι κ : Type*} [Fintype ι] [Fintype κ] (Θ : Matrix ι κ ℚ) :
    (gramMat Θ).IsHermitian := by
  unfold Matrix.IsHermitian gramMat
  simp [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]

theorem gramMat_quadForm_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    (Θ : Matrix ι κ ℚ) (v : κ → ℚ) :
    star v ⬝ᵥ (gramMat Θ).mulVec v = ∑ i : ι, (Θ.mulVec v i) ^ 2 := by
  unfold gramMat
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [star_trivial, dotProduct, sq]

/-- Injectivity of `Θ` implies positive definiteness of `gramMat Θ = Θᵀ * Θ`. -/
theorem gramMat_posDef_of_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    {Θ : Matrix ι κ ℚ} (hinj : Function.Injective Θ.mulVec) :
    (gramMat Θ).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨gramMat_isHermitian Θ, fun v hv => ?_⟩
  rw [gramMat_quadForm_eq]
  have hΘv : Θ.mulVec v ≠ 0 := fun h0 => hv (hinj (by simpa using h0))
  have ⟨i₀, hi₀⟩ : ∃ i₀ : ι, Θ.mulVec v i₀ ≠ 0 := by
    by_contra h; push Not at h; exact hΘv (funext h)
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀)
    (Finset.single_le_sum (fun i _ => sq_nonneg (Θ.mulVec v i)) (Finset.mem_univ i₀))

/-- Injectivity of `Θ` implies `Z(Θ) = det (Θᵀ * Θ) > 0`. -/
theorem volumeZ_pos_of_injective {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {Θ : Matrix ι κ ℚ} (hinj : Function.Injective Θ.mulVec) :
    0 < volumeZ Θ :=
  (gramMat_posDef_of_injective hinj).det_pos

/-- Injectivity of `Θ` implies `Z(Θ) ≠ 0`. -/
theorem volumeZ_ne_zero_of_injective {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {Θ : Matrix ι κ ℚ} (hinj : Function.Injective Θ.mulVec) :
    volumeZ Θ ≠ 0 :=
  (volumeZ_pos_of_injective hinj).ne'

/-- Basis-change determinant identity: `det (Wᵀ * G_Θ * W) = (det W)^2 * Z(Θ)`. -/
theorem det_gramMat_basis_change {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (Θ : Matrix ι κ ℚ) (W : Matrix κ κ ℚ) :
    (Wᵀ * gramMat Θ * W).det = W.det ^ 2 * volumeZ Θ := by
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  unfold volumeZ; ring

/-- **Basis-independent volume ratio:**
for any invertible rational basis `W` and any two lifts `Θ₁, Θ₂` with `Z(Θ₂) ≠ 0`,
`det (Wᵀ * G_{Θ₁} * W) / det (Wᵀ * G_{Θ₂} * W) = Z(Θ₁) / Z(Θ₂)`. -/
theorem volume_ratio_eq_Z_ratio {ι₁ ι₂ κ : Type*}
    [Fintype ι₁] [Fintype ι₂] [Fintype κ] [DecidableEq κ]
    (Θ₁ : Matrix ι₁ κ ℚ) (Θ₂ : Matrix ι₂ κ ℚ) {W : Matrix κ κ ℚ}
    (hW : W.det ≠ 0) (hZ₂ : volumeZ Θ₂ ≠ 0) :
    (Wᵀ * gramMat Θ₁ * W).det / (Wᵀ * gramMat Θ₂ * W).det = volumeZ Θ₁ / volumeZ Θ₂ := by
  rw [det_gramMat_basis_change, det_gramMat_basis_change]
  have hW2 : W.det ^ 2 ≠ 0 := pow_ne_zero 2 hW
  field_simp [hW2, hZ₂]

/-! ### 1. Exact Kronecker Product Volume Factorization -/

/-- `(A ⊗ₖ B)ᵀ * (A ⊗ₖ B) = (Aᵀ * A) ⊗ₖ (Bᵀ * B)`. -/
theorem gramMat_kronecker {ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [Fintype κ₁] [Fintype ι₂] [Fintype κ₂]
    (A : Matrix ι₁ κ₁ ℚ) (B : Matrix ι₂ κ₂ ℚ) :
    gramMat (A ⊗ₖ B) = gramMat A ⊗ₖ gramMat B := by
  unfold gramMat
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  calc ∑ x : ι₁, ∑ y : ι₂, (A x i₁ * B y i₂) * (A x j₁ * B y j₂)
      = ∑ x : ι₁, (A x i₁ * A x j₁) * ∑ y : ι₂, B y i₂ * B y j₂ := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
    _ = (∑ x : ι₁, A x i₁ * A x j₁) * ∑ y : ι₂, B y i₂ * B y j₂ := by
          rw [← Finset.sum_mul]

/-- `Z(A ⊗ₖ B) = Z(A)^{|κ₂|} * Z(B)^{|κ₁|}`. -/
theorem volumeZ_kronecker {ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [Fintype κ₁] [Fintype ι₂] [Fintype κ₂]
    [DecidableEq κ₁] [DecidableEq κ₂]
    (A : Matrix ι₁ κ₁ ℚ) (B : Matrix ι₂ κ₂ ℚ) :
    volumeZ (A ⊗ₖ B) = volumeZ A ^ Fintype.card κ₂ * volumeZ B ^ Fintype.card κ₁ := by
  unfold volumeZ
  rw [gramMat_kronecker, Matrix.det_kronecker]

/-- `p`-adic valuation additivity for a two-factor Kronecker product:
`ν_p(Z(A ⊗ₖ B)) = |κ₂| ν_p(Z(A)) + |κ₁| ν_p(Z(B))`. -/
theorem padicValRat_volumeZ_kronecker {p : ℕ} (hp : p.Prime)
    {ι₁ κ₁ ι₂ κ₂ : Type*}
    [Fintype ι₁] [Fintype κ₁] [Fintype ι₂] [Fintype κ₂]
    [DecidableEq κ₁] [DecidableEq κ₂]
    {A : Matrix ι₁ κ₁ ℚ} {B : Matrix ι₂ κ₂ ℚ}
    (hA : volumeZ A ≠ 0) (hB : volumeZ B ≠ 0) :
    padicValRat p (volumeZ (A ⊗ₖ B)) =
      (Fintype.card κ₂ : ℤ) * padicValRat p (volumeZ A) +
      (Fintype.card κ₁ : ℤ) * padicValRat p (volumeZ B) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [volumeZ_kronecker,
    padicValRat.mul (pow_ne_zero _ hA) (pow_ne_zero _ hB),
    padicValRat.pow (volumeZ A), padicValRat.pow (volumeZ B)]

/-! ### 2. Arbitrary Finite Chain of Tensor Factors `⨂_{j : Fin r} A_j` -/

/-- Recursive input index type `∏_{j : Fin r} Fin (d j)` as iterated products. -/
def chainIn : {r : ℕ} → (Fin r → ℕ) → Type
  | 0, _ => PUnit
  | _ + 1, d => Fin (d 0) × chainIn (fun j => d j.succ)

/-- Recursive output index type `∏_{j : Fin r} Fin (m j)` as iterated products. -/
def chainOut : {r : ℕ} → (Fin r → ℕ) → Type
  | 0, _ => PUnit
  | _ + 1, m => Fin (m 0) × chainOut (fun j => m j.succ)

instance instFintypeChainIn : {r : ℕ} → (d : Fin r → ℕ) → Fintype (chainIn d)
  | 0, _ => inferInstanceAs (Fintype PUnit)
  | _ + 1, d => @instFintypeProd (Fin (d 0)) (chainIn (fun j => d j.succ)) _ (instFintypeChainIn _)

instance instDecEqChainIn : {r : ℕ} → (d : Fin r → ℕ) → DecidableEq (chainIn d)
  | 0, _ => inferInstanceAs (DecidableEq PUnit)
  | _ + 1, d => @instDecidableEqProd (Fin (d 0)) (chainIn (fun j => d j.succ)) _ (instDecEqChainIn _)

instance instFintypeChainOut : {r : ℕ} → (m : Fin r → ℕ) → Fintype (chainOut m)
  | 0, _ => inferInstanceAs (Fintype PUnit)
  | _ + 1, m => @instFintypeProd (Fin (m 0)) (chainOut (fun j => m j.succ)) _ (instFintypeChainOut _)

theorem card_chainIn : {r : ℕ} → (d : Fin r → ℕ) → Fintype.card (chainIn d) = ∏ j : Fin r, d j
  | 0, _ => Fintype.card_eq_one_iff.mpr ⟨PUnit.unit, fun x => PUnit.ext x _⟩
  | _ + 1, d => by
    change Fintype.card (Fin (d 0) × chainIn (fun j => d j.succ)) = ∏ j : Fin _, d j
    rw [Fintype.card_prod, Fintype.card_fin, card_chainIn (fun j => d j.succ), Fin.prod_univ_succ]

/-- Iterated Kronecker product `Θ = A_0 ⊗ₖ A_1 ⊗ₖ ... ⊗ₖ A_{r-1}`. -/
def chainKron : {r : ℕ} → {m d : Fin r → ℕ} →
    ((j : Fin r) → Matrix (Fin (m j)) (Fin (d j)) ℚ) →
    Matrix (chainOut m) (chainIn d) ℚ
  | 0, _, _, _ => fun _ _ => 1
  | _ + 1, _, _, A => A 0 ⊗ₖ chainKron (fun j => A j.succ)

/-- **Exact Kronecker-Chain Volume Identity:**
`Z(⨂_{j : Fin r} A_j) = ∏_{j : Fin r} Z(A_j)^{D / d_j}` where `D = ∏_j d_j`
(assuming all `d_j ≥ 1` so `D / d_j` is exact integer division `∏_{k ≠ j} d_k`). -/
theorem volumeZ_chainKron : ∀ {r : ℕ} {m d : Fin r → ℕ}
    (_hd : ∀ j : Fin r, 0 < d j)
    (A : (j : Fin r) → Matrix (Fin (m j)) (Fin (d j)) ℚ),
    volumeZ (chainKron A) = ∏ j : Fin r, (volumeZ (A j)) ^ ((∏ k : Fin r, d k) / d j)
  | 0, _, _, _, _ => by
    unfold volumeZ gramMat chainKron
    have hM : (Matrix.of fun (_ _ : PUnit.{1}) => (1 : ℚ))ᵀ *
        (Matrix.of fun (_ _ : PUnit.{1}) => (1 : ℚ)) = (1 : Matrix PUnit.{1} PUnit.{1} ℚ) := by
      ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply, Finset.univ_unique]
    rw [Fin.prod_univ_zero]
    change ((Matrix.of fun (_ _ : PUnit.{1}) => (1 : ℚ))ᵀ *
        (Matrix.of fun (_ _ : PUnit.{1}) => (1 : ℚ))).det = 1
    rw [hM]; exact Matrix.det_one
  | r + 1, m, d, hd, A => by
    change volumeZ (A 0 ⊗ₖ chainKron (fun j => A j.succ)) = _
    rw [volumeZ_kronecker, Fintype.card_fin, card_chainIn (fun j => d j.succ),
      volumeZ_chainKron (fun j => hd j.succ) (fun j => A j.succ),
      Fin.prod_univ_succ]
    congr 1
    · congr 1
      rw [Fin.prod_univ_succ, Nat.mul_div_cancel_left _ (hd 0)]
    · rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← pow_mul]
      congr 1
      rw [Fin.prod_univ_succ, mul_comm ((∏ k : Fin r, d k.succ) / d j.succ) (d 0),
        ← Nat.mul_div_assoc (d 0) (Finset.dvd_prod_of_mem (fun k : Fin r => d k.succ) (Finset.mem_univ j))]

/-- **Exact Valuation Addition for Factorized Tensor Operators (Revision 11, B1):**
`ν_p(Z(⨂_j A_j)) = ∑_j (D / d_j) ν_p(Z(A_j))`. -/
theorem padicValRat_volumeZ_chainKron {p : ℕ} (hp : p.Prime)
    {r : ℕ} {m d : Fin r → ℕ} (hd : ∀ j : Fin r, 0 < d j)
    {A : (j : Fin r) → Matrix (Fin (m j)) (Fin (d j)) ℚ}
    (hZ : ∀ j : Fin r, volumeZ (A j) ≠ 0) :
    padicValRat p (volumeZ (chainKron A)) =
      ∑ j : Fin r, (((∏ k : Fin r, d k) / d j : ℕ) : ℤ) * padicValRat p (volumeZ (A j)) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [volumeZ_chainKron hd A]
  have hprod_val : ∀ s : Finset (Fin r),
      padicValRat p (∏ j ∈ s, (volumeZ (A j)) ^ ((∏ k : Fin r, d k) / d j)) =
        ∑ j ∈ s, padicValRat p ((volumeZ (A j)) ^ ((∏ k : Fin r, d k) / d j)) := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simp [padicValRat.one]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        padicValRat.mul (pow_ne_zero _ (hZ a))
          (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hZ j)), ih]
  rw [hprod_val]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [padicValRat.pow (volumeZ (A j))]

/-- Positive volume for a Kronecker chain of injective rational operators. -/
theorem volumeZ_chainKron_pos {r : ℕ} {m d : Fin r → ℕ} (hd : ∀ j : Fin r, 0 < d j)
    {A : (j : Fin r) → Matrix (Fin (m j)) (Fin (d j)) ℚ}
    (hinj : ∀ j : Fin r, Function.Injective (A j).mulVec) :
    0 < volumeZ (chainKron A) := by
  rw [volumeZ_chainKron hd A]
  exact Finset.prod_pos fun j _ => pow_pos (volumeZ_pos_of_injective (hinj j)) _

end GreenV11.B1.TensorVolume
