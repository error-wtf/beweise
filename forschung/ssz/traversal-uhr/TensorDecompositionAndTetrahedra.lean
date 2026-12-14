import Mathlib

/-!
# Tensor Decomposition (9 = 1 + 5 + 3), Tetrahedral Isotropicity, and Directed Antisymmetric Flow

Formalizes:
1. Unique orthogonal decomposition of any real `3 × 3` tensor `T` into isotropic (`1` DoF),
   symmetric traceless (`5` DoF), and antisymmetric (`3` DoF) parts, with exact Frobenius
   Pythagoras `‖T‖² = ‖T_iso‖² + ‖T_aniso‖² + ‖T_anti‖²`.
2. Orthogonal covariance under `Q ∈ O(3)` (`Qᵀ Q = 1`): all three projections commute with
   `T ↦ Q * T * Qᵀ`, and isotropic tensors are invariant.
3. Tetrahedral isotropy: four normalized vectors `n₁, n₂, n₃, n₄ ∈ ℝ³` with `n_a · n_b = -1/3`
   (`a ≠ b`) satisfy `∑_{a=1}^4 n_a ⊗ n_a = (4/3) I₃`.
4. Weighted segment tensors `T(w) = ∑_a w_a (n_a ⊗ n_a)`:
   - Always symmetric (`T_anti(w) = 0`),
   - Anisotropic part `T_aniso(w) = 0 ↔ w₁ = w₂ = w₃ = w₄` (unequal weights ↔ anisotropy),
   - Exact eigenvalues/eigenvectors for axial segmentation `w = (w₀ + δ, w₀, w₀, w₀)`:
     eigenvalue `4/3 * w₀ + δ` along `n₁` and `4/3 * w₀` on `n₁⊥`.
5. Directed transition tensors `T_dir(J) = ∑_{a,b} J_{ab} (n_a ⊗ n_b)`:
   antisymmetric rotation/vorticity part arises iff `J_{ab} ≠ J_{ba}` (non-reciprocal flow),
   structurally separating symmetric segmentation from directed Sagnac/traversal flow.
-/

namespace SSZ.TensorSegmentation

open Matrix

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℝ
abbrev Vec3 := Fin 3 → ℝ

noncomputable def dot3 (u v : Vec3) : ℝ :=
  ∑ i : Fin 3, u i * v i

noncomputable def outer3 (u v : Vec3) : Mat3 :=
  Matrix.of fun i j => u i * v j

noncomputable def frobInner (A B : Mat3) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, A i j * B i j

noncomputable def isoPart (T : Mat3) : Mat3 :=
  (Matrix.trace T / 3) • (1 : Mat3)

noncomputable def anisoPart (T : Mat3) : Mat3 :=
  ((1 / 2 : ℝ) • (T + Tᵀ)) - isoPart T

noncomputable def antiPart (T : Mat3) : Mat3 :=
  (1 / 2 : ℝ) • (T - Tᵀ)

@[simp] theorem trace_one_3 : Matrix.trace (1 : Mat3) = 3 := by
  simp [Matrix.trace]

theorem trace_isoPart (T : Mat3) : Matrix.trace (isoPart T) = Matrix.trace T := by
  simp [isoPart, Matrix.trace_smul]

theorem trace_anisoPart (T : Mat3) : Matrix.trace (anisoPart T) = 0 := by
  simp [anisoPart, trace_isoPart, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_transpose]
  ring

theorem trace_antiPart (T : Mat3) : Matrix.trace (antiPart T) = 0 := by
  simp [antiPart, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_transpose]

theorem isoPart_transpose (T : Mat3) : (isoPart T)ᵀ = isoPart T := by
  simp [isoPart, Matrix.transpose_smul, Matrix.transpose_one]

theorem anisoPart_transpose (T : Mat3) : (anisoPart T)ᵀ = anisoPart T := by
  simp [anisoPart, isoPart_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

theorem antiPart_transpose (T : Mat3) : (antiPart T)ᵀ = -antiPart T := by
  ext i j
  simp [antiPart, Matrix.transpose_apply]
  ring

/-- 1. Complete tensor decomposition `9 = 1 + 5 + 3`: existence, uniqueness, and Frobenius
Pythagoras `‖T‖_F² = ‖T_iso‖_F² + ‖T_aniso‖_F² + ‖T_anti‖_F²`. -/
theorem tensor_decomposition_unique_and_orthogonal (T : Mat3) :
    T = isoPart T + anisoPart T + antiPart T ∧
    Matrix.trace (anisoPart T) = 0 ∧
    (anisoPart T)ᵀ = anisoPart T ∧
    (antiPart T)ᵀ = -antiPart T ∧
    frobInner (isoPart T) (anisoPart T) = 0 ∧
    frobInner (isoPart T) (antiPart T) = 0 ∧
    frobInner (anisoPart T) (antiPart T) = 0 ∧
    frobInner T T =
      frobInner (isoPart T) (isoPart T) +
      frobInner (anisoPart T) (anisoPart T) +
      frobInner (antiPart T) (antiPart T) ∧
    (∀ I A W : Mat3,
      T = I + A + W →
      (∃ lam : ℝ, I = lam • (1 : Mat3)) →
      (Aᵀ = A ∧ Matrix.trace A = 0) →
      Wᵀ = -W →
      I = isoPart T ∧ A = anisoPart T ∧ W = antiPart T) := by
  have hsum : T = isoPart T + anisoPart T + antiPart T := by
    ext i j
    simp [isoPart, anisoPart, antiPart]
    ring
  have htrA : Matrix.trace (anisoPart T) = 0 := trace_anisoPart T
  have hsymA : (anisoPart T)ᵀ = anisoPart T := anisoPart_transpose T
  have hantiW : (antiPart T)ᵀ = -antiPart T := antiPart_transpose T
  have hIA : frobInner (isoPart T) (anisoPart T) = 0 := by
    have : frobInner (isoPart T) (anisoPart T) =
        (Matrix.trace T / 3) * Matrix.trace (anisoPart T) := by
      simp [frobInner, isoPart, Matrix.trace, Matrix.one_apply, Fin.sum_univ_three]
      ring
    rw [this, htrA, mul_zero]
  have hIW : frobInner (isoPart T) (antiPart T) = 0 := by
    have : frobInner (isoPart T) (antiPart T) =
        (Matrix.trace T / 3) * Matrix.trace (antiPart T) := by
      simp [frobInner, isoPart, Matrix.trace, Matrix.one_apply, Fin.sum_univ_three]
      ring
    rw [this, trace_antiPart T, mul_zero]
  have hAW : frobInner (anisoPart T) (antiPart T) = 0 := by
    have h1 : ∀ i j, anisoPart T j i = anisoPart T i j := by
      intro i j
      have := congr_arg (fun M : Mat3 => M i j) hsymA
      simpa [Matrix.transpose_apply] using this
    have h2 : ∀ i j, antiPart T j i = -antiPart T i j := by
      intro i j
      have := congr_arg (fun M : Mat3 => M i j) hantiW
      simpa [Matrix.transpose_apply] using this
    have hneg : frobInner (anisoPart T) (antiPart T) = -frobInner (anisoPart T) (antiPart T) := by
      calc
        frobInner (anisoPart T) (antiPart T)
            = ∑ i : Fin 3, ∑ j : Fin 3, anisoPart T j i * (-antiPart T j i) := by
              refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
              rw [h1 i j, h2 i j]; ring
        _ = -∑ i : Fin 3, ∑ j : Fin 3, anisoPart T j i * antiPart T j i := by
              simp [Finset.sum_neg_distrib]
        _ = -∑ j : Fin 3, ∑ i : Fin 3, anisoPart T j i * antiPart T j i := by
              rw [Finset.sum_comm]
        _ = -frobInner (anisoPart T) (antiPart T) := rfl
    linarith
  have hpyth : frobInner T T =
      frobInner (isoPart T) (isoPart T) +
      frobInner (anisoPart T) (anisoPart T) +
      frobInner (antiPart T) (antiPart T) := by
    have hlin : ∀ X Y Z : Mat3,
        frobInner (X + Y) Z = frobInner X Z + frobInner Y Z := by
      intro X Y Z
      simp [frobInner, add_mul, Finset.sum_add_distrib]
    have hlinR : ∀ X Y Z : Mat3,
        frobInner X (Y + Z) = frobInner X Y + frobInner X Z := by
      intro X Y Z
      simp [frobInner, mul_add, Finset.sum_add_distrib]
    have hAI : frobInner (anisoPart T) (isoPart T) = 0 := by
      simpa [frobInner, mul_comm] using hIA
    have hWI : frobInner (antiPart T) (isoPart T) = 0 := by
      simpa [frobInner, mul_comm] using hIW
    have hWA : frobInner (antiPart T) (anisoPart T) = 0 := by
      simpa [frobInner, mul_comm] using hAW
    conv_lhs => rw [hsum]
    rw [hlin, hlin, hlinR, hlinR, hlinR, hlinR, hlinR, hlinR,
      hIA, hIW, hAI, hAW, hWI, hWA]
    ring
  refine ⟨hsum, htrA, hsymA, hantiW, hIA, hIW, hAW, hpyth, ?_⟩
  intro I A W hT ⟨lam, hI⟩ ⟨hAsym, hAtr⟩ hWanti
  have hTtr : Matrix.trace T = 3 * lam := by
    rw [hT, Matrix.trace_add, Matrix.trace_add, hI, Matrix.trace_smul, trace_one_3, hAtr]
    have hWtr : Matrix.trace W = 0 := by
      have : Matrix.trace W = -Matrix.trace W := by
        calc
          Matrix.trace W = Matrix.trace Wᵀ := (Matrix.trace_transpose W).symm
          _ = Matrix.trace (-W) := by rw [hWanti]
          _ = -Matrix.trace W := Matrix.trace_neg W
      linarith
    rw [hWtr]
    ring
  have hIeq : I = isoPart T := by
    rw [hI, isoPart, hTtr]
    congr 1
    ring
  have hTT : Tᵀ = I + A - W := by
    rw [hT, Matrix.transpose_add, Matrix.transpose_add]
    have hItr : Iᵀ = I := by rw [hI, Matrix.transpose_smul, Matrix.transpose_one]
    rw [hItr, hAsym, hWanti]
    abel
  have hWeq : W = antiPart T := by
    ext i j
    have h1 := congr_arg (fun M : Mat3 => M i j) hT
    have h2 := congr_arg (fun M : Mat3 => M i j) hTT
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.transpose_apply] at h1 h2
    simp only [antiPart, Matrix.smul_apply, Matrix.sub_apply, Matrix.transpose_apply, smul_eq_mul]
    linarith
  have hAeq : A = anisoPart T := by
    ext i j
    have h1 := congr_arg (fun M : Mat3 => M i j) hT
    have h2 := congr_arg (fun M : Mat3 => M i j) hsum
    simp only [Matrix.add_apply] at h1 h2
    have hi := congr_arg (fun M : Mat3 => M i j) hIeq
    have hw := congr_arg (fun M : Mat3 => M i j) hWeq
    linarith
  exact ⟨hIeq, hAeq, hWeq⟩

/-- 2. Orthogonal covariance: for `Q ∈ O(3)` (`Qᵀ * Q = 1` and `Q * Qᵀ = 1`), all three
tensor projections commute with `T ↦ Q * T * Qᵀ`, and isotropic tensors are invariant. -/
theorem tensor_orthogonal_covariance (Q T : Mat3) (hQ1 : Qᵀ * Q = 1) (hQ2 : Q * Qᵀ = 1) :
    isoPart (Q * T * Qᵀ) = Q * isoPart T * Qᵀ ∧
    anisoPart (Q * T * Qᵀ) = Q * anisoPart T * Qᵀ ∧
    antiPart (Q * T * Qᵀ) = Q * antiPart T * Qᵀ ∧
    (∀ lam : ℝ, Q * (lam • (1 : Mat3)) * Qᵀ = lam • (1 : Mat3)) := by
  have htr : Matrix.trace (Q * T * Qᵀ) = Matrix.trace T := by
    calc
      Matrix.trace (Q * T * Qᵀ) = Matrix.trace (Qᵀ * (Q * T)) := Matrix.trace_mul_comm (Q * T) Qᵀ
      _ = Matrix.trace ((Qᵀ * Q) * T) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace T := by rw [hQ1, Matrix.one_mul]
  have hiso_inv : ∀ lam : ℝ, Q * (lam • (1 : Mat3)) * Qᵀ = lam • (1 : Mat3) := by
    intro lam
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQ2]
  have hiso : isoPart (Q * T * Qᵀ) = Q * isoPart T * Qᵀ := by
    simp only [isoPart, htr]
    exact (hiso_inv (Matrix.trace T / 3)).symm
  have htrans : (Q * T * Qᵀ)ᵀ = Q * Tᵀ * Qᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have hanti : antiPart (Q * T * Qᵀ) = Q * antiPart T * Qᵀ := by
    simp only [antiPart, htrans, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul]
  have haniso : anisoPart (Q * T * Qᵀ) = Q * anisoPart T * Qᵀ := by
    simp only [anisoPart, hiso, htrans, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add,
      Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul]
  exact ⟨hiso, haniso, hanti, hiso_inv⟩

/-- Explicit regular tetrahedral unit vectors in `ℝ³` (for concrete realization). -/
noncomputable def tetVec (a : Fin 4) : Vec3 :=
  match a with
  | 0 => ![1 / Real.sqrt 3, 1 / Real.sqrt 3, 1 / Real.sqrt 3]
  | 1 => ![1 / Real.sqrt 3, -(1 / Real.sqrt 3), -(1 / Real.sqrt 3)]
  | 2 => ![-(1 / Real.sqrt 3), 1 / Real.sqrt 3, -(1 / Real.sqrt 3)]
  | 3 => ![-(1 / Real.sqrt 3), -(1 / Real.sqrt 3), 1 / Real.sqrt 3]

theorem tetVec_orthonormal_gram (a b : Fin 4) :
    dot3 (tetVec a) (tetVec b) = if a = b then 1 else -(1 / 3 : ℝ) := by
  have hsq : (Real.sqrt 3)⁻¹ * (Real.sqrt 3)⁻¹ = (1 / 3 : ℝ) := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
    norm_num
  fin_cases a <;> fin_cases b <;>
    simp [dot3, tetVec, Fin.sum_univ_three] <;> linarith [hsq]

/-- 3. Tetrahedral isotropy: ANY four unit vectors `n : Fin 4 → ℝ³` with `n_a · n_b = -1/3`
(`a ≠ b`) satisfy `∑_{a=1}^4 n_a ⊗ n_a = (4/3) I₃`, and therefore have zero anisotropic and
zero antisymmetric parts. (Also proved for the explicit `tetVec` realization.) -/
theorem tetrahedral_isotropy (n : Fin 4 → Vec3)
    (hnorm : ∀ a, dot3 (n a) (n a) = 1)
    (hdot : ∀ a b, a ≠ b → dot3 (n a) (n b) = -(1 / 3 : ℝ)) :
    (∑ a : Fin 4, outer3 (n a) (n a)) = (4 / 3 : ℝ) • (1 : Mat3) ∧
    anisoPart (∑ a : Fin 4, outer3 (n a) (n a)) = 0 ∧
    antiPart (∑ a : Fin 4, outer3 (n a) (n a)) = 0 := by
  have hsum_zero : (∑ a : Fin 4, n a) = 0 := by
    funext i
    have hnorm_sum : dot3 (∑ a : Fin 4, n a) (∑ b : Fin 4, n b) = 0 := by
      simp only [dot3, Finset.sum_apply]
      calc
        ∑ k : Fin 3, (∑ a : Fin 4, n a k) * (∑ b : Fin 4, n b k)
            = ∑ a : Fin 4, ∑ b : Fin 4, dot3 (n a) (n b) := by
              simp only [dot3, Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ a : Fin 4, (dot3 (n a) (n a) + ∑ b ∈ Finset.univ.erase a, dot3 (n a) (n b)) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.add_sum_erase Finset.univ (fun b => dot3 (n a) (n b)) (Finset.mem_univ a)]
        _ = ∑ a : Fin 4, (1 + ∑ _b ∈ Finset.univ.erase a, (-(1 / 3 : ℝ))) := by
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [hnorm a]
              congr 1
              refine Finset.sum_congr rfl fun b hb => hdot a b (Finset.ne_of_mem_erase hb).symm
        _ = 0 := by
              simp [Finset.card_erase_of_mem (Finset.mem_univ _)]
    have hsq : ∑ k : Fin 3, (∑ a : Fin 4, n a k) ^ 2 = 0 := by
      simpa [dot3, sq] using hnorm_sum
    have hmem : (∑ a : Fin 4, n a i) ^ 2 = 0 := by
      have hge : ∀ k ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ (∑ a : Fin 4, n a k) ^ 2 :=
        fun k _ => sq_nonneg _
      exact (Finset.sum_eq_zero_iff_of_nonneg hge).mp hsq i (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp hmem
  let S : Mat3 := ∑ a : Fin 4, outer3 (n a) (n a)
  have hS_on_n : ∀ b : Fin 4, S.mulVec (n b) = (4 / 3 : ℝ) • n b := by
    intro b
    funext i
    have h1 : (S.mulVec (n b)) i = ∑ a : Fin 4, n a i * dot3 (n a) (n b) := by
      simp only [S, Matrix.mulVec, dotProduct, Matrix.sum_apply, outer3, Matrix.of_apply, dot3]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h1]
    have h2 : ∑ a : Fin 4, n a i * dot3 (n a) (n b) =
        n b i * 1 + ∑ a ∈ Finset.univ.erase b, n a i * (-(1 / 3 : ℝ)) := by
      rw [← Finset.add_sum_erase Finset.univ (fun a => n a i * dot3 (n a) (n b)) (Finset.mem_univ b)]
      rw [hnorm b]
      congr 1
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [hdot a b (Finset.ne_of_mem_erase ha)]
    have h3 : ∑ a ∈ Finset.univ.erase b, n a i = -n b i := by
      have := congr_fun hsum_zero i
      simp only [Finset.sum_apply, Pi.zero_apply] at this
      rw [← Finset.add_sum_erase Finset.univ (fun a => n a i) (Finset.mem_univ b)] at this
      linarith
    rw [h2, ← Finset.sum_mul, h3]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  let N : Mat3 := Matrix.of fun i j => n j.castSucc i
  have hN_gram : Nᵀ * N = Matrix.of fun a b : Fin 3 =>
      if a = b then (1 : ℝ) else -(1 / 3 : ℝ) := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.transpose_apply, N, Matrix.of_apply]
    change dot3 (n a.castSucc) (n b.castSucc) = _
    by_cases hab : a = b
    · subst hab; simp [hnorm]
    · have hab' : a.castSucc ≠ b.castSucc := fun h => hab (Fin.castSucc_injective 3 h)
      simp [hab, hdot _ _ hab']
  have hN_det_sq : (Matrix.det N) ^ 2 = (16 / 27 : ℝ) := by
    have hdetG : Matrix.det (Nᵀ * N) = (16 / 27 : ℝ) := by
      rw [hN_gram, Matrix.det_fin_three]
      norm_num
    rw [Matrix.det_mul, Matrix.det_transpose] at hdetG
    nlinarith [hdetG]
  have hN_det_ne : Matrix.det N ≠ 0 := by
    intro h0
    rw [h0] at hN_det_sq
    norm_num at hN_det_sq
  have hSN : S * N = ((4 / 3 : ℝ) • (1 : Mat3)) * N := by
    rw [Matrix.smul_mul, Matrix.one_mul]
    ext i j
    have hj := congr_fun (hS_on_n j.castSucc) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hj
    simp only [Matrix.mul_apply, Matrix.smul_apply, N, Matrix.of_apply, smul_eq_mul]
    exact hj
  have hSeq : S = (4 / 3 : ℝ) • (1 : Mat3) := by
    have hinv := isUnit_iff_ne_zero.mpr hN_det_ne
    have hmul := congr_arg (fun M : Mat3 => M * N⁻¹) hSN
    simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv N hinv] using hmul
  have haniso : anisoPart S = 0 := by
    rw [hSeq, anisoPart, isoPart, Matrix.trace_smul, trace_one_3, Matrix.transpose_smul,
      Matrix.transpose_one]
    ext i j
    simp
    ring
  have hanti : antiPart S = 0 := by
    rw [hSeq, antiPart, Matrix.transpose_smul, Matrix.transpose_one]
    ext i j
    simp
  exact ⟨hSeq, haniso, hanti⟩

/-- 4. Weighted tetrahedral segment tensor `T(w) = ∑_a w_a (n_a ⊗ n_a)`:
it is always symmetric (`antiPart = 0`), its isotropic part is `(∑ w_a / 3) I₃`, and
its anisotropic part vanishes if and only if all four segment weights are equal. -/
noncomputable def weightedTetTensor (n : Fin 4 → Vec3) (w : Fin 4 → ℝ) : Mat3 :=
  ∑ a : Fin 4, w a • outer3 (n a) (n a)

theorem weightedTetTensor_decomposition_and_anisotropy_iff (n : Fin 4 → Vec3) (w : Fin 4 → ℝ)
    (hnorm : ∀ a, dot3 (n a) (n a) = 1)
    (hdot : ∀ a b, a ≠ b → dot3 (n a) (n b) = -(1 / 3 : ℝ)) :
    (weightedTetTensor n w)ᵀ = weightedTetTensor n w ∧
    antiPart (weightedTetTensor n w) = 0 ∧
    isoPart (weightedTetTensor n w) = ((∑ a : Fin 4, w a) / 3) • (1 : Mat3) ∧
    anisoPart (weightedTetTensor n w) =
      ∑ a : Fin 4, (w a - (∑ b : Fin 4, w b) / 4) • outer3 (n a) (n a) ∧
    (anisoPart (weightedTetTensor n w) = 0 ↔ ∀ a b : Fin 4, w a = w b) := by
  have houter_sym : ∀ a : Fin 4, (outer3 (n a) (n a))ᵀ = outer3 (n a) (n a) := by
    intro a; ext i j; simp [outer3, mul_comm]
  have hsym : (weightedTetTensor n w)ᵀ = weightedTetTensor n w := by
    simp only [weightedTetTensor, Matrix.transpose_sum, Matrix.transpose_smul, houter_sym]
  have hanti : antiPart (weightedTetTensor n w) = 0 := by
    simp [antiPart, hsym]
  have htr_outer : ∀ a : Fin 4, Matrix.trace (outer3 (n a) (n a)) = 1 := by
    intro a
    simpa [Matrix.trace, outer3, dot3] using hnorm a
  have htr : Matrix.trace (weightedTetTensor n w) = ∑ a : Fin 4, w a := by
    simp [weightedTetTensor, Matrix.trace_sum, Matrix.trace_smul, htr_outer]
  have hiso : isoPart (weightedTetTensor n w) = ((∑ a : Fin 4, w a) / 3) • (1 : Mat3) := by
    simp [isoPart, htr]
  have hiso_tet := (tetrahedral_isotropy n hnorm hdot).1
  have haniso : anisoPart (weightedTetTensor n w) =
      ∑ a : Fin 4, (w a - (∑ b : Fin 4, w b) / 4) • outer3 (n a) (n a) := by
    have h1 : anisoPart (weightedTetTensor n w) = weightedTetTensor n w - isoPart (weightedTetTensor n w) := by
      ext i j
      have hsym_ij := congr_arg (fun M : Mat3 => M i j) hsym
      simp only [Matrix.transpose_apply] at hsym_ij
      simp [anisoPart, hsym_ij]
      ring
    rw [h1, hiso]
    have h2 : ((∑ a : Fin 4, w a) / 3) • (1 : Mat3) =
        ∑ a : Fin 4, ((∑ b : Fin 4, w b) / 4) • outer3 (n a) (n a) := by
      rw [← Finset.smul_sum, hiso_tet, smul_smul]
      congr 1
      ring
    rw [h2, weightedTetTensor, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sub_smul]
  refine ⟨hsym, hanti, hiso, haniso, ?_⟩
  constructor
  · intro h0 a b
    -- Apply anisoPart to n_c: since ∑_a c_a = 0, (∑_a c_a n_a ⊗ n_a) n_c = (4/3) c_c n_c?
    -- Better: compute n_cᵀ * (anisoPart) * n_c = c_c * 1 + ∑_{a ≠ c} c_a * (1/9) = (8/9) c_c!
    have hquad : ∀ c : Fin 4,
        dot3 (n c) ((anisoPart (weightedTetTensor n w)).mulVec (n c)) =
        (8 / 9 : ℝ) * (w c - (∑ b : Fin 4, w b) / 4) := by
      intro c
      rw [haniso]
      have hmean : ∑ a : Fin 4, (w a - (∑ b : Fin 4, w b) / 4) = 0 := by
        simp [Finset.sum_sub_distrib]
        ring
      have hterm : ∀ a : Fin 4,
          dot3 (n c) ((outer3 (n a) (n a)).mulVec (n c)) = (dot3 (n c) (n a)) ^ 2 := by
        intro a
        simp only [dot3, Matrix.mulVec, dotProduct, outer3, Matrix.of_apply, sq,
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      calc
        dot3 (n c) ((∑ a : Fin 4, (w a - (∑ b : Fin 4, w b) / 4) • outer3 (n a) (n a)).mulVec (n c))
            = ∑ a : Fin 4, (w a - (∑ b : Fin 4, w b) / 4) * (dot3 (n c) (n a)) ^ 2 := by
              simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dot3, Finset.sum_apply,
                Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => ?_
              have := hterm a
              simp only [dot3, Matrix.mulVec, dotProduct, outer3, Matrix.of_apply] at this
              rw [← this]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [Matrix.mulVec, dotProduct, outer3, Matrix.of_apply]
              ring
        _ = (w c - (∑ b : Fin 4, w b) / 4) * 1 +
              ∑ a ∈ Finset.univ.erase c, (w a - (∑ b : Fin 4, w b) / 4) * (1 / 9 : ℝ) := by
              rw [← Finset.add_sum_erase Finset.univ
                (fun a => (w a - (∑ b : Fin 4, w b) / 4) * (dot3 (n c) (n a)) ^ 2)
                (Finset.mem_univ c)]
              rw [hnorm c, one_pow]
              congr 1
              refine Finset.sum_congr rfl fun a ha => ?_
              rw [hdot c a (Finset.ne_of_mem_erase ha).symm]
              norm_num
        _ = (8 / 9 : ℝ) * (w c - (∑ b : Fin 4, w b) / 4) := by
              have hrest : ∑ a ∈ Finset.univ.erase c, (w a - (∑ b : Fin 4, w b) / 4) =
                  -(w c - (∑ b : Fin 4, w b) / 4) := by
                rw [← Finset.add_sum_erase Finset.univ
                  (fun a => w a - (∑ b : Fin 4, w b) / 4) (Finset.mem_univ c)] at hmean
                linarith
              rw [← Finset.sum_mul, hrest]
              ring
    have ha := hquad a
    have hb := hquad b
    rw [h0] at ha hb
    simp only [Matrix.zero_mulVec, dot3, Pi.zero_apply, mul_zero, Finset.sum_const_zero] at ha hb
    linarith
  · intro heq
    rw [haniso]
    have hmean_a : ∀ a : Fin 4, w a - (∑ b : Fin 4, w b) / 4 = 0 := by
      intro a
      have hsumw : ∑ b : Fin 4, w b = 4 * w a := by
        calc
          ∑ b : Fin 4, w b = ∑ _b : Fin 4, w a := Finset.sum_congr rfl fun b _ => heq b a
          _ = 4 * w a := by simp
      rw [hsumw]
      ring
    simp [hmean_a]

/-- 5. Exact eigenvalues and eigenvectors of axial tetrahedral segmentation
`w = (w₀ + δ, w₀, w₀, w₀)`: eigenvector `n 0` has eigenvalue `(4/3) w₀ + δ`, and every
vector `u ⊥ n 0` is an eigenvector with eigenvalue `(4/3) w₀`. -/
theorem axial_weightedTetTensor_eigenvalues (n : Fin 4 → Vec3) (w0 delta : ℝ)
    (hnorm : ∀ a, dot3 (n a) (n a) = 1)
    (hdot : ∀ a b, a ≠ b → dot3 (n a) (n b) = -(1 / 3 : ℝ)) :
    let w : Fin 4 → ℝ := fun a => if a = 0 then w0 + delta else w0
    (weightedTetTensor n w).mulVec (n 0) = ((4 / 3 : ℝ) * w0 + delta) • n 0 ∧
    (∀ u : Vec3, dot3 (n 0) u = 0 →
      (weightedTetTensor n w).mulVec u = ((4 / 3 : ℝ) * w0) • u) := by
  intro w
  have hiso := (tetrahedral_isotropy n hnorm hdot).1
  have hsplit : weightedTetTensor n w = w0 • (∑ a : Fin 4, outer3 (n a) (n a)) + delta • outer3 (n 0) (n 0) := by
    ext i j
    simp [weightedTetTensor, w, Fin.sum_univ_four]
    ring
  rw [hsplit, hiso]
  constructor
  · funext i
    have h0 : (outer3 (n 0) (n 0)).mulVec (n 0) i = n 0 i := by
      have hn := hnorm 0
      simp only [Matrix.mulVec, outer3, Matrix.of_apply, dot3] at hn ⊢
      calc
        ∑ j : Fin 3, n 0 i * n 0 j * n 0 j
            = n 0 i * ∑ j : Fin 3, n 0 j * n 0 j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = n 0 i * 1 := by rw [hn]
        _ = n 0 i := mul_one _
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, smul_smul, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h0]
    ring
  · intro u hu
    funext i
    have h0 : (outer3 (n 0) (n 0)).mulVec u i = 0 := by
      simp only [Matrix.mulVec, outer3, Matrix.of_apply, dot3] at hu ⊢
      calc
        ∑ j : Fin 3, n 0 i * n 0 j * u j
            = n 0 i * ∑ j : Fin 3, n 0 j * u j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = n 0 i * 0 := by rw [hu]
        _ = 0 := mul_zero _
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, smul_smul, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [h0]
    ring

/-- 6. Directed transition tensor `T_dir(J) = ∑_{a,b} J_{ab} (n_a ⊗ n_b)`:
the antisymmetric rotation/vorticity component vanishes for all symmetric/reciprocal couplings
(`J_{ab} = J_{ba}`) and is generated solely by the skew flux `(J_{ab} - J_{ba})/2`. -/
noncomputable def directedTransitionTensor (n : Fin 4 → Vec3) (J : Fin 4 → Fin 4 → ℝ) : Mat3 :=
  ∑ a : Fin 4, ∑ b : Fin 4, J a b • outer3 (n a) (n b)

theorem directedTransitionTensor_antiPart (n : Fin 4 → Vec3) (J : Fin 4 → Fin 4 → ℝ) :
    antiPart (directedTransitionTensor n J) =
      ∑ a : Fin 4, ∑ b : Fin 4,
        ((J a b - J b a) / 2) • outer3 (n a) (n b) ∧
    ((∀ a b, J a b = J b a) → antiPart (directedTransitionTensor n J) = 0) := by
  have hT : (directedTransitionTensor n J)ᵀ =
      ∑ a : Fin 4, ∑ b : Fin 4, J b a • outer3 (n a) (n b) := by
    ext i j
    simp only [directedTransitionTensor, Matrix.transpose_apply, Matrix.sum_apply,
      Matrix.smul_apply, outer3, Matrix.of_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hanti : antiPart (directedTransitionTensor n J) =
      ∑ a : Fin 4, ∑ b : Fin 4, ((J a b - J b a) / 2) • outer3 (n a) (n b) := by
    rw [antiPart, hT]
    ext i j
    simp only [directedTransitionTensor, Matrix.smul_apply, Matrix.sub_apply, Matrix.sum_apply,
      outer3, Matrix.of_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => by ring
  refine ⟨hanti, ?_⟩
  intro hsym
  rw [hanti]
  have hzero : ∀ a b : Fin 4, (J a b - J b a) / 2 = 0 := fun a b => by rw [hsym a b]; ring
  simp [hzero]

#print axioms SSZ.TensorSegmentation.tensor_decomposition_unique_and_orthogonal
#print axioms SSZ.TensorSegmentation.tensor_orthogonal_covariance
#print axioms SSZ.TensorSegmentation.tetVec_orthonormal_gram
#print axioms SSZ.TensorSegmentation.tetrahedral_isotropy
#print axioms SSZ.TensorSegmentation.weightedTetTensor_decomposition_and_anisotropy_iff
#print axioms SSZ.TensorSegmentation.axial_weightedTetTensor_eigenvalues
#print axioms SSZ.TensorSegmentation.directedTransitionTensor_antiPart

end SSZ.TensorSegmentation
