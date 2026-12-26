import Mathlib
import RationalProductFormula
import RationalFamilyHeight
import ArithmeticTensorVolume
import RationalTwistedLattice

/-!
# GraphLiftPrimitive — Revision 11 (B2): Concrete Injective PTATG Graph Lift & Exact Volume Balance

Formalizes Parts I–III of **Revision 11 — B2**, extending the B1 tensor-volume and signed-height
core (with zero redundant reproving of B1):

1. **Concrete injective block lift `A_d(t) : ℚ^r → ℚ^{(d+1)r}`:**
   `A_d(t) = (I_r, t I_r, …, t I_r)^T` with `d` lower blocks (`t ∈ ℚ`).
   - `graphBlock_injective`: `ker A_d(t) = {0}` for every `d, r, t`.
   - `gramMat_graphBlock`: `A_d(t)^T A_d(t) = (1 + d t^2) I_r`.
   - `volumeZ_graphBlock`: `Z(A_d(t)) = (1 + d t^2)^r`.
2. **Tensorized prime-channel operator `Θ_ξ = ⨂_{q ∈ Fin k} A_d(t_q)`:**
   Reuses `GreenV11.B1.TensorVolume.chainKron` and `volumeZ_chainKron`.
   - `gramMat_graphChain`: `Θ_ξ^T Θ_ξ = (∏_q (1 + d t_q^2)) I_D`, `D = ∏_q r_q`.
   - `graphChain_injective`: `ker Θ_ξ = {0}`.
   - `volumeZ_graphChain`: `Z(Θ_ξ) = (∏_q (1 + d t_q^2))^D`.
3. **Primitive integer factorization & Bézout left inverse (for `d ≥ 1`):**
   With `t_q = a_q / b_q`, `gcd(a_q, b_q) = 1`, `b_q > 0`, `B_ξ = ∏_q b_q`, `N_ξ = ∏_q (b_q^2 + d a_q^2)`:
   - `leftInvChain_mul_primChain`: `L_ξ * P_ξ = I_D` over `ℤ`.
   - `graphChain_eq_inv_B_smul_prim`: `Θ_ξ = B_ξ⁻¹ • P_ξ`.
   - `volumeZ_graphChain_prim`: `Z(Θ_ξ) = (N_ξ / B_ξ^2)^D`.
4. **Exact minimal denominator cost (`δ_p^{min}(ξ) = D ν_p(B_ξ)`):**
   - `isPIntegral_graphChain_mul_iff`: `Θ_ξ C` is `p`-integral iff `B_ξ⁻¹ • C` is `p`-integral.
   - `min_index_cost_ge`: any invertible `C` with `Θ_ξ C` `p`-integral satisfies `ν_p(det C) ≥ D ν_p(B_ξ)`.
   - `min_index_cost_achieved`: `C = B_ξ • I_D` achieves exact equality and `p`-integrality.
5. **Exact local and global volume balance:**
   - `local_volume_balance_eq`: `2 D ν_p(B_ξ) - ν_p(Z(Θ₁)/Z(Θ_ξ)) = D ν_p(N_ξ) - ν_p(Z(Θ₁))`.
   - `global_volume_balance_eq`: `log Z(Θ₁) + 2 δ + b_volume = D ∑ᶠ_p ν_p(N_{ξ_p}) log p`.
   - `global_volume_balance_nonneg`: `0 ≤ log Z(Θ₁) + 2 δ + b_volume`.

Zero `sorry`, zero extra axioms, zero external RH imports.
-/

set_option autoImplicit false
open scoped BigOperators Matrix Kronecker
open Finset Matrix Real

namespace GreenV11.B2.GraphLift

open GreenV11.B1.ProductFormula GreenV11.B1.FamilyHeight GreenV11.B1.TensorVolume

/-! ### 1. Local Injective Graph-Lift Block `A_d(t) = (I_r, t I_r, ..., t I_r)^T` -/

/-- Block matrix `A_d(t) : Matrix (Fin ((d+1)*r)) (Fin r) ℚ` stacking `I_r` above `d` copies of `t I_r`. -/
def graphBlock (d r : ℕ) (t : ℚ) : Matrix (Fin ((d + 1) * r)) (Fin r) ℚ :=
  fun i j =>
    let p := finProdFinEquiv.symm i
    if p.2 = j then (if p.1 = 0 then 1 else t) else 0

theorem graphBlock_apply_pair (d r : ℕ) (t : ℚ) (b : Fin (d + 1)) (k j : Fin r) :
    graphBlock d r t (finProdFinEquiv (b, k)) j =
      if k = j then (if b = 0 then 1 else t) else 0 := by
  simp [graphBlock]

theorem graphBlock_injective (d r : ℕ) (t : ℚ) :
    Function.Injective (graphBlock d r t).mulVec := by
  intro v w hvw
  ext j
  have h := congrFun hvw (finProdFinEquiv (0, j))
  have heval : ∀ u : Fin r → ℚ,
      (graphBlock d r t).mulVec u (finProdFinEquiv (0, j)) = u j := fun u => by
    simp [Matrix.mulVec, dotProduct, graphBlock_apply_pair]
  rwa [heval v, heval w] at h

theorem gramMat_graphBlock (d r : ℕ) (t : ℚ) :
    gramMat (graphBlock d r t) = (1 + (d : ℚ) * t ^ 2) • (1 : Matrix (Fin r) (Fin r) ℚ) := by
  ext j₁ j₂
  unfold gramMat
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  rw [← Equiv.sum_comp finProdFinEquiv]
  rw [Fintype.sum_prod_type]
  simp only [graphBlock_apply_pair]
  by_cases hj : j₁ = j₂
  · subst hj
    simp only [ite_true, mul_one]
    have hinner : ∀ b : Fin (d + 1),
        ∑ k : Fin r, (if k = j₁ then if b = 0 then (1 : ℚ) else t else 0) *
          (if k = j₁ then if b = 0 then 1 else t else 0) =
        if b = 0 then 1 else t ^ 2 := fun b => by
      rw [Finset.sum_eq_single j₁]
      · simp only [ite_true]; split_ifs <;> ring
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ j₁) h
    simp_rw [hinner]
    rw [Fin.sum_univ_succ]
    simp [Fin.succ_ne_zero]
  · simp only [hj, ite_false, mul_zero]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : k = j₁
    · subst hk; simp [hj]
    · simp [hk]

theorem volumeZ_graphBlock (d r : ℕ) (t : ℚ) :
    volumeZ (graphBlock d r t) = (1 + (d : ℚ) * t ^ 2) ^ r := by
  unfold volumeZ
  rw [gramMat_graphBlock, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]

theorem volumeZ_graphBlock_pos (d r : ℕ) (t : ℚ) : 0 < volumeZ (graphBlock d r t) :=
  volumeZ_pos_of_injective (graphBlock_injective d r t)

/-! ### 2. Tensorized Prime-Channel Operator `Θ_ξ = ⨂_q A_d(t_q)` (reusing B1 `chainKron`) -/

/-- Tensorized graph lift `Θ_ξ = ⨂_{q : Fin k} A_d(t_q)`. -/
def graphChain {k : ℕ} (d : ℕ) (r : Fin k → ℕ) (t : Fin k → ℚ) :
    Matrix (chainOut (fun q => (d + 1) * r q)) (chainIn r) ℚ :=
  chainKron (fun q => graphBlock d (r q) (t q))

theorem gramMat_graphChain : ∀ {k : ℕ} (d : ℕ) (r : Fin k → ℕ) (t : Fin k → ℚ),
    gramMat (graphChain d r t) =
      (∏ q : Fin k, (1 + (d : ℚ) * (t q) ^ 2)) • (1 : Matrix (chainIn r) (chainIn r) ℚ)
  | 0, d, r, t => by
    ext ⟨⟩ ⟨⟩
    change (∑ _ : PUnit.{1}, (1 : ℚ) * 1) = (∏ q : Fin 0, (1 + (d : ℚ) * (t q) ^ 2)) * 1
    simp [Finset.univ_unique]
  | k + 1, d, r, t => by
    change gramMat (graphBlock d (r 0) (t 0) ⊗ₖ graphChain d (fun q => r q.succ) (fun q => t q.succ)) = _
    rw [gramMat_kronecker, gramMat_graphBlock, gramMat_graphChain, Fin.prod_univ_succ]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
    erw [Matrix.one_apply, Matrix.one_apply]
    change ((1 + (d : ℚ) * t 0 ^ 2) * if i₁ = j₁ then 1 else 0) *
        ((∏ q : Fin k, (1 + (d : ℚ) * t q.succ ^ 2)) * if i₂ = j₂ then 1 else 0) =
      ((1 + (d : ℚ) * t 0 ^ 2) * ∏ q : Fin k, (1 + (d : ℚ) * t q.succ ^ 2)) *
        if (i₁, i₂) = (j₁, j₂) then 1 else 0
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]

theorem graphChain_injective {k : ℕ} (d : ℕ) (r : Fin k → ℕ) (t : Fin k → ℚ) :
    Function.Injective (graphChain d r t).mulVec := by
  intro v w hvw
  have hprod_pos : 0 < ∏ q : Fin k, (1 + (d : ℚ) * (t q) ^ 2) :=
    Finset.prod_pos fun q _ => by positivity
  have hG : (gramMat (graphChain d r t)).mulVec (v - w) = 0 := by
    unfold gramMat
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_sub, hvw, sub_self, Matrix.mulVec_zero]
  rw [gramMat_graphChain, Matrix.smul_mulVec, Matrix.one_mulVec] at hG
  have hzero : v - w = 0 := (smul_eq_zero.mp hG).resolve_left hprod_pos.ne'
  exact sub_eq_zero.mp hzero

/-- Exact determinant formula (reusing B1 `volumeZ_chainKron`):
`Z(Θ_ξ) = (∏_q (1 + d t_q^2))^D` with `D = ∏_q r_q`. -/
theorem volumeZ_graphChain {k : ℕ} (d : ℕ) {r : Fin k → ℕ} (hr : ∀ q : Fin k, 0 < r q)
    (t : Fin k → ℚ) :
    volumeZ (graphChain d r t) =
      (∏ q : Fin k, (1 + (d : ℚ) * (t q) ^ 2)) ^ (∏ q : Fin k, r q) := by
  unfold graphChain
  rw [volumeZ_chainKron hr (fun q => graphBlock d (r q) (t q))]
  simp_rw [volumeZ_graphBlock]
  rw [← Finset.prod_pow]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [← pow_mul, Nat.mul_div_cancel' (Finset.dvd_prod_of_mem r (Finset.mem_univ q))]

/-! ### 3. Primitive Integer Factorization & Bézout Left Inverse (`d ≥ 1`) -/

/-- Primitive integer block `P_{a,b} = (b I_r, a I_r, ..., a I_r)^T`. -/
def primBlock (d r : ℕ) (a b : ℤ) : Matrix (Fin ((d + 1) * r)) (Fin r) ℤ :=
  fun i j =>
    let p := finProdFinEquiv.symm i
    if p.2 = j then (if p.1 = 0 then b else a) else 0

/-- Bézout integer left inverse `L_{a,b} = (u I_r, v I_r, 0, ..., 0)` where `u b + v a = 1`. -/
def leftInvBlock (d r : ℕ) (a b : ℤ) : Matrix (Fin r) (Fin ((d + 1) * r)) ℤ :=
  fun i j =>
    let p := finProdFinEquiv.symm j
    if p.2 = i then
      (if p.1.val = 0 then Int.gcdB a b else if p.1.val = 1 then Int.gcdA a b else 0)
    else 0

theorem leftInvBlock_mul_primBlock {d : ℕ} (hd : 1 ≤ d) (r : ℕ) {a b : ℤ}
    (hgcd : Int.gcd a b = 1) :
    leftInvBlock d r a b * primBlock d r a b = (1 : Matrix (Fin r) (Fin r) ℤ) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply]
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  have hbez : a * Int.gcdA a b + b * Int.gcdB a b = 1 := by
    have h := Int.gcd_eq_gcd_ab a b
    rw [hgcd] at h
    exact h.symm
  have hterm : ∀ c : Fin (d + 1),
      ∑ k : Fin r, leftInvBlock d r a b i (finProdFinEquiv (c, k)) *
        primBlock d r a b (finProdFinEquiv (c, k)) j =
      if i = j then
        (if c.val = 0 then Int.gcdB a b * b else if c.val = 1 then Int.gcdA a b * a else 0)
      else 0 := fun c => by
    simp only [leftInvBlock, primBlock, Equiv.symm_apply_apply]
    by_cases hij : i = j
    · subst hij
      rw [Finset.sum_eq_single i]
      · by_cases h0 : c.val = 0
        · have hc0 : c = 0 := Fin.ext h0
          simp [hc0]
        · have hc0 : c ≠ 0 := fun h => h0 (by simp [h])
          by_cases h1 : c.val = 1
          · simp [h1, hc0]
          · simp [h1, hc0]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ i) h
    · simp only [hij, ite_false]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hk : k = i
      · subst hk; simp [hij]
      · simp [hk]
  simp_rw [hterm]
  by_cases hij : i = j
  · subst hij
    simp only [ite_true]
    rw [Finset.sum_eq_add (⟨0, by omega⟩ : Fin (d + 1)) (⟨1, by omega⟩ : Fin (d + 1))]
    · simp; linarith
    · intro h; have := congrArg Fin.val h; simp at this
    · intro c _ hc
      have h0 : c.val ≠ 0 := fun h => hc.1 (Fin.ext h)
      have h1 : c.val ≠ 1 := fun h => hc.2 (Fin.ext h)
      simp [h0, h1]
    · intro h; exact absurd (Finset.mem_univ _) h
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [hij]

theorem graphBlock_eq_inv_smul_primBlock (d r : ℕ) (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    graphBlock d r ((a : ℚ) / (b : ℚ)) = ((b : ℚ)⁻¹) • (primBlock d r a b).map (Int.cast : ℤ → ℚ) := by
  have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  ext i j
  simp only [graphBlock, primBlock, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  split_ifs <;> simp [hbQ, div_eq_inv_mul]

/-- Iterated Kronecker product over `ℤ` for primitive factors. -/
def chainKronInt : {k : ℕ} → {m r : Fin k → ℕ} →
    ((q : Fin k) → Matrix (Fin (m q)) (Fin (r q)) ℤ) →
    Matrix (chainOut m) (chainIn r) ℤ
  | 0, _, _, _ => fun _ _ => 1
  | _ + 1, _, _, A => A 0 ⊗ₖ chainKronInt (fun q => A q.succ)

/-- Iterated Kronecker product over `ℤ` for left inverses. -/
def chainKronIntLeft : {k : ℕ} → {r m : Fin k → ℕ} →
    ((q : Fin k) → Matrix (Fin (r q)) (Fin (m q)) ℤ) →
    Matrix (chainIn r) (chainOut m) ℤ
  | 0, _, _, _ => fun _ _ => 1
  | _ + 1, _, _, L => L 0 ⊗ₖ chainKronIntLeft (fun q => L q.succ)

/-- Primitive integer chain `P_ξ = ⨂_q P_{a_q, b_q}`. -/
def primChain {k : ℕ} (d : ℕ) (r : Fin k → ℕ) (a b : Fin k → ℤ) :
    Matrix (chainOut (fun q => (d + 1) * r q)) (chainIn r) ℤ :=
  chainKronInt (fun q => primBlock d (r q) (a q) (b q))

/-- Integer left-inverse chain `L_ξ = ⨂_q L_{a_q, b_q}`. -/
def leftInvChain {k : ℕ} (d : ℕ) (r : Fin k → ℕ) (a b : Fin k → ℤ) :
    Matrix (chainIn r) (chainOut (fun q => (d + 1) * r q)) ℤ :=
  chainKronIntLeft (fun q => leftInvBlock d (r q) (a q) (b q))

/-- Product of reduced denominators `B_ξ = ∏_q b_q`. -/
def chainB {k : ℕ} (b : Fin k → ℤ) : ℤ := ∏ q : Fin k, b q

/-- Product of primitive quadratic norms `N_ξ = ∏_q (b_q^2 + d a_q^2)`. -/
def chainN {k : ℕ} (d : ℕ) (a b : Fin k → ℤ) : ℤ :=
  ∏ q : Fin k, ((b q) ^ 2 + (d : ℤ) * (a q) ^ 2)

theorem chainB_pos {k : ℕ} {b : Fin k → ℤ} (hb : ∀ q, 0 < b q) : 0 < chainB b :=
  Finset.prod_pos fun q _ => hb q

theorem chainN_pos {k : ℕ} (d : ℕ) {a b : Fin k → ℤ} (hb : ∀ q, 0 < b q) : 0 < chainN d a b :=
  Finset.prod_pos fun q _ => by
    have h1 : 0 < (b q) ^ 2 := sq_pos_of_pos (hb q)
    have h2 : 0 ≤ (d : ℤ) * (a q) ^ 2 := mul_nonneg (Int.natCast_nonneg d) (sq_nonneg _)
    linarith

theorem leftInvChain_mul_primChain : ∀ {k : ℕ} {d : ℕ} (_hd : 1 ≤ d) (r : Fin k → ℕ)
    {a b : Fin k → ℤ} (_hgcd : ∀ q, Int.gcd (a q) (b q) = 1),
    leftInvChain d r a b * primChain d r a b = (1 : Matrix (chainIn r) (chainIn r) ℤ)
  | 0, _, _, _, _, _, _ => by
    ext ⟨⟩ ⟨⟩
    change (∑ _ : PUnit.{1}, (1 : ℤ) * 1) = (1 : ℤ)
    simp [Finset.univ_unique]
  | k + 1, d, hd, r, a, b, hgcd => by
    have h0 := leftInvBlock_mul_primBlock hd (r 0) (hgcd 0)
    have ih := leftInvChain_mul_primChain hd (fun q => r q.succ) (fun q => hgcd q.succ)
    change (leftInvBlock d (r 0) (a 0) (b 0) ⊗ₖ leftInvChain d (fun q => r q.succ) (fun q => a q.succ) (fun q => b q.succ)) *
      (primBlock d (r 0) (a 0) (b 0) ⊗ₖ primChain d (fun q => r q.succ) (fun q => a q.succ) (fun q => b q.succ)) = _
    rw [← Matrix.mul_kronecker_mul, h0, ih]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.kroneckerMap_apply]
    erw [Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
    by_cases h1 : i₁ = j₁ <;> by_cases h2 : i₂ = j₂ <;> simp [h1, h2]

theorem graphChain_eq_inv_B_smul_prim : ∀ {k : ℕ} (d : ℕ) (r : Fin k → ℕ)
    (a : Fin k → ℤ) {b : Fin k → ℤ} (_hb : ∀ q, b q ≠ 0),
    graphChain d r (fun q => (a q : ℚ) / (b q : ℚ)) =
      ((chainB b : ℚ)⁻¹) • (primChain d r a b).map (Int.cast : ℤ → ℚ)
  | 0, d, r, a, b, _ => by
    ext ⟨⟩ ⟨⟩
    change (1 : ℚ) = ((chainB b : ℚ)⁻¹) * ((1 : ℤ) : ℚ)
    simp [chainB]
  | k + 1, d, r, a, b, hb => by
    change graphBlock d (r 0) ((a 0 : ℚ) / (b 0 : ℚ)) ⊗ₖ
        graphChain d (fun q => r q.succ) (fun q => (a q.succ : ℚ) / (b q.succ : ℚ)) = _
    rw [graphBlock_eq_inv_smul_primBlock d (r 0) (a 0) (hb 0),
        graphChain_eq_inv_B_smul_prim d (fun q => r q.succ) (fun q => a q.succ) (fun q => hb q.succ)]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    change ((b 0 : ℚ)⁻¹ * (primBlock d (r 0) (a 0) (b 0) i₁ j₁ : ℚ)) *
        ((chainB (fun q => b q.succ) : ℚ)⁻¹ * (primChain d (fun q => r q.succ) (fun q => a q.succ) (fun q => b q.succ) i₂ j₂ : ℚ)) =
      ((chainB b : ℚ)⁻¹) * ((primBlock d (r 0) (a 0) (b 0) i₁ j₁ *
        primChain d (fun q => r q.succ) (fun q => a q.succ) (fun q => b q.succ) i₂ j₂ : ℤ) : ℚ)
    rw [show chainB b = b 0 * chainB (fun q => b q.succ) from Fin.prod_univ_succ b]
    push_cast; ring

/-- Primitive closed formula for the Gram determinant: `Z(Θ_ξ) = (N_ξ / B_ξ^2)^D`. -/
theorem volumeZ_graphChain_prim {k : ℕ} (d : ℕ) {r : Fin k → ℕ} (hr : ∀ q, 0 < r q)
    (a : Fin k → ℤ) {b : Fin k → ℤ} (hb : ∀ q, b q ≠ 0) :
    volumeZ (graphChain d r (fun q => (a q : ℚ) / (b q : ℚ))) =
      ((chainN d a b : ℚ) / (chainB b : ℚ) ^ 2) ^ (∏ q : Fin k, r q) := by
  rw [volumeZ_graphChain d hr]
  congr 1
  simp only [chainN, chainB, Int.cast_prod, Int.cast_add, Int.cast_pow, Int.cast_mul, Int.cast_natCast]
  rw [← Finset.prod_pow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun q _ => ?_
  have hbq : (b q : ℚ) ≠ 0 := by exact_mod_cast hb q
  field_simp [hbq]

/-! ### 4. Exact Optimal Denominator Cost: `δ_p^{min}(ξ) = D ν_p(B_ξ)` -/

/-- **Exact `p`-integrality equivalence (via Bézout left inverse `L_ξ`):**
`Θ_ξ C` is `p`-integral iff `B_ξ⁻¹ • C` is `p`-integral. -/
theorem isPIntegral_graphChain_mul_iff {p k d : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (r : Fin k → ℕ) {a b : Fin k → ℤ}
    (hgcd : ∀ q, Int.gcd (a q) (b q) = 1) (hb : ∀ q, b q ≠ 0)
    (C : Matrix (chainIn r) (chainIn r) ℚ) :
    (∀ i j, IsPIntegral p ((graphChain d r (fun q => (a q : ℚ) / (b q : ℚ)) * C) i j)) ↔
    (∀ i j, IsPIntegral p ((((chainB b : ℚ)⁻¹) • C) i j)) := by
  set Pq : Matrix (chainOut (fun q => (d + 1) * r q)) (chainIn r) ℚ :=
    (primChain d r a b).map (Int.cast : ℤ → ℚ)
  set Lq : Matrix (chainIn r) (chainOut (fun q => (d + 1) * r q)) ℚ :=
    (leftInvChain d r a b).map (Int.cast : ℤ → ℚ)
  have hLP : Lq * Pq = 1 := by
    have hZ := leftInvChain_mul_primChain hd r hgcd
    ext i j
    have hij := congrArg (fun M : Matrix _ _ ℤ => (M i j : ℚ)) hZ
    simpa [Lq, Pq, Matrix.mul_apply, Matrix.one_apply] using hij
  rw [graphChain_eq_inv_B_smul_prim d r a hb]
  constructor
  · intro h i j
    have hmul : Lq * (((chainB b : ℚ)⁻¹ • Pq) * C) = (chainB b : ℚ)⁻¹ • C := by
      calc Lq * (((chainB b : ℚ)⁻¹ • Pq) * C)
          = Lq * ((chainB b : ℚ)⁻¹ • (Pq * C)) := by rw [Matrix.smul_mul]
        _ = (chainB b : ℚ)⁻¹ • (Lq * (Pq * C)) := by rw [Matrix.mul_smul]
        _ = (chainB b : ℚ)⁻¹ • ((Lq * Pq) * C) := by rw [← Matrix.mul_assoc]
        _ = (chainB b : ℚ)⁻¹ • C := by rw [hLP, Matrix.one_mul]
    rw [← hmul]
    simp only [Matrix.mul_apply]
    exact isPIntegral_sum hp Finset.univ fun u _ =>
      (isPIntegral_intCast hp (leftInvChain d r a b i u)).mul hp (h u j)
  · intro h i j
    rw [Matrix.smul_mul, ← Matrix.mul_smul]
    simp only [Matrix.mul_apply]
    exact isPIntegral_sum hp Finset.univ fun u _ =>
      (isPIntegral_intCast hp (primChain d r a b i u)).mul hp (h u j)

/-- **Lower bound on denominator cost:** every invertible `C` making `Θ_ξ C` `p`-integral
satisfies `ν_p(det C) ≥ D ν_p(B_ξ)`. -/
theorem min_index_cost_ge {p k d : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (r : Fin k → ℕ) {a b : Fin k → ℤ}
    (hgcd : ∀ q, Int.gcd (a q) (b q) = 1) (hb : ∀ q, b q ≠ 0)
    {C : Matrix (chainIn r) (chainIn r) ℚ} (hC : C.det ≠ 0)
    (hint : ∀ i j, IsPIntegral p ((graphChain d r (fun q => (a q : ℚ) / (b q : ℚ)) * C) i j)) :
    ((∏ q : Fin k, r q : ℕ) : ℤ) * padicValRat p (chainB b : ℚ) ≤ padicValRat p C.det := by
  have : Fact p.Prime := ⟨hp⟩
  have hBint := (isPIntegral_graphChain_mul_iff hp hd r hgcd hb C).mp hint
  let e : Fin (Fintype.card (chainIn r)) ≃ chainIn r := (Fintype.equivFin (chainIn r)).symm
  let M : Matrix (Fin (Fintype.card (chainIn r))) (Fin (Fintype.card (chainIn r))) ℚ :=
    (((chainB b : ℚ)⁻¹) • C).submatrix e e
  have hMint : ∀ i j, IsPIntegral p (M i j) := fun i j => hBint (e i) (e j)
  have hBne : (chainB b : ℚ) ≠ 0 := by
    have : chainB b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => hb q
    exact_mod_cast this
  have hdetM : M.det = ((chainB b : ℚ)⁻¹) ^ (∏ q : Fin k, r q) * C.det := by
    rw [Matrix.det_submatrix_equiv_self e, Matrix.det_smul, card_chainIn]
  have hMne : M.det ≠ 0 := by
    rw [hdetM]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hBne)) hC
  have hval := padicValRat_det_nonneg_of_isPIntegral hp hMint hMne
  rw [hdetM, padicValRat.mul (pow_ne_zero _ (inv_ne_zero hBne)) hC,
    padicValRat.pow ((chainB b : ℚ)⁻¹), padicValRat.inv] at hval
  linarith

/-- **Achievability:** `C = B_ξ • I_D` makes `Θ_ξ C` `p`-integral and achieves
`ν_p(det C) = D ν_p(B_ξ)`. -/
theorem min_index_cost_achieved {p k d : ℕ} (hp : p.Prime) (hd : 1 ≤ d)
    (r : Fin k → ℕ) {a b : Fin k → ℤ}
    (hgcd : ∀ q, Int.gcd (a q) (b q) = 1) (hb : ∀ q, b q ≠ 0) :
    let C : Matrix (chainIn r) (chainIn r) ℚ := (chainB b : ℚ) • 1
    C.det ≠ 0 ∧
    (∀ i j, IsPIntegral p ((graphChain d r (fun q => (a q : ℚ) / (b q : ℚ)) * C) i j)) ∧
    padicValRat p C.det = ((∏ q : Fin k, r q : ℕ) : ℤ) * padicValRat p (chainB b : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  have hBne : (chainB b : ℚ) ≠ 0 := by
    have : chainB b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q _ => hb q
    exact_mod_cast this
  intro C
  refine ⟨?_, ?_, ?_⟩
  · change ((chainB b : ℚ) • (1 : Matrix (chainIn r) (chainIn r) ℚ)).det ≠ 0
    rw [Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hBne
  · rw [isPIntegral_graphChain_mul_iff hp hd r hgcd hb C]
    intro i j
    have hsm : ((chainB b : ℚ)⁻¹) • C = (1 : Matrix (chainIn r) (chainIn r) ℚ) := by
      simp [C, smul_smul, inv_mul_cancel₀ hBne]
    rw [hsm, Matrix.one_apply]
    split_ifs
    · exact isPIntegral_one p
    · exact isPIntegral_zero p
  · change padicValRat p ((chainB b : ℚ) • (1 : Matrix (chainIn r) (chainIn r) ℚ)).det = _
    rw [Matrix.det_smul, Matrix.det_one, mul_one, card_chainIn, padicValRat.pow (chainB b : ℚ)]

/-! ### 5. Exact Local and Global Volume Balance (Parts III §§6–7) -/

/-- **Exact Local Volume Balance:**
`2 δ_p^{min}(ξ) - ν_p(Z(Θ₁) / Z(Θ_ξ)) = D ν_p(N_ξ) - ν_p(Z(Θ₁))`.
All denominator terms cancel identically; only primitive quadratic norms `b_q^2 + d a_q^2` remain. -/
theorem local_volume_balance_eq {p k d : ℕ} (hp : p.Prime)
    {r : Fin k → ℕ} (hr : ∀ q, 0 < r q)
    {a b : Fin k → ℤ} (hb : ∀ q, 0 < b q)
    {Z₁ : ℚ} (hZ₁ : Z₁ ≠ 0) :
    2 * (((∏ q : Fin k, r q : ℕ) : ℤ) * padicValRat p (chainB b : ℚ)) -
      padicValRat p (Z₁ / volumeZ (graphChain d r (fun q => (a q : ℚ) / (b q : ℚ)))) =
    ((∏ q : Fin k, r q : ℕ) : ℤ) * padicValRat p (chainN d a b : ℚ) -
      padicValRat p Z₁ := by
  have : Fact p.Prime := ⟨hp⟩
  have hBne : (chainB b : ℚ) ≠ 0 := by exact_mod_cast (chainB_pos hb).ne'
  have hNne : (chainN d a b : ℚ) ≠ 0 := by exact_mod_cast (chainN_pos d hb).ne'
  have hdiv_ne : (chainN d a b : ℚ) / (chainB b : ℚ) ^ 2 ≠ 0 :=
    div_ne_zero hNne (pow_ne_zero 2 hBne)
  rw [volumeZ_graphChain_prim d hr a (fun q => (hb q).ne'),
    padicValRat.div hZ₁ (pow_ne_zero _ hdiv_ne),
    padicValRat.pow ((chainN d a b : ℚ) / (chainB b : ℚ) ^ 2),
    padicValRat.div hNne (pow_ne_zero 2 hBne),
    padicValRat.pow (chainB b : ℚ)]
  push_cast; ring

/-- **Exact Global Volume Balance:**
`log Z₁ + 2 δ + b_volume = D ∑ᶠ_p ν_p(N_{ξ_p}) log p`. -/
theorem global_volume_balance_eq {k d : ℕ}
    {r : Fin k → ℕ} (hr : ∀ q, 0 < r q)
    (a b : Nat.Primes → Fin k → ℤ)
    (hb : ∀ p q, 0 < b p q)
    {Z₁ : ℚ} (hZ₁ : 0 < Z₁)
    (hB_fin : {p : Nat.Primes | padicValRat p.1 (chainB (b p) : ℚ) ≠ 0}.Finite)
    (hN_fin : {p : Nat.Primes | padicValRat p.1 (chainN d (a p) (b p) : ℚ) ≠ 0}.Finite) :
    let D : ℝ := ((∏ q : Fin k, r q : ℕ) : ℝ)
    let δ : ℝ := ∑ᶠ p : Nat.Primes, D * (padicValRat p.1 (chainB (b p) : ℚ) : ℝ) * Real.log (p.1 : ℝ)
    let b_volume : ℝ := familyHeight (fun p =>
      Z₁ / volumeZ (graphChain d r (fun q => (a p q : ℚ) / (b p q : ℚ))))
    Real.log (Z₁ : ℝ) + 2 * δ + b_volume =
      D * ∑ᶠ p : Nat.Primes, (padicValRat p.1 (chainN d (a p) (b p) : ℚ) : ℝ) * Real.log (p.1 : ℝ) := by
  intro D δ b_volume
  have hZ₁_fin := finite_support_padicValRat Z₁
  have hratio_fin : {p : Nat.Primes |
      padicValRat p.1 (Z₁ / volumeZ (graphChain d r (fun q => (a p q : ℚ) / (b p q : ℚ)))) ≠ 0}.Finite := by
    refine (hZ₁_fin.union (hB_fin.union hN_fin)).subset fun p hp => ?_
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hnot
    have hloc := local_volume_balance_eq p.2 hr (hb p) hZ₁.ne' (d := d) (a := a p)
    rw [hnot.1, hnot.2.1, hnot.2.2] at hloc
    simp only [mul_zero, sub_zero, zero_sub, neg_eq_zero] at hloc
    exact hp hloc
  set P : Finset Nat.Primes := hZ₁_fin.toFinset ∪ hB_fin.toFinset ∪ hN_fin.toFinset ∪ hratio_fin.toFinset
  have hlogZ : Real.log (Z₁ : ℝ) = ∑ p ∈ P, (padicValRat p.1 Z₁ : ℝ) * Real.log (p.1 : ℝ) := by
    rw [show (Z₁ : ℝ) = |(Z₁ : ℝ)| from (abs_of_pos (by exact_mod_cast hZ₁)).symm,
      log_abs_rat_eq_finsum_padicValRat hZ₁.ne']
    exact finsum_eq_sum_of_support_subset _ fun p hp =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        ((Set.Finite.mem_toFinset hZ₁_fin).mpr fun hz => hp (by simp [hz]))))
  have hδ : δ = ∑ p ∈ P, D * (padicValRat p.1 (chainB (b p) : ℚ) : ℝ) * Real.log (p.1 : ℝ) :=
    finsum_eq_sum_of_support_subset _ fun p hp =>
      Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        ((Set.Finite.mem_toFinset hB_fin).mpr fun hz => hp (by simp [hz]))))
  have hN : (∑ᶠ p : Nat.Primes, (padicValRat p.1 (chainN d (a p) (b p) : ℚ) : ℝ) * Real.log (p.1 : ℝ)) =
      ∑ p ∈ P, (padicValRat p.1 (chainN d (a p) (b p) : ℚ) : ℝ) * Real.log (p.1 : ℝ) :=
    finsum_eq_sum_of_support_subset _ fun p hp =>
      Finset.mem_union_left _ (Finset.mem_union_right _
        ((Set.Finite.mem_toFinset hN_fin).mpr fun hz => hp (by simp [hz])))
  have hbvol : b_volume = -∑ p ∈ P, (padicValRat p.1
      (Z₁ / volumeZ (graphChain d r (fun q => (a p q : ℚ) / (b p q : ℚ)))) : ℝ) * Real.log (p.1 : ℝ) := by
    unfold b_volume familyHeight; congr 1
    exact finsum_eq_sum_of_support_subset _ fun p hp =>
      Finset.mem_union_right _
        ((Set.Finite.mem_toFinset hratio_fin).mpr fun hz => hp (by simp [hz]))
  rw [hlogZ, hδ, hbvol, hN, Finset.mul_sum, Finset.mul_sum]
  rw [show ∀ (x y z : ℝ), x + y + -z = x + (y - z) from fun x y z => by ring]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hlocR : 2 * (D * (padicValRat p.1 (chainB (b p) : ℚ) : ℝ)) -
      (padicValRat p.1 (Z₁ / volumeZ (graphChain d r (fun q => (a p q : ℚ) / (b p q : ℚ)))) : ℝ) =
      D * (padicValRat p.1 (chainN d (a p) (b p) : ℚ) : ℝ) - (padicValRat p.1 Z₁ : ℝ) := by
    have hZ := congrArg (Int.cast : ℤ → ℝ) (local_volume_balance_eq p.2 hr (hb p) hZ₁.ne' (d := d) (a := a p))
    simpa [D] using hZ
  have hmul := congrArg (· * Real.log (p.1 : ℝ)) hlocR
  linarith

/-- Nonnegativity of the global balance since every `N_{ξ_p}` is a positive integer. -/
theorem global_volume_balance_nonneg {k d : ℕ}
    {r : Fin k → ℕ} (hr : ∀ q, 0 < r q)
    (a b : Nat.Primes → Fin k → ℤ)
    (hb : ∀ p q, 0 < b p q)
    {Z₁ : ℚ} (hZ₁ : 0 < Z₁)
    (hB_fin : {p : Nat.Primes | padicValRat p.1 (chainB (b p) : ℚ) ≠ 0}.Finite)
    (hN_fin : {p : Nat.Primes | padicValRat p.1 (chainN d (a p) (b p) : ℚ) ≠ 0}.Finite) :
    let D : ℝ := ((∏ q : Fin k, r q : ℕ) : ℝ)
    let δ : ℝ := ∑ᶠ p : Nat.Primes, D * (padicValRat p.1 (chainB (b p) : ℚ) : ℝ) * Real.log (p.1 : ℝ)
    let b_volume : ℝ := familyHeight (fun p =>
      Z₁ / volumeZ (graphChain d r (fun q => (a p q : ℚ) / (b p q : ℚ))))
    0 ≤ Real.log (Z₁ : ℝ) + 2 * δ + b_volume := by
  intro D δ b_volume
  rw [global_volume_balance_eq hr a b hb hZ₁ hB_fin hN_fin]
  refine mul_nonneg (Nat.cast_nonneg _) ?_
  rw [finsum_eq_sum_of_support_subset _ fun p hp =>
    (Set.Finite.mem_toFinset hN_fin).mpr fun hz => hp (by simp [hz])]
  refine Finset.sum_nonneg fun p _ => mul_nonneg ?_ (Real.log_nonneg (by exact_mod_cast p.2.one_le))
  have : Fact p.1.Prime := ⟨p.2⟩
  have hNpos := chainN_pos d (a := a p) (hb p)
  have hval_nn : (0 : ℤ) ≤ padicValRat p.1 (chainN d (a p) (b p) : ℚ) := by
    have habs : ((chainN d (a p) (b p)).natAbs : ℤ) = chainN d (a p) (b p) :=
      Int.natAbs_of_nonneg hNpos.le
    rw [show (chainN d (a p) (b p) : ℚ) = ((chainN d (a p) (b p)).natAbs : ℚ) by
      rw [← Int.cast_natCast, habs], padicValRat.of_nat]
    exact Int.natCast_nonneg _
  exact_mod_cast hval_nn

end GreenV11.B2.GraphLift
