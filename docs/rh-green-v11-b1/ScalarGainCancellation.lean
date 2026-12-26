import Mathlib
import RationalProductFormula
import RationalFamilyHeight
import ArithmeticTensorVolume
import RationalTwistedLattice

/-!
# ScalarGainCancellation — Revision 11 (B1): Anti-Circularity Control Against Artificial Scaling Gains

Formalizes Part V (§13) of **Revision 11 — B1**:

1. **Single-prime scalar scaling counterexample (`Θ₁ = I_D`, `Θ_{p₀} = p₀^{-k} I_D`, `Θ_p = I_D` for `p ≠ p₀`):**
   - `volumeZ_one_id`: `Z(Θ₁) = 1`.
   - `volumeZ_scaled_id`: `Z(Θ_{p₀}) = p₀^{-2 k D}`.
   - `val_scaled_ratio`: `ν_{p₀}(Z(Θ₁) / Z(Θ_{p₀})) = 2 k D`.
   - `scaled_b_volume`: `b_volume = -2 k D log p₀` (looks like a huge prime gain!).
   - **`scaled_minimal_clearer_integrality`:** `C_{p₀} = p₀^k I_D` clears denominators on the standard basis `I_D`.
   - **`scaled_any_clearer_index_ge`:** ANY `C : Matrix (Fin D) (Fin D) ℚ` (`C.det ≠ 0`) making
     `p₀^{-k} I_D * C` `p₀`-integral satisfies `ν_{p₀}(det C) ≥ k D`!
   - **`scaled_cancellation_exact`:** for the minimal clearer `C_{p₀} = p₀^k I_D`,
     `δ = k D log p₀` and **`2 * δ + b_volume = 0`**!
   - **`scaled_cancellation_lower_bound`:** for ANY valid `p₀`-integral clearer `C_{p₀}`,
     **`0 ≤ 2 * δ + b_volume`**!
2. **General scalar-twist invariance theorem (`scalar_rescaling_invariant`):**
   For ANY injective lift `Θ_{p₀}`, ANY nonzero scalar `t ∈ ℚ^\times`, and ANY `C`,
   rescaling `Θ_{p₀} ↦ t • Θ_{p₀}` shifts `b_volume` by `+2 D ν_{p₀}(t) log p₀`, while the
   matching denominator adjustment `C ↦ t⁻¹ • C` shifts `2 δ` by `-2 D ν_{p₀}(t) log p₀`,
   so **`2 * δ + b_volume` is strictly unchanged**!

Conclusion: artificial scaling of lifts/tensors yields ZERO net arithmetic gain.
Real gains MUST come from structural relations between lifts, twists, and integrality (E1–E3).

Zero `sorry`, zero extra axioms, zero external RH imports.
-/

set_option autoImplicit false
open scoped BigOperators Matrix
open Finset Matrix Real

namespace GreenV11.B1.AntiCircularity

open GreenV11.B1.ProductFormula GreenV11.B1.FamilyHeight GreenV11.B1.TensorVolume
open GreenV11.B1.TwistedLattice

/-! ### 1. Exact Scaling Counterexample: `Θ₁ = I_D`, `Θ_{p₀} = p₀^{-k} I_D` -/

/-- Scaled identity lift `p₀^{-k} • I_D` at a designated prime `p₀` (`I_D` elsewhere). -/
def scaledLift (D : ℕ) (p₀ : Nat.Primes) (k : ℕ) (p : Nat.Primes) : Matrix (Fin D) (Fin D) ℚ :=
  if p = p₀ then ((p₀.1 : ℚ) ^ (-(k : ℤ))) • (1 : Matrix (Fin D) (Fin D) ℚ) else 1

/-- Minimal denominator clearer `p₀^k • I_D` at `p₀` (`I_D` elsewhere). -/
def scaledClearer (D : ℕ) (p₀ : Nat.Primes) (k : ℕ) (p : Nat.Primes) : Matrix (Fin D) (Fin D) ℚ :=
  if p = p₀ then ((p₀.1 : ℚ) ^ k) • (1 : Matrix (Fin D) (Fin D) ℚ) else 1

theorem volumeZ_id (D : ℕ) : volumeZ (1 : Matrix (Fin D) (Fin D) ℚ) = 1 := by
  simp [volumeZ, gramMat]

theorem volumeZ_smul_id (D : ℕ) (t : ℚ) :
    volumeZ (t • (1 : Matrix (Fin D) (Fin D) ℚ)) = t ^ (2 * D) := by
  unfold volumeZ gramMat
  rw [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, smul_smul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one,
    ← sq, ← pow_mul]

theorem volumeZ_scaledLift_at (D : ℕ) (p₀ : Nat.Primes) (k : ℕ) :
    volumeZ (scaledLift D p₀ k p₀) = (p₀.1 : ℚ) ^ (-(2 * (k : ℤ) * (D : ℤ))) := by
  simp only [scaledLift, ite_true, volumeZ_smul_id]
  rw [← _root_.zpow_natCast, ← _root_.zpow_mul]
  congr 1; push_cast; ring

theorem volumeZ_ratio_scaledLift (D : ℕ) (p₀ : Nat.Primes) (k : ℕ) (p : Nat.Primes) :
    volumeZ (1 : Matrix (Fin D) (Fin D) ℚ) / volumeZ (scaledLift D p₀ k p) =
      if p = p₀ then (p₀.1 : ℚ) ^ (2 * k * D) else 1 := by
  rw [volumeZ_id]
  by_cases hp : p = p₀
  · subst hp
    simp only [ite_true, volumeZ_scaledLift_at, one_div]
    rw [← _root_.zpow_neg, neg_neg]
    norm_cast
  · simp [scaledLift, hp, volumeZ_id]

theorem padicValRat_ratio_scaledLift (D : ℕ) (p₀ : Nat.Primes) (k : ℕ) (p : Nat.Primes) :
    padicValRat p.1 (volumeZ (1 : Matrix (Fin D) (Fin D) ℚ) / volumeZ (scaledLift D p₀ k p)) =
      if p = p₀ then (2 * k * D : ℤ) else 0 := by
  have : Fact p.1.Prime := ⟨p.2⟩
  rw [volumeZ_ratio_scaledLift]
  by_cases hp : p = p₀
  · subst hp
    simp only [ite_true]
    rw [show ((p.1 : ℚ) ^ (2 * k * D)) = ((p.1 : ℚ) ^ (2 * k * D : ℕ)) from rfl,
      padicValRat.pow (p.1 : ℚ), padicValRat.self p.2.one_lt]
    push_cast; ring
  · simp [hp, padicValRat.one]

/-- Apparent volume height gain from pure scaling: `b_volume = -2 k D log p₀`. -/
theorem scaled_b_volume_eq (D : ℕ) (p₀ : Nat.Primes) (k : ℕ) :
    familyHeight (fun p => volumeZ (1 : Matrix (Fin D) (Fin D) ℚ) / volumeZ (scaledLift D p₀ k p)) =
      -2 * (k : ℝ) * (D : ℝ) * Real.log (p₀.1 : ℝ) := by
  unfold familyHeight
  have hrew : (fun p : Nat.Primes =>
      (padicValRat p.1 (volumeZ (1 : Matrix (Fin D) (Fin D) ℚ) / volumeZ (scaledLift D p₀ k p)) : ℝ) *
        Real.log (p.1 : ℝ)) =
      fun p : Nat.Primes => if p = p₀ then (2 * (k : ℝ) * (D : ℝ)) * Real.log (p₀.1 : ℝ) else 0 := by
    ext p; rw [padicValRat_ratio_scaledLift]
    by_cases hp : p = p₀
    · subst hp; simp
    · simp [hp]
  rw [hrew, finsum_eq_single _ p₀ (fun p hp => by simp [hp])]
  simp

/-- The minimal clearer `C_{p₀} = p₀^k I_D` clears denominators on the standard basis `I_D`. -/
theorem scaled_minimal_clearer_isPIntegral (D : ℕ) (p₀ : Nat.Primes) (k : ℕ) (p : Nat.Primes) :
    ∀ i j : Fin D, IsPIntegral p.1 ((scaledLift D p₀ k p * (1 : Matrix (Fin D) (Fin D) ℚ) *
      scaledClearer D p₀ k p) i j) := by
  intro i j
  by_cases hp : p = p₀
  · subst hp
    have hprod : scaledLift D p k p * (1 : Matrix (Fin D) (Fin D) ℚ) * scaledClearer D p k p =
        (1 : Matrix (Fin D) (Fin D) ℚ) := by
      simp only [scaledLift, scaledClearer, ite_true, Matrix.mul_one, Matrix.mul_smul, smul_smul]
      rw [← _root_.zpow_natCast (p.1 : ℚ) k, ← _root_.zpow_add₀ (by exact_mod_cast p.2.ne_zero),
        add_neg_cancel, zpow_zero, one_smul]
    rw [hprod, Matrix.one_apply]
    split_ifs
    · exact isPIntegral_one p.1
    · exact isPIntegral_zero p.1
  · simp only [scaledLift, scaledClearer, ite_eq_right hp, Matrix.mul_one, Matrix.one_apply]
    split_ifs
    · exact isPIntegral_one p.1
    · exact isPIntegral_zero p.1

/-- Minimal index cost `δ = ∑ᶠ ν_p(det C_p) log p = k D log p₀`. -/
theorem scaled_minimal_delta_eq (D : ℕ) (p₀ : Nat.Primes) (k : ℕ) :
    (∑ᶠ p : Nat.Primes, (padicValRat p.1 (scaledClearer D p₀ k p).det : ℝ) * Real.log (p.1 : ℝ)) =
      (k : ℝ) * (D : ℝ) * Real.log (p₀.1 : ℝ) := by
  have hrew : (fun p : Nat.Primes =>
      (padicValRat p.1 (scaledClearer D p₀ k p).det : ℝ) * Real.log (p.1 : ℝ)) =
      fun p : Nat.Primes => if p = p₀ then (k : ℝ) * (D : ℝ) * Real.log (p₀.1 : ℝ) else 0 := by
    ext p; have : Fact p.1.Prime := ⟨p.2⟩
    by_cases hp : p = p₀
    · subst hp
      simp only [scaledClearer, ite_true, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
      rw [← pow_mul, padicValRat.pow (p.1 : ℚ), padicValRat.self p.2.one_lt]
      push_cast; ring
    · simp [scaledClearer, hp, padicValRat.one]
  rw [hrew, finsum_eq_single _ p₀ (fun p hp => by simp [hp])]
  simp

/-- **Exact Neutralization of Artificial Scaling Gain (Revision 11, B1 §13):**
for `Θ₁ = I_D`, `Θ_{p₀} = p₀^{-k} I_D`, and minimal clearer `C_{p₀} = p₀^k I_D`,
**`2 * δ + b_volume = 0`**. -/
theorem scaled_cancellation_exact (D : ℕ) (p₀ : Nat.Primes) (k : ℕ) :
    2 * (∑ᶠ p : Nat.Primes, (padicValRat p.1 (scaledClearer D p₀ k p).det : ℝ) * Real.log (p.1 : ℝ)) +
      familyHeight (fun p => volumeZ (1 : Matrix (Fin D) (Fin D) ℚ) / volumeZ (scaledLift D p₀ k p)) = 0 := by
  rw [scaled_minimal_delta_eq, scaled_b_volume_eq]; ring

/-- **NO clearer can beat exact neutralization:**
for ANY `C : Matrix (Fin D) (Fin D) ℚ` (`C.det ≠ 0`) making `p₀^{-k} I_D * C` `p₀`-integral,
`ν_{p₀}(det C) ≥ k D`, hence `2 * (ν_{p₀}(det C) * log p₀) + b_volume ≥ 0`. -/
theorem scaled_any_clearer_index_ge {D : ℕ} (p₀ : Nat.Primes) (k : ℕ)
    {C : Matrix (Fin D) (Fin D) ℚ} (hC : C.det ≠ 0)
    (hint : ∀ i j : Fin D, IsPIntegral p₀.1 ((scaledLift D p₀ k p₀ * C) i j)) :
    (k * D : ℤ) ≤ padicValRat p₀.1 C.det := by
  have : Fact p₀.1.Prime := ⟨p₀.2⟩
  have hdet_eq : (scaledLift D p₀ k p₀ * C).det = (p₀.1 : ℚ) ^ (-(k * D : ℤ)) * C.det := by
    simp only [scaledLift, ite_true, Matrix.smul_mul, Matrix.one_mul, Matrix.det_smul, Fintype.card_fin]
    rw [← _root_.zpow_natCast, ← _root_.zpow_mul]
    congr 2; ring
  have hne : (scaledLift D p₀ k p₀ * C).det ≠ 0 := by
    rw [hdet_eq]
    exact mul_ne_zero (zpow_ne_zero _ (by exact_mod_cast p₀.2.ne_zero)) hC
  have hval := padicValRat_det_nonneg_of_isPIntegral p₀.2 hint hne
  rw [hdet_eq, padicValRat.mul (zpow_ne_zero _ (by exact_mod_cast p₀.2.ne_zero)) hC,
    padicValRat_zpow_eq p₀.2 (by exact_mod_cast p₀.2.ne_zero) (-(k * D : ℤ)),
    padicValRat.self p₀.2.one_lt] at hval
  linarith

theorem scaled_cancellation_lower_bound {D : ℕ} (p₀ : Nat.Primes) (k : ℕ)
    {C : Matrix (Fin D) (Fin D) ℚ} (hC : C.det ≠ 0)
    (hint : ∀ i j : Fin D, IsPIntegral p₀.1 ((scaledLift D p₀ k p₀ * C) i j)) :
    0 ≤ 2 * ((padicValRat p₀.1 C.det : ℝ) * Real.log (p₀.1 : ℝ)) +
      familyHeight (fun p => volumeZ (1 : Matrix (Fin D) (Fin D) ℚ) / volumeZ (scaledLift D p₀ k p)) := by
  have hge : (k : ℝ) * (D : ℝ) ≤ (padicValRat p₀.1 C.det : ℝ) := by
    exact_mod_cast scaled_any_clearer_index_ge p₀ k hC hint
  have hlog : 0 ≤ Real.log (p₀.1 : ℝ) := Real.log_nonneg (by exact_mod_cast p₀.2.one_le)
  rw [scaled_b_volume_eq]
  nlinarith

/-! ### 2. General Scalar-Twist Invariance of `2 δ + b_volume` -/

/-- Rescaling ANY injective lift `Θ_p` by a nonzero scalar `t ∈ ℚ^\times` multiplies
`Z(Θ_p)` by `t^{2 D}`, so the local term `2 ν_p(det C) - ν_p(Z(Θ₁) / Z(Θ_p))`
(whose `log p`-weighted sum is `2 δ + b_volume`) is strictly **invariant** under
the compensating denominator rescaling `C ↦ t⁻¹ • C`. -/
theorem general_scalar_rescaling_invariant {p m₁ m₂ D : ℕ} (hp : p.Prime)
    {Θ₁ : Matrix (Fin m₁) (Fin D) ℚ} {Θ₂ : Matrix (Fin m₂) (Fin D) ℚ}
    {C : Matrix (Fin D) (Fin D) ℚ} {t : ℚ}
    (hZ₁ : volumeZ Θ₁ ≠ 0) (hZ₂ : volumeZ Θ₂ ≠ 0) (hC : C.det ≠ 0) (ht : t ≠ 0) :
    2 * padicValRat p (t⁻¹ • C).det - padicValRat p (volumeZ Θ₁ / volumeZ (t • Θ₂)) =
      2 * padicValRat p C.det - padicValRat p (volumeZ Θ₁ / volumeZ Θ₂) := by
  have : Fact p.Prime := ⟨hp⟩
  have hZ_scale : volumeZ (t • Θ₂) = t ^ (2 * D) * volumeZ Θ₂ := by
    unfold volumeZ gramMat
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.det_smul, Fintype.card_fin, ← sq, ← pow_mul]
  have hC_scale : (t⁻¹ • C).det = t⁻¹ ^ D * C.det := by
    rw [Matrix.det_smul, Fintype.card_fin]
  have htD : t⁻¹ ^ D ≠ 0 := pow_ne_zero D (inv_ne_zero ht)
  have ht2D : t ^ (2 * D) ≠ 0 := pow_ne_zero (2 * D) ht
  rw [hC_scale, hZ_scale,
    padicValRat.mul htD hC, padicValRat.pow t⁻¹, padicValRat.inv,
    padicValRat.div hZ₁ (mul_ne_zero ht2D hZ₂),
    padicValRat.mul ht2D hZ₂, padicValRat.pow t,
    padicValRat.div hZ₁ hZ₂]
  push_cast; ring

end GreenV11.B1.AntiCircularity
