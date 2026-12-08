import Mathlib

open Real Complex Matrix
open scoped Matrix

namespace InnerSegmentation

/-! # Mixed-State Clock Theorem (General 2×2 Density Matrix and Purity Gap)

Extending pure quantum-walk eigenstates to arbitrary normalized Hermitian 2×2 density matrices
  `ρ(x, y, z) = (1 / 2) * (I + x σ_x + y σ_y + z σ_z)`
with Bloch vector `r = (x, y, z) ∈ ℝ³`, we prove:
1. `rho_hermitian` & `rho_trace`: `ρ` is Hermitian with `Tr(ρ) = 1`.
2. `rho_pos_iff_bloch_ball`: `ρ` is positive semidefinite (`∀ v, 0 ≤ Re ⟨v, ρ v⟩`)
   **if and only if** `x² + y² + z² ≤ 1`.
3. `rho_purity`: `Tr(ρ²) = (1 + x² + y² + z²) / 2`, so `2 (1 - Re Tr(ρ²)) = 1 - |r|²`.
4. `mixed_state_clock_gap`: With `D_Strom = √(1 - z²)` and `D_perp = √(x² + y²)`,
   for all physical density matrices (`x² + y² + z² ≤ 1`):
     `D_Strom² - D_perp² = 1 - (x² + y² + z²) = 2 (1 - Re Tr(ρ²)) ≥ 0`.
5. `purity_iff_clock_eq`: `D_perp = D_Strom ↔ x² + y² + z² = 1 ↔ Re Tr(ρ²) = 1`,
   and strictly mixed states satisfy `D_perp < D_Strom`.
6. `maximally_mixed_counterexample`: At `ρ = I / 2` (`x = y = z = 0`), `D_perp = 0` while
   `D_Strom = 1` and `Tr(ρ²) = 1 / 2`, proving that transverse coherence cannot
   unconditionally serve as universal proper time.
-/

/-- Pauli matrices `σ_x, σ_y, σ_z` on `Fin 2`. -/
def sigmaX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def sigmaY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Normalized 2×2 Bloch density matrix `ρ(x, y, z) = (I + x σ_x + y σ_y + z σ_z) / 2`. -/
noncomputable def blochRho (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 : ℂ) / 2) • ((1 : Matrix (Fin 2) (Fin 2) ℂ) +
    (x : ℂ) • sigmaX + (y : ℂ) • sigmaY + (z : ℂ) • sigmaZ)

/-- Current-based clock rate `D_Strom(z) = √(1 - z²)`. -/
noncomputable def dStromBloch (z : ℝ) : ℝ := √(1 - z ^ 2)

/-- Transverse-coherence clock rate `D_perp(x, y) = √(x² + y²)`. -/
noncomputable def dPerpBloch (x y : ℝ) : ℝ := √(x ^ 2 + y ^ 2)

/-- Quadratic form `⟨v, ρ v⟩ = ∑ i, conj(v i) * (ρ *ᵥ v) i`. -/
noncomputable def rhoExpect (x y z : ℝ) (v : Fin 2 → ℂ) : ℂ :=
  dotProduct (star v) ((blochRho x y z).mulVec v)

/-- `blochRho x y z` is Hermitian with unit trace. -/
theorem rho_hermitian_and_trace (x y z : ℝ) :
    (blochRho x y z)ᴴ = blochRho x y z ∧ (blochRho x y z).trace = 1 := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [blochRho, sigmaX, sigmaY, sigmaZ, Matrix.conjTranspose_apply] <;> ring
  · simp [blochRho, sigmaX, sigmaY, sigmaZ, Matrix.trace, Fin.sum_univ_two, Matrix.diag]
    ring

/-- Explicit formula for `Re ⟨v, ρ(x, y, z) v⟩` in real coordinates. -/
private lemma rhoExpect_re (x y z : ℝ) (v : Fin 2 → ℂ) :
    (rhoExpect x y z v).re =
      (1 / 2) * ((1 + z) * ((v 0).re ^ 2 + (v 0).im ^ 2) +
                 (1 - z) * ((v 1).re ^ 2 + (v 1).im ^ 2) +
                 2 * x * ((v 0).re * (v 1).re + (v 0).im * (v 1).im) +
                 2 * y * ((v 0).re * (v 1).im - (v 0).im * (v 1).re)) := by
  simp [rhoExpect, blochRho, sigmaX, sigmaY, sigmaZ, dotProduct, Matrix.mulVec,
    Fin.sum_univ_two, Matrix.one_apply]
  ring

/-- **Positivity characterization:** `ρ(x, y, z)` is positive semidefinite iff `x² + y² + z² ≤ 1`. -/
theorem rho_pos_iff_bloch_ball (x y z : ℝ) :
    (∀ v : Fin 2 → ℂ, 0 ≤ (rhoExpect x y z v).re) ↔ x ^ 2 + y ^ 2 + z ^ 2 ≤ 1 := by
  constructor
  · intro hpos
    have h0 := hpos ![1, 0]
    rw [rhoExpect_re] at h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.zero_im] at h0
    have hz1 : 0 ≤ 1 + z := by linarith
    have h1 := hpos ![0, 1]
    rw [rhoExpect_re] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.one_re, Complex.one_im,
      Complex.zero_re, Complex.zero_im] at h1
    have hz2 : 0 ≤ 1 - z := by linarith
    by_cases h1z : 1 + z = 0
    · have hz : z = -1 := by linarith
      have hx0 : x = 0 := by
        by_contra hne
        have ht := hpos ![((-2 / x : ℝ) : ℂ), 1]
        rw [rhoExpect_re] at ht
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_re,
          Complex.ofReal_im, Complex.one_re, Complex.one_im] at ht
        rw [hz] at ht
        have hmul : x * (-2 / x) = -2 := by field_simp [hne]
        nlinarith [hmul]
      have hy0 : y = 0 := by
        by_contra hne
        have ht := hpos ![(Complex.I * ((2 / y : ℝ) : ℂ)), 1]
        rw [rhoExpect_re] at ht
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.one_re, Complex.one_im] at ht
        rw [hz] at ht
        have hmul : y * (2 / y) = 2 := by field_simp [hne]
        nlinarith [hmul]
      subst hz; subst hx0; subst hy0
      norm_num
    · have h1z_pos : 0 < 1 + z := lt_of_le_of_ne hz1 (Ne.symm h1z)
      have hv := hpos ![(-(x : ℂ) + Complex.I * (y : ℂ)), ((1 + z : ℝ) : ℂ)]
      rw [rhoExpect_re] at hv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Complex.add_re, Complex.add_im,
        Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re, Complex.ofReal_im] at hv
      have hfac : (1 + z) * (1 - (x ^ 2 + y ^ 2 + z ^ 2)) ≥ 0 := by nlinarith
      nlinarith
  · intro hball v
    rw [rhoExpect_re]
    set a := (v 0).re
    set b := (v 0).im
    set c := (v 1).re
    set d := (v 1).im
    have hz1 : 0 ≤ 1 + z := by nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg (1 + z)]
    by_cases h1z : 1 + z = 0
    · have hz : z = -1 := by linarith
      have hxy : x = 0 ∧ y = 0 := by
        have h0 : x ^ 2 + y ^ 2 ≤ 0 := by nlinarith
        exact ⟨by nlinarith [sq_nonneg y], by nlinarith [sq_nonneg x]⟩
      rw [hz, hxy.1, hxy.2]
      nlinarith [sq_nonneg c, sq_nonneg d]
    · have h1z_pos : 0 < 1 + z := lt_of_le_of_ne hz1 (Ne.symm h1z)
      have hquad :
          (1 + z) * ((1 + z) * (a ^ 2 + b ^ 2) + (1 - z) * (c ^ 2 + d ^ 2) +
            2 * x * (a * c + b * d) + 2 * y * (a * d - b * c)) =
          ((1 + z) * a + x * c + y * d) ^ 2 +
          ((1 + z) * b + x * d - y * c) ^ 2 +
          (1 - (x ^ 2 + y ^ 2 + z ^ 2)) * (c ^ 2 + d ^ 2) := by
        ring
      have hrhs : 0 ≤ ((1 + z) * a + x * c + y * d) ^ 2 +
          ((1 + z) * b + x * d - y * c) ^ 2 +
          (1 - (x ^ 2 + y ^ 2 + z ^ 2)) * (c ^ 2 + d ^ 2) := by
        have h1 : 0 ≤ 1 - (x ^ 2 + y ^ 2 + z ^ 2) := by linarith
        have h2 : 0 ≤ c ^ 2 + d ^ 2 := by positivity
        nlinarith [sq_nonneg ((1 + z) * a + x * c + y * d),
                   sq_nonneg ((1 + z) * b + x * d - y * c),
                   mul_nonneg h1 h2]
      nlinarith

/-- Exact purity identity: `Tr(ρ²) = (1 + x² + y² + z²) / 2` and `det(ρ) = (1 - |r|²) / 4`. -/
theorem rho_purity_and_det (x y z : ℝ) :
    (blochRho x y z * blochRho x y z).trace = (((1 + x ^ 2 + y ^ 2 + z ^ 2) / 2 : ℝ) : ℂ) ∧
    (blochRho x y z).det = (((1 - (x ^ 2 + y ^ 2 + z ^ 2)) / 4 : ℝ) : ℂ) := by
  constructor
  · apply Complex.ext <;>
      simp [blochRho, sigmaX, sigmaY, sigmaZ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two, sq] <;> ring
  · apply Complex.ext <;>
      simp [blochRho, sigmaX, sigmaY, sigmaZ, Matrix.det_fin_two, sq] <;> ring

/-- **Mixed-State Clock Gap Theorem:** For every physical density matrix (`x² + y² + z² ≤ 1`),
`D_Strom² - D_perp² = 1 - |r|² = 2 (1 - Re Tr(ρ²)) ≥ 0`. -/
theorem mixed_state_clock_gap {x y z : ℝ} (hball : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1) :
    dStromBloch z ^ 2 - dPerpBloch x y ^ 2 = 1 - (x ^ 2 + y ^ 2 + z ^ 2) ∧
    1 - (x ^ 2 + y ^ 2 + z ^ 2) = 2 * (1 - ((blochRho x y z * blochRho x y z).trace).re) ∧
    0 ≤ dStromBloch z ^ 2 - dPerpBloch x y ^ 2 := by
  have hz : 0 ≤ 1 - z ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hxy : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have htr := (rho_purity_and_det x y z).1
  have htr_re : ((blochRho x y z * blochRho x y z).trace).re = (1 + x ^ 2 + y ^ 2 + z ^ 2) / 2 := by
    rw [htr, Complex.ofReal_re]
  unfold dStromBloch dPerpBloch
  rw [Real.sq_sqrt hz, Real.sq_sqrt hxy, htr_re]
  refine ⟨by ring, by ring, by linarith⟩

/-- **Purity Equivalence:** On the Bloch ball (`x² + y² + z² ≤ 1`),
`D_perp = D_Strom ↔ |r|² = 1 ↔ Re Tr(ρ²) = 1`, and strictly mixed states satisfy `D_perp < D_Strom`. -/
theorem purity_iff_clock_eq {x y z : ℝ} (hball : x ^ 2 + y ^ 2 + z ^ 2 ≤ 1) :
    (dPerpBloch x y = dStromBloch z ↔ x ^ 2 + y ^ 2 + z ^ 2 = 1) ∧
    (x ^ 2 + y ^ 2 + z ^ 2 = 1 ↔ ((blochRho x y z * blochRho x y z).trace).re = 1) ∧
    (x ^ 2 + y ^ 2 + z ^ 2 < 1 ↔ dPerpBloch x y < dStromBloch z) := by
  have hgap := mixed_state_clock_gap hball
  have hp_nn : 0 ≤ dPerpBloch x y := Real.sqrt_nonneg _
  have hs_nn : 0 ≤ dStromBloch z := Real.sqrt_nonneg _
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro heq
      have hsq : dStromBloch z ^ 2 - dPerpBloch x y ^ 2 = 0 := by rw [heq]; ring
      linarith [hgap.1]
    · intro hpure
      have hsq : dPerpBloch x y ^ 2 = dStromBloch z ^ 2 := by linarith [hgap.1]
      nlinarith
  · constructor <;> intro h <;> linarith [hgap.2.1]
  · constructor
    · intro hlt
      have hsq : dPerpBloch x y ^ 2 < dStromBloch z ^ 2 := by linarith [hgap.1]
      nlinarith
    · intro hlt
      have hsq : dPerpBloch x y ^ 2 < dStromBloch z ^ 2 := by nlinarith
      linarith [hgap.1]

/-- **Maximally Mixed Counterexample (`ρ = I / 2`):** At rest (`z = 0`), a maximally mixed
state has `D_perp = 0`, `D_Strom = 1`, and `Tr(ρ²) = 1 / 2` — ruling out any unconditional
identification of transverse coherence with universal proper time. -/
theorem maximally_mixed_counterexample :
    blochRho 0 0 0 = ((1 : ℂ) / 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
    dPerpBloch 0 0 = 0 ∧
    dStromBloch 0 = 1 ∧
    ((blochRho 0 0 0 * blochRho 0 0 0).trace).re = 1 / 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [blochRho]
  · simp [dPerpBloch]
  · simp [dStromBloch]
  · rw [(rho_purity_and_det 0 0 0).1, Complex.ofReal_re]
    norm_num

end InnerSegmentation

#print axioms InnerSegmentation.rho_hermitian_and_trace
#print axioms InnerSegmentation.rho_pos_iff_bloch_ball
#print axioms InnerSegmentation.rho_purity_and_det
#print axioms InnerSegmentation.mixed_state_clock_gap
#print axioms InnerSegmentation.purity_iff_clock_eq
#print axioms InnerSegmentation.maximally_mixed_counterexample
