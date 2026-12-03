module

public import ThetaMellinExchange
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Jacobi inversion on the imaginary axis

These statements connect the undifferentiated Jacobi function to the repo's
Gaussian modes, and prove reflection symmetry of the logarithmic differential
expression. They do not commute differentiation with the infinite series.
-/

@[expose] public section

namespace ThetaJacobiInversion

open Complex ThetaModeMellin ThetaMellinExchange
open scoped UpperHalfPlane

/-- Specialization of the modular S law: the factor is `t`, not `1 / t`. -/
theorem jacobiTheta_axis_inv (t : ℝ) (ht : 0 < t) :
    jacobiTheta (I * (↑(t⁻¹) : ℂ) ^ 2) = (t : ℂ) * jacobiTheta (I * (↑t : ℂ) ^ 2) := by
  let z : ℍ := ⟨I * (↑t : ℂ) ^ 2, by
    simpa [← ofReal_pow, mul_comm I] using sq_pos_of_pos ht⟩
  have h := jacobiTheta_S_smul z
  rw [UpperHalfPlane.modular_S_smul] at h
  change jacobiTheta (-(I * (↑t : ℂ) ^ 2))⁻¹ =
    (-I * (I * (↑t : ℂ) ^ 2)) ^ (1 / 2 : ℂ) * jacobiTheta (I * (↑t : ℂ) ^ 2) at h
  have ha : -(I * (↑t : ℂ) ^ 2) * (I * (↑(t⁻¹) : ℂ) ^ 2) = 1 := by
    rw [ofReal_inv, inv_pow]
    calc
      _ = -(I * I) * ((↑t : ℂ) ^ 2 * ((↑t : ℂ) ^ 2)⁻¹) := by ring
      _ = 1 := by rw [I_mul_I, neg_neg, mul_inv_cancel₀ (pow_ne_zero _ (ofReal_ne_zero.mpr ht.ne')), one_mul]
  have hi : (-(I * (↑t : ℂ) ^ 2))⁻¹ = I * (↑(t⁻¹) : ℂ) ^ 2 :=
    inv_eq_of_mul_eq_one_right ha
  have hf : -I * (I * (↑t : ℂ) ^ 2) = (↑t : ℂ) ^ 2 := by
    rw [← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  have hr : (t ^ 2) ^ (1 / 2 : ℝ) = t := by
    rw [← Real.rpow_two, ← Real.rpow_mul ht.le]
    norm_num
  have hp : ((↑t : ℂ) ^ 2) ^ (1 / 2 : ℂ) = (t : ℂ) := by
    have hc := congrArg (fun u : ℝ => (u : ℂ)) hr
    simpa only [ofReal_cpow (sq_nonneg t), ofReal_pow, ofReal_div, ofReal_one,
      ofReal_ofNat] using hc
  rw [hi, hf, hp] at h
  exact h

/-- The undifferentiated Jacobi series uses precisely the repo's Gaussian parameters. -/
theorem jacobiTheta_axis_eq_gaussian (t : ℝ) (ht : 0 < t) :
    jacobiTheta (I * (↑t : ℂ) ^ 2) =
      1 + 2 * ∑' n : ℕ, gaussian (modeParameter n) t := by
  have hp : 0 < (I * (↑t : ℂ) ^ 2).im := by
    simpa [← ofReal_pow, mul_comm I] using sq_pos_of_pos ht
  rw [jacobiTheta_eq_tsum_nat hp]
  congr 1
  congr 1
  apply tsum_congr
  intro n
  simp only [gaussian, negExp, modeParameter, Real.rpow_two, ofReal_exp]
  congr 1
  push_cast
  calc
    _ = (I * I) * ((Real.pi : ℂ) * ((n : ℂ) + 1) ^ 2 * (↑t : ℂ) ^ 2) := by ring
    _ = _ := by rw [I_mul_I]; ring

/-- For `t = exp x`, the weight `sqrt t` compensates for the S factor. -/
noncomputable def weightedLogTheta (x : ℝ) : ℂ :=
  (Real.exp (x / 2) : ℂ) * jacobiTheta (I * (↑(Real.exp x) : ℂ) ^ 2)

theorem weightedLogTheta_even (x : ℝ) : weightedLogTheta (-x) = weightedLogTheta x := by
  have he : Real.exp (-x / 2) * Real.exp x = Real.exp (x / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hc := congrArg (fun u : ℝ => (u : ℂ)) he
  simp only [ofReal_mul] at hc
  simp only [weightedLogTheta, Real.exp_neg x]
  rw [jacobiTheta_axis_inv _ (Real.exp_pos x), ← mul_assoc, hc]

/-- The second derivative of the weighted function is even as well. -/
theorem weightedLogTheta_second_even (x : ℝ) :
    iteratedDeriv 2 weightedLogTheta (-x) = iteratedDeriv 2 weightedLogTheta x := by
  have he : (fun y => weightedLogTheta (-y)) = weightedLogTheta := funext weightedLogTheta_even
  have hd := iteratedDeriv_comp_neg 2 weightedLogTheta x
  simpa [he] using hd.symm

/-- The differential expression underlying the repo's source kernel is even. -/
theorem logThetaDifferential_even (x : ℝ) :
    iteratedDeriv 2 weightedLogTheta (-x) - weightedLogTheta (-x) / 4 =
      iteratedDeriv 2 weightedLogTheta x - weightedLogTheta x / 4 := by
  rw [weightedLogTheta_second_even, weightedLogTheta_even]

#print axioms jacobiTheta_axis_inv
#print axioms jacobiTheta_axis_eq_gaussian
#print axioms weightedLogTheta_even
#print axioms weightedLogTheta_second_even
#print axioms logThetaDifferential_even

end ThetaJacobiInversion
