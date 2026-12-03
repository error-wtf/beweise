import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ConstraintConditioning

/-- One-sided residual test for invertibility and the corresponding sharp-parameter bound.
The multiplication order is fixed; the underlying normed ring need not commute. -/
theorem inverse_perturbation {R : Type*} [NormedRing R] [CompleteSpace R]
    (u : Rˣ) (e : R) (h : ‖(↑u⁻¹ : R) * e‖ < 1) :
    ∃ v : Rˣ, (↑v : R) = ↑u + e ∧
      ‖(↑v⁻¹ : R) - (↑u⁻¹ : R)‖ ≤
        ‖(↑u⁻¹ : R) * e‖ * ‖(↑u⁻¹ : R)‖ / (1 - ‖(↑u⁻¹ : R) * e‖) := by
  let a : R := ↑u⁻¹
  let b : R := a * e
  have hneg : ‖-b‖ < 1 := by simpa only [norm_neg] using h
  have hb : IsUnit (1 + b) := by
    simpa only [sub_neg_eq_add] using isUnit_one_sub_of_norm_lt_one hneg
  have hfac : (↑u : R) * (1 + b) = ↑u + e := by
    rw [mul_add, mul_one]
    change (↑u : R) + ↑u * (↑u⁻¹ * e) = ↑u + e
    rw [← mul_assoc, u.mul_inv, one_mul]
  obtain ⟨v, hv⟩ := hfac ▸ u.isUnit.mul hb
  have hl : (1 + b) * (↑v⁻¹ : R) = a := calc
    _ = a * ((↑v : R) * ↑v⁻¹) := by
      rw [hv, ← mul_assoc, mul_add]
      change (1 + b) * (↑v⁻¹ : R) = ((↑u⁻¹ * ↑u) + b) * ↑v⁻¹
      rw [u.inv_mul]
    _ = a := by rw [v.mul_inv, mul_one]
  let d : R := (↑v⁻¹ : R) - a
  have hd : (↑v⁻¹ : R) = a + d := by dsimp only [d]; abel
  rw [add_mul, one_mul, hd] at hl
  have heq : d = -(b * (a + d)) := calc
    _ = (a + d + b * (a + d)) - a - b * (a + d) := by abel
    _ = _ := by rw [hl, sub_self, zero_sub]
  have hdle : ‖d‖ ≤ ‖b‖ * (‖a‖ + ‖d‖) := calc
    ‖d‖ = ‖b * (a + d)‖ := by simpa only [norm_neg] using congrArg norm heq
    _ ≤ ‖b‖ * ‖a + d‖ := norm_mul_le _ _
    _ ≤ ‖b‖ * (‖a‖ + ‖d‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
  refine ⟨v, hv, ?_⟩
  change ‖d‖ ≤ ‖b‖ * ‖a‖ / (1 - ‖b‖)
  apply (le_div_iff₀ (sub_pos.mpr h)).2
  linarith [hdle]

/-- Replacing the residual norm by the product of norms requires the stronger guard. -/
theorem inverse_perturbation_product {R : Type*} [NormedRing R] [CompleteSpace R]
    (u : Rˣ) (e : R) (h : ‖(↑u⁻¹ : R)‖ * ‖e‖ < 1) :
    ∃ v : Rˣ, (↑v : R) = ↑u + e ∧
      ‖(↑v⁻¹ : R) - (↑u⁻¹ : R)‖ ≤
        ‖(↑u⁻¹ : R)‖ ^ 2 * ‖e‖ / (1 - ‖(↑u⁻¹ : R)‖ * ‖e‖) := by
  have he : ‖(↑u⁻¹ : R) * e‖ ≤ ‖(↑u⁻¹ : R)‖ * ‖e‖ := norm_mul_le _ _
  obtain ⟨v, hv, hb⟩ := inverse_perturbation u e (lt_of_le_of_lt he h)
  refine ⟨v, hv, hb.trans ?_⟩
  rw [sq, mul_assoc, mul_comm ‖(↑u⁻¹ : R)‖ (‖(↑u⁻¹ : R)‖ * ‖e‖)]
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (norm_nonneg _))
    (sub_nonneg.mpr (le_of_lt (lt_of_le_of_lt he h)))).trans
    (div_le_div_of_nonneg_left (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (norm_nonneg _)) (sub_pos.mpr h) (sub_le_sub_left he 1))

end ConstraintConditioning
