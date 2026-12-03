import LocalArithmetic

open Finset Real MeasureTheory
open scoped ArithmeticFunction.Moebius

namespace RHResearch.LocalVolterra

/-- The oriented interval integral after both shifts, including the coefficient of h. -/
theorem shifted_pair (t a b c : ℝ) :
    (∫ u in a..(t - b), (1 - (u - a)) * (c * exp (t - u - b))) =
      c * (t - a - b) := by
  let v := t - a - b
  let F : ℝ → ℝ := fun u => (1 - u) * exp (v - u)
  have h (u : ℝ) : (1 - (u - a)) * (c * exp (t - u - b)) = c * F (u - a) := by
    change _ = c * ((1 - (u - a)) * exp (v - (u - a)))
    rw [show v - (u - a) = t - u - b by dsimp [v]; ring]
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_right,
    sub_self, show t - b - a = v by dsimp [v]; ring]
  exact congrArg (c * ·) (LocalArithmetic.elementary_convolution v)

/-- At a product-log boundary the contribution vanishes despite the ramp jump. -/
theorem shifted_pair_boundary (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (∫ u in log (n : ℝ)..(log ((m * n : ℕ) : ℝ) - log (m : ℝ)),
        (1 - (u - log (n : ℝ))) *
          ((μ m : ℝ) * exp (log ((m * n : ℕ) : ℝ) - u - log (m : ℝ)))) = 0 := by
  rw [shifted_pair, Nat.cast_mul, Real.log_mul (by exact_mod_cast hm.ne') (by exact_mod_cast hn.ne')]
  ring

/-- Integrated translated cells, indexed by positive products and their divisors.
This verifies the grouped finite formula, not the expansion of the original convolution integral. -/
theorem grouped_shifted_integrals (t : ℝ) {K : ℕ} (hK : 0 < K) :
    (∑ k ∈ Icc 1 K, ∑ m ∈ k.divisors,
      ∫ u in log ((k / m : ℕ) : ℝ)..(t - log (m : ℝ)),
        (1 - (u - log ((k / m : ℕ) : ℝ))) * ((μ m : ℝ) * exp (t - u - log (m : ℝ)))) = t := by
  calc
    _ = ∑ k ∈ Icc 1 K, (∑ m ∈ k.divisors, (μ m : ℝ)) * (t - log (k : ℝ)) := by
      apply sum_congr rfl
      intro k _
      rw [sum_mul]
      apply sum_congr rfl
      intro m hm
      obtain ⟨hdvd, hk0⟩ := Nat.mem_divisors.mp hm
      have hprod : k / m * m = k := Nat.div_mul_cancel hdvd
      have hn : k / m ≠ 0 := by
        intro h
        rw [h, zero_mul] at hprod
        exact hk0 hprod.symm
      have hm0 : m ≠ 0 := by
        intro h
        rw [h, mul_zero] at hprod
        exact hk0 hprod.symm
      have hlog : log ((k / m : ℕ) : ℝ) + log (m : ℝ) = log (k : ℝ) := by
        rw [← Real.log_mul (by exact_mod_cast hn) (by exact_mod_cast hm0), ← Nat.cast_mul, hprod]
      rw [shifted_pair, ← hlog]
      ring
    _ = t := LocalArithmetic.collapsed_finite_convolution t hK

#print axioms shifted_pair
#print axioms shifted_pair_boundary
#print axioms grouped_shifted_integrals

end RHResearch.LocalVolterra
