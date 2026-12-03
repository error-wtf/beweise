import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Tactic.Linarith

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace RHResearch.PrimePowerRenewal

noncomputable def logMoebius : ArithmeticFunction ℝ :=
  ⟨fun n => (μ n : ℝ) * Real.log (n : ℝ), by simp⟩

/-- The arithmetic derivative of Möbius, from the finite divisor identity and its convolution inverse. -/
theorem log_moebius_eq_neg_mangoldt_mul :
    logMoebius = -(ArithmeticFunction.vonMangoldt * (μ : ArithmeticFunction ℝ)) := by
  have h : logMoebius * (ζ : ArithmeticFunction ℝ) = -ArithmeticFunction.vonMangoldt := by
    ext n
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    simpa [logMoebius] using (ArithmeticFunction.sum_moebius_mul_log_eq (n := n))
  calc
    logMoebius = (logMoebius * ζ) * (μ : ArithmeticFunction ℝ) := by
      rw [mul_assoc, coe_zeta_mul_coe_moebius, mul_one]
    _ = _ := by
      rw [h]
      ext n
      simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.neg_apply, _root_.neg_mul, Finset.sum_neg_distrib]

/-- Doubling the Mellin argument makes each pole with real part ≤1 nondilating in the Cayley coordinate. -/
theorem doubling_pole_distance (a b : ℝ) (ha : a ≤ 1) :
    (-1 - a)^2 + b^2 ≤ (3 - a)^2 + b^2 := by
  nlinarith

end RHResearch.PrimePowerRenewal

#print axioms RHResearch.PrimePowerRenewal.log_moebius_eq_neg_mangoldt_mul
#print axioms RHResearch.PrimePowerRenewal.doubling_pole_distance
