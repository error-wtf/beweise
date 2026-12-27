import Mathlib
open Real Set MeasureTheory
namespace GreenV11.B12
theorem gamma_majorant (j : ℕ) {c : ℝ} (hc : 0 < c) :
    (∫ x in Ioi (0 : ℝ), x ^ j * exp (-c * x ^ (1/2 : ℝ))) =
      2 * (Nat.factorial (2*j+1) : ℝ) / c^(2*j+2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := (1/2 : ℝ)) (q := j)
    (by norm_num) (by linarith [(Nat.cast_nonneg (α := ℝ) j)]) hc
  simp only [Real.rpow_natCast] at h
  rw [show -((j:ℝ)+1)/(1/2) = -((↑(2*j+2 : ℕ)):ℝ) by push_cast; ring,
    show ((j:ℝ)+1)/(1/2) = ((↑(2*j+1 : ℕ)):ℝ)+1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, Real.rpow_neg hc.le, Real.rpow_natCast] at h
  rw [h]; ring
theorem factorial_ratio (n : ℕ) :
    (Nat.factorial (2*(n+1)+3) : ℝ) =
    (2*(n:ℝ)+5)*(2*n+4)*(Nat.factorial (2*n+3) : ℝ) := by
  rw [show 2*(n+1)+3 = 2*n+3+1+1 by omega, Nat.factorial_succ, Nat.factorial_succ (2*n+3)]
  push_cast
  ring
end GreenV11.B12
