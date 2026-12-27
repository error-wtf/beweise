import Mathlib
namespace GreenV11.B12
noncomputable def poly (L t : ℝ) (n : ℕ) :=
  ∑ j ∈ Finset.range n, t^j / L^(j+1)
theorem exact_remainder (L t : ℝ) (h : L ≠ 0) (ht : L ≠ t) (n : ℕ) :
    1/(L-t) = poly L t n + t^n / (L^n*(L-t)) := by
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    rw [ih, poly, poly, Finset.sum_range_succ, pow_succ, pow_succ]
    field_simp [sub_ne_zero.mpr ht]
    ring
theorem inside (L t : ℝ) (h : 0 < L) (ht : t ≤ L/2) (n : ℕ) :
    |1/(L-t)-poly L t n| ≤ 2*|t|^n/L^(n+1) := by
  rw [exact_remainder L t h.ne' (by linarith) n, add_sub_cancel_left, abs_div,
    abs_mul, abs_pow, abs_pow, abs_of_pos h, abs_of_pos (show 0 < L-t by linarith), pow_succ]
  have hpos : 0 < L-t := by linarith
  field_simp
  nlinarith [mul_nonneg (pow_nonneg (abs_nonneg t) n) (show 0 ≤ L-2*t by linarith)]
theorem outside (L t : ℝ) (h : 0 < L) (ht : L ≤ 3*t) (n : ℕ) :
    |poly L t n| ≤ (3:ℝ)/2*(3^n-1)*t^n/L^(n+1) := by
  have ht0 : 0 < t := by linarith
  induction n with
  | zero => simp [poly]
  | succ n ih =>
    rw [poly, Finset.sum_range_succ]
    apply (abs_add_le _ _).trans
    rw [abs_of_pos (by positivity : 0 < t^n/L^(n+1))]
    refine (add_le_add_left ih _).trans ?_
    have h3 : (1:ℝ) ≤ 3^n := one_le_pow₀ (by norm_num)
    rw [pow_succ 3, pow_succ t, pow_succ L (n+1)]
    field_simp
    nlinarith [mul_nonneg (sub_nonneg.mpr ht) (show 0 ≤ (3:ℝ)*3^n-1 by linarith)]
end GreenV11.B12
