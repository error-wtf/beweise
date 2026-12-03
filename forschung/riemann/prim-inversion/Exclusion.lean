import Mathlib
open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace Exclusion

theorem commonSign {d r s : ℕ} (u : d.Coprime r) (v : d.Coprime s) (w : r.Coprime s) :
    μ (d*r) * μ (d*s) = (μ d)^2 * μ (r*s) := by
  rw [isMultiplicative_moebius.2 u, isMultiplicative_moebius.2 v, isMultiplicative_moebius.2 w]; ring

theorem insertSign {p n : ℕ} (hp : p.Prime) (hn : p.Coprime n) : μ (p*n) = -μ n := by
  rw [isMultiplicative_moebius.2 hn, moebius_apply_prime hp]; ring

theorem finiteInverse {α : Type*} [AddCommGroup α] (D : α →+ α) (x : α) (n : ℕ) :
    ∑ j ∈ range n, D^[j] (x-D x) = x-D^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih]
    clear ih
    rw [show D^[n] (x-D x) = D^[n] x - D^[n] (D x) from by
      induction n with
      | zero => rfl
      | succ k h => simpa only [Function.iterate_succ_apply',map_sub,h]]
    rw [Function.iterate_succ_apply]; abel

/-- One-sided geometric budget after normalization; no absolute bound on q. -/
theorem oneSided (q : ℕ → ℝ) (n : ℕ) {l C : ℝ} (hl : 0 ≤ l) (h : l < 1)
    (hc : 0 ≤ C) (hq : ∀ j ∈ range n, q j ≤ C*l^j) :
    ∑ j ∈ range n, q j ≤ C/(1-l) := by
  apply le_trans (sum_le_sum hq)
  rw [← mul_sum, le_div_iff₀ (by linarith : 0 < 1-l)]
  have t := geom_sum_mul l n
  have t' : (∑ j ∈ range n, l^j)*(1-l) = 1-l^n := by linarith [t]
  rw [mul_assoc,t']; nlinarith [mul_nonneg hc (pow_nonneg hl n)]
end Exclusion
#print axioms Exclusion.commonSign
#print axioms Exclusion.insertSign
#print axioms Exclusion.finiteInverse
#print axioms Exclusion.oneSided
