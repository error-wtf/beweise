import Mathlib

/-! V20 algebraic proof drafts. No kernel replay has been performed. -/
namespace SSZV20

theorem contrast_identity (a b c d : ℝ) :
    (4 / 3 : ℝ) * (a*a+b*b+c*c+d*d) - (4/3)*(a+b+c+d)^2 =
      -(8/3)*(a*b+a*c+a*d+b*c+b*d+c*d) := by ring

theorem positive_contrast (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    a*a+b*b+c*c+d*d ≤ (a+b+c+d)^2 := by
  have h := add_nonneg (add_nonneg (add_nonneg (mul_nonneg ha hb) (mul_nonneg ha hc))
    (add_nonneg (mul_nonneg ha hd) (mul_nonneg hb hc)))
    (add_nonneg (mul_nonneg hb hd) (mul_nonneg hc hd))
  nlinarith

theorem sharp_selector (α : ℝ) (h : 1 - α = 0) : α = 1 := by linarith

theorem pure_null (a : ℝ) : (4/3 : ℝ)*a^2-(4/3)*a^2=0 := by ring

theorem conformal_scale (r s q : ℝ) : r^2*q-r^2*s^2=r^2*(q-s^2) := by ring

theorem radiation_step (φ a : ℝ) (hφ : φ ≠ 0) (ha : a ≠ 0) :
    1/(φ*a)^4 = (1/φ^4)*(1/a^4) := by field_simp

theorem fixed_basis_no_exchange {V : Type*} [AddGroup V]
    (K : V → V) (hK : Function.Injective K) (x y : V) (h : K x = K y) : x = y := hK h

end SSZV20
