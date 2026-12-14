import Mathlib

/-!
Symmetries and even strict positivity on both axes fail to force only
imaginary zeros. This countermodel is a polynomial, not the Riemann ξ.
-/
noncomputable section
namespace RHPhaseParity
open Complex
open scoped ComplexConjugate

/-- A real, even quartic with the four prescribed off-axis roots. -/
def quartet (a b : ℝ) (z : ℂ) : ℂ :=
  ((z-a)^2+(b:ℂ)^2)*((z+a)^2+(b:ℂ)^2)

theorem quartet_entire (a b : ℝ) : Differentiable ℂ (quartet a b) := by
  unfold quartet
  fun_prop

theorem quartet_neg (a b : ℝ) (z : ℂ) : quartet a b (-z) = quartet a b z := by
  unfold quartet
  ring

theorem quartet_real_coeffs (a b : ℝ) (z : ℂ) :
    quartet a b z = z^4 + ofReal (2*(b^2-a^2))*z^2 + ofReal ((a^2+b^2)^2) := by
  unfold quartet
  push_cast
  ring

theorem quartet_conj (a b : ℝ) (z : ℂ) :
    quartet a b (conj z) = conj (quartet a b z) := by simp [quartet]

theorem quartet_factor (a b : ℝ) (z : ℂ) :
    quartet a b z = (z-(a+b*I))*(z-(a-b*I))*(z-(-a+b*I))*(z-(-a-b*I)) := by
  have he (u : ℂ) : (u-b*I)*(u+b*I) = u^2+(b:ℂ)^2 := by
    linear_combination -(b:ℂ)^2 * I_sq
  rw [quartet, ← he, ← he]
  ring

theorem quartet_roots (a b : ℝ) (z : ℂ) :
    quartet a b z = 0 ↔
      z = a+b*I ∨ z = a-b*I ∨ z = -a+b*I ∨ z = -a-b*I := by
  rw [quartet_factor]
  simp only [mul_eq_zero, sub_eq_zero, or_assoc]

theorem quartet_off_axis {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∃ z, quartet a b z = 0 ∧ 0 < z.re := by
  exact ⟨a+b*I, (quartet_roots a b _).mpr (.inl rfl), by simpa using ha⟩

theorem quartet_real_axis (a b x : ℝ) :
    quartet a b x = ofReal (((x-a)^2+b^2)*((x+a)^2+b^2)) := by simp [quartet]

theorem quartet_imag_axis (a b t : ℝ) :
    quartet a b (t*I) = ofReal ((a^2+b^2-t^2)^2+(2*a*t)^2) := by
  rw [quartet_real_coeffs, mul_pow, mul_pow, I_sq, show I ^ 4 = 1 by
    rw [show 4 = 2*2 by decide, pow_mul, I_sq]; norm_num]
  push_cast
  ring

theorem quartet_real_pos (a : ℝ) {b : ℝ} (hb : 0 < b) (x : ℝ) :
    0 < (quartet a b x).re := by
  rw [quartet_real_axis, ofReal_re]
  positivity

theorem quartet_imag_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    0 < (quartet a b (t*I)).re := by
  rw [quartet_imag_axis, ofReal_re]
  by_cases ht : t = 0
  · rw [ht, zero_pow (by decide), sub_zero]
    positivity
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (by positivity))

/-- The gate fails at a regular point for a=1=b, so the example also detects
a putative inference from symmetry to nonnegative transverse sign. -/
theorem quartet_gate_fails :
    (deriv (quartet 1 1) (1/2+I) * conj (quartet 1 1 (1/2+I))).re < 0 := by
  have h : quartet 1 1 = fun z : ℂ => z^4+4 := by
    funext z
    rw [quartet_real_coeffs]
    norm_num
  have hd := ((hasDerivAt_id' (1/2+I)).pow 4).add_const 4
  simp only [Pi.pow_apply] at hd
  rw [h, hd.deriv]
  norm_num [pow_succ, mul_re, mul_im, div_re, div_im, normSq_apply]

end RHPhaseParity
#print axioms RHPhaseParity.quartet_entire
#print axioms RHPhaseParity.quartet_neg
#print axioms RHPhaseParity.quartet_real_coeffs
#print axioms RHPhaseParity.quartet_conj
#print axioms RHPhaseParity.quartet_factor
#print axioms RHPhaseParity.quartet_roots
#print axioms RHPhaseParity.quartet_off_axis
#print axioms RHPhaseParity.quartet_real_axis
#print axioms RHPhaseParity.quartet_imag_axis
#print axioms RHPhaseParity.quartet_real_pos
#print axioms RHPhaseParity.quartet_imag_pos
#print axioms RHPhaseParity.quartet_gate_fails
