module

public import MasonSingular
import Mathlib.Tactic

@[expose] public section

namespace E067P5ActionBlock

open E067MasonAlgebra

/-- Algebraic Lagrangian residuals for (H1, δA1), using the frozen P5 action
slots. `j` is the coefficient of H1; `vDot` and `hDot` are time derivatives.
The action terms in δA1-dot have coefficient -2*v1*V + L*v6*h1/2.
`e1,e2` use ∂L/∂x - ∂t(∂L/∂ẋ), with time-independent background slots. -/
def e1 (L b1 v11 j H1 A1 : ℝ) : ℝ :=
  2 * (L * b1) * H1 + (L * v11) * A1 + j

noncomputable def e2 (L v10 v11 v1 v6 vDot hDot H1 A1 : ℝ) : ℝ :=
  2 * (L * v10) * A1 + (L * v11) * H1 - (-2*v1*vDot + (L*v6/2)*hDot)

def j1 (L b2 b3 b4 b5 phiTD phiT H2T h1T : ℝ) : ℝ :=
  b2*phiTD + b3*phiT + b4*H2T + (L*b5)*h1T

theorem stationary_iff (L b1 v10 v11 v1 v6 vDot hDot j H1 A1 : ℝ) (hL : L ≠ 0) :
    e1 L b1 v11 j H1 A1 = 0 ∧ e2 L v10 v11 v1 v6 vDot hDot H1 A1 = 0 ↔
      equations b1 v11 v10 (-j/L) (-(2*v1/L)*vDot + (v6/2)*hDot) H1 A1 := by
  unfold e1 e2 equations
  rw [← sub_eq_zero (a := 2*b1*H1+v11*A1), ← sub_eq_zero (a := v11*H1+2*v10*A1)]
  have h1 : 2 * (L*b1)*H1 + (L*v11)*A1 + j = L*(2*b1*H1+v11*A1 - -j/L) := by
    field_simp [hL]
    ring
  have h2 : 2*(L*v10)*A1+(L*v11)*H1-(-2*v1*vDot+(L*v6/2)*hDot) =
      L*(v11*H1+2*v10*A1 - (-(2*v1/L)*vDot+(v6/2)*hDot)) := by
    field_simp [hL]
    ring
  rw [h1, h2]
  simp only [mul_eq_zero, hL, false_or]

theorem unique_stationary (L b1 v10 v11 v1 v6 vDot hDot j : ℝ)
    (hL : L ≠ 0) (hd : delta b1 v11 v10 ≠ 0) :
    ∃! x : ℝ × ℝ, e1 L b1 v11 j x.1 x.2 = 0 ∧
      e2 L v10 v11 v1 v6 vDot hDot x.1 x.2 = 0 := by
  simpa only [stationary_iff _ _ _ _ _ _ _ _ _ _ _ hL] using
    MasonSingular.unique_solution b1 v11 v10 (-j/L) (-(2*v1/L)*vDot+(v6/2)*hDot) hd

/-- Pinned neutral stream has v11 = v6 = 0: no two-node feedback in this block. -/
theorem neutral_stationary_iff (L b1 v10 v1 vDot j H1 A1 : ℝ)
    (hL : L ≠ 0) (hb : b1 ≠ 0) (hw : v10 ≠ 0) :
    e1 L b1 0 j H1 A1 = 0 ∧ e2 L v10 0 v1 0 vDot 0 H1 A1 = 0 ↔
      H1 = -j/(L*(2*b1)) ∧ A1 = -(v1*vDot)/(L*v10) := by
  rw [stationary_iff _ _ _ _ _ _ _ _ _ _ _ hL]
  unfold equations
  simp only [zero_mul, add_zero, zero_add, zero_div]
  have hb' : 2*b1 ≠ 0 := mul_ne_zero (by norm_num) hb
  have hw' : 2*v10 ≠ 0 := mul_ne_zero (by norm_num) hw
  rw [mul_comm (2*b1) H1, mul_comm (2*v10) A1,
    ← eq_div_iff hb', ← eq_div_iff hw']
  have h1 : (-j/L)/(2*b1) = -j/(L*(2*b1)) := by rw [div_div]
  have h2 : (-(2*v1/L)*vDot)/(2*v10) = -(v1*vDot)/(L*v10) := by
    field_simp [hL, hw]
  rw [h1,h2]

end E067P5ActionBlock
