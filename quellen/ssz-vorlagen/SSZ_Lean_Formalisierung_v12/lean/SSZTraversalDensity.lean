import Mathlib

set_option autoImplicit false
noncomputable section

namespace SSZPaper.TraversalV10

/-! Algebraic witnesses, not a formal continuum limit or a derivation
    of the fundamental SSZ dynamics. -/

theorem tetra_second_raw (x y z : ℝ) :
    (x+y+z)^2+(x-y-z)^2+(-x+y-z)^2+(-x-y+z)^2 =
      4*(x^2+y^2+z^2) := by ring

theorem tetra_fourth_raw (x y z : ℝ) :
    (x+y+z)^4+(x-y-z)^4+(-x+y-z)^4+(-x-y+z)^4 =
      4*(x^4+y^4+z^4+6*x^2*y^2+6*x^2*z^2+6*y^2*z^2) := by ring

theorem tetra_sixth_raw (x y z : ℝ) :
    (x+y+z)^6+(x-y-z)^6+(-x+y-z)^6+(-x-y+z)^6 =
      4*(x^6+y^6+z^6+15*(x^4*y^2+x^4*z^2+y^4*x^2+
        y^4*z^2+z^4*x^2+z^4*y^2)+90*x^2*y^2*z^2) := by ring

theorem laplace_symbol_nonnegative (c1 c2 c3 c4 h : ℝ)
    (h1 : c1 ≤ 1) (h2 : c2 ≤ 1) (h3 : c3 ≤ 1) (h4 : c4 ≤ 1) :
    0 ≤ (3*(4-c1-c2-c3-c4))/(2*h^2) := by
  apply div_nonneg
  · linarith
  · positivity

theorem laplace_symbol_upper (c1 c2 c3 c4 h : ℝ)
    (hh : h ≠ 0) (h1 : -1 ≤ c1) (h2 : -1 ≤ c2)
    (h3 : -1 ≤ c3) (h4 : -1 ≤ c4) :
    (3*(4-c1-c2-c3-c4))/(2*h^2) ≤ 12/h^2 := by
  have hp : 0 < h^2 := sq_pos_of_ne_zero hh
  calc
    _ ≤ 24/(2*h^2) := div_le_div_of_nonneg_right (by linarith) (by positivity)
    _ = _ := by ring

theorem laplace_symbol_corner (h : ℝ) :
    (3*(4-(-1:ℝ)-(-1)-(-1)-(-1)))/(2*h^2)=12/h^2 := by ring

theorem leapfrog_invariant (x y z q : ℝ)
    (h : z=2*q*y-x) :
    z^2+y^2-2*q*z*y=y^2+x^2-2*q*y*x := by rw [h]; ring

theorem leapfrog_square_completion (x y q : ℝ) :
    x^2+y^2-2*q*x*y=(x-q*y)^2+(1-q^2)*y^2 := by ring

theorem leapfrog_midpoint_identity (x y d k : ℝ) :
    (x-y)^2/2+d^2*k*x*y/2 =
      (1-d^2*k/4)*(x-y)^2/2+d^2*k*((x+y)/2)^2/2 := by ring

theorem leapfrog_positive (x y q : ℝ) (h : q^2 < 1)
    (hn : x ≠ 0 ∨ y ≠ 0) : 0 < x^2+y^2-2*q*x*y := by
  rw [leapfrog_square_completion]
  have hp : 0 < 1-q^2 := by linarith
  rcases eq_or_ne y 0 with hy | hy
  · have hx : x ≠ 0 := hn.resolve_right (fun h => h hy)
    simpa [hy] using (sq_pos_of_ne_zero hx)
  · have hpos : 0 < (1-q^2)*y^2 := mul_pos hp (sq_pos_of_ne_zero hy)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) hpos

theorem cfl_strict (r L : ℝ) (hr : 0 ≤ r)
    (hu : L ≤ 12) (hc : 3*r < 1) :
    r*L < 4 := by
  have h : r*L ≤ r*12 := mul_le_mul_of_nonneg_left hu hr
  linarith

theorem edge_energy_identity (u v : ℝ) :
    u*(u-v)+v*(v-u)= (u-v)^2 := by ring

theorem time_edge_product (x y z : ℝ) :
    z*y-y*x=y*(z-x) := by ring

theorem density_squared_product (A C a b : ℝ)
    (hA : A ≠ 0) (ha : a=C^3/A) (hb : b=A*C) :
    a*b=C^4 := by rw [ha,hb]; field_simp [hA] <;> ring

theorem density_lapse_product (A C a b : ℝ)
    (hA : A ≠ 0) (ha : a=C^3/A) (hb : b=A*C) :
    b^3=a*A^4 := by rw [ha,hb]; field_simp [hA] <;> ring

theorem positive_fourth_unique (x y : ℝ)
    (hx : 0 < x) (hy : 0 < y) (h : x^4=y^4) : x=y := by
  have hs : 0 < x^2+y^2 := by positivity
  have hp : (x^2-y^2)*(x^2+y^2)=0 := by linear_combination h
  have he := (mul_eq_zero.mp hp).resolve_right (ne_of_gt hs)
  have ht : 0 < x+y := by linarith
  have hf : (x-y)*(x+y)=0 := by nlinarith
  have hz := (mul_eq_zero.mp hf).resolve_right (ne_of_gt ht)
  linarith

theorem density_cone_identity (A C a b : ℝ)
    (hA : A ≠ 0) (hC : C ≠ 0) (ha : a=C^3/A) (hb : b=A*C) :
    b/a=A^2/C^2 := by
  rw [ha,hb]
  field_simp [hA,hC] <;> ring

theorem density_common_factor_cone (a b z : ℝ) (hz : z ≠ 0) :
    (z*b)/(z*a)=b/a := by
  by_cases ha : a=0
  · simp [ha]
  · field_simp [hz,ha] <;> ring

theorem density_det_diagonal (A C : ℝ) (hA : A ≠ 0) :
    -(C^3/A)*(A*C)^3= -(A^2*C^6) := by
  field_simp [hA] <;> ring

theorem density_scale_det (d z : ℝ) :
    -(z^4*d)=z^4*(-d) := by ring

theorem weak_field_linear_solution (a1 b1 gamma : ℝ)
    (hN : a1-3*b1=4) (hG : a1+b1=4*gamma) :
    a1=1+3*gamma ∧ b1=gamma-1 := by constructor <;> linarith

theorem weak_field_gr_first (a1 b1 : ℝ)
    (hN : a1-3*b1=4) (hG : a1+b1=4) :
    a1=4 ∧ b1=0 := by constructor <;> linarith

theorem schwarzschild_spatial_density (u : ℝ) :
    (1-u/2)*(1+u/2)=1-u^2/4 := by ring

theorem second_order_metric_jet (a2 b2 beta : ℝ)
    (h : (3*b2-a2)/2+6=2*beta) :
    a2-3*b2=12-4*beta := by linarith

end SSZPaper.TraversalV10

#print axioms SSZPaper.TraversalV10.tetra_second_raw
#print axioms SSZPaper.TraversalV10.tetra_fourth_raw
#print axioms SSZPaper.TraversalV10.tetra_sixth_raw
#print axioms SSZPaper.TraversalV10.laplace_symbol_nonnegative
#print axioms SSZPaper.TraversalV10.laplace_symbol_upper
#print axioms SSZPaper.TraversalV10.laplace_symbol_corner
#print axioms SSZPaper.TraversalV10.leapfrog_invariant
#print axioms SSZPaper.TraversalV10.leapfrog_square_completion
#print axioms SSZPaper.TraversalV10.leapfrog_midpoint_identity
#print axioms SSZPaper.TraversalV10.leapfrog_positive
#print axioms SSZPaper.TraversalV10.cfl_strict
#print axioms SSZPaper.TraversalV10.edge_energy_identity
#print axioms SSZPaper.TraversalV10.time_edge_product
#print axioms SSZPaper.TraversalV10.density_squared_product
#print axioms SSZPaper.TraversalV10.density_lapse_product
#print axioms SSZPaper.TraversalV10.positive_fourth_unique
#print axioms SSZPaper.TraversalV10.density_cone_identity
#print axioms SSZPaper.TraversalV10.density_common_factor_cone
#print axioms SSZPaper.TraversalV10.density_det_diagonal
#print axioms SSZPaper.TraversalV10.density_scale_det
#print axioms SSZPaper.TraversalV10.weak_field_linear_solution
#print axioms SSZPaper.TraversalV10.weak_field_gr_first
#print axioms SSZPaper.TraversalV10.schwarzschild_spatial_density
#print axioms SSZPaper.TraversalV10.second_order_metric_jet
