import CarmenCore.RapidityChart

set_option autoImplicit false
open scoped BigOperators
namespace CarmenCore
noncomputable section

/- V15: algebraic light-cone and transport lemmas. The measure-level theorem
   and general canonical-boost construction are proved in the accompanying paper. -/
def v15Null (t x : ℝ) : ℝ × ℝ := (t+x,t-x)
def v15Cartesian (p m : ℝ) : ℝ × ℝ := ((p+m)/2,(p-m)/2)
def v15Scale (r : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (z.1/r,r*z.2)

theorem v15_null_inverse (t x : ℝ) :
    v15Cartesian (v15Null t x).1 (v15Null t x).2=(t,x) := by
  apply Prod.ext <;> simp [v15Null,v15Cartesian]

theorem v15_cartesian_inverse (p m : ℝ) :
    v15Null (v15Cartesian p m).1 (v15Cartesian p m).2=(p,m) := by
  apply Prod.ext <;> simp [v15Null,v15Cartesian] <;> ring

theorem v15_null_interval (t x : ℝ) : (v15Null t x).1*(v15Null t x).2=t^2-x^2 := by
  simp [v15Null]
  ring

theorem v15_scale_interval (r : ℝ) (hr : r ≠ 0) (z : ℝ × ℝ) :
    (v15Scale r z).1*(v15Scale r z).2=z.1*z.2 := by
  simp only [v15Scale]
  field_simp [hr]

theorem v15_scale_comp (r s : ℝ) (z : ℝ × ℝ) :
    v15Scale r (v15Scale s z)=v15Scale (r*s) z := by
  apply Prod.ext <;> simp [v15Scale, div_div, mul_comm, mul_left_comm]

theorem v15_scale_inverse (r : ℝ) (hr : r ≠ 0) (z : ℝ × ℝ) :
    v15Scale r⁻¹ (v15Scale r z)=z := by
  rw [v15_scale_comp, inv_mul_cancel₀ hr]
  apply Prod.ext <;> simp [v15Scale]

/- Algebraic boost with g^2-s^2=1; sign convention: passive. -/
def v15Boost (g s : ℝ) (t x : ℝ) : ℝ × ℝ := (g*t-s*x,g*x-s*t)

theorem v15_boost_interval (g s t x : ℝ) (h : g^2-s^2=1) :
    (v15Boost g s t x).1^2-(v15Boost g s t x).2^2=t^2-x^2 := by
  simp only [v15Boost]
  calc
    (g*t-s*x)^2-(g*x-s*t)^2=(g^2-s^2)*(t^2-x^2) := by ring
    _=t^2-x^2 := by rw [h,one_mul]

theorem v15_boost_inverse (g s t x : ℝ) (h : g^2-s^2=1) :
    v15Boost g (-s) (v15Boost g s t x).1 (v15Boost g s t x).2=(t,x) := by
  apply Prod.ext <;> simp only [v15Boost] <;> nlinarith [congrArg (fun a : ℝ => a*t) h, congrArg (fun a : ℝ => a*x) h]

theorem v15_boost_comp (g s a b t x : ℝ) :
    v15Boost g s (v15Boost a b t x).1 (v15Boost a b t x).2 =
      v15Boost (g*a+s*b) (g*b+s*a) t x := by
  apply Prod.ext <;> simp [v15Boost] <;> ring

theorem v15_boost_null (g s t x : ℝ) :
    v15Null (v15Boost g s t x).1 (v15Boost g s t x).2 =
      ((g-s)*(t+x),(g+s)*(t-x)) := by
  apply Prod.ext <;> simp [v15Null,v15Boost] <;> ring

theorem v15_boost_factors (g s : ℝ) (h : g^2-s^2=1) : (g-s)*(g+s)=1 := by
  nlinarith

/- Fixed-observer projective ray coordinates, collinear aberration. -/
def v15Aberration (b x : ℝ) := (x-b)/(1-b*x)

theorem v15_aberration_den (b x : ℝ) (hb : |b|<1) (hx : |x|≤1) : 0<1-b*x := by
  have h : |b| * |x| ≤ |b| := by
    calc
      |b| * |x| ≤ |b| * 1 := mul_le_mul_of_nonneg_left hx (abs_nonneg b)
      _ = |b| := mul_one _
  have he : b*x ≤ |b| * |x| := by rw [← abs_mul]; exact le_abs_self _
  linarith

theorem v15_aberration_inverse (b x : ℝ) (h : 1-b*x ≠ 0) (h2 : 1-b^2 ≠ 0) :
    v15Aberration (-b) (v15Aberration b x)=x := by
  have hx : 1-x*b ≠ 0 := by rw [mul_comm x b]; exact h
  have hd : 1-(-b)*v15Aberration b x=(1-b^2)/(1-b*x) := by
    unfold v15Aberration
    field_simp [h]
    ring
  have hn : 1-(-b)*v15Aberration b x ≠ 0 := by rw [hd]; exact div_ne_zero h2 h
  unfold v15Aberration at hn ⊢
  apply (div_eq_iff hn).2
  field_simp [h,hx]
  ring

theorem v15_aberration_square (b x : ℝ) (h : 1-b*x ≠ 0) :
    1-v15Aberration b x^2=(1-b^2)*(1-x^2)/(1-b*x)^2 := by
  have hx : 1-x*b ≠ 0 := by rw [mul_comm x b]; exact h
  unfold v15Aberration
  field_simp [h,hx]
  ring

/- Exact finite weighted observable transport. No density/Jacobian convention hidden. -/
def v15Weighted {ι α : Type*} [Fintype ι] (w : ι → ℝ) (p : ι → α) (f : α → ℝ) : ℝ :=
  ∑ i, w i * f (p i)

theorem v15_weighted_pullback {ι α δ : Type*} [Fintype ι]
    (w : ι → ℝ) (p : ι → α) (T : α → δ) (f : δ → ℝ) :
    v15Weighted w (T ∘ p) f=v15Weighted w p (f ∘ T) := by rfl

theorem v15_label_roundtrip {ι α δ : Type*} (p : ι → α) (T : α → δ) (R : δ → α)
    (h : Function.LeftInverse R T) : R ∘ (T ∘ p)=p := by
  funext i; exact h (p i)

theorem v15_weighted_roundtrip {ι α δ : Type*} [Fintype ι]
    (w : ι → ℝ) (p : ι → α) (T : α → δ) (R : δ → α) (h : Function.LeftInverse R T)
    (f : α → ℝ) : v15Weighted w (R ∘ (T ∘ p)) f=v15Weighted w p f := by
  rw [v15_label_roundtrip p T R h]

theorem v15_weighted_mass {ι α δ : Type*} [Fintype ι]
    (w : ι → ℝ) (p : ι → α) (T : α → δ) :
    v15Weighted w (T ∘ p) (fun _ => 1)=v15Weighted w p (fun _ => 1) := by rfl

theorem v15_weighted_invariant {ι α : Type*} [Fintype ι] (w : ι → ℝ)
    (p : ι → α) (T : α → α) (f : α → ℝ) (h : ∀ x, f (T x)=f x) :
    v15Weighted w (T ∘ p) f=v15Weighted w p f := by
  unfold v15Weighted
  apply Finset.sum_congr rfl
  intro i hi
  rw [Function.comp_apply,h]

/- Canonical little-group cocycle, abstract group action. -/
theorem v15_cocycle {G : Type*} [Group G] (L2 L1 B0 B1 B2 : G) :
    (B2⁻¹*L2*B1)*(B1⁻¹*L1*B0)=B2⁻¹*(L2*L1)*B0 := by group

/- An exact Wigner example: x then y boosts with rational hyperbolic parameters.
   The rest-frame rotation is independently computed by the rational replay. -/

theorem v15_rotation_norm (a b x y : ℝ) (h : a^2+b^2=1) :
    (a*x-b*y)^2+(b*x+a*y)^2=x^2+y^2 := by
  calc
    _=(a^2+b^2)*(x^2+y^2) := by ring
    _=_ := by rw [h,one_mul]

theorem v15_rotation_inverse (a b x y : ℝ) (h : a^2+b^2=1) :
    a*(a*x-b*y)+b*(b*x+a*y)=x ∧
    -b*(a*x-b*y)+a*(b*x+a*y)=y := by
  constructor
  · calc
      _=(a^2+b^2)*x := by ring
      _=x := by rw [h,one_mul]
  · calc
      _=(a^2+b^2)*y := by ring
      _=y := by rw [h,one_mul]

theorem v15_wigner_example_unit : (112:ℝ)^2/113^2+15^2/113^2=1 := by norm_num

theorem v15_wigner_example_nontrivial : (15:ℝ)/113 ≠ 0 := by norm_num

theorem v15_tetra_third_norm : (1:ℝ)/4+3/4*(-1/3)^3=2/9 := by norm_num

theorem v15_tetra_fourth_norm : (1:ℝ)/4+3/4*(-1/3)^4-1/5=8/135 := by norm_num

end
end CarmenCore
