import Mathlib

namespace HermiteBridgeExact

structure Jet where
  value : ℝ
  slope : ℝ
  curvature : ℝ

noncomputable def coeff (h : ℝ) (l r : Jet) : ℝ × ℝ × ℝ :=
  let A := r.value-l.value-h*l.slope-h^2*l.curvature/2
  let B := h*r.slope-h*l.slope-h^2*l.curvature
  let C := h^2*(r.curvature-l.curvature)
  (10*A-4*B+C/2, -15*A+7*B-C, 6*A-3*B+C/2)

noncomputable def value (h : ℝ) (l r : Jet) (t : ℝ) :=
  let (a,b,c) := coeff h l r
  l.value+h*l.slope*t+h^2*l.curvature/2*t^2+a*t^3+b*t^4+c*t^5
noncomputable def slope (h : ℝ) (l r : Jet) (t : ℝ) :=
  let (a,b,c) := coeff h l r
  h*l.slope+h^2*l.curvature*t+3*a*t^2+4*b*t^3+5*c*t^4
noncomputable def curvature (h : ℝ) (l r : Jet) (t : ℝ) :=
  let (a,b,c) := coeff h l r
  h^2*l.curvature+6*a*t+12*b*t^2+20*c*t^3

private theorem dValue (h : ℝ) (l r : Jet) (t : ℝ) :
    HasDerivAt (value h l r) (slope h l r t) t := by
  rcases he : coeff h l r with ⟨a,b,c⟩
  simp only [slope, he]
  have T := hasDerivAt_id t
  have H := ((((hasDerivAt_const t l.value).add (T.const_mul (h*l.slope))).add
    ((T.pow 2).const_mul (h^2*l.curvature/2))).add ((T.pow 3).const_mul a)).add
    ((T.pow 4).const_mul b) |>.add ((T.pow 5).const_mul c)
  convert H using 1
  · funext y
    simp only [value, he, Pi.add_apply, Pi.pow_apply, id_eq]
  · norm_num
    ring

theorem endpoint_jets (h : ℝ) (l r : Jet) :
    deriv (value h l r) 0 = h*l.slope ∧ deriv (value h l r) 1 = h*r.slope := by
  rw [(dValue h l r 0).deriv, (dValue h l r 1).deriv]
  dsimp [slope, coeff]
  constructor <;> ring

theorem algebraic_endpoint_jets (h : ℝ) (l r : Jet) :
    value h l r 0 = l.value ∧ slope h l r 0 = h*l.slope ∧
    curvature h l r 0 = h^2*l.curvature ∧ value h l r 1 = r.value ∧
    slope h l r 1 = h*r.slope ∧ curvature h l r 1 = h^2*r.curvature := by
  dsimp [value,slope,curvature,coeff]
  constructor <;> [ring; constructor <;> skip]
  · ring
  · exact ⟨by ring, by ring, by ring, by ring⟩

/-- Zero endpoint jets imply all six coefficients of a quintic difference vanish. -/
theorem quintic_unique {a b c d e f : ℝ} (h0 : a = 0) (h1 : b = 0) (h2 : 2*c = 0)
    (h3 : a+b+c+d+e+f = 0) (h4 : b+2*c+3*d+4*e+5*f = 0)
    (h5 : 2*c+6*d+12*e+20*f = 0) :
    a=0 ∧ b=0 ∧ c=0 ∧ d=0 ∧ e=0 ∧ f=0 :=
  ⟨h0,h1,by linarith,by linarith,by linarith,by linarith⟩

noncomputable def w (t : ℝ) := 6*t^5-15*t^4+10*t^3

theorem weighted_blend_different :
    (1-w (1/2))*0 + w (1/2)*(1/2) ≠
      value 1 ⟨0,0,0⟩ ⟨1,1,0⟩ (1/2) := by norm_num [w,value,coeff]
end HermiteBridgeExact
#print axioms HermiteBridgeExact.algebraic_endpoint_jets
#print axioms HermiteBridgeExact.endpoint_jets
#print axioms HermiteBridgeExact.quintic_unique
#print axioms HermiteBridgeExact.weighted_blend_different
