import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic

/-! Pointwise differential expressions; no claim about self-adjoint domains. -/
namespace RadialTransform

noncomputable def changeRadial (a : ℝ) (w : ℝ → ℝ) (x : ℝ) : ℝ :=
  Real.exp (a*x) * w (Real.exp x)

private theorem expScale (a x : ℝ) :
    HasDerivAt (fun t => Real.exp (a*t)) (Real.exp (a*x) * a) x := by
  have ha : HasDerivAt (fun t => a * t) a x := by
    simpa using ((hasDerivAt_id x).const_mul a)
  exact (Real.hasDerivAt_exp (a*x)).comp x ha

private theorem pull (w : ℝ → ℝ) (x : ℝ)
    (hw : DifferentiableAt ℝ w (Real.exp x)) :
    HasDerivAt (fun t => w (Real.exp t)) (deriv w (Real.exp x) * Real.exp x) x :=
  hw.hasDerivAt.comp x (Real.hasDerivAt_exp x)

theorem radial_chain (a : ℝ) (w : ℝ → ℝ)
    (hw : ∀ r > 0, DifferentiableAt ℝ w r)
    (hww : ∀ r > 0, DifferentiableAt ℝ (deriv w) r) (x : ℝ) :
    deriv (deriv (changeRadial a w)) x - (2*a+1)*deriv (changeRadial a w) x
      + a*(a+1)*changeRadial a w x =
    Real.exp (a*x) * (Real.exp x)^2 * deriv (deriv w) (Real.exp x) := by
  have hfirst (t : ℝ) :
      deriv (changeRadial a w) t =
        Real.exp (a*t) * (a * w (Real.exp t) + Real.exp t * deriv w (Real.exp t)) := by
    have h := ((expScale a t).mul (pull w t (hw _ (Real.exp_pos t)))).deriv
    change deriv (changeRadial a w) t =
      Real.exp (a*t) * a * w (Real.exp t) +
        Real.exp (a*t) * (deriv w (Real.exp t) * Real.exp t) at h
    rw [h]
    ring
  have hsum := (pull w x (hw _ (Real.exp_pos x))).const_mul a |>.add
    ((Real.hasDerivAt_exp x).mul (pull (deriv w) x (hww _ (Real.exp_pos x))))
  have hsecond := ((expScale a x).mul hsum).deriv
  simp only [Pi.mul_def, Pi.add_def] at hsecond
  rw [funext hfirst, hsecond, changeRadial]
  ring

/-- The coefficient in the radial equation before the coordinate change. -/
noncomputable def reducedResidual (k l E : ℝ) (V w : ℝ → ℝ) (r : ℝ) : ℝ :=
  -k * deriv (deriv w) r + (k*l*(l+1)/r^2 + V r - E)*w r

/-- Logarithmic Liouville transformation: the energy retains the exp(2x) weight. -/
theorem langer_residual (k l E : ℝ) (V w : ℝ → ℝ)
    (hw : ∀ r > 0, DifferentiableAt ℝ w r)
    (hww : ∀ r > 0, DifferentiableAt ℝ (deriv w) r) (x : ℝ) :
    -k * deriv (deriv (changeRadial (-1/2) w)) x +
       (k*(l+1/2)^2 + (Real.exp x)^2*(V (Real.exp x)-E))*changeRadial (-1/2) w x =
    Real.exp ((-1/2)*x) * (Real.exp x)^2 * reducedResidual k l E V w (Real.exp x) := by
  have hc := radial_chain (-1/2) w hw hww x
  have hr : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  have hexpand : Real.exp ((-1/2)*x) * (Real.exp x)^2 *
      reducedResidual k l E V w (Real.exp x) =
      -k * (Real.exp ((-1/2)*x) * (Real.exp x)^2 * deriv (deriv w) (Real.exp x)) +
      (k*l*(l+1) + (Real.exp x)^2*(V (Real.exp x)-E))*changeRadial (-1/2) w x := by
    unfold reducedResidual
    have hscale : changeRadial (-1/2) w x = Real.exp ((-1/2)*x) * w (Real.exp x) := rfl
    rw [hscale]
    field_simp [hr]
    ring
  rw [hexpand]
  linear_combination -k * hc

/-- Unitary multiplier gives a nonzero coefficient of the first derivative. -/
theorem flat_measure_chain (w : ℝ → ℝ)
    (hw : ∀ r > 0, DifferentiableAt ℝ w r)
    (hww : ∀ r > 0, DifferentiableAt ℝ (deriv w) r) (x : ℝ) :
    deriv (deriv (changeRadial (1/2) w)) x - 2*deriv (changeRadial (1/2) w) x
      + 3/4 * changeRadial (1/2) w x =
    Real.exp ((1/2)*x) * (Real.exp x)^2 * deriv (deriv w) (Real.exp x) := by
  have hc := radial_chain (1/2) w hw hww x
  linear_combination hc

/-- The naive angular term differs even at l=0. -/
theorem naive_residual_gap (k l y : ℝ) :
    k*l*(l+1)*y - k*(l+1/2)^2*y = -(k*y)/4 := by ring

end RadialTransform

#print axioms RadialTransform.radial_chain
#print axioms RadialTransform.langer_residual
#print axioms RadialTransform.flat_measure_chain
#print axioms RadialTransform.naive_residual_gap
