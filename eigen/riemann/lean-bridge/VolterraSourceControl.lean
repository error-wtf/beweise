import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

/-! A synthetic source control, not a statement about the Riemann Theta kernel. -/
open Complex MeasureTheory

namespace VolterraSourceControl

noncomputable def gaussian (a x : ℝ) : ℝ := Real.exp (-(x - a)^2 / 4)
noncomputable def weight : ℝ := Real.exp (1/4) + Real.exp (-1/4)
noncomputable def source (x : ℝ) : ℝ :=
  weight * gaussian 0 x + (gaussian 1 x + gaussian (-1) x)

noncomputable def term (z : ℂ) (a x : ℝ) : ℂ :=
  Complex.exp (I * z * x) * (gaussian a x : ℂ)

noncomputable def transform (z : ℂ) : ℂ :=
  ∫ x : ℝ, Complex.exp (I * z * x) * (source x : ℂ)

lemma gaussian_reflect (a x : ℝ) : gaussian a (-x) = gaussian (-a) x := by
  unfold gaussian
  rw [show (-x - a)^2 = (x - -a)^2 by ring]

theorem source_even (x : ℝ) : source (-x) = source x := by
  unfold source
  simp only [gaussian_reflect, neg_zero, neg_neg]
  ring

theorem source_positive (x : ℝ) : 0 < source x := by
  unfold source weight gaussian
  positivity

private lemma term_quadratic (z : ℂ) (a x : ℝ) :
    term z a x = Complex.exp ((-1/4 : ℂ) * (x : ℂ)^2 +
      ((a : ℂ)/2 + I*z)*x - (a : ℂ)^2/4) := by
  unfold term gaussian
  push_cast
  -- Combine the two exponentials before comparing exponents.
  rw [← Complex.exp_add]
  congr 1
  ring

private lemma term_integrable (z : ℂ) (a : ℝ) : Integrable (term z a) := by
  rw [show term z a = (fun x : ℝ => _) from funext (term_quadratic z a)]
  simpa only [sub_eq_add_neg] using
    (integrable_cexp_quadratic' (by norm_num : ((-1/4 : ℂ)).re < 0)
      ((a : ℂ)/2 + I*z) (-((a : ℂ)^2/4)))

private lemma term_integral (z : ℂ) (a : ℝ) :
    (∫ x : ℝ, term z a x) =
      ((Real.pi : ℂ) / (1/4 : ℂ)) ^ (1/2 : ℂ) *
        Complex.exp (-z^2) * Complex.exp (I*z*a) := by
  simp_rw [term_quadratic, sub_eq_add_neg]
  rw [integral_cexp_quadratic (by norm_num : ((-1/4 : ℂ)).re < 0)]
  have h : -(a : ℂ)^2/4 - ((a : ℂ)/2 + I*z)^2 / (4*(-1/4 : ℂ)) = -z^2 + I*z*a := by
    linear_combination z^2 * Complex.I_sq
  rw [show -(-1/4 : ℂ) = 1/4 by ring, show -((a : ℂ)^2/4) = -(a : ℂ)^2/4 by ring,
    h, Complex.exp_add]
  ring

private lemma split_integrand (z : ℂ) (x : ℝ) :
    Complex.exp (I*z*x) * (source x : ℂ) =
      (weight : ℂ) * term z 0 x + (term z 1 x + term z (-1) x) := by
  simp only [source, term, ofReal_add, ofReal_mul]
  ring

theorem weighted_integrable (z : ℂ) :
    Integrable (fun x : ℝ => Complex.exp (I*z*x) * (source x : ℂ)) := by
  simp_rw [split_integrand]
  exact ((term_integrable z 0).const_mul (weight : ℂ)).add
    ((term_integrable z 1).add (term_integrable z (-1)))

theorem transform_formula (z : ℂ) : transform z =
    ((Real.pi : ℂ)/(1/4 : ℂ))^(1/2 : ℂ) * Complex.exp (-z^2) *
      ((weight : ℂ) + Complex.exp (I*z) + Complex.exp (-(I*z))) := by
  unfold transform
  simp_rw [split_integrand]
  have h1 : (∫ x : ℝ, (weight : ℂ) * term z 0 x + (term z 1 x + term z (-1) x)) =
      (∫ x : ℝ, (weight : ℂ) * term z 0 x) + (∫ x : ℝ, term z 1 x + term z (-1) x) :=
    integral_add ((term_integrable z 0).const_mul (weight : ℂ))
      ((term_integrable z 1).add (term_integrable z (-1)))
  have h2 : (∫ x : ℝ, term z 1 x + term z (-1) x) =
      (∫ x : ℝ, term z 1 x) + (∫ x : ℝ, term z (-1) x) :=
    integral_add (term_integrable z 1) (term_integrable z (-1))
  rw [h1, h2, integral_const_mul]
  simp only [term_integral, ofReal_zero, ofReal_one, ofReal_neg, mul_zero, mul_one,
    mul_neg, Complex.exp_zero]
  ring

theorem off_axis_zero_at : transform ((Real.pi : ℂ) + I/4) = 0 := by
  let z : ℂ := (Real.pi : ℂ) + I/4
  change transform z = 0
  have hp : I*z = (Real.pi : ℂ)*I - 1/4 := by
    dsimp [z]
    linear_combination (1/4 : ℂ) * Complex.I_sq
  have hn : -(I*z) = -((Real.pi : ℂ)*I) + 1/4 := by rw [hp]; ring
  have hneg : Complex.exp (-((Real.pi : ℂ)*I)) = -1 := by
    simp [Complex.exp_neg, Complex.exp_pi_mul_I]
  have hw : (weight : ℂ) = Complex.exp (1/4) + Complex.exp (-1/4) := by
    unfold weight
    push_cast
    rfl
  rw [transform_formula, hn, hp, sub_eq_add_neg]
  simp only [Complex.exp_add, Complex.exp_pi_mul_I, hneg, hw]
  ring

theorem off_axis_zero :
    ∃ z : ℂ, 0 < z.im ∧ z.im < 1/2 ∧ transform z = 0 := by
  let z : ℂ := (Real.pi : ℂ) + I/4
  have him : z.im = 1/4 := by norm_num [z, div_im]
  exact ⟨z, by rw [him]; norm_num, by rw [him]; norm_num, off_axis_zero_at⟩

end VolterraSourceControl

#print axioms VolterraSourceControl.source_even
#print axioms VolterraSourceControl.source_positive
#print axioms VolterraSourceControl.weighted_integrable
#print axioms VolterraSourceControl.transform_formula
#print axioms VolterraSourceControl.off_axis_zero_at
#print axioms VolterraSourceControl.off_axis_zero
