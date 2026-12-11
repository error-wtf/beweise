import Mathlib

namespace SSZProfileDisambiguation

noncomputable def inverseProfile (a r : ℝ) : ℝ := 1 - Real.exp (-(a / r))
noncomputable def directProfile (a r : ℝ) : ℝ := 1 - Real.exp (-(a * r))

theorem inverse_deriv (a r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (inverseProfile a) (-(a / r^2) * Real.exp (-(a / r))) r := by
  have h₁ : HasDerivAt (fun y : ℝ => a / y) (-a / r^2) r := by
    have h₀ : HasDerivAt (fun y : ℝ => a / y) _ r :=
      (hasDerivAt_const r a).div (hasDerivAt_id r) hr
    simpa only [id_eq, zero_mul, mul_one, zero_sub] using h₀
  have h := h₁.neg.exp.const_sub 1
  change HasDerivAt (inverseProfile a) (-(Real.exp (-(a/r)) * -(-a/r^2))) r at h
  convert h using 1
  ring

theorem direct_deriv (a r : ℝ) :
    HasDerivAt (directProfile a) (a * Real.exp (-(a * r))) r := by
  have h₁ : HasDerivAt (fun y : ℝ => a*y) a r := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id r).const_mul a
  have h := h₁.neg.exp.const_sub 1
  change HasDerivAt (directProfile a) (-(Real.exp (-(a*r)) * -a)) r at h
  convert h using 1
  ring

theorem inverse_decreasing (a : ℝ) (ha : 0 < a) :
    StrictAntiOn (inverseProfile a) (Set.Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  change 0 < y at hy
  have hdiv : a / y < a / x := div_lt_div_of_pos_left ha hx hxy
  have hex := Real.exp_lt_exp.mpr (neg_lt_neg hdiv)
  exact sub_lt_sub_left hex 1

theorem direct_increasing (a : ℝ) (ha : 0 < a) : StrictMono (directProfile a) := by
  intro x y hxy
  exact sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_left hxy ha))) 1

theorem same_iff_unit (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    inverseProfile a x = directProfile a x ↔ x = 1 := by
  constructor
  · intro h
    have e : Real.exp (-(a / x)) = Real.exp (-(a * x)) := by
      unfold inverseProfile directProfile at h
      linarith
    have h1 : a / x = a * x := neg_inj.mp (Real.exp_injective e)
    have h2 : a = a * x * x := (div_eq_iff hx.ne').mp h1
    have h3 : a * (x*x-1) = 0 := by linear_combination -h2
    have h4 : x*x-1 = 0 := (mul_eq_zero.mp h3).resolve_left ha.ne'
    have h5 : (x-1)*(x+1) = 0 := by linear_combination h4
    rcases mul_eq_zero.mp h5 with h6 | h6 <;> linarith
  · rintro rfl
    simp [inverseProfile, directProfile]

theorem wrong_gradient_positive (phi rs r : ℝ) (hp : 0 < phi) (hs : 0 < rs) :
    0 < (phi / rs) * Real.exp (-(phi*rs/r)) :=
  mul_pos (div_pos hp hs) (Real.exp_pos _)

theorem physical_inverse_gradient (phi rs r : ℝ) (hp : 0 < phi) (hs : 0 < rs) (hr : 0 < r) :
    deriv (inverseProfile (phi*rs)) r < 0 := by
  rw [(inverse_deriv _ _ hr.ne').deriv]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos (div_pos (mul_pos hp hs) (pow_pos hr 2))) (Real.exp_pos _)

end SSZProfileDisambiguation
