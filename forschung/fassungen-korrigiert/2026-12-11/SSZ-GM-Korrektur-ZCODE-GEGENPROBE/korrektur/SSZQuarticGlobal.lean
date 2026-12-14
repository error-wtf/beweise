import korrektur.SSZClosureLogic

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace SSZPaper.Korrektur

/-- Scalar lower-lapse estimate for any energy budget x<1. -/
theorem lower_lapse_general_budget (y x : ℝ) (hx : 0 ≤ x) (hx1 : x < 1)
    (h : (max 0 (1-Real.exp (y/2)))^3 ≤ x) :
    (1-x)^2/9 ≤ Real.exp y := by
  let a : ℝ := (2+x)/3
  let z : ℝ := max 0 (1-Real.exp (y/2))
  have ha : 0 < a := by dsimp [a]; linarith
  have ha1 : a < 1 := by dsimp [a]; linarith
  have hz : 0 ≤ z := le_max_left _ _
  have hx3 : x ≤ a^3 := by
    have hh : 0 ≤ (x-1)^2*(x+8) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    dsimp [a]
    nlinarith only [hh]
  have hza : z ≤ a := by
    by_contra hn
    have hgt : a < z := lt_of_not_ge hn
    have hpos : 0 < (z-a)*(z^2+z*a+a^2) := by
      apply mul_pos (sub_pos.mpr hgt)
      nlinarith [sq_nonneg z, mul_nonneg hz ha.le, mul_pos ha ha]
    have hle : z^3 ≤ a^3 := (show z^3 ≤ x from h).trans hx3
    nlinarith only [hpos, hle]
  have h0 : 1-Real.exp (y/2) ≤ z := le_max_right _ _
  have hbase : 0 ≤ 1-a := by linarith
  have hbase' : 1-a ≤ Real.exp (y/2) := by linarith
  have hs : (1-a)^2 ≤ (Real.exp (y/2))^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hbase')
      (add_nonneg (Real.exp_pos (y/2)).le hbase)]
  have he : (Real.exp (y/2))^2 = Real.exp y := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [he] at hs
  have heq : (1-a)^2 = (1-x)^2/9 := by dsimp [a]; ring
  rwa [heq] at hs

/-- A truncated positive exponential cannot reach its clipping value
    if the cubic bound is strictly below that value cubed. -/
theorem upper_lapse_from_truncation (y R x : ℝ)
    (hR : 0 < R) (hx : 0 ≤ x)
    (h : (min R (max 0 (Real.exp (y/2)-1)))^3 ≤ (R+1)*x)
    (hstrict : (R+1)*x < R^3) :
    Real.exp y < (1+R)^2 := by
  have _hx := hx
  let z : ℝ := max 0 (Real.exp (y/2)-1)
  have hzR : z < R := by
    by_contra hn
    have hh : min R z = R := min_eq_left (le_of_not_gt hn)
    change (min R z)^3 ≤ (R+1)*x at h
    rw [hh] at h
    linarith
  have hz : Real.exp (y/2)-1 ≤ z := le_max_right _ _
  have hlt : Real.exp (y/2) < 1+R := by linarith
  have hs : (Real.exp (y/2))^2 < (1+R)^2 := by
    nlinarith [mul_pos (sub_pos.mpr hlt)
      (show 0 < 1+R+Real.exp (y/2) by positivity)]
  have he : (Real.exp (y/2))^2 = Real.exp y := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rwa [he] at hs

theorem explicit_clipping_radius (x : ℝ) (hx : 0 ≤ x) :
    0 < 1+2*x ∧ ((1+2*x)+1)*x < (1+2*x)^3 := by
  constructor
  · linarith
  · nlinarith only [hx, sq_nonneg x, mul_nonneg hx (sq_nonneg x)]

/-- Strict binding permits use of the endpoint charge as well. -/
theorem binding_below_energy_threshold (m Q C e : ℝ)
    (hm : 0 < m) (hC : 0 < C)
    (hQ : Q ≤ 1/(m*C)) (hb : e < m*Q) :
    e < 1/C := by
  have hh := mul_le_mul_of_nonneg_left hQ hm.le
  have heq : m*(1/(m*C)) = 1/C := by
      field_simp [ne_of_gt hm, ne_of_gt hC]
  rw [heq] at hh
  exact lt_of_lt_of_le hb hh

namespace Analytic

/-- The upper truncation estimate is an explicit analytic obligation,
    derived in the V4 dossier from the mixed-gradient inequality.
    It is not a globally assumed axiom. -/
def UpperTruncatedMorreyCubeBound (p : Parameters) (Q C : ℝ) : Prop :=
  ∀ u : QuarticDomain p, ∀ R > 0, ∀ᵐ x ∂volume,
    (min R (max 0 (Real.exp (u.1.2.y x/2)-1)))^3 ≤
      (R+1)*C*quarticFunctional p Q u

theorem arbitrary_budget_upper_lapse (p : Parameters) (Q C E0 : ℝ)
    (hC : 0 < C) (hE0 : 0 ≤ E0)
    (hM : UpperTruncatedMorreyCubeBound p Q C)
    (u : QuarticDomain p) (hE : quarticFunctional p Q u ≤ E0) :
    ∀ᵐ x ∂volume, Real.exp (u.1.2.y x) < (2+2*C*E0)^2 := by
  let X := C*E0
  let R := 1+2*X
  have hX : 0 ≤ X := mul_nonneg hC.le hE0
  obtain ⟨hR, hstrict⟩ := explicit_clipping_radius X hX
  filter_upwards [hM u R hR] with x hx
  have hmul := mul_le_mul_of_nonneg_left hE hC.le
  have hmul' := mul_le_mul_of_nonneg_left hmul
    (show 0 ≤ R+1 by linarith)
  have hb : (min R (max 0 (Real.exp (u.1.2.y x/2)-1)))^3 ≤
      (R+1)*X := by
    calc
      _ ≤ (R+1)*C*quarticFunctional p Q u := hx
      _ = (R+1)*(C*quarticFunctional p Q u) := by ring
      _ ≤ (R+1)*X := hmul'
  have hh := upper_lapse_from_truncation (u.1.2.y x) R X hR hX hb hstrict
  have heq : (1+R)^2 = (2+2*C*E0)^2 := by dsimp [R, X]; ring
  rwa [heq] at hh

theorem general_budget_lower_lapse (p : Parameters) (Q C E0 : ℝ)
    (hC : 0 < C) (hE0 : 0 ≤ E0) (hsmall : C*E0 < 1)
    (hM : MorreyCubeBound p Q C)
    (u : QuarticDomain p) (hE : quarticFunctional p Q u ≤ E0) :
    ∀ᵐ x ∂volume, (1-C*E0)^2/9 ≤ Real.exp (u.1.2.y x) := by
  filter_upwards [hM u] with x hx
  exact lower_lapse_general_budget (u.1.2.y x) (C*E0)
    (mul_nonneg hC.le hE0) hsmall
    (hx.trans (mul_le_mul_of_nonneg_left hE hC.le))

end Analytic
end SSZPaper.Korrektur

#print axioms SSZPaper.Korrektur.lower_lapse_general_budget
#print axioms SSZPaper.Korrektur.upper_lapse_from_truncation
#print axioms SSZPaper.Korrektur.explicit_clipping_radius
#print axioms SSZPaper.Korrektur.binding_below_energy_threshold
#print axioms SSZPaper.Korrektur.Analytic.arbitrary_budget_upper_lapse
#print axioms SSZPaper.Korrektur.Analytic.general_budget_lower_lapse
