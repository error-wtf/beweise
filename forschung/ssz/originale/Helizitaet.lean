import Mathlib
noncomputable section
namespace Original

/- D064, S. 2–4. x = c k > 0. Signed coefficient w distinguishes the two equations. -/
def freq (w x : ℝ) := (Real.sqrt (w^2+4*x^2)+w)/2

theorem freq_solution (w : ℝ) {x : ℝ} (hx : 0 < x) :
    0 < freq w x ∧ (freq w x)^2 - w*freq w x - x^2 = 0 := by
  have hh := Real.sq_sqrt (show 0 ≤ w^2+4*x^2 by positivity)
  have hk := Real.sqrt_nonneg (w^2+4*x^2)
  unfold freq
  constructor
  · nlinarith [sq_pos_of_pos hx]
  · linarith

theorem freq_unique (w : ℝ) {x z : ℝ} (hx : 0 < x) (hz : 0 < z)
    (h : z^2-w*z-x^2 = 0) : z = freq w x := by
  obtain ⟨hp,he⟩ := freq_solution w hx
  have ht : 0 < z-w := pos_of_mul_pos_right (by nlinarith [sq_pos_of_pos hx] : 0 < z*(z-w)) hz.le
  have h0 : (z-freq w x)*(z-w+freq w x) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_right (by positivity))

theorem printed_minus (w : ℝ) {x : ℝ} (hx : 0 < x) :
    w/2 - Real.sqrt (w^2+4*x^2)/2 = -freq (-w) x ∧
    w/2 - Real.sqrt (w^2+4*x^2)/2 < 0 := by
  have h : w/2 - Real.sqrt (w^2+4*x^2)/2 = -freq (-w) x := by
    rw [freq,neg_sq]; ring
  exact ⟨h,h.symm ▸ neg_neg_of_pos (freq_solution (-w) hx).1⟩

theorem helicity_gap (w x : ℝ) : freq w x - freq (-w) x = w := by
  unfold freq
  rw [neg_sq]
  ring

theorem weak_rotation_bound (w : ℝ) {x : ℝ} (hx : 0 < x) :
    0 ≤ freq w x - (x+w/2) ∧ freq w x - (x+w/2) ≤ w^2/(8*x) := by
  have hh := Real.sq_sqrt (show 0 ≤ w^2+4*x^2 by positivity)
  have hk := Real.sqrt_nonneg (w^2+4*x^2)
  unfold freq
  constructor
  · nlinarith [sq_nonneg w]
  · rw [le_div_iff₀ (by positivity)]
    nlinarith only [hh,sq_nonneg (Real.sqrt (w^2+4*x^2)-2*x)]

theorem group_speed {c k : ℝ} (hc : 0 < c) (hk : 0 < k) (w : ℝ) :
    HasDerivAt (fun t => freq w (c*t)) (2*c^2*k/Real.sqrt (w^2+4*(c*k)^2)) k ∧
    0 < 2*c^2*k/Real.sqrt (w^2+4*(c*k)^2) ∧
    2*c^2*k/Real.sqrt (w^2+4*(c*k)^2) ≤ c := by
  have hs : 0 < w^2+4*(c*k)^2 := by positivity
  have h := (((((hasDerivAt_id' k).const_mul c).pow 2).const_mul 4).const_add (w^2)).sqrt hs.ne'
  refine ⟨?_,by positivity,?_⟩
  · unfold freq
    convert (h.add_const w).div_const 2 using 1
    simp only [Pi.pow_apply]
    ring
  · rw [div_le_iff₀ (by positivity)]
    have hh : 2*c*k ≤ Real.sqrt (w^2+4*(c*k)^2) := by
      nlinarith [Real.sq_sqrt hs.le,Real.sqrt_nonneg (w^2+4*(c*k)^2),sq_nonneg w]
    nlinarith only [mul_le_mul_of_nonneg_left hh hc.le]

end Original
#print axioms Original.freq_solution
#print axioms Original.freq_unique
#print axioms Original.printed_minus
#print axioms Original.helicity_gap
#print axioms Original.weak_rotation_bound
#print axioms Original.group_speed
