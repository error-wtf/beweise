import Mathlib

namespace RegularArealCenterNoGo
noncomputable def kretschmann (r a da dda : ℝ) :=
  dda^2 + 4*(da/r)^2 + 4*((1-a)/r^2)^2

theorem angular_lower (r a da dda : ℝ) :
    4*((1-a)/r^2)^2 ≤ kretschmann r a da dda := by
  unfold kretschmann
  nlinarith [sq_nonneg dda, sq_nonneg (da/r)]

theorem quadratic_rate {r a da dda C : ℝ} (hr : 0 < r) (hc : 0 ≤ C)
    (hk : kretschmann r a da dda ≤ 4*C^2) : |a-1| ≤ C*r^2 := by
  have h := (angular_lower r a da dda).trans hk
  have hq : |(1-a)/r^2| ≤ C := by
    by_contra! hq
    have hs := sq_lt_sq' (show -|(1-a)/r^2| < C by linarith [abs_nonneg ((1-a)/r^2)]) hq
    rw [sq_abs] at hs
    nlinarith
  rw [abs_div, abs_of_pos (sq_pos_of_pos hr), abs_sub_comm] at hq
  exact (div_le_iff₀ (sq_pos_of_pos hr)).mp hq

theorem canonical_gap_lower {r a da dda : ℝ} (hr : 0 < r) (ha : a ≤ 1/2) :
    1/r^4 ≤ kretschmann r a da dda := by
  have hp : 0 < r^2 := pow_pos hr 2
  have h : (1/2)/r^2 ≤ (1-a)/r^2 := div_le_div_of_nonneg_right (by linarith) hp.le
  have h0 : 0 ≤ (1/2)/r^2 := by positivity
  have hs := mul_le_mul h h h0 (h0.trans h)
  have he : 4*(((1/2:ℝ)/r^2)*((1/2:ℝ)/r^2)) = 1/r^4 := by field_simp; ring
  rw [← he]
  exact le_trans (by nlinarith) (angular_lower r a da dda)
end RegularArealCenterNoGo
#print axioms RegularArealCenterNoGo.angular_lower
#print axioms RegularArealCenterNoGo.quadratic_rate
#print axioms RegularArealCenterNoGo.canonical_gap_lower
