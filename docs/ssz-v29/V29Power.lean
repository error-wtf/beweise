import V28Critical
open Filter Topology
namespace SSZ.V29
noncomputable section

theorem inner_power_profile_energy {a r G L z : ℝ} (ha : 1/2 < a) (hr : 0 < r) :
    (∫ _s : ℝ in (0:ℝ)..r, a^2/(2*G)) = a^2*r/(2*G) ∧
    (a^4*L^2*z^4/(2*G*r^(2*a))) * (∫ s : ℝ in (0:ℝ)..r, s^(2*a-2)) =
      a^4/(2*a-1) * (L^2*z^4/(2*G*r)) := by
  constructor
  · rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  · rw [integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero,
      show 2*a-2+1=2*a-1 by ring, Real.rpow_sub hr, Real.rpow_one]
    have hn := (Real.rpow_pos_of_pos hr (2*a)).ne'
    rw [div_eq_mul_inv (a^4*L^2*z^4), mul_inv_rev, div_eq_mul_inv (r^(2*a)/r)]
    field_simp

theorem quartic_exponent_optimal {a : ℝ} (ha : 1/2 < a) :
    16/27 ≤ a^4/(2*a-1) ∧ (a^4/(2*a-1) = 16/27 ↔ a = 2/3) := by
  have hp : 0 < 2*a-1 := by linarith
  have h : 27*a^4-16*(2*a-1)=(3*a-2)^2*(3*a^2+4*a+4) := by ring
  have ht : 0 < 3*a^2+4*a+4 := by nlinarith
  constructor
  · rw [le_div_iff₀ hp]
    nlinarith [mul_nonneg (sq_nonneg (3*a-2)) ht.le]
  · rw [div_eq_iff hp.ne']
    constructor
    · intro he
      have hh := (mul_eq_zero.mp (show (3*a-2)^2*(3*a^2+4*a+4)=0 by linarith)).resolve_right ht.ne'
      nlinarith
    · rintro rfl
      norm_num

theorem annular_limits (j t v Q : ℝ) (hj : 0 < j) :
    Tendsto (fun n : ℕ => (n:ℝ)*j) atTop atTop ∧
    Tendsto (fun n : ℕ => Q^2/(4*((n:ℝ)*j))+t/n+v/(n:ℝ)^3) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := hn.atTop_mul_const hj
  refine ⟨h,?_⟩
  have h4 := h.const_mul_atTop (by norm_num : (0:ℝ)<4)
  simpa using (((h4.const_div_atTop (Q^2)).add (hn.const_div_atTop t)).add
    (((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hn).const_div_atTop v))

theorem improved_inner_comparison {G L r d z : ℝ} (hr : 0 < r)
    (hs : r ≤ 9/4*G*d)
    (h : 2*G*d ≤ 4/9*r + 16/27*L^2*z^4/r) :
    G*r*d ≤ 16/27*L^2*z^4 := by
  field_simp at h
  nlinarith [mul_le_mul_of_nonneg_right hs hr.le]

theorem residual_square {k t b : ℝ} (ht : 0 ≤ t) (hk : t ≤ k) (hb : 2*k-t ≤ b) :
    k^2 ≤ b^2/4+t*b := by
  have h := pow_le_pow_left₀ (by linarith : 0 ≤ 2*k-t) hb 2
  nlinarith [mul_le_mul_of_nonneg_left hb ht, mul_le_mul_of_nonneg_left hk ht]

theorem sharp_inner {G L r d z : ℝ} (hg : 0 < G) (hr : 0 < r) (hz : 0 < z)
    (hs : r ≤ 9/4*G*d) (h : 2*G*d ≤ 4/9*r + 16/27*L^2*z^4/r) :
    d^2/z^8 ≤ (64*L^2/(243*G^2))/z^4 + (64*L^4/(729*G^2))/r^2 := by
  have hh := residual_square (k:=G*r*d) (t:=4/9*r^2) (b:=16/27*L^2*z^4)
    (by positivity) (by nlinarith [mul_le_mul_of_nonneg_right hs hr.le])
    (by field_simp at h; linarith)
  field_simp
  linarith

theorem outer_comparison {G L d z z₀ : ℝ} (hg : 0 < G) (hz : 0 < z₀) (hm : z₀ ≤ z)
    (h : G*(9/4*G*d)*d ≤ 16/27*L^2*z₀^4) :
    d^2/z^8 ≤ (64*L^2/(243*G^2))/z^4 := by
  have hp := hz.trans_le hm
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz.le hm 4) (sq_nonneg L)
  field_simp
  linarith
end
end SSZ.V29
