import Mathlib

/- Real-variable and algebraic components only. No claim of a formal RH proof. -/
namespace GreenV4
open Real
noncomputable section
set_option maxHeartbeats 4000000

def profile (b d t : ℝ) : ℝ :=
  Real.exp (-10*t^2-d*Real.cosh (2*t)) *
    (1+Real.exp (-1/40)/Real.cosh (b/20)*Real.cosh t)

theorem profile_even (b d t : ℝ) : profile b d (-t) = profile b d t := by
  simp [profile, mul_neg, Real.cosh_neg]

theorem profile_pos (b d t : ℝ) : 0 < profile b d t := by
  unfold profile
  have hc := Real.cosh_pos (b/20)
  have ht := Real.cosh_pos t
  positivity

theorem profile_smooth (b d : ℝ) : ContDiff ℝ ⊤ (profile b d) := by
  unfold profile
  fun_prop

theorem flux_balance (l r u v : ℝ) (hl : l = 0-u) (hr : r = 0-v)
    (hm : u = v) (hp : 0 < r) : l = r ∧ 0 < l+r := by
  constructor <;> linarith

theorem slope_bound (t p q a : ℝ) (ht : 0<t) (hp : 19≤p) (ha : 19*t≤a)
    (hq : q ≤ 4*t*p + 4*t) : 27*t < 2*a-q/p := by
  rw [lt_sub_iff_add_lt, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ (by linarith : 0<p)]
  nlinarith [mul_le_mul_of_nonneg_right ha (by linarith : 0≤p)]

theorem simple_factor (b : ℝ) (hb : 0 < b) :
    let z : ℂ := ↑Real.pi + ↑(b/20 : ℝ)*Complex.I
    Complex.cos z = -↑(Real.cosh (b/20)) ∧ Complex.sin z ≠ 0 := by
  dsimp only
  rw [Complex.cos_add, Complex.sin_add, Complex.cos_pi, Complex.sin_pi,
      Complex.cos_mul_I, Complex.sin_mul_I, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  have h : Real.sinh (b/20) ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr (by linarith))
  simp only [zero_mul, sub_zero, neg_one_mul, zero_add, ne_eq, neg_eq_zero, mul_eq_zero, Complex.ofReal_eq_zero, h, Complex.I_ne_zero, or_self, not_false_eq_true, and_self]

theorem boundary_gap (a e m d K : ℝ) (hm : 0 < m) (ha : m≤a)
    (he : e≤d*K) (hd : d*K ≤ m / 2) : e < a := by linarith

theorem disk_zero (g : ℂ → ℂ) (a : ℂ) (r m : ℝ) (hr : 0 < r)
    (hg : Differentiable ℂ g) (hc : ‖g a‖ < m)
    (hf : ∀ z ∈ Metric.sphere a r, m ≤ ‖g z‖) :
    ∃ z ∈ Metric.ball a r, g z = 0 := by
  by_contra! h
  have hm : 0 < m := lt_of_le_of_lt (norm_nonneg _) hc
  have ha := Metric.mem_ball_self (x := a) hr
  have key : ∀ z ∈ closure (Metric.ball a r), g z ≠ 0 := by
    intro z hz
    rw [closure_ball a hr.ne'] at hz
    rcases (Metric.mem_closedBall.mp hz).eq_or_lt with he|hl
    · exact norm_pos_iff.mp (hm.trans_le (hf z (Metric.mem_sphere.mpr he)))
    · exact h z (Metric.mem_ball.mpr hl)
  have hd : DiffContOnCl ℂ (fun z => (g z)⁻¹) (Metric.ball a r) :=
    (hg.differentiableOn.inv key).diffContOnCl
  have bound : ∀ z ∈ frontier (Metric.ball a r), ‖(g z)⁻¹‖ ≤ m⁻¹ := by
    rw [frontier_ball a hr.ne']
    intro z hz
    rw [norm_inv]
    simpa only [one_div] using one_div_le_one_div_of_le hm (hf z hz)
  have hle := Complex.norm_le_of_forall_mem_frontier_norm_le
    Metric.isBounded_ball hd bound (subset_closure ha)
  change ‖(g a)⁻¹‖ ≤ m⁻¹ at hle
  rw [norm_inv] at hle
  exact (inv_lt_inv₀ hm (norm_pos_iff.mpr (h a ha))).mpr hc |>.not_ge hle

theorem nonreal_of_perturbation (g f : ℂ → ℂ) (a : ℂ) (r m : ℝ)
    (hr : 0 < r) (ha : r < a.im) (hb : a.im+r < 1/2)
    (hm : 0 < m) (hg : Differentiable ℂ g) (hf : f a = 0)
    (hmin : ∀ z ∈ Metric.sphere a r, m ≤ ‖f z‖)
    (herr : ∀ z ∈ Metric.closedBall a r, ‖g z - f z‖ ≤ m/4) :
    ∃ z : ℂ, 0 < z.im ∧ z.im < 1/2 ∧ g z = 0 := by
  have hc := herr a (Metric.mem_closedBall_self hr.le)
  rw [hf, sub_zero] at hc
  have hbound : ∀ z ∈ Metric.sphere a r, m/2 ≤ ‖g z‖ := by
    intro z hz
    have he := herr z (Metric.sphere_subset_closedBall hz)
    rw [norm_sub_rev] at he
    linarith [norm_sub_norm_le (f z) (g z), hmin z hz]
  obtain ⟨z,hz,hzero⟩ := disk_zero g a r (m/2) hr hg (by linarith) hbound
  have hd := Metric.mem_ball.mp hz
  rw [dist_eq_norm] at hd
  have hi := (Complex.abs_im_le_norm (z-a)).trans_lt hd
  rw [Complex.sub_im] at hi
  exact ⟨z, by linarith [(abs_lt.mp hi).1], by linarith [(abs_lt.mp hi).2], hzero⟩

theorem arithmetic_margin (z s : ℝ) (hs : 25/12 < s) (h : |z-s|≤1/12) :
    2 < z := by linarith [(abs_le.mp h).1]

def schur (x u : ℝ) : ℝ :=
  (1+u*(10*x*(1-x)^2))*(27*x-4)+10*(1-x)*(1-3*x)-11*u*(10*x*(1-x)^2)^2

theorem schur_quarter (x : ℝ) (hx : 0≤x) (hy : x≤1) : 0 < schur x (1/4) := by
  by_cases upper0 : 8*x ≤ 1
  · have ha : 0 ≤ (8*x-0) := by linarith
    have hc : 0 ≤ (1-8*x) := by linarith
    have eq : schur x (1/4) = (6)*1*(8*x-0)^0*(1-8*x)^6 + (265/48)*6*(8*x-0)^1*(1-8*x)^5 + (1873/384)*15*(8*x-0)^2*(1-8*x)^4 + (8527/2048)*20*(8*x-0)^3*(1-8*x)^3 + (84695/24576)*15*(8*x-0)^4*(1-8*x)^2 + (136297/49152)*6*(8*x-0)^5*(1-8*x)^1 + (570285/262144)*1*(8*x-0)^6*(1-8*x)^0 := by unfold schur; ring
    rw [eq]
    by_cases h : 0 < (8*x-0)
    · positivity
    · have h' : 0 < (1-8*x) := by linarith
      positivity
  by_cases upper1 : 8*x ≤ 2
  · have ha : 0 ≤ (8*x-1) := by linarith
    have hc : 0 ≤ (2-8*x) := by linarith
    have eq : schur x (1/4) = (570285/262144)*1*(8*x-1)^0*(2-8*x)^6 + (620479/393216)*6*(8*x-1)^1*(2-8*x)^5 + (69221/65536)*15*(8*x-1)^2*(2-8*x)^4 + (21037/32768)*20*(8*x-1)^3*(2-8*x)^3 + (5757/16384)*15*(8*x-1)^4*(2-8*x)^2 + (4655/24576)*6*(8*x-1)^5*(2-8*x)^1 + (629/4096)*1*(8*x-1)^6*(2-8*x)^0 := by unfold schur; ring
    rw [eq]
    by_cases h : 0 < (8*x-1)
    · positivity
    · have h' : 0 < (2-8*x) := by linarith
      positivity
  by_cases upper2 : 8*x ≤ 3
  · have ha : 0 ≤ (8*x-2) := by linarith
    have hc : 0 ≤ (3-8*x) := by linarith
    have eq : schur x (1/4) = (629/4096)*1*(8*x-2)^0*(3-8*x)^6 + (2893/24576)*6*(8*x-2)^1*(3-8*x)^5 + (10223/49152)*15*(8*x-2)^2*(3-8*x)^4 + (13823/32768)*20*(8*x-2)^3*(3-8*x)^3 + (147295/196608)*15*(8*x-2)^4*(3-8*x)^2 + (462349/393216)*6*(8*x-2)^5*(3-8*x)^1 + (441957/262144)*1*(8*x-2)^6*(3-8*x)^0 := by unfold schur; ring
    rw [eq]
    by_cases h : 0 < (8*x-2)
    · positivity
    · have h' : 0 < (3-8*x) := by linarith
      positivity
  by_cases upper3 : 8*x ≤ 4
  · have ha : 0 ≤ (8*x-3) := by linarith
    have hc : 0 ≤ (4-8*x) := by linarith
    have eq : schur x (1/4) = (441957/262144)*1*(8*x-3)^0*(4-8*x)^6 + (431761/196608)*6*(8*x-3)^1*(4-8*x)^5 + (137117/49152)*15*(8*x-3)^2*(4-8*x)^4 + (14135/4096)*20*(8*x-3)^3*(4-8*x)^3 + (12787/3072)*15*(8*x-3)^4*(4-8*x)^2 + (3769/768)*6*(8*x-3)^5*(4-8*x)^1 + (363/64)*1*(8*x-3)^6*(4-8*x)^0 := by unfold schur; ring
    rw [eq]
    by_cases h : 0 < (8*x-3)
    · positivity
    · have h' : 0 < (4-8*x) := by linarith
      positivity
  by_cases upper4 : 8*x ≤ 5
  · have ha : 0 ≤ (8*x-4) := by linarith
    have hc : 0 ≤ (5-8*x) := by linarith
    have eq : schur x (1/4) = (363/64)*1*(8*x-4)^0*(5-8*x)^6 + (4943/768)*6*(8*x-4)^1*(5-8*x)^5 + (7393/1024)*15*(8*x-4)^2*(5-8*x)^4 + (32801/4096)*20*(8*x-4)^3*(5-8*x)^3 + (143999/16384)*15*(8*x-4)^4*(5-8*x)^2 + (1878391/196608)*6*(8*x-4)^5*(5-8*x)^1 + (2699669/262144)*1*(8*x-4)^6*(5-8*x)^0 := by unfold schur; ring
    rw [eq]
    by_cases h : 0 < (8*x-4)
    · positivity
    · have h' : 0 < (5-8*x) := by linarith
      positivity
  by_cases upper5 : 8*x ≤ 6
  · have ha : 0 ≤ (8*x-5) := by linarith
    have hc : 0 ≤ (6-8*x) := by linarith
    have eq : schur x (1/4) = (2699669/262144)*1*(8*x-5)^0*(6-8*x)^6 + (4342225/393216)*6*(8*x-5)^1*(6-8*x)^5 + (2313431/196608)*15*(8*x-5)^2*(6-8*x)^4 + (408467/32768)*20*(8*x-5)^3*(6-8*x)^3 + (645775/49152)*15*(8*x-5)^4*(6-8*x)^2 + (338881/24576)*6*(8*x-5)^5*(6-8*x)^1 + (59085/4096)*1*(8*x-5)^6*(6-8*x)^0 := by unfold schur; ring
    rw [eq]
    by_cases h : 0 < (8*x-5)
    · positivity
    · have h' : 0 < (6-8*x) := by linarith
      positivity
  by_cases upper6 : 8*x ≤ 7
  · have ha : 0 ≤ (8*x-6) := by linarith
    have hc : 0 ≤ (7-8*x) := by linarith
    have eq : schur x (1/4) = (59085/4096)*1*(8*x-6)^0*(7-8*x)^6 + (370139/24576)*6*(8*x-6)^1*(7-8*x)^5 + (770807/49152)*15*(8*x-6)^2*(7-8*x)^4 + (533977/32768)*20*(8*x-6)^3*(7-8*x)^3 + (3325159/196608)*15*(8*x-6)^4*(7-8*x)^2 + (6899675/393216)*6*(8*x-6)^5*(7-8*x)^1 + (4774461/262144)*1*(8*x-6)^6*(7-8*x)^0 := by unfold schur; ring
    rw [eq]
    by_cases h : 0 < (8*x-6)
    · positivity
    · have h' : 0 < (7-8*x) := by linarith
      positivity
  · have ha : 0 ≤ (8*x-7) := by linarith
    have hc : 0 ≤ (8-8*x) := by linarith
    have eq : schur x (1/4) = (4774461/262144)*1*(8*x-7)^0*(8-8*x)^6 + (1855927/98304)*6*(8*x-7)^1*(8-8*x)^5 + (160383/8192)*15*(8*x-7)^2*(8-8*x)^4 + (41623/2048)*20*(8*x-7)^3*(8-8*x)^3 + (2705/128)*15*(8*x-7)^4*(8-8*x)^2 + (1057/48)*6*(8*x-7)^5*(8-8*x)^1 + (23)*1*(8*x-7)^6*(8-8*x)^0 := by unfold schur; ring
    rw [eq]
    by_cases h : 0 < (8*x-7)
    · positivity
    · have h' : 0 < (8-8*x) := by linarith
      positivity

theorem schur_positive (x u : ℝ) (hx : 0≤x) (hy : x≤1) (hu : 0≤u) (hv : u≤1/4) :
    0 < schur x u := by
  have h := schur_quarter x hx hy
  have h0 : 0 < schur x 0 := by
    unfold schur
    nlinarith [sq_nonneg (60*x-13)]
  have he : schur x u = (1-4*u)*schur x 0 + (4*u)*schur x (1/4) := by unfold schur; ring
  rw [he]
  by_cases hz : u = 0
  · simpa [hz] using h0
  have h1 : 0 ≤ 1-4*u := by linarith
  have h2 : 0 < u := lt_of_le_of_ne hu (Ne.symm hz)
  positivity

end
end GreenV4
#check GreenV4.profile
#print axioms GreenV4.profile
#check GreenV4.profile_even
#print axioms GreenV4.profile_even
#check GreenV4.profile_pos
#print axioms GreenV4.profile_pos
#check GreenV4.profile_smooth
#print axioms GreenV4.profile_smooth
#check GreenV4.flux_balance
#print axioms GreenV4.flux_balance
#check GreenV4.slope_bound
#print axioms GreenV4.slope_bound
#check GreenV4.simple_factor
#print axioms GreenV4.simple_factor
#check GreenV4.boundary_gap
#print axioms GreenV4.boundary_gap
#check GreenV4.arithmetic_margin
#print axioms GreenV4.arithmetic_margin
#check GreenV4.schur
#print axioms GreenV4.schur
#check GreenV4.schur_quarter
#print axioms GreenV4.schur_quarter
#check GreenV4.schur_positive
#print axioms GreenV4.schur_positive
#check GreenV4.disk_zero
#print axioms GreenV4.disk_zero
#check GreenV4.nonreal_of_perturbation
#print axioms GreenV4.nonreal_of_perturbation
open Lean in
run_cmd do
  let e ← getEnv
  for (n, ci) in e.constants.toList do
    if n.getPrefix == `GreenV4 then
      let deps := (ci.type.getUsedConstants ++ ((ci.value? true).map (·.getUsedConstants)).getD #[]).toList.eraseDups
      logInfo m!"DEPS {n} {deps.filter (fun d => d.getPrefix == `GreenV4)}"
