import CarmenCore.PhysicalLimits

set_option autoImplicit false

open scoped BigOperators

namespace CarmenCore

/- The continuous formula is a positive-base exponential representation of R(θ). -/
noncomputable section

def spiral (R θ : ℝ) : ℝ :=
  R*Real.exp ((2*θ/Real.pi)*Real.log golden)

theorem spiral_zero (R : ℝ) : spiral R 0=R := by
  simp [spiral]

theorem spiral_quarter (R θ : ℝ) : spiral R (θ+Real.pi/2)=golden*spiral R θ := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have h : 2*(θ+Real.pi/2)/Real.pi = 2*θ/Real.pi+1 := by
    field_simp [hpi] <;> ring
  unfold spiral
  rw [h,add_mul,one_mul,Real.exp_add,Real.exp_log golden_pos]
  ring

theorem spiral_full_turn (R θ : ℝ) : spiral R (θ+2*Real.pi)=golden^4*spiral R θ := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have he : 2*(θ+2*Real.pi)/Real.pi=2*θ/Real.pi+4 := by
    field_simp [hpi] <;> ring
  have h4 : Real.exp (4*Real.log golden)=golden^4 := by
    rw [show (4:ℝ)*Real.log golden =
      (Real.log golden+Real.log golden)+(Real.log golden+Real.log golden) by ring]
    simp only [Real.exp_add,Real.exp_log golden_pos]
    ring
  unfold spiral
  rw [he,add_mul,Real.exp_add,h4]
  ring

theorem spiral_discrete (R : ℝ) (n : ℕ) : spiral R (angle n)=growth R n := by
  induction n with
  | zero => simp [angle,spiral,growth]
  | succ n ih =>
    have h : angle (n+1)=angle n+Real.pi/2 := by linarith [quarter_angle n]
    rw [h,spiral_quarter,ih,growth_step]

theorem pi_not_two_golden_under_bound (hpi : Real.pi < (22:ℝ)/7) :
    Real.pi<2*golden := by
  have hs := Real.sqrt_nonneg (5:ℝ)
  have he := Real.sq_sqrt (show (0:ℝ)≤5 by norm_num)
  have hg : (15:ℝ)/7 < Real.sqrt 5 := by
    by_contra hn
    push_neg at hn
    have hh : 0≤((15:ℝ)/7-Real.sqrt 5)*((15:ℝ)/7+Real.sqrt 5) := by
      apply mul_nonneg <;> linarith
    nlinarith
  unfold golden
  linarith

/- The original N=4γk relation is a hypothesis, γ here is SR input. -/
def lorentz (β : ℝ) : ℝ := 1/Real.sqrt (1-β^2)

theorem sublight_radicand (β : ℝ) (h : |β|<1) : 0<1-β^2 := by
  have hl := (abs_lt.mp h).1
  have hu := (abs_lt.mp h).2
  have hh : 0<(1-β)*(1+β) := mul_pos (by linarith) (by linarith)
  nlinarith

theorem lorentz_positive (β : ℝ) (h : |β|<1) : 0<lorentz β := by
  unfold lorentz
  exact div_pos (by norm_num) (Real.sqrt_pos.2 (sublight_radicand β h))

theorem lorentz_square (β : ℝ) (h : |β|<1) :
    lorentz β^2*(1-β^2)=1 := by
  have hs : Real.sqrt (1-β^2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (sublight_radicand β h))
  have he := Real.sq_sqrt (le_of_lt (sublight_radicand β h))
  unfold lorentz
  field_simp [hs] <;> nlinarith

theorem segmentation_product_clock (β k : ℝ) (h : |β|<1) (hk : k≠0) :
    clockRate (4*lorentz β*k)=Real.sqrt (1-β^2)/k := by
  have hs : Real.sqrt (1-β^2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.2 (sublight_radicand β h))
  unfold clockRate lorentz
  field_simp [hs,hk] <;> ring

theorem lorentz_rest : lorentz 0=1 := by norm_num [lorentz]

theorem sagnac_proper_sum (T β : ℝ) (h : |β|<1) :
    (plusTime T β+minusTime T β)*Real.sqrt (1-β^2)=2*T*lorentz β := by
  have hm : 1-β≠0 := by
    have hu := (abs_lt.mp h).2
    exact ne_of_gt (by linarith)
  have hp : 1+β≠0 := by
    have hl := (abs_lt.mp h).1
    exact ne_of_gt (by linarith)
  have hr := sublight_radicand β h
  have hs : Real.sqrt (1-β^2) ≠0 := ne_of_gt (Real.sqrt_pos.2 hr)
  have he := Real.sq_sqrt (le_of_lt hr)
  rw [sagnac_sum T β hm hp]
  unfold lorentz
  field_simp [ne_of_gt hr,hs] <;> linear_combination 2*T*he


theorem phase_only_not_strict_clock (F : ℕ → ℝ) :
    ¬ StrictMono (fun n : ℕ => F (phase n)) := by
  intro h
  have he : phase 4 = phase 0 := by decide
  have hh := h (show (0:ℕ)<4 by decide)
  rw [he] at hh
  exact (lt_irrefl _) hh

theorem pi_lt_two_golden : Real.pi < 2*golden := by
  apply pi_not_two_golden_under_bound
  linarith [Real.pi_lt_3141593]

theorem spiral_log_index (R θ : ℝ) (hR : R≠0) :
    Real.log (spiral R θ / R) = (2*θ/Real.pi)*Real.log golden := by
  unfold spiral
  rw [show R*Real.exp (2*θ/Real.pi*Real.log golden)/R =
    Real.exp (2*θ/Real.pi*Real.log golden) by field_simp [hR]]
  exact Real.log_exp _

theorem geometric_remainder_tends_zero (T β : ℝ) (hb : |β|<1) :
    Filter.Tendsto (fun n : ℕ => T/(1-β)-T*(∑ j ∈ Finset.range n,β^j))
      Filter.atTop (nhds 0) := by
  have hm : 1-β≠0 := by
    have hu := (abs_lt.mp hb).2
    exact ne_of_gt (by linarith)
  have he : (fun n : ℕ => T/(1-β)-T*(∑ j ∈ Finset.range n,β^j)) =
      (fun n : ℕ => T/(1-β)*β^n) := by
    funext n
    rw [geometric_series_limit_error T β n hm]
    ring
  rw [he]
  have h := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hb).const_mul (T/(1-β))
  simpa using h

end

end CarmenCore
