import SagnacFactorization
import CarmenCore.RapidityChart
import UnitCircleLorentz
import EulerPhiTransposition
import ClockRateReconstruction

/-! Positive gerichtete Laufzeiten. Der passive Boost hat Parameter −η.
Nur der erste Satz setzt den stationären Ring voraus. -/
set_option autoImplicit false
open InnerSegmentation Real Matrix
open scoped goldenRatio
namespace CarmenCore.V25.Timing
open UnitCircleLorentz ClockRoute

theorem ring_speed {L c v : ℝ} (hL : 0 < L) (hc : 0 < c) (hv : |v| < c) :
    (Tplus L c v - Tminus L c v) / (Tplus L c v + Tminus L c v) = v / c := by
  have hp : 0 < c - v := by linarith [(abs_lt.mp hv).2]
  have hm : 0 < c + v := by linarith [(abs_lt.mp hv).1]
  unfold Tplus Tminus
  apply (div_eq_div_iff (by positivity) hc.ne').mpr
  field_simp
  ring

variable {p m : ℝ} (hp : 0 < p) (hm : 0 < m)
include hp hm

theorem physical_range : |(p-m)/(p+m)| < 1 := by
  rw [← chart_measured_inverse p m hp hm]
  exact chart_inverse_sublight _ (by positivity)

theorem measured_circle :
    ((p-m)/(p+m))^2 + (2*√(p*m)/(p+m))^2 = 1 := by
  rw [div_pow, div_pow, ← add_div, mul_pow, sq_sqrt (by positivity)]
  apply (div_eq_iff (by positivity)).mpr
  ring

theorem isotropic_ratio :
    exp (((p-m)/(p+m))*chartIsotropic ((p-m)/(p+m))) = √(p/m) := by
  rw [chart_beta_isotropic, ← chart_measured_inverse p m hp hm]
  have h := chart_eta_exp_ratio _ (chart_inverse_sublight (p/m) (by positivity))
  rw [chart_ratio_inverse _ (by positivity), two_mul, exp_add, ← sq] at h
  exact (sqrt_sq (exp_pos _).le).symm.trans (congrArg Real.sqrt h)

theorem ratio_circle (q : ℝ) (hq : q = √(p/m)) :
    (q^2-1)/(q^2+1) = (p-m)/(p+m) ∧ 2*q/(q^2+1) = 2*√(p*m)/(p+m) := by
  rw [hq, sq_sqrt (by positivity)]
  constructor
  · exact chart_measured_inverse p m hp hm
  · have h : √(p/m)*m = √(p*m) := by
      calc
        _ = √(p/m)*√(m^2) := by rw [sqrt_sq hm.le]
        _ = _ := by rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp
    field_simp
    nlinarith

theorem passive_cone (t x : ℝ) :
    lightCone (boostR (-chartEta ((p-m)/(p+m))) *ᵥ ![t,x]) 0 = (√(p/m))⁻¹*(t+x) ∧
    lightCone (boostR (-chartEta ((p-m)/(p+m))) *ᵥ ![t,x]) 1 = √(p/m)*(t-x) := by
  have h := isotropic_ratio hp hm
  rw [chart_beta_isotropic] at h
  rw [boost_lightcone_u, boost_lightcone_w, neg_neg, exp_neg, h]
  exact ⟨rfl,rfl⟩

theorem aberration (x y z : ℝ) (h : x^2+y^2+z^2=1) :
    let d := p+m-x*(p-m)
    0 < d ∧ (((p+m)*x-(p-m))/d)^2 +
      (2*√(p*m)*y/d)^2 + (2*√(p*m)*z/d)^2 = 1 := by
  dsimp only
  have hx : x^2 ≤ 1 := by nlinarith [sq_nonneg y,sq_nonneg z]
  have hd : 0 < p+m-x*(p-m) := by
    have hu : x ≤ 1 := by nlinarith
    have hl : -1 ≤ x := by nlinarith
    rcases eq_or_lt_of_le hu with he | he
    · rw [he]; linarith
    · nlinarith [mul_pos (sub_pos.mpr he) hp, mul_nonneg (show 0 ≤ 1+x by linarith) hm.le]
  refine ⟨hd, ?_⟩
  simp only [div_pow, ← add_div, mul_pow, sq_sqrt (mul_pos hp hm).le]
  apply (div_eq_iff (by positivity)).mpr
  linear_combination 4*p*m*h

theorem flat_clock (c : ℝ) (hc : c ≠ 0) :
    clockRateSq (staticMetric 1 1) c ![c*((p-m)/(p+m)),0,0] =
      (2*√(p*m)/(p+m))^2 := by
  rw [clockRateSq_static]
  simp [Fin.sum_univ_succ, Matrix.one_apply]
  have h := measured_circle hp hm
  field_simp at h ⊢
  nlinarith

theorem clock_factor :
    2*√(p*m)/(p+m) = (gamma ((p-m)/(p+m)))⁻¹ := by
  unfold gamma
  rw [one_div, inv_inv]
  have h := measured_circle hp hm
  rw [show 1-((p-m)/(p+m))^2 = (2*√(p*m)/(p+m))^2 by linarith,
      sqrt_sq (by positivity)]

theorem golden_times (h : √(p/m) = φ) :
    (p-m)/(p+m) = 1 / √5 := by
  have hex := exp_rapidity (physical_range hp hm)
  change exp _ = √(chartRatio ((p-m)/(p+m))) at hex
  rw [← chart_measured_inverse p m hp hm, chart_ratio_inverse _ (by positivity), h] at hex
  have he := congrArg Real.log hex
  rw [Real.log_exp] at he
  rw [← chart_measured_inverse p m hp hm, ← tanh_rapidity (chart_inverse_sublight _ (by positivity)),
      he, tanh_log_goldenRatio]

omit hp hm in
theorem golden_step :
    UnitCircle.shift (π/2) = eulerPhiOp := by
  rw [UnitCircle.shift_quarter, ← pow_one eulerPhiOp, eulerPhi_pow]
  simp [mul_comm]

end CarmenCore.V25.Timing
#print axioms CarmenCore.V25.Timing.ring_speed
#print axioms CarmenCore.V25.Timing.physical_range
#print axioms CarmenCore.V25.Timing.measured_circle
#print axioms CarmenCore.V25.Timing.isotropic_ratio
#print axioms CarmenCore.V25.Timing.ratio_circle
#print axioms CarmenCore.V25.Timing.passive_cone
#print axioms CarmenCore.V25.Timing.aberration
#print axioms CarmenCore.V25.Timing.flat_clock
#print axioms CarmenCore.V25.Timing.golden_step
#print axioms CarmenCore.V25.Timing.clock_factor
#print axioms CarmenCore.V25.Timing.golden_times
