import Mathlib
noncomputable section
namespace SSZ.D053

/-- Eq. 10 with radii expressed in the same unit. -/
def profile (a rc r : ℝ) := 1 - a * Real.exp (-((r/rc)^2))

theorem increasing {a rc : ℝ} (ha : 0 < a) (hc : 0 < rc) :
    StrictMonoOn (profile a rc) (Set.Ici 0) := by
  intro r hr s _ h
  have hn : 0 ≤ r := hr
  have ht := div_lt_div_of_pos_right h hc
  have hq : (r/rc)^2 < (s/rc)^2 := by nlinarith [div_nonneg hn hc.le]
  exact sub_lt_sub_left (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (neg_lt_neg hq)) ha) _

theorem smaller_nearby {a rc r : ℝ} (ha : 0 < a) (hc : 0 < rc) (hr : 0 < r)
    {d : ℝ} (hd : 0 < d) :
    ∃ s : ℝ, 0 < s ∧ |s-r| < d ∧ profile a rc s < profile a rc r := by
  let s := r - min r d / 2
  have hs : 0 < s := by unfold s; linarith [min_le_left r d]
  have lt : s < r := by unfold s; linarith [lt_min hr hd]
  refine ⟨s,hs,?_,increasing ha hc hs.le hr.le lt⟩
  rw [abs_lt]
  unfold s at *
  constructor <;> linarith [min_le_right r d]

theorem envelope {a : ℝ} (ha : 0 < a) (hu : a ≤ 15/100) (rc r : ℝ) :
    17/20 ≤ profile a rc r ∧ profile a rc r < 1 := by
  have h := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg (r/rc)))
  unfold profile
  constructor
  · linarith [mul_le_mul_of_nonneg_left h ha.le]
  · exact sub_lt_self _ (mul_pos ha (Real.exp_pos _))

theorem at_two_pc {a : ℝ} (ha : 0 < a) (hu : a ≤ 15/100) :
    9/10 < profile a (19/10) 2 := by
  unfold profile
  rw [Real.exp_neg,← div_eq_mul_inv]
  have he := Real.add_one_le_exp ((2/(19/10))^2)
  have he' : a / Real.exp ((2/(19/10))^2) < 1/10 := by
    rw [div_lt_iff₀ (Real.exp_pos _)]
    linarith
  linarith

/-- Eq. 14a, radius coordinate in parsecs, output in nominal solar masses.
    pc is metres per parsec, c in m/s, mu the nominal solar mass parameter. -/
def solarMasses (a rc c pc mu : ℝ) :=
  c^2 * pc * (∫ r in (0:ℝ)..(9/2), profile a rc r) / mu

theorem integrated_lower {a : ℝ} (ha : 0 < a) (hu : a ≤ 15/100) (rc : ℝ) :
    153/40 ≤ ∫ r in (0:ℝ)..(9/2), profile a rc r := by
  have hp : Continuous (profile a rc) := by unfold profile; fun_prop
  have h : (∫ _r in (0:ℝ)..(9/2), (17/20:ℝ)) ≤
      ∫ r in (0:ℝ)..(9/2), profile a rc r :=
    intervalIntegral.integral_mono_on (by norm_num)
      (continuous_const.intervalIntegrable _ _) (hp.intervalIntegrable _ _)
      (fun r _ => (envelope ha hu rc r).1)
  rw [intervalIntegral.integral_const,smul_eq_mul] at h
  linarith

theorem mass_mismatch {a c pc mu : ℝ} (ha : 0 < a) (hu : a ≤ 15/100) (rc : ℝ)
    (hc : 299000000 ≤ c) (hp : 30000000000000000 ≤ pc)
    (hm : 0 < mu) (hmu : mu ≤ 133000000000000000000) :
    75000000000000 < solarMasses a rc c pc mu := by
  have hsq : 299000000^2 ≤ c^2 := by nlinarith
  have hprod := mul_le_mul hsq hp (by norm_num) (sq_nonneg _)
  have h := mul_le_mul hprod (integrated_lower ha hu rc) (by norm_num)
    (mul_nonneg (sq_nonneg _) (by linarith))
  rw [solarMasses,lt_div_iff₀ hm]
  linarith only [h,hmu]

/-- Leading expression in Eq. 12 in km/s. -/
def excess (g v : ℝ) := v*(1/g-1)

theorem speed_bound {g v : ℝ} (hg : 17/20 ≤ g) (hv : 0 ≤ v) (hu : v ≤ 11) :
    excess g v ≤ 33/17 := by
  have h : 1/g ≤ 20/17 := by rw [div_le_iff₀ (by linarith : 0 < g)]; linarith
  unfold excess
  nlinarith

theorem required_speed (v : ℝ) : excess (9/10) v = 5 ↔ v = 45 := by
  unfold excess
  constructor <;> intro h <;> linarith

theorem required_factor {g v : ℝ} (hg : 0 < g) (hl : 14 ≤ v) (hu : v ≤ 16)
    (h : excess g (v-5) = 5) : 9/14 ≤ g ∧ g ≤ 11/16 := by
  unfold excess at h
  field_simp at h
  constructor <;> nlinarith [mul_le_mul_of_nonneg_left hl hg.le,mul_le_mul_of_nonneg_left hu hg.le]

theorem kinetic_ratio {g v u : ℝ} (hg : 0 < g) (hv : 0 < v) (hu : 0 ≤ u) :
    u^2 = v^2/g ↔ u = v/Real.sqrt g := by
  have hs := Real.sqrt_pos.mpr hg
  have he : (v/Real.sqrt g)^2 = v^2/g := by rw [div_pow,Real.sq_sqrt hg.le]
  rw [← he]
  exact sq_eq_sq₀ hu (by positivity)

theorem negative_rhs {g c v : ℝ} (hg : 0 < g) (hu : g ≤ 9/10)
    (hc : 299000 ≤ c) (hv : |v| ≤ 16) :
    v^2+2*c^2*(1-1/g) < 0 := by
  have h : 10/9 ≤ 1/g := by rw [le_div_iff₀ hg]; linarith
  have hv' : v^2 ≤ 256 := by nlinarith [(abs_le.mp hv).1,(abs_le.mp hv).2]
  nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg c)]

theorem radio_shift :
    (5:ℝ) - 5*(92/100) = 2/5 ∧ 5/(92/100) - 5 = (10/23:ℝ) ∧
    ∀ f : ℝ, f-f*(92/100) = 1 ↔ f = 25/2 := by
  refine ⟨by norm_num,by norm_num,?_⟩
  intro f
  constructor <;> intro h <;> linarith

theorem figure_scale {s : ℝ} :
    Real.sqrt (10^2+s^2*(1-88/100))-10 = 5 ↔ s^2 = 3125/3 := by
  rw [sub_eq_iff_eq_add,Real.sqrt_eq_iff_eq_sq (by nlinarith [sq_nonneg s]) (by norm_num)]
  constructor <;> intro h <;> linarith

end SSZ.D053
#print axioms SSZ.D053.increasing
#print axioms SSZ.D053.smaller_nearby
#print axioms SSZ.D053.envelope
#print axioms SSZ.D053.at_two_pc
#print axioms SSZ.D053.integrated_lower
#print axioms SSZ.D053.mass_mismatch
#print axioms SSZ.D053.speed_bound
#print axioms SSZ.D053.required_speed
#print axioms SSZ.D053.required_factor
#print axioms SSZ.D053.kinetic_ratio
#print axioms SSZ.D053.negative_rhs
#print axioms SSZ.D053.radio_shift
#print axioms SSZ.D053.figure_scale
