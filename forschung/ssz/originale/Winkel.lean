import Mathlib

/-! D035 pp.1–3,6–8,11, D044 §§4,9, D046 and D048.
The fraction of a turn, its angle in radians, and the ratio of successive
radii have different roles. No assumption about a physical horizon is used. -/
noncomputable section
namespace SSZ.Winkel

def quarterPeriod : ℝ := 1 / 4
def quarterAngle : ℝ := quarterPeriod * (2 * Real.pi)
def golden : ℝ := (1 + Real.sqrt 5) / 2
def radialFactor (k : ℝ) : ℝ := Real.exp (k * quarterAngle)

theorem quarter_angle_eq : quarterAngle = Real.pi / 2 := by
  unfold quarterAngle quarterPeriod
  ring

theorem two_quarters_iff (a : ℝ) : 2 * a = Real.pi ↔ a = quarterAngle := by
  rw [quarter_angle_eq]
  constructor <;> intro h <;> linarith

theorem quarter_turn_chain :
    2 * quarterAngle = 2 * (1 / 4) * (2 * Real.pi) ∧
    2 * (1 / 4) * (2 * Real.pi) = (1 / 2) * (2 * Real.pi) ∧
    (1 / 2) * (2 * Real.pi) = Real.pi ∧
    2 * (Real.pi / 4) ≠ Real.pi := by
  rw [quarter_angle_eq]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [Real.pi_pos]

theorem normalized_turns :
    quarterAngle / (2 * Real.pi) = quarterPeriod ∧
    Real.pi / (2 * Real.pi) = 1 / 2 ∧ Real.pi ≠ 1 / 2 := by
  have hp := Real.pi_pos
  unfold quarterAngle
  refine ⟨mul_div_cancel_right₀ _ (by positivity), ?_, ?_⟩
  · field_simp
  · linarith [Real.pi_gt_three]

theorem golden_square : golden ^ 2 = golden + 1 := by
  unfold golden
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]

theorem distinct_scales :
    quarterPeriod < 1 ∧ 1 < quarterAngle ∧ quarterAngle < golden ∧ golden < 2 := by
  rw [quarter_angle_eq]
  unfold quarterPeriod golden
  have h := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)
  have hlo : (11 : ℝ) / 5 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hhi : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith [Real.pi_gt_three, Real.pi_lt_d6]

theorem golden_not_half_turn :
    Real.pi < 2 * golden ∧ 2 * golden < 2 * Real.pi := by
  have hs := distinct_scales
  rw [quarter_angle_eq] at hs
  constructor <;> linarith [Real.pi_gt_three]

/-- At every positive radius, measured in arc lengths, not abstract angles. -/
theorem circumference_iff {r : ℝ} (hr : 0 < r) (s : ℝ) :
    4 * (r * s) = 2 * Real.pi * r ↔ s = quarterAngle := by
  rw [quarter_angle_eq]
  constructor
  · intro h
    apply mul_left_cancel₀ hr.ne'
    linarith
  · intro h
    rw [h]
    ring

theorem golden_arc_excess {r : ℝ} (hr : 0 < r) :
    2 * Real.pi * r < 4 * (r * golden) := by
  linarith [mul_lt_mul_of_pos_right golden_not_half_turn.1 hr]

theorem pentagon_angle : Real.pi = 5 * Real.arccos (golden / 2) := by
  have h : golden / 2 = Real.cos (Real.pi / 5) := by
    rw [Real.cos_pi_div_five]
    unfold golden
    ring
  rw [h, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  ring

/-- Each positive factor occurs for one and only one exponential slope. -/
theorem radial_factor_iff {a : ℝ} (ha : 0 < a) (k : ℝ) :
    radialFactor k = a ↔ k = 2 * Real.log a / Real.pi := by
  unfold radialFactor
  have he : Real.exp (k * quarterAngle) = a ↔ k * quarterAngle = Real.log a := by
    nth_rw 1 [← Real.exp_log ha]
    exact Real.exp_eq_exp
  rw [he, quarter_angle_eq, eq_div_iff Real.pi_pos.ne']
  constructor <;> intro h <;> linarith

theorem golden_gt_one : 1 < golden :=
  distinct_scales.2.1.trans distinct_scales.2.2.1

theorem golden_radial_step :
    radialFactor (2 * Real.log golden / Real.pi) = golden ∧ radialFactor 0 = 1 := by
  refine ⟨(radial_factor_iff (lt_trans zero_lt_one golden_gt_one) _).2 rfl, ?_⟩
  simp [radialFactor]

/-- n = 1 already contradicts the integer-multiple claim. -/
theorem segmentation_not_always_integral :
    ¬ ∀ n : ℕ, ∃ m : ℕ, 4 * golden ^ n = 4 * (m : ℝ) := by
  intro h
  obtain ⟨m, hm⟩ := h 1
  rw [pow_one] at hm
  have h1 : (1 : ℝ) < m := by linarith [golden_gt_one]
  have h2 : (m : ℝ) < 2 := by linarith [distinct_scales.2.2.2]
  norm_cast at h1 h2
  omega

theorem log_index_segmentation {r R : ℝ} (hr : 0 < r) (hR : 0 < R) :
    4 * golden ^ (Real.log (R / r) / Real.log golden) = 4 * (R / r) := by
  have hg : 0 < golden := lt_trans zero_lt_one golden_gt_one
  rw [Real.rpow_def_of_pos hg, mul_div_cancel₀ _ (Real.log_pos golden_gt_one).ne',
    Real.exp_log (div_pos hR hr)]

def segmentCount (f t : ℝ) : ℝ := 2 * Real.pi * f * t / quarterAngle

theorem segment_rate_period {f : ℝ} (hf : 0 < f) :
    segmentCount f 1 = 4 * f ∧ segmentCount f (1 / f) = 4 ∧
    (segmentCount f (1 / f) = 4 * f ↔ f = 1) := by
  have hp := Real.pi_pos
  have h (t : ℝ) : segmentCount f t = 4 * f * t := by
    unfold segmentCount
    rw [quarter_angle_eq]
    field_simp
    ring
  have ht : segmentCount f (1 / f) = 4 := by rw [h]; field_simp
  rw [ht, h 1, mul_one]
  exact ⟨rfl, rfl, by constructor <;> intro hh <;> linarith⟩

theorem wavelength_from_rate {c f : ℝ} (hc : 0 < c) (hf : 0 < f) :
    4 * c / segmentCount f 1 = c / f ∧ c / (4 * c / segmentCount f 1) =
      segmentCount f 1 / 4 := by
  rw [(segment_rate_period hf).1]
  constructor <;> field_simp

/-- D048 p.5 also writes 2π = φ + φ, which fails for both readings. -/
theorem full_turn_not_two_steps :
    quarterAngle + quarterAngle < 2 * Real.pi ∧ golden + golden < 2 * Real.pi := by
  rw [quarter_angle_eq]
  constructor <;> linarith [Real.pi_pos, golden_not_half_turn.2]

/-- D048 p.14 inverts the circumference relation. -/
theorem circumference_inversion {r : ℝ} (hr : 0 < r) :
    (2 * Real.pi * r) / (2 * Real.pi) = r ∧
    (2 * Real.pi / (2 * Real.pi * r) = r ↔ r = 1) := by
  have hp := Real.pi_pos
  constructor
  · field_simp
  · rw [div_eq_iff (by positivity)]
    constructor
    · intro h
      have hh : 1 = r ^ 2 := by
        apply mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity)
        linarith
      nlinarith
    · intro h
      rw [h]
      ring

/-- D046 p.8 with the printed positive exponent. -/
theorem segment_bound {s L : ℝ} (hs : 0 < s) (hL : 0 < L) (n : ℕ) :
    golden ^ n * s ≤ L ↔ (n : ℝ) ≤ Real.log (L / s) / Real.log golden := by
  have hg : 0 < golden := lt_trans zero_lt_one golden_gt_one
  rw [← le_div_iff₀ hs, ← Real.log_le_log_iff (pow_pos hg n) (div_pos hL hs),
    Real.log_pow, le_div_iff₀ (Real.log_pos golden_gt_one)]

theorem arbitrary_threshold {L : ℝ} (hL : 0 < L) (m : ℕ) :
    ∃ s : ℝ, 0 < s ∧ ∀ n : ℕ, golden ^ n * s ≤ L ↔ n ≤ m := by
  have hg : 0 < golden := lt_trans zero_lt_one golden_gt_one
  refine ⟨L / golden ^ m, by positivity, fun n => ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ (by positivity), mul_comm L,
    mul_le_mul_iff_left₀ hL, pow_le_pow_iff_right₀ golden_gt_one]

open Filter Topology

theorem spiral_zero_limits :
    Tendsto (fun k : ℝ => Real.sqrt (1 + k ^ 2) / k) (𝓝[>] 0) atTop ∧
    Tendsto (fun k : ℝ => Real.sqrt (1 + k ^ 2) / k) (𝓝[<] 0) atBot := by
  have h : Tendsto (fun k : ℝ => Real.sqrt (1 + k ^ 2)) (𝓝 0) (𝓝 1) := by
    have hc : Continuous (fun k : ℝ => Real.sqrt (1 + k ^ 2)) := by fun_prop
    simpa using hc.tendsto 0
  simp only [div_eq_mul_inv]
  exact ⟨(h.mono_left nhdsWithin_le_nhds).pos_mul_atTop zero_lt_one tendsto_inv_nhdsGT_zero,
    (h.mono_left nhdsWithin_le_nhds).pos_mul_atBot zero_lt_one tendsto_inv_nhdsLT_zero⟩

theorem shrinking_limit {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Tendsto (fun n : ℕ => b * Real.exp (-a * n)) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop ha)
  simpa only [Function.comp_def, neg_mul, mul_zero] using h.const_mul b

theorem false_shrinking_limits {a : ℝ} (ha : 0 < a) (r₀ : ℝ) :
    (¬ Tendsto (fun n : ℕ => r₀ * Real.exp (-a * n)) atTop (𝓝 1)) ∧
    (¬ Tendsto (fun n : ℕ => 4 * golden * Real.exp (-a * n)) atTop (𝓝 Real.pi)) := by
  exact ⟨fun h => zero_ne_one (tendsto_nhds_unique (shrinking_limit ha r₀) h),
    fun h => Real.pi_pos.ne (tendsto_nhds_unique (shrinking_limit ha (4 * golden)) h)⟩

/-- D035 p.3, where both expressions are printed next to an increasing trend. -/
theorem wavelength_and_radius_decrease {c N M : ℝ} (hc : 0 < c) (hN : 0 < N) (hNM : N < M) :
    (4 * c / N) / 2 = 2 * c / N ∧
    4 * c / M < 4 * c / N ∧ 2 * c / M < 2 * c / N := by
  refine ⟨by ring, ?_, ?_⟩ <;> exact div_lt_div_of_pos_left (by positivity) hN hNM

/-- D044 §5 p.10 reverses both fractions on the second observation. -/
theorem reciprocal_observations {fA fB NA NB : ℝ} (ha : 0 < fA) (hb : 0 < fB)
    (hA : 0 < NA) (hB : 0 < NB) :
    fB / fA = NA / NB ↔ fA / fB = NB / NA := by
  rw [div_eq_div_iff ha.ne' hB.ne', div_eq_div_iff hb.ne' hA.ne']
  constructor <;> intro h <;> linarith

theorem reciprocal_realization {NA NB : ℝ} (hA : 0 < NA) (hB : 0 < NB) :
    ∃ fA fB : ℝ, 0 < fA ∧ 0 < fB ∧ fB / fA = NA / NB ∧ fA / fB = NB / NA ∧
      (fA < fB ↔ NB < NA) := by
  exact ⟨NB, NA, hB, hA, rfl, rfl, Iff.rfl⟩

theorem grover_iterations_not_always_natural :
    ¬ ∀ N : ℕ, 0 < N → ∃ m : ℕ, (m : ℝ) = 4 / Real.pi * Real.sqrt N := by
  intro h
  obtain ⟨m, hm⟩ := h 1 (by decide)
  rw [Nat.cast_one, Real.sqrt_one, mul_one] at hm
  have hlo : (1 : ℝ) < m := by
    rw [hm, lt_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_d6]
  have hhi : (m : ℝ) < 2 := by
    rw [hm, div_lt_iff₀ Real.pi_pos]
    linarith [Real.pi_gt_three]
  norm_cast at hlo hhi
  omega

/-- D046 p.3, taking the signed radial difference D exactly as printed. -/
theorem signed_spiral_ratio {r k : ℝ} (hr : 0 < r) (hk : k ≠ 0) :
    r * (Real.exp (k * Real.pi) - 1) ≠ 0 ∧
    (Real.sqrt (1 + k ^ 2) * r * ((Real.exp (k * Real.pi) - 1) / k)) /
      (r * (Real.exp (k * Real.pi) - 1)) = Real.sqrt (1 + k ^ 2) / k := by
  have h : Real.exp (k * Real.pi) - 1 ≠ 0 := by
    rw [sub_ne_zero, Ne, Real.exp_eq_one_iff]
    exact mul_ne_zero hk Real.pi_pos.ne'
  exact ⟨mul_ne_zero hr.ne' h, by field_simp⟩

end SSZ.Winkel
#print axioms SSZ.Winkel.quarter_angle_eq
#print axioms SSZ.Winkel.two_quarters_iff
#print axioms SSZ.Winkel.quarter_turn_chain
#print axioms SSZ.Winkel.normalized_turns
#print axioms SSZ.Winkel.golden_square
#print axioms SSZ.Winkel.distinct_scales
#print axioms SSZ.Winkel.golden_not_half_turn
#print axioms SSZ.Winkel.circumference_iff
#print axioms SSZ.Winkel.golden_arc_excess
#print axioms SSZ.Winkel.pentagon_angle
#print axioms SSZ.Winkel.radial_factor_iff
#print axioms SSZ.Winkel.golden_gt_one
#print axioms SSZ.Winkel.golden_radial_step
#print axioms SSZ.Winkel.segmentation_not_always_integral
#print axioms SSZ.Winkel.log_index_segmentation
#print axioms SSZ.Winkel.segment_rate_period
#print axioms SSZ.Winkel.wavelength_from_rate
#print axioms SSZ.Winkel.full_turn_not_two_steps
#print axioms SSZ.Winkel.circumference_inversion
#print axioms SSZ.Winkel.segment_bound
#print axioms SSZ.Winkel.arbitrary_threshold
#print axioms SSZ.Winkel.spiral_zero_limits
#print axioms SSZ.Winkel.shrinking_limit
#print axioms SSZ.Winkel.false_shrinking_limits
#print axioms SSZ.Winkel.wavelength_and_radius_decrease
#print axioms SSZ.Winkel.reciprocal_observations
#print axioms SSZ.Winkel.reciprocal_realization
#print axioms SSZ.Winkel.grover_iterations_not_always_natural
#print axioms SSZ.Winkel.signed_spiral_ratio
