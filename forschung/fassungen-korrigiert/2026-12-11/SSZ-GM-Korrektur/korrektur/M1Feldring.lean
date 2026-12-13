import korrektur.M1Ringbreite
import korrektur.M1Entfernung
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
namespace SSZ.M1

def collar (u : Space → ℝ) (R : ℝ) :=
  (Ring R).indicator (fun x => R⁻¹ * ‖u x‖)

theorem eventually_in_ball (x : Space) :
    ∀ᶠ n : ℕ in atTop, x ∈ EuBall 0 (n+1) := by
  obtain ⟨m,hm⟩ := exists_nat_gt (Esq (x - 0))
  filter_upwards [eventually_ge_atTop m] with n hn
  have hs : (m:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  change Esq (x-0) < ((n:ℝ)+1)^2
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem ring_six_small {u : Space → ℝ} (hu : MemLp u 6 volume) :
    ∀ᶠ n : ℕ in atTop, (∫ x in Ring (n+1), (u x)^6) ≤ 1 := by
  have hi := integrable_pow_six_of_memLp_six hu
  have h : Tendsto (fun n : ℕ => ∫ x, (Ring (n+1)).indicator (fun z => u z ^ 6) x)
      atTop (𝓝 (∫ _ : Space, (0:ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => u x ^ 6)
      (fun n => hi.aestronglyMeasurable.indicator (ring_measurable _)) hi ?_ ?_
    · intro n
      apply Eventually.of_forall
      intro x
      by_cases hx : x ∈ Ring (n+1)
      · rw [indicator_of_mem hx,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
      · rw [indicator_of_notMem hx,norm_zero]; positivity
    · apply Eventually.of_forall
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_in_ball x] with n hn
      exact (indicator_of_notMem (fun hx : x ∈ Ring (n+1) => hx.2 hn) _).symm
  rw [integral_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds zero_lt_one)] with n hn
  rw [← integral_indicator (ring_measurable _)]
  exact le_of_lt hn

theorem collar_bound {u : Space → ℝ} (hu : MemLp u 6 volume) {R : ℝ} (hr : 1 ≤ R)
    (hs : (∫ x in Ring R, u x^6) ≤ 1) :
    eLpNorm (collar u R) 2 volume ≤ ENNReal.ofReal 132 := by
  have hR : 0 < R := by linarith
  have hi := (integrable_pow_six_of_memLp_six hu).indicator (ring_measurable R)
  have hc : Integrable ((Ring R).indicator (fun _ => 2*(R⁻¹)^3)) :=
    (integrable_indicator_iff (ring_measurable R)).mpr
      (integrableOn_const (measure_Ring_lt_top hR).ne)
  have hm := (hu.aestronglyMeasurable.norm.const_mul R⁻¹).indicator (ring_measurable R)
  have hp (x : Space) : collar u R x ^ 2 ≤ (Ring R).indicator (fun _ => 2*(R⁻¹)^3) x +
      3 * (Ring R).indicator (fun z => u z^6) x := by
    by_cases h : x ∈ Ring R
    · rw [collar,indicator_of_mem h,indicator_of_mem h,indicator_of_mem h,Real.norm_eq_abs,
        mul_pow,sq_abs,← mul_pow]
      have hh := shell_young (inv_nonneg.mpr hR.le) (inv_le_one_of_one_le₀ hr) one_pos (u x)
      linarith only [hh,Even.pow_nonneg (by decide : Even 4) (R⁻¹*u x)]
    · simp [collar,h]
  have hi2 : Integrable (fun x => collar u R x ^ 2) :=
    (hc.add (hi.const_mul 3)).mono_nonneg (hm.pow 2)
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall hp)
  have hle : (∫ x, collar u R x ^ 2) ≤ 132^2 := by
    refine (integral_mono hi2 (hc.add (hi.const_mul 3)) hp).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add hc (hi.const_mul 3),integral_const_mul,
      integral_indicator (ring_measurable R),integral_indicator (ring_measurable R),
      setIntegral_const,smul_eq_mul]
    have hv : volume.real (Ring R)*(2*(R⁻¹)^3) ≤ 128 := by
      apply (mul_le_mul_of_nonneg_right (measureReal_Ring hR) (by positivity : 0 ≤ 2*(R⁻¹)^3)).trans
      exact le_of_eq (by field_simp; norm_num)
    linarith
  have h2 : eLpNorm (collar u R) 2 volume ^ 2 ≤ ENNReal.ofReal 132 ^ 2 := by
    unfold collar; rw [eLpNorm_two_sq_gen hm hi2,← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hle
  have h3 := ENNReal.rpow_le_rpow h2 (by norm_num : (0:ℝ) ≤ 1/2)
  simpa only [← ENNReal.rpow_natCast_mul, show ((2:ℕ):ℝ)*(1/2)=1 by norm_num, ENNReal.rpow_one] using h3

end SSZ.M1
#print axioms SSZ.M1.eventually_in_ball
#print axioms SSZ.M1.ring_six_small
#print axioms SSZ.M1.collar_bound
