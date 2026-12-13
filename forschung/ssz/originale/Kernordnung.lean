import Kernpotential

/-! D053, equations 5 and 10. Comparison for the potential kernel on the
positive half-axis. No profile value or regularity at zero is presumed. -/
noncomputable section
namespace SSZ.D053
open Real MeasureTheory Set Filter Topology

def kernel (g : ℝ → ℝ) (x : ℝ) := (1 - g x) / x^2

variable {g : ℝ → ℝ} {C p t R : ℝ}

theorem finite_core (hR : 0 < R) (hp : 1 < p)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioc 0 R)))
    (h : ∀ x ∈ Ioc 0 R, 0 ≤ 1 - g x ∧ 1 - g x ≤ C * x ^ p) :
    IntervalIntegrable (kernel g) volume 0 R := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
  have hi : IntervalIntegrable (fun x : ℝ => x ^ (p-2)) volume 0 R :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] at hi
  refine (hi.const_mul C).mono' ?_ ?_
  · unfold kernel
    exact (aestronglyMeasurable_const.sub hg).div₀ (show AEStronglyMeasurable (fun x : ℝ => x^2) (volume.restrict (Ioc 0 R)) from (continuous_id.pow 2).aestronglyMeasurable)
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, kernel, abs_of_nonneg (div_nonneg (h x hx).1 (sq_nonneg _))]
    have he : x ^ (p-2) = x ^ p / x ^ 2 := by
      simpa only [Nat.cast_ofNat] using Real.rpow_sub_natCast hx.1.ne' p 2
    rw [he, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (h x hx).2 (sq_nonneg _)

theorem power_compare (ht : 0 < t) (hR : t ≤ R)
    (hi : IntervalIntegrable (kernel g) volume t R)
    (h : ∀ x ∈ Ioc 0 R, C * x ^ p ≤ 1 - g x) :
    C * (∫ x in t..R, x ^ (p-2)) ≤ ∫ x in t..R, kernel g x := by
  have hn : (0:ℝ) ∉ uIcc t R := by
    rw [uIcc_of_le hR]
    exact fun hx => ht.not_ge hx.1
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hR
    ((intervalIntegral.intervalIntegrable_rpow (Or.inr hn)).const_mul _) hi ?_
  intro x hx
  have hx0 := ht.trans_le hx.1
  have he : x ^ (p-2) = x ^ p / x ^ 2 := by
    simpa only [Nat.cast_ofNat] using Real.rpow_sub_natCast hx0.ne' p 2
  rw [he, ← mul_div_assoc, kernel]
  exact div_le_div_of_nonneg_right (h x ⟨hx0, hx.2⟩) (sq_nonneg _)

theorem log_lower (ht : 0 < t) (hR : t ≤ R)
    (hi : IntervalIntegrable (kernel g) volume t R)
    (h : ∀ x ∈ Ioc 0 R, C*x ≤ 1 - g x) :
    C * (log R - log t) ≤ ∫ x in t..R, kernel g x := by
  have hn : (0:ℝ) ∉ uIcc t R := by
    rw [uIcc_of_le hR]
    exact fun hx => ht.not_ge hx.1
  have H := power_compare (p:=1) (C:=C) ht hR hi (by simpa using h)
  rw [show (1:ℝ)-2 = -1 by norm_num] at H
  simp only [Real.rpow_neg_one] at H
  rwa [integral_inv hn, Real.log_div (ht.trans_le hR).ne' ht.ne'] at H

theorem power_lower (ht : 0 < t) (hR : t ≤ R) (hp : p < 1)
    (hi : IntervalIntegrable (kernel g) volume t R)
    (h : ∀ x ∈ Ioc 0 R, C*x^p ≤ 1 - g x) :
    C * ((t^(p-1) - R^(p-1))/(1-p)) ≤ ∫ x in t..R, kernel g x := by
  have hn : (0:ℝ) ∉ uIcc t R := by
    rw [uIcc_of_le hR]
    exact fun hx => ht.not_ge hx.1
  have H := power_compare ht hR hi h
  rw [integral_rpow (Or.inr ⟨by linarith,hn⟩), show p-2+1 = p-1 by ring] at H
  rwa [show (t^(p-1) - R^(p-1))/(1-p) = (R^(p-1)-t^(p-1))/(p-1) by
    rw [← neg_div_neg_eq]; ring_nf]

theorem log_divergence (hc : 0 < C) (hR : 0 < R)
    (hi : ∀ t ∈ Ioc 0 R, IntervalIntegrable (kernel g) volume t R)
    (h : ∀ x ∈ Ioc 0 R, C*x ≤ 1 - g x) :
    Tendsto (fun t => ∫ x in t..R, kernel g x) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [Ioc_mem_nhdsGT hR,
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (log R - b/C))] with t ht hb
  refine le_trans ?_ (log_lower ht.1 ht.2 (hi t ht) h)
  rw [mul_comm, ← div_le_iff₀ hc]
  linarith

theorem power_divergence (hc : 0 < C) (hR : 0 < R) (hp : p < 1)
    (hi : ∀ t ∈ Ioc 0 R, IntervalIntegrable (kernel g) volume t R)
    (h : ∀ x ∈ Ioc 0 R, C*x^p ≤ 1 - g x) :
    Tendsto (fun t => ∫ x in t..R, kernel g x) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro b
  have hn := tendsto_rpow_neg_nhdsGT_zero (show p-1 < 0 by linarith)
  filter_upwards [Ioc_mem_nhdsGT hR,
    hn.eventually (eventually_ge_atTop (b/C * (1-p) + R^(p-1)))] with t ht hb
  refine le_trans ?_ (power_lower ht.1 ht.2 hp (hi t ht) h)
  rw [mul_comm, ← div_le_iff₀ hc, le_div_iff₀ (sub_pos.mpr hp)]
  linarith

theorem infinite_core (hc : 0 < C) (hR : 0 < R) (hp : p ≤ 1)
    (h : ∀ x ∈ Ioc 0 R, C*x^p ≤ 1 - g x) :
    ¬ IntervalIntegrable (kernel g) volume 0 R := by
  intro hfin
  have hi : ∀ t ∈ Ioc 0 R, IntervalIntegrable (kernel g) volume t R := by
    intro t ht
    apply hfin.mono_set
    rw [uIcc_of_le ht.2, uIcc_of_le hR.le]
    exact Icc_subset_Icc ht.1.le le_rfl
  have hd : Tendsto (fun t => ∫ x in t..R, kernel g x) (𝓝[>] 0) atTop := by
    rcases hp.eq_or_lt with he|hl
    · subst p
      simp only [Real.rpow_one] at h
      exact log_divergence hc hR hi h
    · exact power_divergence hc hR hl hi h
  obtain ⟨t,ht,ht'⟩ := ((eventually_mem_set.mpr (Ioc_mem_nhdsGT hR)).and
    (hd.eventually (eventually_gt_atTop (∫ x in (0:ℝ)..R, kernel g x)))).exists
  have hn : 0 ≤ᵐ[volume.restrict (Ioc 0 R)] kernel g := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact div_nonneg ((mul_nonneg hc.le (Real.rpow_nonneg hx.1.le p)).trans (h x hx))
      (sq_nonneg _)
  exact ht'.not_ge (intervalIntegral.integral_mono_interval ht.1.le ht.2 le_rfl hn hfin)

theorem exact_threshold {B : ℝ} (hc : 0 < C) (hR : 0 < R)
    (hg : AEStronglyMeasurable g (volume.restrict (Ioc 0 R)))
    (h : ∀ x ∈ Ioc 0 R, C*x^p ≤ 1 - g x ∧ 1 - g x ≤ B*x^p) :
    IntervalIntegrable (kernel g) volume 0 R ↔ 1 < p := by
  constructor
  · intro hi
    exact lt_of_not_ge (fun hp => infinite_core hc hR hp (fun x hx => (h x hx).1) hi)
  · intro hp
    exact finite_core (C:=B) hR hp hg fun x hx =>
      ⟨(mul_nonneg hc.le (Real.rpow_nonneg hx.1.le p)).trans (h x hx).1, (h x hx).2⟩

theorem original_not_integrable (ha : 0 < C) (ht : 0 < t) (hR : 0 < R) :
    ¬ IntervalIntegrable (kernel (profile C t)) volume 0 R := by
  have hc : 0 < 1 - profile C t R := by
    unfold profile
    rw [sub_sub_cancel]
    positivity
  apply infinite_core hc hR (show (0:ℝ) ≤ 1 by norm_num)
  intro x hx
  rw [Real.rpow_zero, mul_one]
  exact sub_le_sub_left ((increasing ha ht).monotoneOn hx.1.le hR.le hx.2) 1

/-- At fixed positive scale and nonnegative amplitude, a regular central
    integral forces the trivial profile in the family printed in eq. 10. -/
theorem original_finite_iff (ha : 0 ≤ C) (ht : 0 < t) (hR : 0 < R) :
    IntervalIntegrable (kernel (profile C t)) volume 0 R ↔ C = 0 := by
  constructor
  · intro h
    exact ha.eq_or_lt.resolve_right (fun hc => original_not_integrable hc ht hR h) |>.symm
  · intro h
    subst C
    rw [show kernel (profile 0 t) = fun _ => 0 by ext x; simp [kernel,profile]]
    exact intervalIntegrable_const

end SSZ.D053
#print axioms SSZ.D053.finite_core
#print axioms SSZ.D053.power_compare
#print axioms SSZ.D053.log_lower
#print axioms SSZ.D053.power_lower
#print axioms SSZ.D053.log_divergence
#print axioms SSZ.D053.power_divergence
#print axioms SSZ.D053.infinite_core
#print axioms SSZ.D053.exact_threshold
#print axioms SSZ.D053.original_not_integrable
#print axioms SSZ.D053.original_finite_iff
