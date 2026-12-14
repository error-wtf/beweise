import Nebelprofil
noncomputable section
namespace SSZ.D053
open Filter MeasureTheory Topology

/-- D053 eq. 5, unsigned integral on a truncated interval. -/
def core (a rc t R : ℝ) :=
  ∫ x in t..R, (1 - profile a rc x) / x^2

theorem core_lower {a rc t R : ℝ} (ha : 0 < a) (hc : 0 < rc) (ht : 0 < t) (h : t ≤ R) :
    (1 - profile a rc R) * (t⁻¹ - R⁻¹) ≤ core a rc t R := by
  let c := 1 - profile a rc R
  have hn : ∀ x ∈ Set.uIcc t R, x ≠ 0 := by
    rw [Set.uIcc_of_le h]
    exact fun x hx => (ht.trans_le hx.1).ne'
  have hi : IntervalIntegrable (fun x => c / x^2) volume t R :=
    (continuousOn_const.div (continuousOn_id.pow 2) fun x hx => pow_ne_zero _ (hn x hx)).intervalIntegrable
  have hp : Continuous (profile a rc) := by unfold profile; fun_prop
  have hj : IntervalIntegrable (fun x => (1-profile a rc x) / x^2) volume t R :=
    ((continuousOn_const.sub hp.continuousOn).div (continuousOn_id.pow 2)
      fun x hx => pow_ne_zero _ (hn x hx)).intervalIntegrable
  have he : (∫ x in t..R, c / x^2) = -c * R⁻¹ - -c * t⁻¹ := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => -c*x⁻¹) _ hi
    intro x hx
    simpa [div_eq_mul_inv] using (hasDerivAt_inv (hn x hx)).const_mul (-c)
  have hl := intervalIntegral.integral_mono_on h hi hj (fun x hx =>
    div_le_div_of_nonneg_right
      (sub_le_sub_left ((increasing ha hc).monotoneOn (ht.le.trans hx.1)
        (ht.le.trans h) hx.2) 1) (sq_nonneg x))
  rw [he] at hl
  change c * (t⁻¹ - R⁻¹) ≤ _
  unfold core
  exact le_trans (by apply le_of_eq; ring) hl

theorem core_diverges {a rc R : ℝ} (ha : 0 < a) (hc : 0 < rc) (hr : 0 < R) :
    Tendsto (fun t => core a rc t R) (𝓝[>] 0) atTop := by
  have hp : 0 < 1 - profile a rc R := by
    unfold profile
    rw [sub_sub_cancel]
    positivity
  apply tendsto_atTop.2
  intro b
  have h := (tendsto_inv_nhdsGT_zero.const_mul_atTop hp).eventually
    (eventually_ge_atTop (b + (1 - profile a rc R) * R⁻¹))
  filter_upwards [Ioc_mem_nhdsGT hr, h] with t ht hb
  apply le_trans _ (core_lower ha hc ht.1 ht.2)
  linarith

end SSZ.D053
#print axioms SSZ.D053.core_lower
#print axioms SSZ.D053.core_diverges
