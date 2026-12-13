import korrektur.M1Gewinn
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology
noncomputable section
namespace SSZ.M1

def gap (p : Parameters) {t : ℝ} (ht : 1 < t) (Q : ℝ) (u : QuarticDomain p) :=
  t * quarticFunctional p Q u - quarticFunctional p (t*Q) (scaled p ht u)

theorem gap_limits (p : Parameters) {t Q : ℝ} (ht : 1 < t) (s : ℕ → QuarticDomain p)
    (h : Tendsto (fun n => gap p ht Q (s n)) atTop (𝓝 0)) :
    Tendsto (fun n => W2 p (s n).1.2 + W4 p (s n).1.2) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x, defectDensity p t (s n) x) atTop (𝓝 0) := by
  have hw (n : ℕ) := add_nonneg (W2_nonnegative p (s n).1.2) (W4_nonnegative p (s n).1.2)
  have hi (n : ℕ) : 0 ≤ ∫ x, defectDensity p t (s n) x :=
    integral_nonneg (defect_nonneg p ht _)
  have ht1 := sub_pos.mpr ht
  constructor
  · have hh : Tendsto (fun n => gap p ht Q (s n)/(t-1)) atTop (𝓝 0) := by
      simpa using h.div_const (t-1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh hw ?_
    intro n
    rw [le_div_iff₀ ht1,mul_comm,gap,exact_scaling_gap]
    exact le_add_of_nonneg_right (hi n)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h hi ?_
    intro n
    change _ ≤ gap p ht Q (s n)
    rw [gap,exact_scaling_gap]
    exact le_add_of_nonneg_left (mul_nonneg ht1.le (hw n))

theorem gain_vanishes (p : Parameters) {t Q e : ℝ} (ht : 1 < t) (s : ℕ → QuarticDomain p)
    (he : Tendsto (fun n => quarticFunctional p Q (s n)) atTop (𝓝 e))
    (h : Tendsto (fun n => gap p ht Q (s n)) atTop (𝓝 0)) :
    (∀ᶠ n in atTop, Integrable (gain p (s n))) ∧
    Tendsto (fun n => ∫ x, gain p (s n) x) atTop (𝓝 0) := by
  obtain ⟨hw,hi⟩ := gap_limits p ht s h
  obtain ⟨δ,hδ,k⟩ := small_lapse p (le_refl (1/4)) (by norm_num)
  obtain ⟨B,hB,hb⟩ := density_cube_bound p (show 0 ≤ |e|+1 by positivity)
  have aux (R : ℝ) (hR : 0 < R) : ∀ᶠ n in atTop, Integrable (gain p (s n)) ∧
      (∫ x, gain p (s n) x) ≤ coeff p t R * (∫ x, defectDensity p t (s n) x) +
        16*p.lam/R^2*B := by
    filter_upwards [hw.eventually (gt_mem_nhds hδ),
      he.eventually (gt_mem_nhds (show e < |e|+1 by linarith [le_abs_self e]))] with n hn hE
    have hy := k (s n) hn
    obtain ⟨a,b⟩ := hb Q (s n) (le_of_lt hE) (hy.mono fun _ hx => hx.2)
    obtain ⟨c,d⟩ := integrated_gain p ht hR (s n) (hy.mono fun _ hx => hx.1) a
    have := p.lamPos
    exact ⟨c,d.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left b (by positivity)))⟩
  refine ⟨(aux 1 one_pos).mono fun _ hn => hn.1,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    exact Eventually.of_forall fun n => ha.trans_le (integral_nonneg (gain_nn p _))
  · intro a ha
    have := p.lamPos
    let R := 1+16*p.lam*B/a
    have hr : 1 < R := by unfold R; exact lt_add_of_pos_right _ (by positivity)
    have hR : 0 < R := by linarith
    have hh : 16*p.lam/R^2*B < a := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      have hh : 16*p.lam*B/a < R^2 := by unfold R at *; nlinarith
      rw [div_lt_iff₀ ha] at hh
      linarith
    have hc := (hi.const_mul (coeff p t R)).add_const (16*p.lam/R^2*B)
    rw [mul_zero,zero_add] at hc
    filter_upwards [aux R hR,hc.eventually (gt_mem_nhds hh)] with n hn hlt
    exact hn.2.trans_lt hlt

theorem free_threshold (p : Parameters) {t Q e : ℝ} (ht : 1 < t) (s : ℕ → QuarticDomain p)
    (he : Tendsto (fun n => quarticFunctional p Q (s n)) atTop (𝓝 e))
    (h : Tendsto (fun n => gap p ht Q (s n)) atTop (𝓝 0)) : p.m*Q ≤ e := by
  obtain ⟨hi,hg⟩ := gain_vanishes p ht s he h
  have hw := (gap_limits p ht s h).1
  have lim : Tendsto (fun d : ℝ => p.m*d*Q) (𝓝[<] 1) (𝓝 (p.m*Q)) := by
    simpa using ((tendsto_nhdsWithin_of_tendsto_nhds
      (s := Iio (1:ℝ)) (tendsto_id : Tendsto id (𝓝 (1:ℝ)) (𝓝 1))).const_mul p.m).mul_const Q
  apply le_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (lt_mem_nhds (show (1:ℝ)/4 < 1 by norm_num))] with d hd hd0
  have hd4 : 1/4 ≤ d := le_of_lt hd0
  obtain ⟨δ,hδ,k⟩ := small_lapse p hd4 hd
  have hh := he.add hg
  rw [add_zero] at hh
  apply ge_of_tendsto hh
  filter_upwards [hi,hw.eventually (gt_mem_nhds hδ)] with n hn hw0
  exact gain_lower p Q (by linarith : 0 < d) (s n) ((k _ hw0).mono fun _ hx => hx.1) hn

end SSZ.M1
#print axioms SSZ.M1.gap_limits
#print axioms SSZ.M1.gain_vanishes
#print axioms SSZ.M1.free_threshold
