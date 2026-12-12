import korrektur.M1FeldSobolev
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology ENNReal NNReal ContDiff
noncomputable section
namespace SSZ.M1

theorem field_six_bound (f : SegmentProfile) {B : ℝ} (hb : 132 ≤ B)
    (hg : ∀ i, (∫ x, (f.grad i x)^2) ≤ B) :
    (∫ x, (f.y x)^6) ≤ (sobBound B ^ 6).toReal := by
  have aux (n : ℕ) : ∃ k : ℕ, n ≤ k ∧ eLpNorm (fieldH f n (k+1)) 6 volume ≤ sobBound B := by
    have hu : MemLp (smoothAt n f.y) 6 volume :=
      (memLp_six_moll (kern_smooth n) (kern_compact n)
      (kern n).nonneg_normed (kern n).integral_normed f.yL6).1
    obtain ⟨k,hk,h⟩ := ((eventually_ge_atTop n).and (ring_six_small hu)).exists
    exact ⟨k,hk,fieldH_L6 f (by linarith) hb hg n _ (by positivity)
      (collar_bound hu (by simp) h)⟩
  choose k hk hkn using aux
  let K (i : ℕ) := Metric.closedBall (0 : Space) (i:ℝ)
  have hm (i : ℕ) : MeasurableSet (K i) := Metric.isClosed_closedBall.measurableSet
  have hi := integrable_pow_six_of_memLp_six f.yL6
  have hmono : Monotone K := fun _ _ hab => Metric.closedBall_subset_closedBall (by exact_mod_cast hab)
  have hU : (⋃ i, K i) = univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨i,hi1⟩ := exists_nat_gt ‖x‖
    exact mem_iUnion.mpr ⟨i,Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hi1.le)⟩
  have lim := tendsto_setIntegral_of_monotone hm hmono hi.integrableOn
  rw [hU,setIntegral_univ] at lim
  apply le_of_tendsto lim
  apply Eventually.of_forall
  intro i
  have hK : ∀ x ∈ K i, ‖x‖ ≤ (i:ℝ) := by
    intro x hx
    simpa [K,Metric.mem_closedBall] using hx
  obtain ⟨ns,hns,H⟩ := (tendstoInMeasure_moll_restrict f.yL6 hK (hm i)).exists_seq_tendsto_ae
  let u := fun n => fieldH f (ns n) (k (ns n)+1)
  have hu : ∀ᵐ x ∂(volume.restrict (K i)), Tendsto (fun n => u n x) atTop (𝓝 (f.y x)) := by
    filter_upwards [H] with x hx
    apply hx.congr'
    filter_upwards [(tendsto_atTop_mono hk tendsto_id |>.comp hns.tendsto_atTop).eventually
      (eventually_in_ball x)] with n hn
    unfold u fieldH
    change x ∈ EuBall 0 (k (ns n)+1) at hn
    rw [Pi.mul_apply,cut_eq_one_of_le (by positivity) (le_of_lt hn),one_mul]
    rfl
  let F := fun (n : ℕ) (x : Space) => ENNReal.ofReal ((u n x)^6)
  have hc (n : ℕ) : Continuous (u n) := (fieldH_C1 f _ _).continuous
  have fin : sobBound B ^ 6 ≠ ⊤ := ENNReal.pow_ne_top (sobBound_finite B)
  apply (ENNReal.ofReal_le_iff_le_toReal fin).mp
  rw [ofReal_integral_eq_lintegral_ofReal hi.integrableOn
    (Eventually.of_forall fun x => Even.pow_nonneg (by decide : Even 6) _)]
  calc
    _ = ∫⁻ x in K i, liminf (fun n => F n x) atTop := by
      apply lintegral_congr_ae
      filter_upwards [hu] with x hx
      exact (ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hx.pow 6)).liminf_eq.symm
    _ ≤ liminf (fun n => ∫⁻ x in K i, F n x) atTop := lintegral_liminf_le
      (fun n => (ENNReal.continuous_ofReal.comp ((hc n).pow 6)).measurable)
    _ ≤ _ := by
      refine liminf_le_of_frequently_le ?_
      apply Eventually.frequently
      filter_upwards with n
      apply (setLIntegral_le_lintegral (K i) (F n)).trans
      unfold F
      rw [← lpSix_identity (hc n).aestronglyMeasurable]
      exact pow_le_pow_left' (hkn (ns n)) _

end SSZ.M1
#print axioms SSZ.M1.field_six_bound
