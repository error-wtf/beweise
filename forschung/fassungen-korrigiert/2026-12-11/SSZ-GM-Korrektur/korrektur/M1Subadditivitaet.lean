import korrektur.M1Grenze
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology
noncomputable section
namespace SSZ.M1

theorem uniform_scaling_gap (p : Parameters) {Q e t : ℝ} (hQ : 0 < Q) (ht : 1 < t)
    (hi : SSZPaper.InfimumWitness (quarticFunctional p Q) e) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : QuarticDomain p, quarticFunctional p Q u < e+δ →
      δ ≤ gap p ht Q u := by
  by_contra! h
  choose s hs using fun n : ℕ => h (1/((n:ℝ)+1)) (by positivity)
  have he : Tendsto (fun n => quarticFunctional p Q (s n)) atTop (𝓝 e) := by
    have hu : Tendsto (fun n : ℕ => e+1/((n:ℝ)+1)) atTop (𝓝 e) := by
      simpa using (tendsto_const_nhds (x := e)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun n => hi.1 _) (fun n => (hs n).1.le)
  have hg : Tendsto (fun n => gap p ht Q (s n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat ?_ (fun n => (hs n).2.le)
    intro n
    change 0 ≤ gap p ht Q (s n)
    rw [gap,exact_scaling_gap]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr ht.le)
      (add_nonneg (W2_nonnegative _ _) (W4_nonnegative _ _)))
      (integral_nonneg (defect_nonneg p ht _))
  obtain ⟨b,hb,_,hlt⟩ := quartic_strict_binding p hQ
  rw [SSZPaper.infimum_witness_unique _ b e hb hi] at hlt
  exact (not_le.mpr hlt) (free_threshold p ht s he hg)

theorem quartic_strict_scaling (p : Parameters) {Q e t v : ℝ} (hQ : 0 < Q) (ht : 1 < t)
    (hi : SSZPaper.InfimumWitness (quarticFunctional p Q) e)
    (hv : SSZPaper.InfimumWitness (quarticFunctional p (t*Q)) v) : v < t*e := by
  obtain ⟨δ,hδ,k⟩ := uniform_scaling_gap p hQ ht hi
  obtain ⟨s,_,hs⟩ := quartic_minimizing_sequence p hi
  have hh : v + δ ≤ t*e := by
    apply ge_of_tendsto (hs.const_mul t)
    filter_upwards [hs.eventually (gt_mem_nhds (lt_add_of_pos_right e hδ))] with n hn
    have h := k (s n) hn
    unfold gap at h
    change v + δ ≤ t*quarticFunctional p Q (s n)
    linarith [hv.1 (scaled p ht (s n))]
  linarith

theorem quartic_ratio_drop (p : Parameters) {Q P e v : ℝ} (hQ : 0 < Q) (hP : Q < P)
    (hi : SSZPaper.InfimumWitness (quarticFunctional p Q) e)
    (hv : SSZPaper.InfimumWitness (quarticFunctional p P) v) : v*Q < P*e := by
  have hk : SSZPaper.InfimumWitness (quarticFunctional p (P/Q*Q)) v := by
    rwa [div_mul_cancel₀ _ hQ.ne']
  have h := quartic_strict_scaling p hQ ((one_lt_div hQ).mpr hP) hi hk
  rwa [div_mul_eq_mul_div,lt_div_iff₀ hQ] at h

theorem quartic_strict_subadditivity (p : Parameters) {Q P e f v : ℝ}
    (hQ : 0 < Q) (hP : 0 < P)
    (hi : SSZPaper.InfimumWitness (quarticFunctional p Q) e)
    (hj : SSZPaper.InfimumWitness (quarticFunctional p P) f)
    (hv : SSZPaper.InfimumWitness (quarticFunctional p (Q+P)) v) : v < e+f := by
  have a := quartic_ratio_drop p hQ (lt_add_of_pos_right Q hP) hi hv
  have b := quartic_ratio_drop p hP (lt_add_of_pos_left P hQ) hj hv
  exact lt_of_mul_lt_mul_left (by linarith only [a,b] : (Q+P)*v < (Q+P)*(e+f))
    (by positivity)

theorem quartic_subadditivity_all (p : Parameters) {Q P : ℝ} (hQ : 0 < Q) (hP : 0 < P) :
    ∃ e f v, SSZPaper.InfimumWitness (quarticFunctional p Q) e ∧
      SSZPaper.InfimumWitness (quarticFunctional p P) f ∧
      SSZPaper.InfimumWitness (quarticFunctional p (Q+P)) v ∧ v < e+f := by
  obtain ⟨e,hi,_⟩ := quartic_strict_binding p hQ
  obtain ⟨f,hj,_⟩ := quartic_strict_binding p hP
  obtain ⟨v,hv,_⟩ := quartic_strict_binding p (add_pos hQ hP)
  exact ⟨e,f,v,hi,hj,hv,quartic_strict_subadditivity p hQ hP hi hj hv⟩

end SSZ.M1
#print axioms SSZ.M1.uniform_scaling_gap
#print axioms SSZ.M1.quartic_strict_scaling
#print axioms SSZ.M1.quartic_ratio_drop
#print axioms SSZ.M1.quartic_strict_subadditivity
#print axioms SSZ.M1.quartic_subadditivity_all
