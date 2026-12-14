import korrektur.M1Feldschluss
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology
noncomputable section
namespace SSZ.M1

theorem minimizing_uniform_of_gradient (p : Parameters) :
    ∃ Q₀ > 0, ∀ Q : ℝ, 0 < Q → Q < Q₀ → ∀ e : ℝ, ∀ s : ℕ → QuarticDomain p,
    MinimizingSequence (quarticFunctional p Q) e s →
    ∀ z : QuarticDomain p, SSZPaper.GlobalMinimum (quarticFunctional p Q) z →
    ∀ a : ℕ → Space, Tendsto (fun n => fieldDistanceSq (s n).1.2 z.1.2 (a n)) atTop (𝓝 0) →
    FieldUniformConvergence (fun n => (s n).1.2) z.1.2 a := by
  obtain ⟨q,hq,H⟩ := small_charge_fourth p
  refine ⟨q,hq,?_⟩
  intro Q hQ hQq e s hs z hz a ha
  have hc : MinimizingSequence (quarticFunctional p Q) (quarticFunctional p Q z)
      (fun _ => z) :=
    ⟨⟨hz,fun ε he => ⟨z,lt_add_of_pos_right _ he⟩⟩,tendsto_const_nhds⟩
  obtain ⟨M,hM⟩ := H Q hQ hQq _ _ hc
  obtain ⟨N,hN⟩ := H Q hQ hQq _ _ hs
  exact uniform_of_gradient_sq _ _ _ _ (hM M le_rfl).2.1
    (eventually_atTop.2 ⟨N,fun n hn => (hN n hn).2⟩) ha

theorem matter_distance_nonneg (f g : MatterProfile) (a : Space) :
    0 ≤ matterDistanceSq f g a := by
  unfold matterDistanceSq
  exact add_nonneg (integral_nonneg fun _ => by positivity)
    (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => by positivity)

theorem field_distance_nonneg (y z : SegmentProfile) (a : Space) :
    0 ≤ fieldDistanceSq y z a := by
  exact integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The remaining norm-convergence problem. No claim that minimizers exist. -/
def NormCompactness (p : Parameters) : Prop :=
  ∃ Q0 > 0, ∀ Q, 0 < Q → Q < Q0 → ∀ e : ℝ,
    ∀ seq : ℕ → QuarticDomain p,
    MinimizingSequence (quarticFunctional p Q) e seq →
    ∃ (u : QuarticDomain p) (index : ℕ → ℕ) (shift : ℕ → Space),
      StrictMono index ∧ SSZPaper.GlobalMinimum (quarticFunctional p Q) u ∧
      Tendsto (fun n =>
        matterDistanceSq (seq (index n)).1.1 u.1.1 (shift n) +
        fieldDistanceSq (seq (index n)).1.2 u.1.2 (shift n) +
        fieldDistanceFourth (seq (index n)).1.2 u.1.2 (shift n))
        atTop (𝓝 0)

theorem compactness_iff_norm (p : Parameters) :
    QuarticCompactnessTarget p ↔ NormCompactness p := by
  constructor
  · rintro ⟨q,hq,H⟩
    refine ⟨q,hq,?_⟩
    intro Q hQ hQq e s hs
    obtain ⟨u,i,a,hi,hu,ht,_⟩ := H Q hQ hQq e s hs
    exact ⟨u,i,a,hi,hu,ht⟩
  · rintro ⟨q,hq,H⟩
    obtain ⟨q',hq',K⟩ := minimizing_uniform_of_gradient p
    refine ⟨min q q',lt_min hq hq',?_⟩
    intro Q hQ hQq e s hs
    obtain ⟨u,i,a,hi,hu,ht⟩ := H Q hQ (lt_min_iff.mp hQq).1 e s hs
    have hsub : MinimizingSequence (quarticFunctional p Q) e (fun n => s (i n)) :=
      ⟨hs.1,hs.2.comp hi.tendsto_atTop⟩
    refine ⟨u,i,a,hi,hu,ht,K Q hQ (lt_min_iff.mp hQq).2 e _ hsub u hu a ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
      (fun n => field_distance_nonneg _ _ _) ?_
    intro n
    exact (le_add_of_nonneg_left (matter_distance_nonneg _ _ _)).trans
      (le_add_of_nonneg_right (show 0 ≤ fieldDistanceFourth _ _ _ from
        integral_nonneg fun _ => sq_nonneg _))
end SSZ.M1
#print axioms SSZ.M1.minimizing_uniform_of_gradient
#print axioms SSZ.M1.matter_distance_nonneg
#print axioms SSZ.M1.field_distance_nonneg
#print axioms SSZ.M1.compactness_iff_norm
