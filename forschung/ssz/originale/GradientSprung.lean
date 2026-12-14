import Gradient

/-! When M = 0, the equation stated using only the total derivative
admits discontinuous functions even under positivity and a common datum. -/
noncomputable section
namespace SszItem9
open Filter Set Topology

def jump (s : ℝ) : ℝ := if s ≤ 1 then 0 else 1

theorem jump_discontinuous : ¬ ContinuousAt jump 1 := by
  intro hc
  have ht : Tendsto jump (𝓝[>] 1) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 1 < s := hs
    simp [jump,hs'.not_ge]
  have h := tendsto_nhds_unique (hc.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 1))) ht
  simp [jump] at h

theorem jump_deriv (s : ℝ) : deriv jump s = 0 := by
  rcases lt_trichotomy s 1 with h|h|h
  · apply HasDerivAt.deriv
    apply (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with y hy
    exact ite_eq_left (le_of_lt (show y < 1 from hy))
  · subst s
    exact deriv_zero_of_not_differentiableAt (fun hd => jump_discontinuous hd.continuousAt)
  · apply HasDerivAt.deriv
    apply (hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with y hy
    exact ite_eq_right (not_le_of_gt (show 1 < y from hy))

theorem raw_zero_nonunique (p : ℝ) :
    ∃ f g : ℝ → ℝ, (∀ s : ℝ, 0 < s → 0 < 1 + f s ∧ 0 < 1 + g s ∧
        sszt_eq p 0 f s ∧ sszt_eq p 0 g s) ∧ f 1 = g 1 ∧ f 2 ≠ g 2 := by
  refine ⟨jump, fun _ => 0, ?_, by norm_num [jump], by norm_num [jump]⟩
  intro s _
  have hp : 0 < 1 + jump s := by unfold jump; split <;> norm_num
  exact ⟨hp, by norm_num, by simp [sszt_eq, jump_deriv], by simp [sszt_eq]⟩

end SszItem9

#print axioms SszItem9.jump_discontinuous
#print axioms SszItem9.jump_deriv
#print axioms SszItem9.raw_zero_nonunique
