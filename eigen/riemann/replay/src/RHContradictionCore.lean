import Mathlib
import GreenOrientation

open Filter Set
open scoped Topology

namespace RHContradictionCore

/-- Same-sign seam of the actual candidate gives equality, not cancellation. -/
theorem matched_positive_outward {ML MR EL ER : ℝ → ℝ} {l r : ℝ}
    (hl : ∀ x ≥ 0, EL x = ML x - ML 0) (hr : ∀ x ≥ 0, ER x = MR x - MR 0)
    (hL : Tendsto ML atTop (𝓝 0)) (hR : Tendsto MR atTop (𝓝 0))
    (hEl : Tendsto EL atTop (𝓝 l)) (hEr : Tendsto ER atTop (𝓝 r))
    (hseam : ML 0 = MR 0) (hpos : 0 < r) : l = r ∧ 0 < l+r := by
  have h := GreenOrientation.matched_outward_limits hl hr hL hR hEl hEr hseam
  exact ⟨h, by linarith⟩

theorem monotonicity_alone_insufficient : ∃ M : ℝ → ℝ,
    StrictMonoOn M (Ici 0) ∧ Tendsto M atTop (𝓝 0) ∧ M 0 = -1 := by
  rcases GreenOrientation.positive_sum_counterexample with ⟨M, ρ, h, hlim, hz, _⟩
  refine ⟨M, ?_, hlim, hz⟩
  apply (strictMono_of_deriv_pos (fun x => ?_)).strictMonoOn
  rw [(h x).1.deriv]
  exact (h x).2

end RHContradictionCore

#print axioms RHContradictionCore.matched_positive_outward
#print axioms RHContradictionCore.monotonicity_alone_insufficient
