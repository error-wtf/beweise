import RiemannXiKernel
import RHHalfLineGluing
import RHContradictionCore

open MeasureTheory Filter
open scoped Topology

namespace RHXiSeam
open RiemannXiKernel RHHalfLineGluing

/-- The exact separation premise can be tested at the origin. -/
theorem origin_jump (α : ℂ) :
    volterraUminus kernel α 0 - volterraUplus kernel α 0 = xiFourier α := by
  simpa only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, xiFourier] using
    volterra_difference_identity (xi_fourier_kernel α).1 0

/-- Actual Xi-source plus the declared seam traces and outward energy hypotheses.
The conclusion is strict positivity of the sum, not a contradiction. -/
theorem xi_matching_implies_production_equality {α : ℂ} (hz : xiFourier α = 0)
    (p : ℝ → ℝ) (q P : ℝ) {L R EL ER : ℝ → ℝ} {l r : ℝ}
    (hL0 : L 0 = trace q P 0 (volterraUminus kernel α 0) (-momentum p (volterraUminus kernel α) 0))
    (hR0 : R 0 = trace q P 0 (volterraUplus kernel α 0) (momentum p (volterraUplus kernel α) 0))
    (hl : ∀ t ≥ 0, EL t = L t - L 0) (hr : ∀ t ≥ 0, ER t = R t - R 0)
    (hL : Tendsto L atTop (𝓝 0)) (hR : Tendsto R atTop (𝓝 0))
    (hEl : Tendsto EL atTop (𝓝 l)) (hEr : Tendsto ER atTop (𝓝 r))
    (hpos : 0 < r) : l = r ∧ 0 < l+r := by
  have hs := matched_origin_trace p q P (xi_fourier_kernel α).1 hz
  exact RHContradictionCore.matched_positive_outward hl hr hL hR hEl hEr
    (hL0.trans (hs.trans hR0.symm)) hpos

end RHXiSeam

#print axioms RHXiSeam.origin_jump
#print axioms RHXiSeam.xi_matching_implies_production_equality
