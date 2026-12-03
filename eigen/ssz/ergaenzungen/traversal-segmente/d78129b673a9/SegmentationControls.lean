import SSZSegmentationMeasure
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open MeasureTheory Set intervalIntegral
open scoped BigOperators
namespace SegmentationControls
open SSZSegmentation

/-- The two coordinate maps differ throughout the open parameter interval. -/
theorem geo_lt_lin {a b t : ℝ} (ha : 0 < a) (hab : a < b) (ht : 0 < t) (ht' : t < 1) :
    geo a b t < lin a b t := by
  have hs : 1 - t + t = 1 := sub_add_cancel 1 t
  have hc := strictConvexOn_exp.2 (Set.mem_univ (Real.log a)) (Set.mem_univ (Real.log b))
    (Real.log_lt_log ha hab).ne (sub_pos.mpr ht') ht hs
  simp only [smul_eq_mul, Real.exp_log ha, Real.exp_log (ha.trans hab)] at hc
  have hl : (1-t)*Real.log a + t*Real.log b = Real.log a + (Real.log b-Real.log a)*t := by ring
  have hr : (1-t)*a + t*b = a + (b-a)*t := by ring
  rwa [hl, hr] at hc

/-- The same test function (radius) detects different limits on the same interval. -/
theorem first_moment_strict {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫ t in (0:ℝ)..1, geo a b t) < ∫ t in (0:ℝ)..1, lin a b t := by
  have hg : Continuous (geo a b) := by unfold geo; fun_prop
  have hl : Continuous (lin a b) := by unfold lin; fun_prop
  refine integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
    hg.continuousOn hl.continuousOn ?_ ?_
  · intro t ht
    rcases ht.2.lt_or_eq with h | h
    · exact (geo_lt_lin ha hab ht.1 h).le
    · subst t
      have hlb : Real.log a + (Real.log b - Real.log a) = Real.log b := by ring
      have hbr : a + (b-a) = b := by ring
      simp [geo, lin, hlb, hbr, Real.exp_log (ha.trans hab)]
  · exact ⟨1/2, ⟨by norm_num, by norm_num⟩, geo_lt_lin ha hab (by norm_num) (by norm_num)⟩

/-- On a grid with oriented cells, exact cell contributions for a single fixed integrand
sum to its integral, independently of the grid. This does not use equal masses. -/
theorem fixed_integrand_partition {F : ℝ → ℝ} (hF : Continuous F) (grid : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∫ r in grid i..grid (i+1), F r) = ∫ r in grid 0..grid n, F r :=
  sum_integral_adjacent_intervals (fun i _ => hF.intervalIntegrable (grid i) (grid (i+1)))

/-- Exercise the actual imported formulas: n=1 has a nonzero mass and a genuine difference. -/
example : (7:ℝ) * midpoint (fun _ => 1) 1 = 7 ∧
    geo 3 12 (node 1 0) < lin 3 12 (node 1 0) := by
  refine ⟨mass_preserved 7 1 (by decide), ?_⟩
  apply geo_lt_lin <;> norm_num [node]

end SegmentationControls

#print axioms SegmentationControls.geo_lt_lin
#print axioms SegmentationControls.first_moment_strict
#print axioms SegmentationControls.fixed_integrand_partition
