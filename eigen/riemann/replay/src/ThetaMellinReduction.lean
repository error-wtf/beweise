module

public import RiemannReduction
public import ThetaMellinXi
import Mathlib.Tactic.NormNum

/-! # The nonvanishing target for the literal theta Mellin integral

The identification with the entire extension transports the zero correspondence
on the open critical strip. The existing Mathlib RH reduction then makes the
remaining nonvanishing obligation explicit; this module supplies no such proof.
-/

public section

namespace ThetaMellinReduction

open ThetaMellinExchange ThetaMellinXi ThetaXiContinuation

/-- The literal integral and ζ have the same zeros in the open critical strip. -/
theorem thetaSeries_mellin_zero_iff_zeta (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) :
    mellin thetaSeries s = 0 ↔ riemannZeta s = 0 := by
  rw [thetaSeries_mellin_eq_extension]
  exact mellinExtension_zero_iff_zeta s h0 h1

/-- RH is equivalent to nonvanishing of the literal integral in the right strip,
with no cutoff on the imaginary part. -/
theorem rh_iff_theta_mellin_nonvanishing : RiemannHypothesis ↔
    (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → mellin thetaSeries s ≠ 0) := by
  rw [RiemannReduction.rh_iff_right_strip_nonvanishing]
  have point (s : ℂ) (h : (1 / 2 : ℝ) < s.re) (h1 : s.re < 1) :
      mellin thetaSeries s ≠ 0 ↔ riemannZeta s ≠ 0 :=
    not_congr (thetaSeries_mellin_zero_iff_zeta s ((by norm_num : (0 : ℝ) < 1 / 2).trans h) h1)
  exact ⟨fun nz s h h1 => (point s h h1).mpr (nz s h h1),
    fun nz s h h1 => (point s h h1).mp (nz s h h1)⟩

end ThetaMellinReduction
