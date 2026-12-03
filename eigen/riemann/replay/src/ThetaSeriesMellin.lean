module

public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.MellinTransform
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import ThetaModeMellin

/-! # Absolute summability of the theta-mode Mellin values

The derivative-theta source expands over modes `c = π n²`. For the full
series one needs the values of the previous module to form a summable
family. This module proves exactly that, with the half-plane hypothesis
`1 < Re s` carried in the statement, and nothing more: the exchange of
the series with the Mellin integral and any identification with `ζ(s)`
remain separate steps.

Alpöge-lesson applied: formulate the analytic prerequisite as an explicit
type (`Summable`), keep the conclusion exact, and do not smuggle the
boundary `Re s = 1` into the claim.
-/

@[expose] public section

namespace ThetaSeriesMellin

open Complex ThetaModeMellin

/-- Mellin value of one theta mode with profile parameter `c`, exactly the
value asserted by `ThetaModeMellin.thetaMode_hasMellin`. -/
noncomputable def thetaModeMellinValue (s : ℂ) (c : ℝ) : ℂ :=
  s * (s - 1) / 4 * (c : ℂ) ^ (-(s / 2)) * Gamma (s / 2)

/-- Every mode value is the kernel-proven Mellin value of an actual profile. -/
theorem hasMellin_thetaModeMellinValue {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (thetaMode c) s (thetaModeMellinValue s c) :=
  thetaMode_hasMellin hc hs

/-- The mode values along `c = π (n+1)²` form an absolutely summable series
for `1 < Re s`. The `+1` shift avoids the singular slot `c = 0` at `n = 0`;
dropping finitely many summands does not affect summability. -/
theorem thetaModeMellinValue_series_summable (s : ℂ) (hs : 1 < s.re) :
    Summable (fun n : ℕ => thetaModeMellinValue s (Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2))) := by
  have hpos : ∀ n : ℕ, 0 < Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2) := by intro n; positivity
  have hre : (-(s / 2) : ℂ).re = -(s.re) / 2 := by
    rw [neg_re, div_ofNat_re]
    ring
  have hexp : ((2 : ℕ) : ℝ) * (-(s.re) / 2) = -(s.re) := by norm_num; ring
  have hnormeq : ∀ n : ℕ,
      ‖thetaModeMellinValue s (Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2))‖ =
        (‖s * (s - 1) / 4‖ * ‖Gamma (s / 2)‖ * Real.pi ^ (-(s.re) / 2)) *
          (1 / (((n + 1 : ℕ) : ℝ) ^ s.re)) := by
    intro n
    rw [thetaModeMellinValue, norm_mul, norm_mul,
      norm_cpow_eq_rpow_re_of_pos (hpos n), hre, ← Real.rpow_natCast,
      Real.mul_rpow (le_of_lt Real.pi_pos) (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ) ^ ((2 : ℕ) : ℝ)),
      ← Real.rpow_mul (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ)) ((2 : ℕ) : ℝ) (-(s.re) / 2),
      hexp,
      Real.rpow_neg (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ)), inv_eq_one_div]
    ring
  have hanchortail : Summable (fun n : ℕ => 1 / ((n : ℝ) ^ s.re)) :=
    (Real.summable_one_div_nat_rpow).mpr hs
  have hshift : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) ^ s.re)) :=
    (summable_nat_add_iff 1).mpr hanchortail
  have hscaled : Summable (fun n : ℕ =>
      (‖s * (s - 1) / 4‖ * ‖Gamma (s / 2)‖ * Real.pi ^ (-(s.re) / 2)) *
        (1 / (((n + 1 : ℕ) : ℝ) ^ s.re))) :=
    Summable.mul_left _ hshift
  rw [← summable_norm_iff, funext fun n => hnormeq n]
  exact hscaled

#print axioms thetaModeMellinValue_series_summable
#print axioms hasMellin_thetaModeMellinValue

end ThetaSeriesMellin
