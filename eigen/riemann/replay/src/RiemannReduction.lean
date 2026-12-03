module

public import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # The exact nonvanishing target

This is a reduction to Mathlib's `RiemannHypothesis`, not a proof of the
remaining nonvanishing statement. No profile, Green identity or external
RH candidate is assumed or imported.
-/

public section

namespace RiemannReduction

open Complex

private theorem gammaReal_ne_zero {s : ℂ} (hs0 : s ≠ 0)
    (htriv : ¬∃ n : ℕ, s = -2 * (n + 1)) : Gammaℝ s ≠ 0 := by
  intro hg
  obtain ⟨n, hn⟩ := Gammaℝ_eq_zero_iff.mp hg
  cases n with
  | zero => exact hs0 (by simpa using hn)
  | succ n =>
    apply htriv
    refine ⟨n, hn.trans ?_⟩
    rw [Nat.cast_succ]
    ring

/-- Mathlib's RH is equivalent to nonvanishing on `1/2 < re s < 1`,
with no restriction on `im s`. The nonvanishing itself remains open here. -/
theorem rh_iff_right_strip_nonvanishing : RiemannHypothesis ↔
    (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → riemannZeta s ≠ 0) := by
  constructor
  · intro rh s hhalf hlt hz
    have hs1 : s ≠ 1 := by
      rintro rfl
      norm_num at hlt
    have htriv : ¬∃ n : ℕ, s = -2 * (n + 1) := by
      rintro ⟨n, hn⟩
      have hre := congrArg re hn
      simp [mul_re] at hre
      have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    exact (ne_of_gt hhalf) (rh s hz htriv hs1)
  · intro rightStrip s hz htriv hs1
    have rightNonzero (w : ℂ) (hw : (1 / 2 : ℝ) < w.re) : riemannZeta w ≠ 0 := by
      by_cases hw1 : w.re < 1
      · exact rightStrip w hw hw1
      · exact riemannZeta_ne_zero_of_one_le_re (le_of_not_gt hw1)
    rcases lt_trichotomy s.re (1 / 2 : ℝ) with hleft | hline | hright
    · exfalso
      have hs0 : s ≠ 0 := by
        rintro rfl
        norm_num [riemannZeta_zero] at hz
      have hcomp : completedRiemannZeta s = 0 := by
        rw [riemannZeta_def_of_ne_zero hs0] at hz
        exact (div_eq_zero_iff.mp hz).resolve_right (gammaReal_ne_zero hs0 htriv)
      have hmirror : (1 / 2 : ℝ) < (1 - s).re := by
        rw [sub_re, one_re]
        linarith
      apply rightNonzero (1 - s) hmirror
      rw [riemannZeta_def_of_ne_zero (sub_ne_zero.mpr hs1.symm),
        completedRiemannZeta_one_sub, hcomp, zero_div]
    · exact hline
    · exact (rightNonzero s hright hz).elim

end RiemannReduction
