module

public import ThetaMellinExchange
public import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Entire continuation of the half-plane theta Mellin transform

The regularized completed zeta from Mathlib supplies the entire extension.
Uniqueness concerns the function already certified on `1 < Re s`; it does
not prove that the original Mellin integral converges outside that domain.
-/

@[expose] public section

namespace ThetaXiContinuation

open Complex Filter Set ThetaMellinExchange
open scoped Topology

/-- One half of the usual entire Riemann ξ, with the poles removed explicitly. -/
noncomputable def mellinExtension (s : ℂ) : ℂ :=
  (s * (s - 1) * completedRiemannZeta₀ s + 1) / 4

/-- The apparent poles at zero and one are absent in the entire expression. -/
theorem mellinExtension_entire : Differentiable ℂ mellinExtension := by
  have h : Differentiable ℂ (fun s : ℂ => s * (s - 1)) :=
    differentiable_id.mul (differentiable_id.sub (differentiable_const (c := (1 : ℂ))))
  exact ((h.mul differentiable_completedZeta₀).add (differentiable_const (c := (1 : ℂ)))).div_const 4

@[simp] theorem mellinExtension_zero : mellinExtension 0 = 1 / 4 := by
  simp [mellinExtension]

@[simp] theorem mellinExtension_one : mellinExtension 1 = 1 / 4 := by
  simp [mellinExtension]

/-- Functional equation for the entire continuation, including the removable points. -/
theorem mellinExtension_one_sub (s : ℂ) : mellinExtension (1 - s) = mellinExtension s := by
  unfold mellinExtension
  rw [completedRiemannZeta₀_one_sub]
  ring

/-- Agreement with the ordinary completed-zeta formula away from the poles. -/
theorem mellinExtension_eq_completed (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    mellinExtension s = s * (s - 1) / 4 * completedRiemannZeta s := by
  have hs : 1 - s ≠ 0 := sub_ne_zero.mpr h1.symm
  rw [mellinExtension, completedRiemannZeta_eq]
  field_simp
  ring

/-- Rearrange the Archimedean factor only on a domain where it is nonzero. -/
theorem mellinExtension_eq_zeta (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    mellinExtension s = s * (s - 1) / 4 * Gammaℝ s * riemannZeta s := by
  have hs : s ≠ 0 := by
    intro he
    simp [he] at h0
  have hg := Gammaℝ_ne_zero_of_re_pos h0
  have hc : Gammaℝ s * (completedRiemannZeta s / Gammaℝ s) = completedRiemannZeta s := by
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hg]
  rw [mellinExtension_eq_completed s hs h1, riemannZeta_def_of_ne_zero hs,
    mul_assoc, hc]

/-- Existence and value of the literal integral still have the half-plane hypothesis. -/
theorem thetaSeries_hasMellin_extension (s : ℂ) (hs : 1 < s.re) :
    HasMellin thetaSeries s (mellinExtension s) := by
  have h1 : s ≠ 1 := by
    intro he
    simp [he] at hs
  rw [mellinExtension_eq_zeta s (zero_lt_one.trans hs) h1, Gammaℝ_def, neg_div, ← mul_assoc]
  exact thetaSeries_hasMellin s hs

/-- Uniqueness of an entire function representing the certified half-plane values. -/
theorem existsUnique_entire_mellin_extension : ∃! F : ℂ → ℂ, Differentiable ℂ F ∧
    ∀ s : ℂ, 1 < s.re → HasMellin thetaSeries s (F s) := by
  refine ⟨mellinExtension, ⟨mellinExtension_entire, thetaSeries_hasMellin_extension⟩, ?_⟩
  intro F hF
  have hnear : ∀ᶠ s in 𝓝 (2 : ℂ), 1 < s.re :=
    (isOpen_lt continuous_const continuous_re).mem_nhds (show 1 < (2 : ℂ).re by norm_num)
  have heq : F =ᶠ[𝓝 (2 : ℂ)] mellinExtension := hnear.mono fun s hs =>
    ((hF.2 s hs).2).symm.trans (thetaSeries_hasMellin_extension s hs).2
  exact (analyticOnNhd_univ_iff_differentiable.mpr hF.1).eq_of_eventuallyEq
    (analyticOnNhd_univ_iff_differentiable.mpr mellinExtension_entire) heq

/-- A zero-correspondence statement, not a nonvanishing result, on the open strip. -/
theorem mellinExtension_zero_iff_zeta (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) :
    mellinExtension s = 0 ↔ riemannZeta s = 0 := by
  have hs0 : s ≠ 0 := by intro he; simp [he] at h0
  have hs1 : s ≠ 1 := by intro he; simp [he] at h1
  have hs : s * (s - 1) / 4 * Gammaℝ s ≠ 0 :=
    mul_ne_zero (div_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) (by norm_num))
      (Gammaℝ_ne_zero_of_re_pos h0)
  rw [mellinExtension_eq_zeta s h0 hs1, mul_eq_zero, or_iff_right hs]

/-- A check at a nonzero value detects a factor of two. -/
theorem mellinExtension_two : mellinExtension (2 : ℂ) = (Real.pi : ℂ) / 12 :=
  ((thetaSeries_hasMellin_extension 2 (by norm_num)).2).symm.trans thetaSeries_hasMellin_two.2

#print axioms mellinExtension_entire
#print axioms mellinExtension_one_sub
#print axioms thetaSeries_hasMellin_extension
#print axioms existsUnique_entire_mellin_extension
#print axioms mellinExtension_zero_iff_zeta
#print axioms mellinExtension_two

end ThetaXiContinuation
