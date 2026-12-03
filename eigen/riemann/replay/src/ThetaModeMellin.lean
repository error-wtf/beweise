module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # One derivative-theta term in the Mellin integral

The source term uses `c = π n²` and powers `t^(9/2)` and `t^(5/2)`.
Absorb `t^(-1/2)` into the profile so that Mathlib's Mellin weight
`t^(s-1)` pairs with the integer powers `4` and `2`. The result is for
one term of the unfolded series; it does not exchange the series with
the integral or identify the full transform on the critical strip.
-/

@[expose] public section

namespace ThetaModeMellin

open Complex

noncomputable def negExp (t : ℝ) : ℂ := (Real.exp (-t) : ℂ)

noncomputable def gaussian (c t : ℝ) : ℂ := negExp (c * t ^ (2 : ℝ))

noncomputable def weightedGaussian (c : ℝ) (a : ℂ) (t : ℝ) : ℂ :=
  (t : ℂ) ^ a • gaussian c t

/-- One source term after multiplying the profile by `t^(-1/2)`. -/
noncomputable def thetaMode (c t : ℝ) : ℂ :=
  (2 * (c : ℂ)^2) • weightedGaussian c 4 t - (3 * (c : ℂ)) • weightedGaussian c 2 t

private theorem negExp_hasMellin {s : ℂ} (hs : 0 < s.re) : HasMellin negExp s (Gamma s) := by
  constructor
  · simpa only [MellinConvergent, negExp, smul_eq_mul, mul_comm] using GammaIntegral_convergent hs
  · rw [Gamma_eq_integral hs, GammaIntegral_eq_mellin]
    rfl

private theorem gaussian_hasMellin {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (gaussian c) s ((c : ℂ) ^ (-(s / 2)) * Gamma (s / 2) / 2) := by
  have hs' : 0 < (s / 2).re := by
    rw [div_ofNat_re]
    exact div_pos hs (by norm_num)
  have hg := negExp_hasMellin hs'
  constructor
  · exact (MellinConvergent.comp_rpow (a := 2) (by norm_num)).2
      ((MellinConvergent.comp_mul_left hc).2 hg.1)
  · change mellin (fun t : ℝ => (fun y : ℝ => negExp (c * y)) (t ^ (2 : ℝ))) s = _
    rw [mellin_comp_rpow (fun y : ℝ => negExp (c * y)) s (2 : ℝ),
      mellin_comp_mul_left negExp _ hc]
    have heq : ((1 : ℂ) / 2) * ((c : ℂ) ^ (-(s / 2)) * Gamma (s / 2)) =
        (c : ℂ) ^ (-(s / 2)) * Gamma (s / 2) / 2 := by
      field_simp
    have hprod : ∀ z : ℂ, ((2 : ℝ)⁻¹ • ((c : ℂ) ^ (-(s / 2)) • z)) =
        (c : ℂ) ^ (-(s / 2)) * z / 2 := by
      intro z
      simp only [Complex.real_smul, smul_eq_mul]
      field_simp
      norm_num
    have habs : |(2 : ℝ)| = 2 := abs_of_pos (show (0 : ℝ) < 2 by norm_num)
    rw [habs, ← hg.2]
    exact hprod _

private theorem weightedGaussian_hasMellin {c : ℝ} (hc : 0 < c) {s a : ℂ}
    (hs : 0 < (s + a).re) : HasMellin (weightedGaussian c a) s
      ((c : ℂ) ^ (-((s + a) / 2)) * Gamma ((s + a) / 2) / 2) := by
  have hg := gaussian_hasMellin hc hs
  exact ⟨MellinConvergent.cpow_smul.mpr hg.1, (mellin_cpow_smul (gaussian c) s a).trans hg.2⟩

/-- Convergence and exact Mellin value for a single derivative-theta mode. -/
theorem thetaMode_hasMellin {c : ℝ} (hc : 0 < c) {s : ℂ} (hs : 0 < s.re) :
    HasMellin (thetaMode c) s (s * (s - 1) / 4 * (c : ℂ) ^ (-(s / 2)) * Gamma (s / 2)) := by
  have hs₂ : 0 < (s + (2 : ℂ)).re := by norm_num [add_re]; linarith
  have hs₄ : 0 < (s + (4 : ℂ)).re := by norm_num [add_re]; linarith
  have h₂ := weightedGaussian_hasMellin hc hs₂
  have h₄ := weightedGaussian_hasMellin hc hs₄
  let a : ℂ := 2 * (c : ℂ)^2
  let b : ℂ := 3 * (c : ℂ)
  have f := hasMellin_const_smul h₄.1 a
  have g := hasMellin_const_smul h₂.1 b
  have h := hasMellin_sub f.1 g.1
  refine ⟨h.1, ?_⟩
  change mellin (fun t => a • weightedGaussian c 4 t - b • weightedGaussian c 2 t) s = _
  rw [h.2, f.2, g.2, h₄.2, h₂.2]
  simp only [a, b, smul_eq_mul]
  let z : ℂ := s / 2
  have hz : 0 < z.re := by
    dsimp only [z]
    rw [div_ofNat_re]
    exact div_pos hs (by norm_num)
  have hz₀ : z ≠ 0 := by
    intro he
    simp [he] at hz
  have hz₁ : z + 1 ≠ 0 := by
    intro he
    have hr := congrArg re he
    simp at hr
    linarith
  have hc₀ : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  rw [show (s + 4) / 2 = z + 1 + 1 by dsimp [z]; ring,
    show (s + 2) / 2 = z + 1 by dsimp [z]; ring,
    Gamma_add_one (z + 1) hz₁, Gamma_add_one z hz₀]
  have hp (w : ℂ) : (c : ℂ) ^ (-(w + 1)) = (c : ℂ) ^ (-w) * (c : ℂ)⁻¹ := by
    rw [neg_add, cpow_add _ _ hc₀, cpow_neg_one]
  rw [hp (z + 1), hp z]
  dsimp only [z]
  field_simp
  ring

end ThetaModeMellin
