import SSZAnalyticTargets
import SSZEnergyBridges

/-! T02 Kontrolle: Typtest der geplanten Aussagen und Hilfslemma-Namen.
    Diese Datei ist kein Beweisversuch und zaehlt nicht. -/

set_option autoImplicit false

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace T02Kontrolle
open SSZPaper.Analytic

-- Zieldefinition, wortlich
#check (SSZPaper.Analytic.UnboundedGravityCollapseTarget : SSZPaper.Analytic.Parameters → Prop)

-- Geplante Aussage T02A
#check fun (p : Parameters) (Q : ℝ) (hQ : 0 < Q) (u : GravityDomain p) =>
  gravity_energy_strict_positive p Q hQ u.1.1 u.1.2 u.2

-- Geplante Aussage T02B
#check fun (p : Parameters) (Q : ℝ) (_hQ : 0 < Q)
    (_hw : SSZPaper.InfimumWitness (gravityFunctional p Q) 0)
    (_u : GravityDomain p)
    (_hu : SSZPaper.GlobalMinimum (gravityFunctional p Q) _u) =>
  False

-- Hilfslemma-Namen
#check @MeasureTheory.integral_mono_ae
#check @MeasureTheory.Integrable.const_mul
#check @MeasureTheory.Integrable.div_const
#check @MeasureTheory.Integrable.add
#check @Real.exp_mul
#check @SSZPaper.minimizer_attains_infimum
#check @SSZPaper.collapse_no_global_minimum
#check @SSZPaper.Analytic.collapse_target_from_profiles
#check @SSZPaper.Analytic.gravity_energy_lower_of_lapse
#check @SSZPaper.Analytic.concrete_potential_upper
#check @SSZPaper.Analytic.matterT_nonnegative
#check @SSZPaper.Analytic.W2_nonnegative
#check @SSZPaper.Analytic.density_nonnegative
#check @SSZPaper.Analytic.mstar_positive

-- AM-GM-Kern: (w*t - 1)^2 ≥ 0 und t,w > 0 liefern w ≤ t*w^2 + 1/t
example (t w : ℝ) (ht : 0 < t) (hw : 0 < w) : w ≤ t*w^2 + 1/t := by
  have h1 : 0 ≤ w*t := mul_nonneg hw.le ht.le
  have hsq : (w*t - 1)^2 = t*t*w^2 - 2*w*t + 1 := by ring
  have h4 : 0 ≤ t*t*w^2 - 2*w*t + 1 := by rw [← hsq]; exact sq_nonneg _
  have h5 : w*t ≤ t*t*w^2 + 1 := by linarith
  have h9 : w ≤ (t*t*w^2 + 1)/t := by
    apply (le_div_iff₀ ht).2
    exact h5
  have h10 : (t*t*w^2 + 1)/t = t*w^2 + 1/t := by
    field_simp [ht.ne']
  rw [h10] at h9
  exact h9

-- exp(-4y) = (exp(-2y))^2
example (y : ℝ) : Real.exp (-4*y) = (Real.exp (-2*y))^2 := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

-- (exp(-y))^4 ≥ D^4 aus exp(-y) ≥ D (zweimal Quadrieren, Muster aus SSZEnergyBridges)
example (y D : ℝ) (hD : 0 < D) (h : D ≤ Real.exp (-y)) :
    D^4 ≤ Real.exp (-4*y) := by
  have e1 : (Real.exp (-y))^2 = Real.exp (-2*y) := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  have e2 : (Real.exp (-2*y))^2 = Real.exp (-4*y) := by
    rw [pow_two, ← Real.exp_add]; congr 1; ring
  have p1 : D^2 ≤ (Real.exp (-y))^2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ Real.exp (-y) + D by linarith [Real.exp_pos (-y)])]
  rw [e1] at p1
  have p2 : D^4 ≤ (Real.exp (-2*y))^2 := by
    have hp : 0 ≤ D^2 := sq_nonneg D
    nlinarith [mul_nonneg (sub_nonneg.mpr p1)
      (show 0 ≤ Real.exp (-2*y) + D^2 by linarith [Real.exp_pos (-2*y)])]
  rw [e2] at p2
  exact p2

end T02Kontrolle
