/-
RadialP0.lean — P0 Radial-Schrödinger: exakte Operatoridentität (Einheitlichkeit).

Inhalt (alle Aussagen VOLLSTÄNDIG allgemein, keine Testfunktionen):

  * `map_exp_volume_eq` — der Pushforward des Lebesgue-Maßes unter `Real.exp`
    ist auf `Ioi 0` das Lebesgue-Maß mit Dichte `r ↦ 1/r` (Jacobifaktor der
    Substitution r = eˣ). Das ist der exakte Maß-Kern der RSG-Transformation.
  * `lintegral_exp_pullback` — normerhaltende Pullback-Identität:
      ∫⁻ x : ℝ, (eˣ) · g (eˣ) = ∫⁻ r ∈ Ioi 0, g r        (g : ℝ → ℝ≥0∞ messbar)
    d.h. W(x) = w(eˣ) ist unitär L²((0,∞), dr) → L²(ℝ, eˣ dx).
  * `liouville_isometry` — der Liouville-Faktor e^(x/2):
      ∫⁻ x : ℝ, (e^(x/2) · u (eˣ))² = ∫⁻ r ∈ Ioi 0, (u r)²
    d.h. u(x) = e^(x/2)·w(eˣ) ist unitär L²((0,∞), dr) → L²(ℝ, dx) —
    die flache Operatordarstellung der reduzierten Radialgleichung.

Das reproduziert die normtheoretische Kernidentität der symbolischen Suite
(radial_derivation.py, D2/D4/D5) in voller Allgemeinheit.
-/

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open MeasureTheory Measure Set Real
open scoped ENNReal

noncomputable section
namespace RadialP0

/-- Meßbarkeit der Dichte `r ↦ 1/r` (auf `Ioi 0` über `exp(-log r)`, außerhalb
abgeklappt auf `0`, was `ofReal r⁻¹` dort sowieso ist). -/
private lemma measurable_rho : Measurable fun r : ℝ => ENNReal.ofReal r⁻¹ := by
  have hpsi : Measurable fun r : ℝ =>
      Set.indicator (Set.Ioi (0:ℝ)) (fun t => ENNReal.ofReal (Real.exp (-Real.log t))) r :=
    Measurable.indicator
      (ENNReal.continuous_ofReal.measurable.comp
        (Real.measurable_exp.comp (measurable_neg.comp Real.measurable_log)))
      measurableSet_Ioi
  have hEq : (fun r : ℝ => ENNReal.ofReal r⁻¹)
      = fun r : ℝ => Set.indicator (Set.Ioi (0:ℝ))
          (fun t => ENNReal.ofReal (Real.exp (-Real.log t))) r := by
    funext r
    by_cases hr : 0 < r
    · simp only [Set.indicator, Set.mem_Ioi, hr, ite_true]
      rw [Real.exp_neg, Real.exp_log hr]
    · simp only [Set.indicator, Set.mem_Ioi, hr, ite_false]
      rw [ENNReal.ofReal_eq_zero]
      exact inv_nonpos'.2 (not_lt.mp hr)
  rw [hEq]
  exact hpsi

/-- Der Pushforward des Lebesgue-Maßes unter `Real.exp` trägt auf `Ioi 0`
die Dichte `r ↦ 1/r`:  exp*_λ = (1/r) · λ|_(0,∞). -/
theorem map_exp_volume_eq :
    (volume : Measure ℝ).map Real.exp
      = (volume.restrict (Set.Ioi (0:ℝ))).withDensity (fun r => ENNReal.ofReal r⁻¹) := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply Real.measurable_exp hs]
  have hs' : MeasurableSet (s ∩ Set.Ioi (0:ℝ)) := hs.inter measurableSet_Ioi
  -- Preimage: exp ⁻¹' s = log '' (s ∩ Ioi 0)
  have hpre : Real.exp ⁻¹' s = Real.log '' (s ∩ Set.Ioi (0:ℝ)) := by
    apply Set.ext; intro x
    constructor
    · intro hx
      exact ⟨Real.exp x, ⟨hx, Real.exp_pos x⟩, Real.log_exp x⟩
    · rintro ⟨y, ⟨hys, hy0⟩, hxy⟩
      rw [Set.mem_preimage, show Real.exp x = y from by rw [← hxy, Real.exp_log hy0]]
      exact hys
  -- Jacobifaktor: log ist auf Ioi 0 wachsend mit log' = 1/r
  have hderiv : ∀ r ∈ s ∩ Set.Ioi (0:ℝ),
      HasDerivWithinAt Real.log r⁻¹ (s ∩ Set.Ioi (0:ℝ)) r := fun r hr =>
    (Real.hasDerivAt_log (ne_of_gt hr.2)).hasDerivWithinAt
  have hmono : MonotoneOn Real.log (s ∩ Set.Ioi (0:ℝ)) := fun a ha b hb hab =>
    Real.log_le_log ha.2 hab
  have hvol : volume (Real.log '' (s ∩ Set.Ioi (0:ℝ)))
      = ∫⁻ a in (s ∩ Set.Ioi (0:ℝ)), ENNReal.ofReal a⁻¹ ∂volume := by
    rw [← lintegral_deriv_eq_volume_image_of_monotoneOn hs' hderiv hmono]
  rw [hpre, hvol, MeasureTheory.withDensity_apply (fun r => ENNReal.ofReal r⁻¹) hs,
    Measure.restrict_restrict hs]

/-- Normerhaltende Pullback-Identität:  W(x) = w(eˣ) ist unitär
L²((0,∞), dr) → L²(ℝ, eˣ dx). -/
theorem lintegral_exp_pullback (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) * g (Real.exp x))
      = ∫⁻ r in Set.Ioi (0:ℝ), g r := by
  set F : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal y * g y with hFdef
  have hof : Measurable fun y : ℝ => ENNReal.ofReal y := ENNReal.continuous_ofReal.measurable
  have hFm : Measurable F := hof.mul hg
  -- Schritt 1: als lintegral über den Pushforward
  have h1 : (∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) * g (Real.exp x))
      = ∫⁻ z, F z ∂volume.map Real.exp := by
    rw [← lintegral_map hFm Real.measurable_exp]
  -- Schritt 2: Support des Pushforwards liegt in Ioi 0
  have hsupp : (volume.map Real.exp) (Set.Ioi (0:ℝ))ᶜ = 0 := by
    rw [Measure.map_apply Real.measurable_exp measurableSet_Ioi.compl,
      show Real.exp ⁻¹' (Set.Ioi (0:ℝ))ᶜ = (∅ : Set ℝ) from by
        ext x; simp [Real.exp_pos x], measure_empty]
  -- Schritt 3: Zerlegung in restrict Ioi 0 (+ Rest = 0)
  have h2 : ∫⁻ z, F z ∂volume.map Real.exp
      = ∫⁻ z, F z ∂((volume.map Real.exp).restrict (Set.Ioi (0:ℝ))) := by
    have hdec : (volume.map Real.exp).restrict (Set.Ioi (0:ℝ))
        + (volume.map Real.exp).restrict (Set.Ioi (0:ℝ))ᶜ = volume.map Real.exp :=
      Measure.restrict_add_restrict_compl measurableSet_Ioi
    conv_lhs => rw [← hdec]
    rw [lintegral_add_measure, Measure.restrict_zero_set hsupp,
      lintegral_zero_measure, add_zero]
  -- Schritt 4: Dichte einsetzen
  rw [h1, h2, map_exp_volume_eq]
  rw [setLIntegral_withDensity_eq_setLIntegral_mul (volume.restrict (Set.Ioi (0:ℝ))) measurable_rho hFm
    measurableSet_Ioi]
  -- Schritt 5: punktweise Vereinfachung auf Ioi 0
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun r hr => by
    show ENNReal.ofReal r⁻¹ * (ENNReal.ofReal r * g r) = g r
    rw [← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt (Real.inv_pos.mpr hr)),
      Real.inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one, one_mul])]
  rw [Measure.restrict_restrict measurableSet_Ioi, Set.inter_self]

/-- Die Liouville-Isometrie:  u(x) = e^(x/2) · u₀(eˣ) ist unitär
L²((0,∞), dr) → L²(ℝ, dx). -/
theorem liouville_isometry (u : ℝ → ℝ) (hu : Measurable u) :
    (∫⁻ x : ℝ, ENNReal.ofReal ((Real.exp (x/2) * u (Real.exp x))^2))
      = ∫⁻ r in Set.Ioi (0:ℝ), ENNReal.ofReal ((u r)^2) := by
  have hu2 : Measurable fun r : ℝ => ENNReal.ofReal ((u r)^2) := by
    have hmul : Measurable fun r : ℝ => ENNReal.ofReal (u r * u r) :=
      ENNReal.continuous_ofReal.measurable.comp (hu.mul hu)
    convert hmul using 1
    exact funext fun r => congrArg ENNReal.ofReal (pow_two (u r))
  have hpoint : ∀ x : ℝ,
      ENNReal.ofReal ((Real.exp (x/2) * u (Real.exp x))^2)
        = ENNReal.ofReal (Real.exp x) * ENNReal.ofReal ((u (Real.exp x))^2) := by
    intro x
    rw [← ENNReal.ofReal_mul (le_of_lt (Real.exp_pos x))]
    congr 1
    have hx2 : (Real.exp (x/2))^2 = Real.exp x := by
      rw [pow_two, ← Real.exp_add]; congr 1; ring
    linear_combination (u (Real.exp x))^2 * hx2
  have key := lintegral_exp_pullback (fun r => ENNReal.ofReal ((u r)^2)) hu2
  calc (∫⁻ x : ℝ, ENNReal.ofReal ((Real.exp (x/2) * u (Real.exp x))^2))
      = ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) * ENNReal.ofReal ((u (Real.exp x))^2) :=
        lintegral_congr (fun x => hpoint x)
    _ = ∫⁻ r in Set.Ioi (0:ℝ), ENNReal.ofReal ((u r)^2) := key

end RadialP0
