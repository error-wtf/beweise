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

/-- Meßbarkeit der Dichte `r ↦ 1/r` als reellwertige Funktion (inv ist auf
`ℝ` nicht global stetig; über `exp(−log r)` auf `Ioi 0` und Abklappen auf `≤ 0`). -/
private lemma measurable_rho : Measurable fun r : ℝ => ENNReal.ofReal r⁻¹ := by
  have hψ : (fun r : ℝ => ENNReal.ofReal r⁻¹)
      = fun r => if r ∈ Set.Ioi (0:ℝ) then ENNReal.ofReal (Real.exp (−Real.log r))
                 else ENNReal.ofReal (0:ℝ) := by
    funext r
    by_cases hr : 0 < r
    · simp only [if_pos hr]
      rw [Real.exp_neg, Real.exp_log hr]
    · simp only [if_neg hr]
      rw [ENNReal.ofReal_eq_zero]
      rcases lt_or_eq_of_le (le_of_lt (by linarith : (0:ℝ) < 0) |>.symm ▸ by
        linarith) with h0 | h0
      · exact le_of_lt (Real.inv_neg.mpr h0)
      · exact le_of_eq (Real.inv_zero h0 ▸ rfl)
  rw [hψ]
  exact Measurable.piecewise measurableSet_Ioi
    (ENNReal.continuous_ofReal.measurable.comp
      (Real.measurable_exp.comp (measurable_neg.comp Real.measurable_log)))
    measurable_const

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
      rw [show Real.exp x = y from by rw [← hxy, Real.exp_log hy0]]
      exact hys
  -- Jacobifaktor: log ist auf Ioi 0 wachsend mit log' = 1/r
  have hderiv : ∀ r ∈ s ∩ Set.Ioi (0:ℝ),
      HasDerivWithinAt Real.log r⁻¹ (s ∩ Set.Ioi (0:ℝ)) r := fun r hr =>
    (Real.hasDerivAt_log (ne_of_gt hr.2)).hasDerivWithinAt
  have hmono : MonotoneOn Real.log (s ∩ Set.Ioi (0:ℝ)) := fun a ha b hb hab =>
    Real.log_le_log ha.2 hab
  have hvol : volume (Real.log '' (s ∩ Set.Ioi (0:ℝ)))
      = ∫⁻ a in (s ∩ Set.Ioi (0:ℝ)), (fun r => ENNReal.ofReal r⁻¹) a ∂volume := by
    rw [← lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hs' hderiv hmono
          (fun _ => (1 : ℝ≥0∞)), setLIntegral_one, mul_one]
  rw [hpre, hvol, MeasureTheory.withDensity_apply hs, Measure.restrict_restrict hs']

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
      = ∫⁻ z in volume.map Real.exp, F z := by
    rw [lintegral_map hFm Real.measurable_exp]
  -- Schritt 2: Support des Pushforwards liegt in Ioi 0
  have hsupp : (volume.map Real.exp) (Set.Ioi (0:ℝ))ᶜ = 0 := by
    rw [Measure.map_apply Real.measurable_exp measurableSet_Ioi.compl,
      show Real.exp ⁻¹' (Set.Ioi (0:ℝ))ᶜ = (∅ : Set ℝ) from by
        ext x; simp [Real.exp_pos x], Measure.empty]
  have h2 : ∫⁻ z in volume.map Real.exp, F z
      = ∫⁻ z in (volume.map Real.exp).restrict (Set.Ioi (0:ℝ)), F z := by
    rw [Measure.add_restrict (volume.map Real.exp) (Set.Ioi (0:ℝ)),
      lintegral_add_measure, Measure.restrict_zero_set hsupp,
      lintegral_zero_measure, add_zero]
  -- Schritt 3: Dichte einsetzen
  rw [h1, h2, map_exp_volume_eq]
  -- Schritt 4: lintegral unter withDensity wird Produkt
  rw [lintegral_withDensity_eq_lintegral_mul volume measurable_rho hFm]
  -- Schritt 5: punktweise Vereinfachung auf Ioi 0
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun r hr => by
    show ENNReal.ofReal r⁻¹ * (ENNReal.ofReal r * g r) = g r
    rw [ENNReal.mul_assoc, ENNReal.ofReal_mul
        (mul_nonneg (le_of_lt (Real.inv_pos.mpr hr)) (le_of_lt hr)),
      Real.inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one, one_mul])]

/-- Die Liouville-Isometrie:  u(x) = e^(x/2) · u₀(eˣ) ist unitär
L²((0,∞), dr) → L²(ℝ, dx). -/
theorem liouville_isometry (u : ℝ → ℝ) (hu : Measurable u) :
    (∫⁻ x : ℝ, ENNReal.ofReal ((Real.exp (x/2) * u (Real.exp x))^2))
      = ∫⁻ r in Set.Ioi (0:ℝ), ENNReal.ofReal ((u r)^2) := by
  have hpoint : ∀ x : ℝ,
      ENNReal.ofReal ((Real.exp (x/2) * u (Real.exp x))^2)
        = ENNReal.ofReal (Real.exp x) * ENNReal.ofReal ((u (Real.exp x))^2) := by
    intro x
    rw [← ENNReal.ofReal_mul (mul_nonneg (le_of_lt (Real.exp_pos x))
      (sq_nonneg (u (Real.exp x))))]
    congr 1
    rw [pow_two, pow_two, mul_assoc, mul_comm (Real.exp (x/2)) (u (Real.exp x)),
      ← mul_assoc, ← mul_assoc (Real.exp (x/2)) (Real.exp (x/2)), pow_two]
    rw [← Real.exp_add, two_mul]
  have key := lintegral_exp_pullback (fun r => ENNReal.ofReal ((u r)^2))
    (ENNReal.continuous_ofReal.measurable.comp (hu.pow 2))
  calc (∫⁻ x : ℝ, ENNReal.ofReal ((Real.exp (x/2) * u (Real.exp x))^2))
      = ∫⁻ x : ℝ, ENNReal.ofReal (Real.exp x) * (fun r => ENNReal.ofReal ((u r)^2)) (Real.exp x) :=
        lintegral_congr (fun x => hpoint x)
    _ = ∫⁻ r in Set.Ioi (0:ℝ), ENNReal.ofReal ((u r)^2) := key

end RadialP0
