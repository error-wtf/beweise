import LandauLaplace

/-!
# LandauTaylorDirect — Direkte dominierte Taylor-Entwicklung der Laplace-Transformierten (A11-DIRECT)

Dieses Modul beweist den im Folgeauftrag (`FINAL CLOSURE DIRECTIVE II`, §2)
vorgeschlagenen verkürzten Weg, der wiederholte Differentiation unter dem Integral
vollständig umgeht:

1. `pow_div_factorial_le_exp_div_pow`: Für `u ≥ 0`, `δ > 0`, `n : ℕ` gilt
   `u^n / n! ≤ exp(δ * u) / δ^n`.
2. `moment_integrableOn_of_laplace_shift`: Konvergiert die nichtnegative
   Laplace-Transformation bei `b - δ` (`δ > 0`), so ist jedes Moment
   `u ↦ u^n * g u * exp(-b * u)` auf `Ioi 0` absolut integrierbar.
3. **`laplace_hasSum_taylor_moments`**: Für jedes `z : ℂ` mit `‖z‖ < δ` gilt exakt
   `∫ u in Ioi 0, (g u : ℂ) * exp (-(b + z) * u) = ∑' n, ((-z)^n / n!) * ∫ u in Ioi 0, u^n * g u * exp(-b * u)`
   durch direkten Reihen-Integral-Austausch (`MeasureTheory.integral_tsum`).

Alle Sätze sind ohne `sorry` und ausschließlich auf `[propext, Classical.choice, Quot.sound]` bewiesen.
-/

set_option autoImplicit false
open MeasureTheory Filter Set Real Complex
open scoped ENNReal Topology Nat

namespace RH.A11

noncomputable section

/-- Elementare Majorante: für `u ≥ 0`, `δ > 0`, `n : ℕ` gilt
    `u ^ n / n! ≤ exp (δ * u) / δ ^ n`. -/
theorem pow_div_factorial_le_exp_div_pow {u δ : ℝ} (hu : 0 ≤ u) (hδ : 0 < δ) (n : ℕ) :
    u ^ n / (n ! : ℝ) ≤ Real.exp (δ * u) / δ ^ n := by
  have hterm := Real.pow_div_factorial_le_exp (δ * u) (mul_nonneg hδ.le hu) n
  have hrew : (δ * u) ^ n / (n ! : ℝ) = δ ^ n * (u ^ n / (n ! : ℝ)) := by
    rw [mul_pow]; ring
  rw [hrew] at hterm
  rw [le_div_iff₀ (pow_pos hδ n)]
  linarith

/-- Konvergiert `g(u) * exp(-(b - δ) * u)` auf `Ioi 0` (`δ > 0`), so ist jedes
    gewichtete Moment `u^n * g(u) * exp(-b * u)` auf `Ioi 0` integrierbar. -/
theorem moment_integrableOn_of_laplace_shift {g : ℝ → ℝ}
    (hg_m : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hg_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u)
    {b δ : ℝ} (hδ : 0 < δ)
    (hint : IntegrableOn (fun u : ℝ => g u * Real.exp (-(b - δ) * u)) (Ioi (0 : ℝ)))
    (n : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ n * g u * Real.exp (-b * u)) (Ioi (0 : ℝ)) := by
  refine (hint.const_mul ((n ! : ℝ) / δ ^ n)).mono' ?_ ?_
  · have hpow : Continuous (fun u : ℝ => u ^ n) := continuous_pow n
    have hexp : Continuous (fun u : ℝ => Real.exp (-b * u)) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    exact (hpow.aestronglyMeasurable.mul hg_m).mul hexp.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu
    have hgnn : 0 ≤ g u := hg_nn u hu
    have hnn : 0 ≤ u ^ n * g u * Real.exp (-b * u) := by positivity
    rw [Real.norm_of_nonneg hnn]
    have hfac_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    have hmaj := pow_div_factorial_le_exp_div_pow hu_pos.le hδ n
    have hun : u ^ n ≤ ((n ! : ℝ) / δ ^ n) * Real.exp (δ * u) := by
      have := mul_le_mul_of_nonneg_left hmaj hfac_pos.le
      calc u ^ n = (n ! : ℝ) * (u ^ n / (n ! : ℝ)) := by field_simp [hfac_pos.ne']
        _ ≤ (n ! : ℝ) * (Real.exp (δ * u) / δ ^ n) := this
        _ = ((n ! : ℝ) / δ ^ n) * Real.exp (δ * u) := by ring
    calc u ^ n * g u * Real.exp (-b * u)
        ≤ (((n ! : ℝ) / δ ^ n) * Real.exp (δ * u)) * g u * Real.exp (-b * u) := by
          gcongr
      _ = ((n ! : ℝ) / δ ^ n) * (g u * (Real.exp (δ * u) * Real.exp (-b * u))) := by ring
      _ = ((n ! : ℝ) / δ ^ n) * (g u * Real.exp (-(b - δ) * u)) := by
          rw [← Real.exp_add]; congr 3; ring

/-- **Direkte dominierte Taylor-Reihe der komplexen Laplace-Transformierten:**
    Für jedes `z : ℂ` mit `‖z‖ < δ` lässt sich `F(b + z)` ohne wiederholte
    Differentiation unter dem Integral exakt als Potenzreihe der reellen Momente
    darstellen. -/
theorem laplace_hasSum_taylor_moments {g : ℝ → ℝ}
    (hg_m : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hg_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u)
    {b δ : ℝ}
    (hint : IntegrableOn (fun u : ℝ => g u * Real.exp (-(b - δ) * u)) (Ioi (0 : ℝ)))
    {z : ℂ} (hz : ‖z‖ < δ) :
    (∫ u in Ioi (0 : ℝ), (g u : ℂ) * Complex.exp (-((b : ℂ) + z) * (u : ℂ))) =
      ∑' n : ℕ, ((-z) ^ n / (n ! : ℂ)) *
        ∫ u in Ioi (0 : ℝ), ((u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ) := by
  let f : ℕ → ℝ → ℂ := fun n u =>
    ((-z) ^ n / (n ! : ℂ)) * ((u ^ n * g u * Real.exp (-b * u) : ℝ) : ℂ)
  have hmeas : ∀ n, AEStronglyMeasurable (f n) (volume.restrict (Ioi (0 : ℝ))) := fun n => by
    have hm_r : AEStronglyMeasurable (fun u : ℝ => u ^ n * g u * Real.exp (-b * u))
        (volume.restrict (Ioi (0 : ℝ))) :=
      ((continuous_pow n).aestronglyMeasurable.mul hg_m).mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hm_r).const_mul _
  have hsum_norm : ∀ u ∈ Ioi (0 : ℝ),
      (∑' n : ℕ, ‖f n u‖ₑ) ≤ ENNReal.ofReal (g u * Real.exp (-(b - δ) * u)) := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hgnn : 0 ≤ g u := hg_nn u hu
    have hterm : ∀ n : ℕ,
        ‖f n u‖ₑ = ENNReal.ofReal ((‖z‖ * u) ^ n / (n ! : ℝ)) *
          ENNReal.ofReal (g u * Real.exp (-b * u)) := by
      intro n
      rw [← ofReal_norm]
      dsimp only [f]
      rw [norm_mul, norm_div, norm_pow, norm_neg, Complex.norm_natCast,
        Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ u ^ n * g u * Real.exp (-b * u))]
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_pow]
      ring
    calc ∑' n : ℕ, ‖f n u‖ₑ
        = ∑' n : ℕ, ENNReal.ofReal ((‖z‖ * u) ^ n / (n ! : ℝ)) *
            ENNReal.ofReal (g u * Real.exp (-b * u)) := tsum_congr hterm
      _ = (∑' n : ℕ, ENNReal.ofReal ((‖z‖ * u) ^ n / (n ! : ℝ))) *
            ENNReal.ofReal (g u * Real.exp (-b * u)) := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal (Real.exp (‖z‖ * u)) *
            ENNReal.ofReal (g u * Real.exp (-b * u)) := by
          rw [← ennreal_exp_eq_tsum (mul_nonneg (norm_nonneg z) hu_pos.le)]
      _ = ENNReal.ofReal (g u * (Real.exp (‖z‖ * u) * Real.exp (-b * u))) := by
          rw [← ENNReal.ofReal_mul (Real.exp_nonneg _)]; congr 1; ring
      _ = ENNReal.ofReal (g u * Real.exp (-(b - ‖z‖) * u)) := by
          rw [← Real.exp_add]; congr 2; ring
      _ ≤ ENNReal.ofReal (g u * Real.exp (-(b - δ) * u)) := by
          refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hgnn)
          exact Real.exp_le_exp.mpr (by nlinarith)
  have hne_top : (∑' n : ℕ, ∫⁻ u in Ioi (0 : ℝ), ‖f n u‖ₑ) ≠ ⊤ := by
    rw [← lintegral_tsum (fun n => (hmeas n).enorm)]
    refine ne_top_of_le_ne_top ?_ (setLIntegral_mono' measurableSet_Ioi hsum_norm)
    have hlt := hint.hasFiniteIntegral
    refine ne_top_of_le_ne_top hlt.ne (setLIntegral_mono' measurableSet_Ioi fun u hu => ?_)
    have hgnn : 0 ≤ g u := hg_nn u hu
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg hgnn (Real.exp_nonneg _))]
  have hswap : (∫ u in Ioi (0 : ℝ), ∑' n : ℕ, f n u) =
      ∑' n : ℕ, ∫ u in Ioi (0 : ℝ), f n u :=
    integral_tsum hmeas hne_top
  have hpt : ∀ u ∈ Ioi (0 : ℝ),
      (g u : ℂ) * Complex.exp (-((b : ℂ) + z) * (u : ℂ)) = ∑' n : ℕ, f n u := by
    intro u _
    have hsplit : -((b : ℂ) + z) * (u : ℂ) = (-z * (u : ℂ)) + ((-b * u : ℝ) : ℂ) := by
      push_cast; ring
    have hexp : HasSum (fun n : ℕ => (-z * (u : ℂ)) ^ n / (n ! : ℂ))
        (Complex.exp (-z * (u : ℂ))) := by
      have h := NormedSpace.expSeries_div_hasSum_exp (-z * (u : ℂ))
      simpa [Complex.exp_eq_exp_ℂ] using h
    rw [hsplit, Complex.exp_add, ← hexp.tsum_eq, ← tsum_mul_right, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    dsimp only [f]
    push_cast
    rw [mul_pow]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hpt, hswap]
  refine tsum_congr fun n => ?_
  dsimp only [f]
  exact integral_const_mul _ _

end

end RH.A11
