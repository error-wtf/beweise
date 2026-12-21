import Mathlib

/-!
# LandauLaplace — Nichtnegativer Tonelli–Taylor-Kern des Landau-Satzes (A11)

Dieses Modul beweist unbedingt (0 `sorry`, nur Standardaxiome) den zentralen
**nichtnegativen Laplace-Transformations-Kern** von Landaus Satz (A11):

1. `ennreal_exp_eq_tsum`: für `x ≥ 0` gilt
   `ENNReal.ofReal (Real.exp x) = ∑' k : ℕ, ENNReal.ofReal (x ^ k / k.factorial)`.
2. **`laplace_lintegral_eq_tsum_moments`** (Tonelli für nichtnegative Laplace-Integrale):
   Für jede messbare nichtnegative Funktion `g : ℝ → ℝ≥0∞` und beliebige `σ ≤ σ₀` gilt
   in `ℝ≥0∞`:
   `∫⁻ u in Ioi 0, g u * ofReal (exp (-σ * u)) = ∑' k, ofReal ((σ₀ - σ)^k / k!) * ∫⁻ u in Ioi 0, g u * ofReal (u^k * exp (-σ₀ * u))`.
3. **`laplace_lintegral_lt_top_of_tsum_lt_top`**:
   Konvergiert die Taylor-Momentreihe bei `r = σ₀ - σ ≥ 0`, so ist das Laplace-Integral
   bei `σ` endlich (`< ⊤`).
4. **`laplace_integrableOn_halfplane_of_tsum_lt_top`**:
   Für jedes nichtnegative reelle `g : ℝ → ℝ` (mit `0 ≤ g u` auf `Ioi 0`, `AEMeasurable`)
   folgt aus der Konvergenz der Momentreihe bei `r = σ₀ - σ₁ ≥ 0` die **absolute Konvergenz**
   des komplexen Laplace-Integrals `∫ u in Ioi 0, (g u : ℂ) * exp (-s * u)` auf der
   gesamten Halbebene `Re(s) ≥ σ₁`!
5. **`mellin_of_laplace_subst`**: die Substitution `X = exp u` überführt das nichtnegative
   Mellin-Integral auf `Ioi 1` in das entsprechende Laplace-Integral auf `Ioi 0`.

Hinweis: Dies schließt den **Tonelli-, Monotonie- und Halbebenen-Baustein** von Landaus Satz
unbedingt ab. Die Verknüpfung mit `1 / ζ(1 + s)`, die Poisson–Fourier-Inversion der
Nullfortsetzung und der unbedingte arithmetische Producer (`RiemannHypothesis`) bleiben
weiterhin ausdrücklich **offen**.
-/

set_option autoImplicit false
open MeasureTheory Filter Set Real
open scoped ENNReal Topology Nat
namespace RH.A11

noncomputable section

/-- Die Exponentialreihe in `ℝ≥0∞` für nichtnegative reelle Argumente `x ≥ 0`. -/
theorem ennreal_exp_eq_tsum {x : ℝ} (hx : 0 ≤ x) :
    ENNReal.ofReal (Real.exp x) = ∑' k : ℕ, ENNReal.ofReal (x ^ k / (k ! : ℝ)) := by
  have hhas : HasSum (fun k : ℕ => x ^ k / (k ! : ℝ)) (Real.exp x) := by
    have h := NormedSpace.expSeries_div_hasSum_exp x
    simpa [Real.exp_eq_exp_ℝ] using h
  rw [← hhas.tsum_eq]
  exact ENNReal.ofReal_tsum_of_nonneg (fun k => div_nonneg (pow_nonneg hx k) (Nat.cast_nonneg _))
    hhas.summable

/-- `k`-tes nichtnegatives Laplace-Moment von `g` an der Abszisse `σ₀`. -/
def laplaceMoment (g : ℝ → ℝ≥0∞) (σ₀ : ℝ) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ u in Ioi (0 : ℝ), g u * ENNReal.ofReal (u ^ k * Real.exp (-σ₀ * u))

/-- **Zentraler Tonelli–Taylor-Satz für nichtnegative Laplace-Integrale:**
    Für jedes `g : ℝ → ℝ≥0∞` (`AEMeasurable`) und `σ ≤ σ₀` gilt exakt in `ℝ≥0∞`:
    `∫⁻ u in Ioi 0, g u * exp(-σ u) = ∑' k, ((σ₀ - σ)^k / k!) * M_k(σ₀)`. -/
theorem laplace_lintegral_eq_tsum_moments {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    {σ σ₀ : ℝ} (hσ : σ ≤ σ₀) :
    (∫⁻ u in Ioi (0 : ℝ), g u * ENNReal.ofReal (Real.exp (-σ * u))) =
      ∑' k : ℕ, ENNReal.ofReal ((σ₀ - σ) ^ k / (k ! : ℝ)) * laplaceMoment g σ₀ k := by
  set r : ℝ := σ₀ - σ
  have hr : 0 ≤ r := sub_nonneg.mpr hσ
  have hpt : ∀ u ∈ Ioi (0 : ℝ),
      g u * ENNReal.ofReal (Real.exp (-σ * u)) =
        ∑' k : ℕ, ENNReal.ofReal (r ^ k / (k ! : ℝ)) *
          (g u * ENNReal.ofReal (u ^ k * Real.exp (-σ₀ * u))) := by
    intro u hu
    have hu_pos : 0 < u := hu
    have hru : 0 ≤ r * u := mul_nonneg hr hu_pos.le
    have hexp : Real.exp (-σ * u) = Real.exp (r * u) * Real.exp (-σ₀ * u) := by
      rw [← Real.exp_add]; congr 1; dsimp only [r]; ring
    rw [hexp, ENNReal.ofReal_mul (Real.exp_nonneg _), ennreal_exp_eq_tsum hru,
      ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    have hpow : (r * u) ^ k / (k ! : ℝ) = (r ^ k / (k ! : ℝ)) * u ^ k := by
      rw [mul_pow]; ring
    rw [hpow, ENNReal.ofReal_mul (div_nonneg (pow_nonneg hr k) (Nat.cast_nonneg _)),
      ENNReal.ofReal_mul (pow_nonneg hu_pos.le k)]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hpt]
  have hm : ∀ k : ℕ, AEMeasurable
      (fun u : ℝ => ENNReal.ofReal (r ^ k / (k ! : ℝ)) *
        (g u * ENNReal.ofReal (u ^ k * Real.exp (-σ₀ * u))))
      (volume.restrict (Ioi (0 : ℝ))) := fun k => by
    refine AEMeasurable.const_mul ?_ _
    refine hg.mul (ENNReal.measurable_ofReal.comp ?_).aemeasurable
    exact (continuous_pow k |>.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).measurable
  rw [lintegral_tsum hm]
  refine tsum_congr fun k => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

/-- Konvergiert die Taylor-Momentreihe bei `r = σ₀ - σ`, so ist das Laplace-Integral
    bei `σ` endlich (`< ⊤`). -/
theorem laplace_lintegral_lt_top_of_tsum_lt_top {g : ℝ → ℝ≥0∞}
    (hg : AEMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    {σ σ₀ : ℝ} (hσ : σ ≤ σ₀)
    (ht : (∑' k : ℕ, ENNReal.ofReal ((σ₀ - σ) ^ k / (k ! : ℝ)) * laplaceMoment g σ₀ k) < ⊤) :
    (∫⁻ u in Ioi (0 : ℝ), g u * ENNReal.ofReal (Real.exp (-σ * u))) < ⊤ := by
  rwa [laplace_lintegral_eq_tsum_moments hg hσ]

/-- **Halbebenen-Konvergenzsatz (Landau-Kern):**
    Ist `g : ℝ → ℝ` nichtnegativ auf `Ioi 0` (`AEMeasurable`) und konvergiert die
    Momentreihe bei `σ₁ ≤ σ₀`, dann ist das komplexe Laplace-Integral
    `u ↦ (g u : ℂ) * exp (-s * u)` für **jedes** `s : ℂ` mit `σ₁ ≤ s.re` absolut
    integrierbar auf `Ioi 0`. -/
theorem laplace_integrableOn_halfplane_of_tsum_lt_top {g : ℝ → ℝ}
    (hg_m : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hg_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u)
    {σ₁ σ₀ : ℝ} (hσ : σ₁ ≤ σ₀)
    (ht : (∑' k : ℕ, ENNReal.ofReal ((σ₀ - σ₁) ^ k / (k ! : ℝ)) *
      laplaceMoment (fun u => ENNReal.ofReal (g u)) σ₀ k) < ⊤)
    {s : ℂ} (hs : σ₁ ≤ s.re) :
    IntegrableOn (fun u : ℝ => (g u : ℂ) * Complex.exp (-s * (u : ℂ))) (Ioi (0 : ℝ)) := by
  have hgm : AEMeasurable (fun u => ENNReal.ofReal (g u)) (volume.restrict (Ioi (0 : ℝ))) :=
    ENNReal.measurable_ofReal.comp_aemeasurable hg_m.aemeasurable
  have hlt : (∫⁻ u in Ioi (0 : ℝ),
      ENNReal.ofReal (g u) * ENNReal.ofReal (Real.exp (-σ₁ * u))) < ⊤ :=
    laplace_lintegral_lt_top_of_tsum_lt_top hgm hσ ht
  have hmeas : AEStronglyMeasurable
      (fun u : ℝ => (g u : ℂ) * Complex.exp (-s * (u : ℂ)))
      (volume.restrict (Ioi (0 : ℝ))) := by
    have h1 : AEStronglyMeasurable (fun u : ℝ => (g u : ℂ)) (volume.restrict (Ioi (0 : ℝ))) :=
      Complex.continuous_ofReal.comp_aestronglyMeasurable hg_m
    have h2 : Continuous (fun u : ℝ => Complex.exp (-s * (u : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    exact h1.mul h2.aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  have hle : (∫⁻ u in Ioi (0 : ℝ), ‖(g u : ℂ) * Complex.exp (-s * (u : ℂ))‖ₑ) ≤
      ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (g u) * ENNReal.ofReal (Real.exp (-σ₁ * u)) := by
    refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
    have hu_pos : 0 < u := hu
    have hgnn : 0 ≤ g u := hg_nn u hu
    rw [← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hgnn, Complex.norm_exp]
    have hre : (-s * (u : ℂ)).re = -s.re * u := by
      simp [Complex.mul_re]
    rw [hre, ENNReal.ofReal_mul hgnn]
    exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith)))
      zero_le
  exact lt_of_le_of_lt hle hlt

/-- **Mellin–Laplace-Substitution `X = exp u`:**
    Für jedes `g : ℝ → ℝ≥0∞` gilt
    `∫⁻ X in Ioi 1, g (log X) * X^(-s-1) = ∫⁻ u in Ioi 0, g u * exp (-s u)`. -/
theorem mellin_lintegral_eq_laplace (g : ℝ → ℝ≥0∞) (s : ℝ) :
    (∫⁻ X in Ioi (1 : ℝ), g (Real.log X) * ENNReal.ofReal (X ^ (-s - 1))) =
      ∫⁻ u in Ioi (0 : ℝ), g u * ENNReal.ofReal (Real.exp (-s * u)) := by
  have himg : Real.exp '' Ioi (0 : ℝ) = Ioi (1 : ℝ) := by
    ext X
    simp only [mem_image, mem_Ioi]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact Real.one_lt_exp_iff.mpr hu
    · intro hX; exact ⟨Real.log X, Real.log_pos hX, Real.exp_log (by linarith)⟩
  rw [← himg]
  have hderiv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt Real.exp (Real.exp u) (Ioi (0 : ℝ)) u :=
    fun u _ => (Real.hasDerivAt_exp u).hasDerivWithinAt
  have hinj : Set.InjOn Real.exp (Ioi (0 : ℝ)) := Real.exp_injective.injOn
  rw [lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  refine setLIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  have he : 0 < Real.exp u := Real.exp_pos u
  rw [Real.log_exp, abs_of_pos he, mul_left_comm, ← ENNReal.ofReal_mul he.le]
  congr 2
  rw [Real.rpow_def_of_pos he, Real.log_exp, ← Real.exp_add]
  congr 1
  ring

end

end RH.A11
