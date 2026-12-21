import LandauTaylorDirect

/-!
# FiniteTaylorContinuation — Endliche Taylor-Fortsetzung ohne abstrakte Konvergenzabszisse (A11-DIRECT)

Dieses Modul formalisiert den in `FINAL CLOSURE DIRECTIVE IV` (Priorität 1)
vorgeschlagenen direkten Landau-Weg, der die abstrakte Konvergenzabszisse
vollständig umgeht:

1. `compact_interval_uniform_ball`: Über jedem kompakten reellen Intervall
   `[σ, b₀]` innerhalb einer offenen Menge `U ⊆ ℂ` existiert ein einheitlicher
   positiver Radius `r > 0`, sodass jede abgeschlossene Kugel `closedBall (b : ℂ) r`
   in `U` liegt.
2. `laplace_step_left`: Gilt die Taylor-Reihe der holomorphen Fortsetzung `Q` bei
   einem Entwicklungspunkt `b` bis zum Radius `r > 0` mit den Laplace-Momenten
   von `g ≥ 0`, so erzwingt Tonelli (`laplace_lintegral_eq_tsum_moments`) die
   Integrabilität von `g(u) · exp(-(b - h) · u)` für jedes `0 < h < r`.
3. `laplace_finite_continuation`: Endliche Induktion über `k` Schritte erweitert
   die absolute Integrabilität von `b₀` bis zu jedem vorgegebenen `σ ≤ b₀`.
4. **`off_axis_contradiction_of_product_identity`**: Aus der holomorphen
   Produktidentität `J(s) · (F(s) - C / (s - a)) = (s - J(s)) · Ŵ(s)`,
   `J(s₀) = 0`, `s₀ ≠ 0` und `Ŵ(s₀) ≠ 0` folgt unmittelbar `False` — ohne
   Laurent-Entwicklung, ohne Vielfachheitsanalyse und ohne maximale Nullstelle.

Alle Sätze sind ohne `sorry` und ausschließlich auf `[propext, Classical.choice, Quot.sound]` bewiesen.
-/

set_option autoImplicit false
open MeasureTheory Filter Set Real Complex Metric
open scoped ENNReal Topology Nat

namespace RH.A11.Continuation

open RH.A11

noncomputable section

/-- **Gleichmäßiger Radius über einem kompakten reellen Intervall:**
    Ist `U ⊆ ℂ` offen und enthält das Bild von `[σ, b₀]`, so existiert ein
    einheitliches `r > 0` mit `ball (b : ℂ) r ⊆ U` für alle `b ∈ [σ, b₀]`. -/
theorem compact_interval_uniform_ball {U : Set ℂ} (hU : IsOpen U) {σ b₀ : ℝ}
    (hsub : (fun x : ℝ => (x : ℂ)) '' Icc σ b₀ ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ b ∈ Icc σ b₀, ball (b : ℂ) r ⊆ U := by
  have hcomp : IsCompact ((fun x : ℝ => (x : ℂ)) '' Icc σ b₀) :=
    isCompact_Icc.image Complex.continuous_ofReal
  obtain ⟨r, hr_pos, hr_sub⟩ := hcomp.exists_thickening_subset_open hU hsub
  refine ⟨r, hr_pos, fun b hb => ?_⟩
  intro z hz
  apply hr_sub
  rw [Metric.mem_thickening_iff]
  exact ⟨(b : ℂ), ⟨b, hb, rfl⟩, hz⟩

/-- **Einzelner Tonelli–Taylor-Schritt nach links:**
    Ist die Momentenreihe `∑' n, (h^n / n!) * ∫ u^n g(u) exp(-b u) du` konvergent
    (z. B. durch Auswertung der holomorphen Taylor-Reihe von `Q` bei `b - h`),
    so ist `g(u) * exp(-(b - h) * u)` auf `Ioi 0` absolut integrierbar. -/
theorem laplace_step_left {g : ℝ → ℝ}
    (hg_m : AEStronglyMeasurable g (volume.restrict (Ioi (0 : ℝ))))
    (hg_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u)
    {b h : ℝ} (hh : 0 ≤ h)
    (hm_int : ∀ n : ℕ, IntegrableOn (fun u : ℝ => u ^ n * g u * Real.exp (-b * u)) (Ioi (0 : ℝ)))
    (hsum : Summable (fun n : ℕ => (h ^ n / (n ! : ℝ)) *
      ∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u))) :
    IntegrableOn (fun u : ℝ => (g u : ℂ) * Complex.exp (-((b - h : ℝ) : ℂ) * (u : ℂ))) (Ioi (0 : ℝ)) := by
  have htsum_lt_top :
      (∑' n : ℕ, ENNReal.ofReal ((b - (b - h)) ^ n / (n ! : ℝ)) *
        laplaceMoment (fun u => ENNReal.ofReal (g u)) b n) < ⊤ := by
    have hterm : ∀ n : ℕ,
        ENNReal.ofReal ((b - (b - h)) ^ n / (n ! : ℝ)) *
          laplaceMoment (fun u => ENNReal.ofReal (g u)) b n =
        ENNReal.ofReal ((h ^ n / (n ! : ℝ)) *
          ∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u)) := by
      intro n
      have hsub_eq : b - (b - h) = h := by ring
      rw [hsub_eq]
      have hnn_int : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ u ^ n * g u * Real.exp (-b * u) := by
        intro u hu; have := hg_nn u hu; have : 0 < u := hu; positivity
      have hlm : laplaceMoment (fun u => ENNReal.ofReal (g u)) b n =
          ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ n * g u * Real.exp (-b * u)) := by
        unfold laplaceMoment
        refine setLIntegral_congr_fun measurableSet_Ioi fun u hu => ?_
        have hu_pos : 0 < u := hu
        have hgnn : 0 ≤ g u := hg_nn u hu
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      rw [hlm]
      have hlint : (∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ n * g u * Real.exp (-b * u))) =
          ENNReal.ofReal (∫ u in Ioi (0 : ℝ), u ^ n * g u * Real.exp (-b * u)) :=
        (ofReal_integral_eq_lintegral_ofReal (hm_int n)
          (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu; exact hnn_int u hu)).symm
      rw [hlint, ← ENNReal.ofReal_mul (by positivity)]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (by positivity)
      (integral_nonneg_of_ae (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
                                 have := hg_nn u hu; have : 0 < u := hu; positivity))) hsum]
    exact ENNReal.ofReal_lt_top
  exact laplace_integrableOn_halfplane_of_tsum_lt_top hg_m hg_nn (by linarith : b - h ≤ b)
    htsum_lt_top (by simp : b - h ≤ ((b - h : ℝ) : ℂ).re)

/-- **Endliche Induktion der Integrabilität nach links:**
    Gegeben eine Schrittweite `step > 0` und ein einheitlicher Fortsetzungssatz,
    der aus Integrabilität bei `b ∈ [σ, b₀]` die Integrabilität bei `max σ (b - step)`
    folgern lässt, gilt Integrabilität bei `σ` nach endlich vielen Schritten. -/
theorem laplace_finite_continuation {P : ℝ → Prop} {σ b₀ step : ℝ}
    (hstep : 0 < step) (hσb : σ ≤ b₀) (hP0 : P b₀)
    (hadv : ∀ b ∈ Icc σ b₀, P b → P (max σ (b - step))) :
    P σ := by
  have hind : ∀ k : ℕ, P (max σ (b₀ - (k : ℝ) * step)) := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul, sub_zero, max_eq_right hσb]
      exact hP0
    | succ k ih =>
      set bk := max σ (b₀ - (k : ℝ) * step)
      have hbk_mem : bk ∈ Icc σ b₀ := by
        refine ⟨le_max_left _ _, max_le hσb ?_⟩
        have : 0 ≤ (k : ℝ) * step := by positivity
        linarith
      have hnext := hadv bk hbk_mem ih
      have heq : max σ (bk - step) = max σ (b₀ - ((k + 1 : ℕ) : ℝ) * step) := by
        dsimp only [bk]
        by_cases h : σ ≤ b₀ - (k : ℝ) * step
        · rw [max_eq_right h]
          congr 1; push_cast; ring
        · push Not at h
          rw [max_eq_left h.le]
          rw [max_eq_left (by linarith : σ - step ≤ σ)]
          symm
          apply max_eq_left
          push_cast; linarith
      rwa [heq] at hnext
  obtain ⟨k, hk⟩ := exists_nat_gt ((b₀ - σ) / step)
  have hle : b₀ - (k : ℝ) * step ≤ σ := by
    have : b₀ - σ < (k : ℝ) * step := (div_lt_iff₀ hstep).mp hk
    linarith
  have hres := hind k
  rwa [max_eq_left hle] at hres

/-- **Direkter Off-Axis-Widerspruch ohne Polentwicklung und ohne Vielfachheitsannahme:**
    Gilt die holomorphe Produktidentität `J(s) * (F(s) - C / (s - a)) = (s - J(s)) * Ŵ(s)`
    im Punkt `s₀` mit `J(s₀) = 0`, `s₀ ≠ 0` und `Ŵ(s₀) ≠ 0`, so entsteht ein unmittelbarer
    Widerspruch. -/
theorem off_axis_contradiction_of_product_identity {J F What : ℂ → ℂ} {C a s₀ : ℂ}
    (hid : J s₀ * (F s₀ - C / (s₀ - a)) = (s₀ - J s₀) * What s₀)
    (hJ0 : J s₀ = 0) (hs0_ne : s₀ ≠ 0) (hWhat_ne : What s₀ ≠ 0) : False := by
  rw [hJ0, zero_mul, sub_zero] at hid
  exact mul_ne_zero hs0_ne hWhat_ne hid.symm

end

end RH.A11.Continuation
