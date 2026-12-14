import korrektur.M1TranslierteSchranken
import korrektur.M1Kompaktheitsreduktion

/-!
# Clarkson $L^4$-Ungleichung, starke $L^4$-Konvergenz und gewichteter Gradientenschluss (P2 & P3)

1. **P2 (Clarkson für euklidische Vektoren & integrierte Feldgradienten):**
   - `clarkson_vec_fourth`: für $a, b : \mathrm{Fin}\, 3 \to \mathbb{R}$ gilt
     $$\left(\sum_i \left(\frac{a_i+b_i}{2}\right)^2\right)^2 + \left(\sum_i \left(\frac{a_i-b_i}{2}\right)^2\right)^2
       \le \frac{1}{2}\left(\left(\sum_i a_i^2\right)^2 + \left(\sum_i b_i^2\right)^2\right).$$
   - `clarkson_field_fourth_integral`: integrierte Fassung für eine Folge von `SegmentProfile`-Gradienten.
   - `strong_L4_of_weak_lsc_and_norm`: schwache Unterhalbstetigkeit der $L^4$-Norm des Mittels
     zusammen mit Normkonvergenz $\int (\mathrm{fieldGradientSq}\, y_n)^2 \to \int (\mathrm{fieldGradientSq}\, y)^2$
     impliziert starke $L^4$-Konvergenz `fieldDistanceFourth (y n) y 0 → 0`.
2. **P3 (Gewichteter Gradientenschluss $Z_n = e^{y_n/2} D y_n$):**
   - `weightedGrad`, `weightedGradSq_eq_W4_integrand` ($(\sum_i Z_i^2)^2 = e^{2y} (\mathrm{fieldGradientSq}\, y)^2$).
   - `grad_diff_weighted_decomp`: exakte Identität
     $$D y_n(x) - D y(x) = e^{-y_n(x)/2}(Z_n(x) - Z(x)) + (e^{-y_n(x)/2} - e^{-y(x)/2}) Z(x).$$
   - `fieldDistanceFourth_tendsto_of_weighted`: Übertragung der starken $L^4$-Konvergenz von $Z_n \to Z$
     auf die ungewichteten Feldgradienten `fieldDistanceFourth (y n) y 0 → 0` unter `SafeField`.
-/

set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set SSZPaper.Korrektur.Analytic
open scoped Topology BigOperators

namespace SSZ.M1

/-! ### 1. P2 — Clarkson-Ungleichung für euklidische Vektoren & integrierte L⁴-Konvergenz -/

/-- Elementweise euklidische Clarkson-Ungleichung der Ordnung 4 auf `Fin 3 → ℝ`:
`‖(a+b)/2‖⁴ + ‖(a-b)/2‖⁴ ≤ (‖a‖⁴ + ‖b‖⁴)/2`. -/
theorem clarkson_vec_fourth (a b : Fin 3 → ℝ) :
    (∑ i : Fin 3, ((a i + b i) / 2) ^ 2) ^ 2 + (∑ i : Fin 3, ((a i - b i) / 2) ^ 2) ^ 2 ≤
      ((∑ i : Fin 3, a i ^ 2) ^ 2 + (∑ i : Fin 3, b i ^ 2) ^ 2) / 2 := by
  let u := ∑ i : Fin 3, ((a i + b i) / 2) ^ 2
  let v := ∑ i : Fin 3, ((a i - b i) / 2) ^ 2
  let A := ∑ i : Fin 3, a i ^ 2
  let B := ∑ i : Fin 3, b i ^ 2
  have hu : 0 ≤ u := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hv : 0 ≤ v := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hpara : u + v = (A + B) / 2 := by
    change (∑ i : Fin 3, ((a i + b i) / 2) ^ 2) + ∑ i : Fin 3, ((a i - b i) / 2) ^ 2 =
      ((∑ i : Fin 3, a i ^ 2) + ∑ i : Fin 3, b i ^ 2) / 2
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hsq : u ^ 2 + v ^ 2 ≤ (u + v) ^ 2 := by nlinarith
  have hquad : ((A + B) / 2) ^ 2 ≤ (A ^ 2 + B ^ 2) / 2 := by nlinarith [sq_nonneg (A - B)]
  nlinarith

/-- Integrierte Clarkson-Ungleichung der Ordnung 4 für beliebige `Fin 3 → Space → ℝ`-Gradienten. -/
theorem clarkson_grad_integral (gn g : Fin 3 → Space → ℝ)
    (hgn : Integrable (fun x => (∑ i : Fin 3, gn i x ^ 2) ^ 2))
    (hg : Integrable (fun x => (∑ i : Fin 3, g i x ^ 2) ^ 2))
    (hmid : Integrable (fun x => (∑ i : Fin 3, ((gn i x + g i x) / 2) ^ 2) ^ 2))
    (hdiff : Integrable (fun x => (∑ i : Fin 3, ((gn i x - g i x) / 2) ^ 2) ^ 2)) :
    (∫ x, (∑ i : Fin 3, ((gn i x + g i x) / 2) ^ 2) ^ 2) +
        (∫ x, (∑ i : Fin 3, ((gn i x - g i x) / 2) ^ 2) ^ 2) ≤
      ((∫ x, (∑ i : Fin 3, gn i x ^ 2) ^ 2) + (∫ x, (∑ i : Fin 3, g i x ^ 2) ^ 2)) / 2 := by
  rw [← integral_add hmid hdiff, ← integral_add hgn hg, ← integral_div]
  refine integral_mono (hmid.add hdiff) ((hgn.add hg).div_const 2) fun x => ?_
  exact clarkson_vec_fourth (fun i => gn i x) (fun i => g i x)

/-- Starke `L⁴`-Konvergenz aus Normkonvergenz und schwacher Unterhalbstetigkeit des Mittelwerts:
gilt `∫ (∑ ((gn_n + g)/2)² )² ≥ ∫ (∑ g²)² − ε` schließlich und `∫ (∑ gn_n²)² → ∫ (∑ g²)²`,
so folgt `∫ (∑ (gn_n - g)² )² → 0`. -/
theorem strong_L4_of_weak_lsc_and_norm (gn : ℕ → Fin 3 → Space → ℝ) (g : Fin 3 → Space → ℝ)
    (hgn : ∀ n, Integrable (fun x => (∑ i : Fin 3, gn n i x ^ 2) ^ 2))
    (hg : Integrable (fun x => (∑ i : Fin 3, g i x ^ 2) ^ 2))
    (hmid : ∀ n, Integrable (fun x => (∑ i : Fin 3, ((gn n i x + g i x) / 2) ^ 2) ^ 2))
    (hdiff : ∀ n, Integrable (fun x => (∑ i : Fin 3, ((gn n i x - g i x) / 2) ^ 2) ^ 2))
    (hnorm : Tendsto (fun n => ∫ x, (∑ i : Fin 3, gn n i x ^ 2) ^ 2) atTop
      (𝓝 (∫ x, (∑ i : Fin 3, g i x ^ 2) ^ 2)))
    (hlsc : ∀ ε > 0, ∀ᶠ n in atTop,
      (∫ x, (∑ i : Fin 3, g i x ^ 2) ^ 2) - ε ≤
        ∫ x, (∑ i : Fin 3, ((gn n i x + g i x) / 2) ^ 2) ^ 2) :
    Tendsto (fun n => ∫ x, (∑ i : Fin 3, (gn n i x - g i x) ^ 2) ^ 2) atTop (𝓝 0) := by
  have hhalf : Tendsto (fun n => ∫ x, (∑ i : Fin 3, ((gn n i x - g i x) / 2) ^ 2) ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have h1 := (Metric.tendsto_atTop.mp hnorm) (ε / 2) (by linarith)
    have h2 := hlsc (ε / 4) (by linarith)
    obtain ⟨N₁, hN₁⟩ := h1
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp h2
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
    have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
    have hclark := clarkson_grad_integral (gn n) g (hgn n) hg (hmid n) (hdiff n)
    have hnorm_n := (abs_lt.mp (hN₁ n hn1)).2
    have hlsc_n := hN₂ n hn2
    have hnonneg : 0 ≤ ∫ x, (∑ i : Fin 3, ((gn n i x - g i x) / 2) ^ 2) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    linarith
  have hscale : (fun n => ∫ x, (∑ i : Fin 3, (gn n i x - g i x) ^ 2) ^ 2) =
      fun n => 16 * ∫ x, (∑ i : Fin 3, ((gn n i x - g i x) / 2) ^ 2) ^ 2 := by
    ext n
    rw [← integral_const_mul]
    congr 1; ext x
    have hsum : (∑ i : Fin 3, (gn n i x - g i x) ^ 2) =
        4 * ∑ i : Fin 3, ((gn n i x - g i x) / 2) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    ring
  rw [hscale]
  simpa using hhalf.const_mul 16

/-! ### 2. P3 — Gewichteter Gradientenschluss `Z_n = exp(y_n/2) Dy_n` -/

/-- Gewichteter Feldgradient `Z(y) = exp(y/2) · Dy`. -/
def weightedGrad (y : SegmentProfile) (i : Fin 3) (x : Space) : ℝ :=
  Real.exp (y.y x / 2) * y.grad i x

/-- Die vierte Normpotenz von `Z(y)` ist exakt der `W4`-Integrand `exp(2y) · (fieldGradientSq y)^2`. -/
theorem weightedGradSq_eq_W4_integrand (y : SegmentProfile) (x : Space) :
    (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2 =
      Real.exp (2 * y.y x) * (fieldGradientSq y x) ^ 2 := by
  unfold weightedGrad fieldGradientSq
  have h1 : (∑ i : Fin 3, (Real.exp (y.y x / 2) * y.grad i x) ^ 2) =
      Real.exp (y.y x) * ∑ i : Fin 3, y.grad i x ^ 2 := by
    have hmul : ∀ i : Fin 3, (Real.exp (y.y x / 2) * y.grad i x) ^ 2 =
        Real.exp (y.y x) * y.grad i x ^ 2 := by
      intro i
      rw [mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
    simp_rw [hmul, ← Finset.mul_sum]
  rw [h1, mul_pow, ← Real.exp_nat_mul]
  congr 2

/-- Exakte Zerlegung der Differenz der ungewichteten Feldgradienten:
`Dy_n(x) - Dy(x) = exp(-y_n(x)/2)(Z_n(x) - Z(x)) + (exp(-y_n(x)/2) - exp(-y(x)/2)) Z(x)`. -/
theorem grad_diff_weighted_decomp (yn y : SegmentProfile) (i : Fin 3) (x : Space) :
    yn.grad i x - y.grad i x =
      Real.exp (-yn.y x / 2) * (weightedGrad yn i x - weightedGrad y i x) +
        (Real.exp (-yn.y x / 2) - Real.exp (-y.y x / 2)) * weightedGrad y i x := by
  unfold weightedGrad
  have h1 : Real.exp (-yn.y x / 2) * Real.exp (yn.y x / 2) = 1 := by
    rw [← Real.exp_add, show -yn.y x / 2 + yn.y x / 2 = 0 by ring, Real.exp_zero]
  have h2 : Real.exp (-y.y x / 2) * Real.exp (y.y x / 2) = 1 := by
    rw [← Real.exp_add, show -y.y x / 2 + y.y x / 2 = 0 by ring, Real.exp_zero]
  calc
    yn.grad i x - y.grad i x
      = (Real.exp (-yn.y x / 2) * Real.exp (yn.y x / 2)) * yn.grad i x -
          (Real.exp (-y.y x / 2) * Real.exp (y.y x / 2)) * y.grad i x := by rw [h1, h2, one_mul, one_mul]
    _ = Real.exp (-yn.y x / 2) * (Real.exp (yn.y x / 2) * yn.grad i x - Real.exp (y.y x / 2) * y.grad i x) +
          (Real.exp (-yn.y x / 2) - Real.exp (-y.y x / 2)) * (Real.exp (y.y x / 2) * y.grad i x) := by ring

/-- Punktweise `L⁴`-Schranke: unter `1/4 ≤ exp(y_n)` (`exp(-2 y_n) ≤ 16`) folgt
`(∑ (Dy_n - Dy)²)² ≤ 8 · (16 · (∑ (Z_n - Z)²)² + (exp(-y_n/2) - exp(-y/2))⁴ · (∑ Z²)²)`. -/
theorem fieldDistanceFourth_integrand_le (yn y : SegmentProfile) (x : Space)
    (hy_safe : 1 / 4 ≤ Real.exp (yn.y x)) :
    (∑ i : Fin 3, (yn.grad i x - y.grad i x) ^ 2) ^ 2 ≤
      128 * (∑ i : Fin 3, (weightedGrad yn i x - weightedGrad y i x) ^ 2) ^ 2 +
        8 * (Real.exp (-yn.y x / 2) - Real.exp (-y.y x / 2)) ^ 4 *
          (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2 := by
  have hexp_neg2 : Real.exp (-2 * yn.y x) ≤ 16 := by
    have hpos : 0 < Real.exp (yn.y x) := Real.exp_pos _
    have hinv : Real.exp (-yn.y x) ≤ 4 := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ hpos]
      linarith
    rw [show (-2 * yn.y x : ℝ) = ↑(2 : ℕ) * (-yn.y x) by ring, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le hinv 2).trans (by norm_num)
  have hpoint_sq : ∀ i : Fin 3, (yn.grad i x - y.grad i x) ^ 2 ≤
      2 * (Real.exp (-yn.y x) * (weightedGrad yn i x - weightedGrad y i x) ^ 2 +
        (Real.exp (-yn.y x / 2) - Real.exp (-y.y x / 2)) ^ 2 * weightedGrad y i x ^ 2) := by
    intro i
    rw [grad_diff_weighted_decomp yn y i x]
    have hsq2 : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := fun u v => by
      nlinarith [sq_nonneg (u - v)]
    have hexp_sq : Real.exp (-yn.y x / 2) ^ 2 = Real.exp (-yn.y x) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    have hle := hsq2 (Real.exp (-yn.y x / 2) * (weightedGrad yn i x - weightedGrad y i x))
      ((Real.exp (-yn.y x / 2) - Real.exp (-y.y x / 2)) * weightedGrad y i x)
    rw [mul_pow, mul_pow, hexp_sq] at hle
    exact hle
  have hsum_le : (∑ i : Fin 3, (yn.grad i x - y.grad i x) ^ 2) ≤
      2 * Real.exp (-yn.y x) * (∑ i : Fin 3, (weightedGrad yn i x - weightedGrad y i x) ^ 2) +
        2 * (Real.exp (-yn.y x / 2) - Real.exp (-y.y x / 2)) ^ 2 *
          (∑ i : Fin 3, weightedGrad y i x ^ 2) := by
    calc
      ∑ i : Fin 3, (yn.grad i x - y.grad i x) ^ 2
        ≤ ∑ i : Fin 3, 2 * (Real.exp (-yn.y x) * (weightedGrad yn i x - weightedGrad y i x) ^ 2 +
            (Real.exp (-yn.y x / 2) - Real.exp (-y.y x / 2)) ^ 2 * weightedGrad y i x ^ 2) :=
          Finset.sum_le_sum fun i _ => hpoint_sq i
      _ = _ := by
          simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum]
          ring
  have hnonneg1 : 0 ≤ ∑ i : Fin 3, (yn.grad i x - y.grad i x) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpow : (∑ i : Fin 3, (yn.grad i x - y.grad i x) ^ 2) ^ 2 ≤
      (2 * Real.exp (-yn.y x) * (∑ i : Fin 3, (weightedGrad yn i x - weightedGrad y i x) ^ 2) +
        2 * (Real.exp (-yn.y x / 2) - Real.exp (-y.y x / 2)) ^ 2 *
          (∑ i : Fin 3, weightedGrad y i x ^ 2)) ^ 2 :=
    pow_le_pow_left₀ hnonneg1 hsum_le 2
  have hsq2 : ∀ u v : ℝ, (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := fun u v => by
    nlinarith [sq_nonneg (u - v)]
  have hcomb := hpow.trans (hsq2 _ _)
  have hexp_sq2 : Real.exp (-yn.y x) ^ 2 = Real.exp (-2 * yn.y x) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  have h128 : 2 * (2 * Real.exp (-yn.y x) * (∑ i : Fin 3, (weightedGrad yn i x - weightedGrad y i x) ^ 2)) ^ 2 ≤
      128 * (∑ i : Fin 3, (weightedGrad yn i x - weightedGrad y i x) ^ 2) ^ 2 := by
    have hnn : 0 ≤ (∑ i : Fin 3, (weightedGrad yn i x - weightedGrad y i x) ^ 2) ^ 2 := sq_nonneg _
    calc
      2 * (2 * Real.exp (-yn.y x) * (∑ i : Fin 3, (weightedGrad yn i x - weightedGrad y i x) ^ 2)) ^ 2
        = 8 * Real.exp (-2 * yn.y x) * (∑ i : Fin 3, (weightedGrad yn i x - weightedGrad y i x) ^ 2) ^ 2 := by
            rw [mul_pow, mul_pow, hexp_sq2]; ring
      _ ≤ 8 * 16 * (∑ i : Fin 3, (weightedGrad yn i x - weightedGrad y i x) ^ 2) ^ 2 := by gcongr
      _ = 128 * (∑ i : Fin 3, (weightedGrad yn i x - weightedGrad y i x) ^ 2) ^ 2 := by ring
  have h8 : 2 * (2 * (Real.exp (-yn.y x / 2) - Real.exp (-y.y x / 2)) ^ 2 *
        (∑ i : Fin 3, weightedGrad y i x ^ 2)) ^ 2 =
      8 * (Real.exp (-yn.y x / 2) - Real.exp (-y.y x / 2)) ^ 4 *
        (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2 := by ring
  linarith

/-- Übertragung der starken `L⁴`-Konvergenz von `Z_n → Z` auf `fieldDistanceFourth (yn n) y 0 → 0`. -/
theorem fieldDistanceFourth_tendsto_of_weighted (yn : ℕ → SegmentProfile) (y : SegmentProfile)
    (hsafe : ∀ n, SafeField (yn n))
    (hint_diff : ∀ n, Integrable (fun x => (∑ i : Fin 3, ((yn n).grad i x - y.grad i x) ^ 2) ^ 2))
    (hint_wdiff : ∀ n, Integrable (fun x => (∑ i : Fin 3, (weightedGrad (yn n) i x - weightedGrad y i x) ^ 2) ^ 2))
    (hint_rem : ∀ n, Integrable (fun x =>
      (Real.exp (-(yn n).y x / 2) - Real.exp (-y.y x / 2)) ^ 4 * (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2))
    (hZ : Tendsto (fun n => ∫ x, (∑ i : Fin 3, (weightedGrad (yn n) i x - weightedGrad y i x) ^ 2) ^ 2)
      atTop (𝓝 0))
    (hR : Tendsto (fun n => ∫ x,
      (Real.exp (-(yn n).y x / 2) - Real.exp (-y.y x / 2)) ^ 4 * (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun n => fieldDistanceFourth (yn n) y 0) atTop (𝓝 0) := by
  have hbound : Tendsto (fun n =>
      128 * (∫ x, (∑ i : Fin 3, (weightedGrad (yn n) i x - weightedGrad y i x) ^ 2) ^ 2) +
      8 * (∫ x, (Real.exp (-(yn n).y x / 2) - Real.exp (-y.y x / 2)) ^ 4 *
        (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2)) atTop (𝓝 0) := by
    simpa using (hZ.const_mul 128).add (hR.const_mul 8)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hbound
    (fun n => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
  have hle : ∫ x, (∑ i : Fin 3, ((yn n).grad i x - y.grad i x) ^ 2) ^ 2 ≤
      128 * (∫ x, (∑ i : Fin 3, (weightedGrad (yn n) i x - weightedGrad y i x) ^ 2) ^ 2) +
      8 * (∫ x, (Real.exp (-(yn n).y x / 2) - Real.exp (-y.y x / 2)) ^ 4 *
        (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint_wdiff n).const_mul 128) ((hint_rem n).const_mul 8)]
    refine integral_mono_ae (hint_diff n) (((hint_wdiff n).const_mul 128).add ((hint_rem n).const_mul 8)) ?_
    filter_upwards [hsafe n] with x hx
    simpa [mul_assoc] using fieldDistanceFourth_integrand_le (yn n) y x hx.1
  simpa [fieldDistanceFourth] using hle

end SSZ.M1

#print axioms SSZ.M1.clarkson_vec_fourth
#print axioms SSZ.M1.clarkson_grad_integral
#print axioms SSZ.M1.strong_L4_of_weak_lsc_and_norm
#print axioms SSZ.M1.weightedGradSq_eq_W4_integrand
#print axioms SSZ.M1.grad_diff_weighted_decomp
#print axioms SSZ.M1.fieldDistanceFourth_integrand_le
#print axioms SSZ.M1.fieldDistanceFourth_tendsto_of_weighted
