import korrektur.M1QuarticLSC

/-!
# Starke L⁶-Feldkonvergenz aus SafeField, lokaler L²-Konvergenz und Tightness (P2)

Dieses Modul beweist den verkürzten Abschluss für die starke `L⁶(ℝ³)`-Konvergenz
des Segmentfeldes ohne allgemeine `L⁶`-Reflexivität:
1. `safeField_abs_le_log4`: Aus `1/4 ≤ exp(y) ≤ 4` f.ü. folgt `|y| ≤ log 4` f.ü.
2. `safeField_diff_sixth_le_sq`: Für zwei `SafeField`-Profile gilt f.ü.
   `(y_n - y)^6 ≤ (2 log 4)^4 (y_n - y)^2`.
3. `real_sub_sixth_le`: Elementare Konvexitätsungleichung `(a - b)^6 ≤ 32 (a^6 + b^6)`.
4. `strong_L6_of_local_L2_and_tight`: Aus `SafeField`, gleichmäßiger äußerer `L⁶`-Tightness
   und lokaler starker `L²`-Konvergenz auf jeder Kugel `EuBall 0 R` folgt die globale
   starke `L⁶(ℝ³)`-Konvergenz `∫ (y_n - y)^6 → 0`.
-/

set_option autoImplicit false
noncomputable section

namespace SSZ.M1

open Filter MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology

/-- Aus `SafeField y` (`1/4 ≤ exp(y) ≤ 4` f.ü.) folgt `|y| ≤ log 4` f.ü. -/
theorem safeField_abs_le_log4 {y : SegmentProfile} (hy : SafeField y) :
    ∀ᵐ x ∂volume, |y.y x| ≤ Real.log 4 := by
  filter_upwards [hy] with x hx
  have h1 : -Real.log 4 ≤ y.y x := by
    have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 4) hx.1
    rw [Real.log_exp, one_div, Real.log_inv] at hlog
    exact hlog
  have h2 : y.y x ≤ Real.log 4 := by
    have hlog := Real.log_le_log (Real.exp_pos _) hx.2
    rw [Real.log_exp] at hlog
    exact hlog
  exact abs_le.mpr ⟨h1, h2⟩

/-- Punktweise `L⁶ ≤ C · L²`-Abschätzung für Differenzen zweier `SafeField`-Profile. -/
theorem safeField_diff_sixth_le_sq {y₁ y₂ : SegmentProfile}
    (hy₁ : SafeField y₁) (hy₂ : SafeField y₂) :
    ∀ᵐ x ∂volume, (y₁.y x - y₂.y x) ^ 6 ≤ (2 * Real.log 4) ^ 4 * (y₁.y x - y₂.y x) ^ 2 := by
  filter_upwards [safeField_abs_le_log4 hy₁, safeField_abs_le_log4 hy₂] with x h1 h2
  have hdiff : |y₁.y x - y₂.y x| ≤ 2 * Real.log 4 := by
    calc
      |y₁.y x - y₂.y x| ≤ |y₁.y x| + |y₂.y x| := abs_sub _ _
      _ ≤ Real.log 4 + Real.log 4 := add_le_add h1 h2
      _ = 2 * Real.log 4 := by ring
  have hsq : (y₁.y x - y₂.y x) ^ 2 ≤ (2 * Real.log 4) ^ 2 := by
    rw [← sq_abs (y₁.y x - y₂.y x)]
    exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
  have h4 : (y₁.y x - y₂.y x) ^ 4 ≤ (2 * Real.log 4) ^ 4 := by
    have h4' : ((y₁.y x - y₂.y x) ^ 2) ^ 2 ≤ ((2 * Real.log 4) ^ 2) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hsq 2
    nlinarith
  have h6 : (y₁.y x - y₂.y x) ^ 6 = (y₁.y x - y₂.y x) ^ 4 * (y₁.y x - y₂.y x) ^ 2 := by ring
  rw [h6]
  exact mul_le_mul_of_nonneg_right h4 (sq_nonneg _)

/-- Elementare Konvexitätsungleichung `(a - b)^6 ≤ 32 (a^6 + b^6)` für alle `a, b : ℝ`. -/
theorem real_sub_sixth_le (a b : ℝ) :
    (a - b) ^ 6 ≤ 32 * (a ^ 6 + b ^ 6) := by
  have h1 : (a - b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
    nlinarith [sq_nonneg (a + b)]
  have h3 : ((a - b) ^ 2) ^ 3 ≤ (2 * (a ^ 2 + b ^ 2)) ^ 3 :=
    pow_le_pow_left₀ (sq_nonneg _) h1 3
  have h3_poly : (a ^ 2 + b ^ 2) ^ 3 ≤ 4 * (a ^ 6 + b ^ 6) := by
    have hsq : 0 ≤ (a ^ 2 - b ^ 2) ^ 2 * (a ^ 2 + b ^ 2) := by positivity
    linarith
  calc
    (a - b) ^ 6 = ((a - b) ^ 2) ^ 3 := by ring
    _ ≤ (2 * (a ^ 2 + b ^ 2)) ^ 3 := h3
    _ = 8 * (a ^ 2 + b ^ 2) ^ 3 := by ring
    _ ≤ 8 * (4 * (a ^ 6 + b ^ 6)) := by linarith
    _ = 32 * (a ^ 6 + b ^ 6) := by ring

/-- **Starke `L⁶(ℝ³)`-Konvergenz aus `SafeField`, lokaler `L²`-Konvergenz und `L⁶`-Tightness:**
Wenn `yn` und `y` `SafeField` erfüllen, `(yn.y - y.y)` lokal in `L²(EuBall 0 R)` gegen `0`
konvergiert und `yn.y^6`, `y.y^6` gleichmäßig klein außerhalb großer Kugeln sind, dann
konvergiert `∫ x, (yn.y x - y.y x)^6 → 0`. -/
theorem strong_L6_of_local_L2_and_tight
    (yn : ℕ → SegmentProfile) (y : SegmentProfile)
    (hyn_safe : ∀ n, SafeField (yn n)) (hy_safe : SafeField y)
    (hlocal : ∀ R > 0,
      Tendsto (fun n => ∫ x in EuBall 0 R, ((yn n).y x - y.y x) ^ 2) atTop (𝓝 0))
    (htight : ∀ ε > 0, ∃ R > 0,
      (∀ n, ∫ x in (EuBall 0 R)ᶜ, ((yn n).y x) ^ 6 < ε) ∧
      (∫ x in (EuBall 0 R)ᶜ, (y.y x) ^ 6 < ε)) :
    Tendsto (fun n => ∫ x, ((yn n).y x - y.y x) ^ 6) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R, hR, hyn_out, hy_out⟩ := htight (ε / 128) (by positivity)
  have hloc := hlocal R hR
  rw [Metric.tendsto_atTop] at hloc
  let K : ℝ := (2 * Real.log 4) ^ 4 + 1
  have hK : 0 < K := by positivity
  obtain ⟨N, hN⟩ := hloc (ε / (2 * K)) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hdiff_int : Integrable (fun x => ((yn n).y x - y.y x) ^ 6) := by
    have hsum_int : Integrable (fun x => 32 * (((yn n).y x) ^ 6 + (y.y x) ^ 6)) := by
      have h1 : Integrable (fun x => ((yn n).y x) ^ 6) := by
        have hi := (yn n).yL6.integrable_norm_rpow (by norm_num) (by norm_num)
        refine hi.congr (Eventually.of_forall fun x => ?_)
        simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat]
        have h6 : |(yn n).y x| ^ (6 : ℕ) = (|(yn n).y x| ^ 2) ^ 3 := by ring
        rw [show |(yn n).y x| ^ (6 : ℝ) = |(yn n).y x| ^ (6 : ℕ) from by norm_cast, h6, sq_abs]
        ring
      have h2 : Integrable (fun x => (y.y x) ^ 6) := by
        have hi := y.yL6.integrable_norm_rpow (by norm_num) (by norm_num)
        refine hi.congr (Eventually.of_forall fun x => ?_)
        simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat]
        have h6 : |y.y x| ^ (6 : ℕ) = (|y.y x| ^ 2) ^ 3 := by ring
        rw [show |y.y x| ^ (6 : ℝ) = |y.y x| ^ (6 : ℕ) from by norm_cast, h6, sq_abs]
        ring
      exact (h1.add h2).const_mul 32
    have hmeas : AEStronglyMeasurable (fun x => ((yn n).y x - y.y x) ^ 6) volume :=
      ((yn n).yL6.aestronglyMeasurable.sub y.yL6.aestronglyMeasurable).pow 6
    refine hsum_int.mono' hmeas (Eventually.of_forall fun x => ?_)
    have hnn : 0 ≤ ((yn n).y x - y.y x) ^ 6 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul]; positivity
    rw [Real.norm_of_nonneg hnn]
    exact real_sub_sixth_le _ _
  have hball_meas : MeasurableSet (EuBall (0 : Space) R) := by
    unfold EuBall Esq
    exact measurableSet_lt (by fun_prop) measurable_const
  have hball_lt_top : volume (EuBall (0 : Space) R) < ⊤ := by
    have hsub : EuBall (0 : Space) R ⊆ Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-R) R := by
      intro x hx j _
      unfold EuBall Esq at hx
      simp only [sub_zero] at hx
      have hxi : (x j) ^ 2 ≤ ∑ i : Fin 3, (x i) ^ 2 :=
        Finset.single_le_sum (f := fun i : Fin 3 => (x i) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      have hsq : (x j) ^ 2 ≤ R ^ 2 := hxi.trans hx.le
      have habs : |x j| ≤ R := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hR.le]
        exact Real.sqrt_le_sqrt hsq
      exact abs_le.mp habs
    have hpi : volume (Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-R) R) < ⊤ := by
      change (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ))
        (Set.pi Set.univ fun _ : Fin 3 => Set.Icc (-R) R) < ⊤
      rw [Measure.pi_pi]
      exact ENNReal.prod_lt_top fun _ _ => measure_Icc_lt_top
    exact (measure_mono hsub).trans_lt hpi
  have hsplit : ∫ x, ((yn n).y x - y.y x) ^ 6 =
      (∫ x in EuBall 0 R, ((yn n).y x - y.y x) ^ 6) +
        (∫ x in (EuBall 0 R)ᶜ, ((yn n).y x - y.y x) ^ 6) :=
    (integral_add_compl hball_meas hdiff_int).symm
  have hin_le : ∫ x in EuBall 0 R, ((yn n).y x - y.y x) ^ 6 ≤
      K * ∫ x in EuBall 0 R, ((yn n).y x - y.y x) ^ 2 := by
    have h2_int : Integrable (fun x => K * ((yn n).y x - y.y x) ^ 2) (volume.restrict (EuBall 0 R)) := by
      have hconst : Integrable (fun _ : Space => K * (2 * Real.log 4) ^ 2)
          (volume.restrict (EuBall 0 R)) :=
        integrableOn_const (hs := hball_lt_top.ne)
      have hmeas : AEStronglyMeasurable (fun x => K * ((yn n).y x - y.y x) ^ 2)
          (volume.restrict (EuBall 0 R)) :=
        (((yn n).yL6.aestronglyMeasurable.sub y.yL6.aestronglyMeasurable).pow 2 |>.const_mul K).restrict
      refine hconst.mono' hmeas ?_
      filter_upwards [ae_restrict_of_ae (safeField_abs_le_log4 (hyn_safe n)),
        ae_restrict_of_ae (safeField_abs_le_log4 hy_safe)] with x hx1 hx2
      have hdiff : |((yn n).y x - y.y x)| ≤ 2 * Real.log 4 := by
        calc
          |((yn n).y x - y.y x)| ≤ |(yn n).y x| + |y.y x| := abs_sub _ _
          _ ≤ Real.log 4 + Real.log 4 := add_le_add hx1 hx2
          _ = 2 * Real.log 4 := by ring
      have hsq : ((yn n).y x - y.y x) ^ 2 ≤ (2 * Real.log 4) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
      rw [Real.norm_of_nonneg (mul_nonneg hK.le (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left hsq hK.le
    have hae : (fun x => ((yn n).y x - y.y x) ^ 6) ≤ᵐ[volume.restrict (EuBall 0 R)]
        fun x => K * ((yn n).y x - y.y x) ^ 2 := by
      filter_upwards [ae_restrict_of_ae (safeField_diff_sixth_le_sq (hyn_safe n) hy_safe)] with x hx
      have hK_le : (2 * Real.log 4) ^ 4 ≤ K := by dsimp [K]; linarith
      exact hx.trans (mul_le_mul_of_nonneg_right hK_le (sq_nonneg _))
    calc
      ∫ x in EuBall 0 R, ((yn n).y x - y.y x) ^ 6
          ≤ ∫ x in EuBall 0 R, K * ((yn n).y x - y.y x) ^ 2 :=
        integral_mono_ae hdiff_int.integrableOn h2_int hae
      _ = K * ∫ x in EuBall 0 R, ((yn n).y x - y.y x) ^ 2 := integral_const_mul K _
  have hout_le : ∫ x in (EuBall 0 R)ᶜ, ((yn n).y x - y.y x) ^ 6 ≤
      32 * ((∫ x in (EuBall 0 R)ᶜ, ((yn n).y x) ^ 6) +
        (∫ x in (EuBall 0 R)ᶜ, (y.y x) ^ 6)) := by
    have h1 : Integrable (fun x => ((yn n).y x) ^ 6) (volume.restrict (EuBall 0 R)ᶜ) := by
      have hi : Integrable (fun x => ((yn n).y x) ^ 6) := by
        have hi0 := (yn n).yL6.integrable_norm_rpow (by norm_num) (by norm_num)
        refine hi0.congr (Eventually.of_forall fun x => ?_)
        simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat]
        have h6 : |(yn n).y x| ^ (6 : ℕ) = (|(yn n).y x| ^ 2) ^ 3 := by ring
        rw [show |(yn n).y x| ^ (6 : ℝ) = |(yn n).y x| ^ (6 : ℕ) from by norm_cast, h6, sq_abs]
        ring
      exact hi.integrableOn
    have h2 : Integrable (fun x => (y.y x) ^ 6) (volume.restrict (EuBall 0 R)ᶜ) := by
      have hi : Integrable (fun x => (y.y x) ^ 6) := by
        have hi0 := y.yL6.integrable_norm_rpow (by norm_num) (by norm_num)
        refine hi0.congr (Eventually.of_forall fun x => ?_)
        simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat]
        have h6 : |y.y x| ^ (6 : ℕ) = (|y.y x| ^ 2) ^ 3 := by ring
        rw [show |y.y x| ^ (6 : ℝ) = |y.y x| ^ (6 : ℕ) from by norm_cast, h6, sq_abs]
        ring
      exact hi.integrableOn
    have hint_rhs : Integrable (fun x => 32 * (((yn n).y x) ^ 6 + (y.y x) ^ 6))
        (volume.restrict (EuBall 0 R)ᶜ) := (h1.add h2).const_mul 32
    have hmono := integral_mono hdiff_int.integrableOn hint_rhs
      (fun x => real_sub_sixth_le ((yn n).y x) (y.y x))
    rwa [integral_const_mul, integral_add h1 h2] at hmono
  have hloc_n : ∫ x in EuBall 0 R, ((yn n).y x - y.y x) ^ 2 < ε / (2 * K) := by
    have hd := hN n hn
    have hnn : 0 ≤ ∫ x in EuBall 0 R, ((yn n).y x - y.y x) ^ 2 :=
      setIntegral_nonneg hball_meas fun _ _ => sq_nonneg _
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at hd
  have hin_lt : ∫ x in EuBall 0 R, ((yn n).y x - y.y x) ^ 6 < ε / 2 := by
    have hmul : K * ∫ x in EuBall 0 R, ((yn n).y x - y.y x) ^ 2 < K * (ε / (2 * K)) :=
      mul_lt_mul_of_pos_left hloc_n hK
    have hKeq : K * (ε / (2 * K)) = ε / 2 := by field_simp [hK.ne']
    linarith
  have hout_lt : ∫ x in (EuBall 0 R)ᶜ, ((yn n).y x - y.y x) ^ 6 < ε / 2 := by
    have hsum_out : (∫ x in (EuBall 0 R)ᶜ, ((yn n).y x) ^ 6) +
        (∫ x in (EuBall 0 R)ᶜ, (y.y x) ^ 6) < ε / 64 := by
      linarith [hyn_out n, hy_out]
    linarith
  have htot_nn : 0 ≤ ∫ x, ((yn n).y x - y.y x) ^ 6 :=
    integral_nonneg fun x => by
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul]; positivity
  rw [Real.dist_eq, sub_zero, abs_of_nonneg htot_nn, hsplit]
  linarith

end SSZ.M1

#print axioms SSZ.M1.safeField_abs_le_log4
#print axioms SSZ.M1.safeField_diff_sixth_le_sq
#print axioms SSZ.M1.real_sub_sixth_le
#print axioms SSZ.M1.strong_L6_of_local_L2_and_tight
