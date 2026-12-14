import korrektur.M1MorreyMixed

/-! T06, Prüfebene 5: Nichtvakuität der gemischten Morrey-Abschätzung (O1).

    Die Voraussetzungen von `MorreyMixed` sind für ein nicht triviales Paar gleichzeitig erfüllt
    (v = η₁ mit klassischem Gradienten, g ≠ 0); der Satz `morreyMixed` aus korrektur.M1MorreyMixed
    beruht also nicht auf widersprüchlichen Voraussetzungen.
    Herleitung: HERLEITUNGEN/M1_T06_StufeH_b_MorreyMixed.md, Abschnitt 2 (6).
    Kein sorry, kein Axiom, keine Zusatzvoraussetzung. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Metric ContinuousLinearMap SSZPaper.Korrektur.Analytic
open scoped ContDiff Topology NNReal ENNReal

namespace SSZ.M1

/-! ### Nichtvakuität (Prüfebene 5) -/

/-- **Nichtvakuität von (O1).** Die Voraussetzungen von `MorreyMixed` sind für ein nicht triviales
    Paar gleichzeitig erfüllt: v = η₁ (Abschneider um den Ursprung; v(0) = 1, kompakter Träger) mit
    dem klassischen Gradienten g_i = ∂_i v, und g ist nicht die Nullfunktion (im Punkt √(3/2)·e₀
    ist ∂₀ v = −3·√(3/2) ≠ 0). Die Hypothesen von `morreyMixed` sind also nicht widersprüchlich. -/
theorem morreyMixed_nicht_vakuum :
    ∃ (v : Space → ℝ) (g : Fin 3 → Space → ℝ),
      AEStronglyMeasurable v volume ∧ (∀ i, AEStronglyMeasurable (g i) volume) ∧
      Integrable (fun x => |v x| ^ 6) ∧ Integrable (fun z => gnormSq g z) ∧
      Integrable (fun z => (gnormSq g z) ^ 2) ∧ WeakGradient v g ∧
      v (0 : Space) = 1 ∧ g ≠ 0 := by
  have hR : (0 : ℝ) < 1 := one_pos
  refine ⟨cut (0 : Space) 1,
    fun i z => fderiv ℝ (cut (0 : Space) 1) z (Pi.single i (1 : ℝ)), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_cut 0 1).aestronglyMeasurable
  · intro i
    exact (continuous_partial_cut 0 1 i).aestronglyMeasurable
  · -- |v|⁶ ≤ |v| (wegen 0 ≤ v ≤ 1), und |v| ist stetig mit kompaktem Träger
    refine (((continuous_cut 0 1).abs).integrable_of_hasCompactSupport
      ((cut_hasCompactSupport 0 hR).abs)).mono' ((continuous_cut 0 1).abs.pow 6).aestronglyMeasurable ?_
    filter_upwards with x
    have hle : |cut (0 : Space) 1 x| ≤ 1 :=
      (abs_of_nonneg (cut_nonneg 0 1 x)).le.trans (cut_le_one 0 1 x)
    rw [Real.norm_eq_abs, abs_pow, abs_abs]
    calc |cut (0 : Space) 1 x| ^ 6 = |cut (0 : Space) 1 x| * |cut (0 : Space) 1 x| ^ 5 := by ring
      _ ≤ |cut (0 : Space) 1 x| * 1 :=
          mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (abs_nonneg _) hle 5).trans_eq (one_pow 5)) (abs_nonneg _)
      _ = |cut (0 : Space) 1 x| := mul_one _
  · -- Quadrate der partiellen Ableitungen: stetig, kompakter Träger (Produkt)
    have hi2 : ∀ i, Integrable (fun z => (fderiv ℝ (cut (0 : Space) 1) z (Pi.single i (1 : ℝ))) ^ 2) :=
      fun i => integrable_congr_pointwise (fun z => sq _)
        (((continuous_partial_cut 0 1 i).mul (continuous_partial_cut 0 1 i)).integrable_of_hasCompactSupport
          (hasCompactSupport_mul_right (partial_cut_hasCompactSupport 0 hR i)))
    show Integrable (fun z => ∑ i, (fderiv ℝ (cut (0 : Space) 1) z (Pi.single i (1 : ℝ))) ^ 2)
    exact integrable_finsetSum Finset.univ
      (f := fun i z => (fderiv ℝ (cut (0 : Space) 1) z (Pi.single i (1 : ℝ))) ^ 2)
      (fun i _ => hi2 i)
  · -- (gnormSq g)² ≤ 18·gnormSq g, denn |g| = |∇η₁| ≤ 3√2
    have hi2 : ∀ i, Integrable (fun z => (fderiv ℝ (cut (0 : Space) 1) z (Pi.single i (1 : ℝ))) ^ 2) :=
      fun i => integrable_congr_pointwise (fun z => sq _)
        (((continuous_partial_cut 0 1 i).mul (continuous_partial_cut 0 1 i)).integrable_of_hasCompactSupport
          (hasCompactSupport_mul_right (partial_cut_hasCompactSupport 0 hR i)))
    have hI1 : Integrable (fun z => ∑ i, (fderiv ℝ (cut (0 : Space) 1) z (Pi.single i (1 : ℝ))) ^ 2) :=
      integrable_finsetSum Finset.univ
        (f := fun i z => (fderiv ℝ (cut (0 : Space) 1) z (Pi.single i (1 : ℝ))) ^ 2)
        (fun i _ => hi2 i)
    have hle : ∀ z : Space,
        (∑ i, (fderiv ℝ (cut (0 : Space) 1) z (Pi.single i (1 : ℝ))) ^ 2) ^ 2 ≤
          18 * ∑ i, (fderiv ℝ (cut (0 : Space) 1) z (Pi.single i (1 : ℝ))) ^ 2 := by
      intro z
      have h1 := emag_gradCut_le 0 hR z
      have h2 := pow_le_pow_left₀ (emag_nonneg (gradCut 0 1 z)) h1 2
      have h3 : (emag (gradCut 0 1 z)) ^ 2 =
          ∑ i, (fderiv ℝ (cut (0 : Space) 1) z (Pi.single i (1 : ℝ))) ^ 2 := by
        simpa only [gradCut] using emag_sq (gradCut 0 1 z)
      have h4 : (3 * Real.sqrt 2 / 1) ^ 2 = 18 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      rw [h3, h4] at h2
      have hnn : (0 : ℝ) ≤ ∑ i, (fderiv ℝ (cut (0 : Space) 1) z (Pi.single i (1 : ℝ))) ^ 2 :=
        Finset.sum_nonneg fun i _ => sq_nonneg _
      have hmul := mul_nonneg hnn
        (show (0 : ℝ) ≤ 18 - ∑ i, (fderiv ℝ (cut (0 : Space) 1) z (Pi.single i (1 : ℝ))) ^ 2 by linarith)
      nlinarith
    have hae2 : AEStronglyMeasurable
        (fun z => (∑ i, (fderiv ℝ (cut (0 : Space) 1) z (Pi.single i (1 : ℝ))) ^ 2) ^ 2) volume :=
      (Finset.aestronglyMeasurable_sum (s := Finset.univ)
        (f := fun i (z : Space) => (fderiv ℝ (cut (0 : Space) 1) z (Pi.single i (1 : ℝ))) ^ 2)
        (fun i _ => (continuous_partial_cut 0 1 i).aestronglyMeasurable.pow 2)).pow 2
    show Integrable (fun z => (∑ i, (fderiv ℝ (cut (0 : Space) 1) z (Pi.single i (1 : ℝ))) ^ 2) ^ 2)
    refine (hI1.const_mul 18).mono' hae2 ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hle z
  · -- schwacher Gradient: partielle Integration für die C¹-Funktion η₁ mit kompaktem Träger
    intro i test ht hts
    have htc : Continuous test := ht.continuous
    have hIt : Integrable test := htc.integrable_of_hasCompactSupport hts
    have hIp : Integrable (fun x => fderiv ℝ (cut (0 : Space) 1) x (Pi.single i (1 : ℝ)) * test x) :=
      integrable_bdd_on_compactSupport hIt hts (continuous_partial_cut 0 1 i)
    have hIv : Integrable (fun x => cut (0 : Space) 1 x * fderiv ℝ test x (Pi.single i (1 : ℝ))) :=
      integrable_bdd_on_compactSupport ((partial_cont ht i).integrable_of_hasCompactSupport
        (partial_hasCompactSupport hts i)) (partial_hasCompactSupport hts i) (continuous_cut 0 1)
    have hIprod : Integrable (fun x => cut (0 : Space) 1 x * test x) :=
      integrable_bdd_on_compactSupport hIt hts (continuous_cut 0 1)
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hIp hIv hIprod
      (fun x _ => differentiable_cut 0 1 x) (fun x _ => ht.differentiable (by simp) x)
  · exact cut_eq_one_of_le hR (by simp [Esq])
  · -- g ≠ 0
    intro h
    have hE : Esq (Real.sqrt (3 / 2) • (Pi.single 0 (1 : ℝ) : Space) - 0) = 3 / 2 := by
      show (∑ j, ((Real.sqrt (3 / 2) • (Pi.single 0 (1 : ℝ) : Space) - 0) j) ^ 2) = 3 / 2
      rw [Finset.sum_eq_single 0]
      · simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
        rw [ite_eq_left trivial, mul_one]
        exact Real.sq_sqrt (show (0 : ℝ) ≤ 3 / 2 by norm_num)
      · intro j _ hj
        simp [hj]
      · simp
    have e0 : (Real.sqrt (3 / 2) • (Pi.single 0 (1 : ℝ) : Space) - 0) 0 = Real.sqrt (3 / 2) := by
      simp only [Pi.sub_apply, Pi.zero_apply, sub_zero, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      rw [ite_eq_left trivial, mul_one]
    have e1 : thetaDer (3 / 2 / (1 : ℝ) ^ 2) = -(3 / 2) := by
      norm_num [thetaDer]
    have hs0 : Real.sqrt (3 / 2) ≠ 0 := by positivity
    have h1 := congrFun (congrFun h 0) (Real.sqrt (3 / 2) • (Pi.single 0 (1 : ℝ) : Space))
    rw [fderiv_cut_apply, hE, e1, e0, Pi.zero_apply, one_pow, div_one, mul_one] at h1
    rcases mul_eq_zero.mp h1 with h3 | h3
    · norm_num at h3
    · rcases mul_eq_zero.mp h3 with h4 | h4
      · norm_num at h4
      · exact hs0 h4

end SSZ.M1

#print axioms SSZ.M1.morreyMixed_nicht_vakuum
