/-
  M1H1Compactness.lean — Konkrete H¹-zu-L²-Kompaktheit (Rellich–Kondrachov auf ℝ³)

  Beweist ohne Arzelà–Ascoli oder abstrakte Sobolev-Bibliothek:
  1. `exists_smooth_compact_L2_close`: `C_c^∞(ℝ³)` ist dicht in `L²(ℝ³)`.
  2. `L2_translate_le_of_weakGradient`: Für `f, g i ∈ L²(ℝ³)` mit `WeakGradient f g` gilt
     `‖f(· - h) - f‖_{L²} ≤ ∑ i, |h i| * ‖g i‖_{L²}`.
  3. `h1_tight_weak_implies_strong_L2`: Schwache `L²`-Konvergenz + gleichmäßige `H¹`-Schranke
     + `L²`-Tightness impliziert starke `L²`-Konvergenz.
-/

import korrektur.M1L2Kompaktheit
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.MeasureTheory.Function.ContinuousMapDense

namespace SSZ.M1

open SSZPaper.Korrektur.Analytic
open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace ContDiff Convolution

noncomputable section

/-! ### 1. Dichte von `C_c^∞(ℝ³)` in `L²(ℝ³)` -/

theorem exists_smooth_compact_L2_close {f : Space → ℝ} (hf : MemLp f 2 volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : Space → ℝ, ContDiff ℝ ∞ φ ∧ HasCompactSupport φ ∧
      ∫ x, (f x - φ x) ^ 2 ≤ ε := by
  have hε4 : 0 < ε / 4 := by linarith
  have hf' : MemLp f (ENNReal.ofReal 2) volume := by simpa using hf
  obtain ⟨g, hg_supp, hg_int, hg_cont, hg_mem⟩ :=
    hf'.exists_hasCompactSupport_integral_rpow_sub_le (p := 2) (by norm_num) hε4
  have hg_mem2 : MemLp g 2 volume := by simpa using hg_mem
  have hg_uc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  -- Wähle Radius `R ≥ 0` so, dass `tsupport g ⊆ closedBall 0 R`, also `supp(φ_δ ⋆ g) ⊆ closedBall 0 (R + 1)`
  obtain ⟨R₀, hR₀⟩ := hg_supp.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0
  have hR_nonneg : 0 ≤ R := le_max_right _ _
  have hR : tsupport g ⊆ closedBall 0 R :=
    hR₀.trans (closedBall_subset_closedBall (le_max_left _ _))
  have hvol : 0 < (volume (closedBall (0 : Space) (R + 1))).toReal := by
    have hpos : 0 < volume (closedBall (0 : Space) (R + 1)) :=
      Measure.measure_pos_of_nonempty_interior _ ⟨0, by
        rw [interior_closedBall 0 (by linarith)]
        exact mem_ball_self (by linarith)⟩
    exact ENNReal.toReal_pos hpos.ne' (measure_closedBall_lt_top).ne
  let η : ℝ := Real.sqrt (ε / (4 * (volume (closedBall (0 : Space) (R + 1))).toReal))
  have hη : 0 < η := Real.sqrt_pos.mpr (div_pos hε (mul_pos (by norm_num) hvol))
  obtain ⟨δ, hδ, hgδ⟩ := Metric.uniformContinuous_iff.mp hg_uc η hη
  let δ' := min δ 1
  have hδ' : 0 < δ' := lt_min hδ zero_lt_one
  let bump : ContDiffBump (0 : Space) := ⟨δ' / 2, δ', half_pos hδ', half_lt_self hδ'⟩
  let φ : Space → ℝ := bump.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g
  have hφ_cd : ContDiff ℝ ∞ φ :=
    bump.hasCompactSupport_normed.contDiff_convolution_left _ bump.contDiff_normed
      hg_cont.locallyIntegrable
  have hφ_supp : HasCompactSupport φ :=
    bump.hasCompactSupport_normed.convolution _ hg_supp
  have hφ_dist : ∀ x, |g x - φ x| ≤ η := by
    intro x
    rw [abs_sub_comm, ← Real.dist_eq]
    refine bump.dist_normed_convolution_le hg_cont.aestronglyMeasurable fun y hy => ?_
    exact (hgδ (lt_of_lt_of_le (mem_ball_iff_norm.mp (by simpa using hy)) (min_le_left _ _))).le
  have hφ_zero_out : ∀ x ∉ closedBall (0 : Space) (R + 1), g x = 0 ∧ φ x = 0 := by
    intro x hx
    have hxg : g x = 0 := by
      by_contra hne
      have hmem : x ∈ tsupport g := subset_tsupport g hne
      have hxR := hR hmem
      exact hx (closedBall_subset_closedBall (by linarith) hxR)
    have hxφ : φ x = 0 := by
      dsimp [φ]
      rw [convolution_eq_right' _ bump.support_normed_eq.subset]
      · simp [hxg]
      · intro y hy
        by_contra hne
        rw [hxg] at hne
        have hyR := hR (subset_tsupport g hne)
        have hdist : dist y 0 ≤ R := hyR
        have hxy : dist x y < δ' := by simpa [mem_ball, dist_comm] using hy
        have hxR1 : dist x 0 ≤ R + 1 := by
          calc dist x 0 ≤ dist x y + dist y 0 := dist_triangle x y 0
            _ ≤ δ' + R := add_le_add hxy.le hdist
            _ ≤ 1 + R := add_le_add (min_le_right _ _) le_rfl
            _ = R + 1 := by ring
        exact hx hxR1
    exact ⟨hxg, hxφ⟩
  have hφ_mem : MemLp φ 2 volume := hφ_cd.continuous.memLp_of_hasCompactSupport hφ_supp
  have hgφ_int : Integrable (fun x => (g x - φ x) ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using (hg_mem2.sub hφ_mem).integrable_sq
  have hgφ_le : ∫ x, (g x - φ x) ^ 2 ≤ ε / 4 := by
    have hind : (fun x => (g x - φ x) ^ 2) =
        (closedBall (0 : Space) (R + 1)).indicator (fun x => (g x - φ x) ^ 2) := by
      ext x
      by_cases hx : x ∈ closedBall (0 : Space) (R + 1)
      · simp [Set.indicator_of_mem hx]
      · have ⟨h1, h2⟩ := hφ_zero_out x hx
        simp [Set.indicator_of_notMem hx, h1, h2]
    rw [hind, integral_indicator measurableSet_closedBall]
    have hconst : IntegrableOn (fun _ : Space => η ^ 2) (closedBall (0 : Space) (R + 1)) volume :=
      integrableOn_const (hs := measure_closedBall_lt_top.ne)
    calc ∫ x in closedBall (0 : Space) (R + 1), (g x - φ x) ^ 2
        ≤ ∫ _ in closedBall (0 : Space) (R + 1), η ^ 2 := by
          refine setIntegral_mono_on (hgφ_int.integrableOn) hconst measurableSet_closedBall ?_
          intro x _
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hφ_dist x) 2
      _ = (volume (closedBall (0 : Space) (R + 1))).toReal * η ^ 2 := by
          simp [Measure.real, smul_eq_mul]
      _ = (volume (closedBall (0 : Space) (R + 1))).toReal *
            (ε / (4 * (volume (closedBall (0 : Space) (R + 1))).toReal)) := by
          dsimp [η]
          rw [Real.sq_sqrt (div_pos hε (mul_pos (by norm_num) hvol)).le]
      _ = ε / 4 := by
          have hne : (volume (closedBall (0 : Space) (R + 1))).toReal ≠ 0 := hvol.ne'
          field_simp
  have hf_sub : ∫ x, (f x - g x) ^ 2 ≤ ε / 4 := by
    refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun x => ?_))) hg_int
    simp [Real.norm_eq_abs, sq_abs]
  have hfg_int : Integrable (fun x => (f x - g x) ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using (hf.sub hg_mem2).integrable_sq
  have hfφ_int : Integrable (fun x => (f x - φ x) ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using (hf.sub hφ_mem).integrable_sq
  refine ⟨φ, hφ_cd, hφ_supp, ?_⟩
  have htri : ∫ x, (f x - φ x) ^ 2 ≤ ∫ x, (2 * (f x - g x) ^ 2 + 2 * (g x - φ x) ^ 2) := by
    refine integral_mono hfφ_int ((hfg_int.const_mul 2).add (hgφ_int.const_mul 2)) fun x => ?_
    nlinarith [sq_nonneg ((f x - g x) - (g x - φ x))]
  rw [integral_add (hfg_int.const_mul 2) (hgφ_int.const_mul 2),
    integral_const_mul, integral_const_mul] at htri
  linarith

/-! ### 2. `L²`-Translationsabschätzung aus `WeakGradient` -/

private theorem memLp_comp_sub {f : Space → ℝ} (hf : MemLp f 2 volume) (h : Space) :
    MemLp (fun x => f (x - h)) 2 volume := by
  have hmp : MeasurePreserving (fun x : Space => x - h) volume volume :=
    measurePreserving_sub_right volume h
  exact hf.comp_measurePreserving hmp

private theorem memLp_comp_add {φ : Space → ℝ} (hφ : MemLp φ 2 volume) (h : Space) :
    MemLp (fun x => φ (x + h)) 2 volume := by
  have hmp : MeasurePreserving (fun x : Space => x + h) volume volume :=
    measurePreserving_add_right volume h
  exact hφ.comp_measurePreserving hmp

private theorem integral_mul_comp_add_eq {f φ : Space → ℝ} (_hf : MemLp f 2 volume)
    (_hφ : MemLp φ 2 volume) (h : Space) :
    ∫ x, f (x - h) * φ x = ∫ x, f x * φ (x + h) := by
  rw [← integral_sub_right_eq_self (fun y => f y * φ (y + h)) h]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [sub_add_cancel]

private theorem test_sub_eq_intervalIntegral {φ : Space → ℝ} (hφ : ContDiff ℝ ∞ φ) (x h : Space) :
    φ (x + h) - φ x =
      ∫ t in (0 : ℝ)..1, ∑ i : Fin 3, h i * (fderiv ℝ φ (x + t • h)) (Pi.single i (1 : ℝ)) := by
  let γ : ℝ → ℝ := fun t => φ (x + t • h)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt γ (∑ i : Fin 3, h i * (fderiv ℝ φ (x + t • h)) (Pi.single i (1 : ℝ))) t := by
    intro t _
    have hφ1 : HasFDerivAt φ (fderiv ℝ φ (x + t • h)) (x + t • h) :=
      (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hline : HasDerivAt (fun s : ℝ => x + s • h) h t := by
      simpa using ((hasDerivAt_id t).smul_const h).const_add x
    have hcomp := hφ1.comp_hasDerivAt t hline
    have hsum : (fderiv ℝ φ (x + t • h)) h =
        ∑ i : Fin 3, h i * (fderiv ℝ φ (x + t • h)) (Pi.single i (1 : ℝ)) := by
      have hdecomp : h = ∑ i : Fin 3, h i • Pi.single i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rhs; rw [hdecomp]
      simp [map_sum, map_smul, smul_eq_mul]
    rw [hsum] at hcomp
    exact hcomp
  have hcont : Continuous (fun t : ℝ => ∑ i : Fin 3, h i * (fderiv ℝ φ (x + t • h)) (Pi.single i (1 : ℝ))) := by
    refine continuous_finsetSum Finset.univ fun i _ => continuous_const.mul ?_
    exact ((hφ.continuous_fderiv (by simp)).comp (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  simpa [γ] using hi.symm

theorem l2_inner_le_sqrt_mul_sqrt {u v : Space → ℝ}
    (hu : MemLp u 2 volume) (hv : MemLp v 2 volume) :
    |∫ x, u x * v x| ≤ Real.sqrt (∫ x, u x ^ 2) * Real.sqrt (∫ x, v x ^ 2) := by
  have heq : ∫ x, u x * v x = ⟪hu.toLp _, hv.toLp _⟫_ℝ := by
    rw [L2.inner_def]
    refine (integral_congr_ae ?_).symm
    filter_upwards [hu.coeFn_toLp, hv.coeFn_toLp] with x hx1 hx2
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hx1, hx2]; ring
  have hnu : ‖hu.toLp _‖ = Real.sqrt (∫ x, u x ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hu.coeFn_toLp] with x hx
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hx, sq]
  have hnv : ‖hv.toLp _‖ = Real.sqrt (∫ x, v x ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [hv.coeFn_toLp] with x hx
    simp only [RCLike.inner_apply, conj_trivial]
    rw [hx, sq]
  rw [heq, ← hnu, ← hnv]
  exact abs_real_inner_le_norm _ _

theorem L2_translate_le_of_weakGradient
    {f : Space → ℝ} {g : Fin 3 → Space → ℝ}
    (hf : MemLp f 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hw : WeakGradient f g) (h : Space) :
    ∫ x, (f (x - h) - f x) ^ 2 ≤ (∑ i : Fin 3, |h i| * Real.sqrt (∫ x, g i x ^ 2)) ^ 2 := by
  let C : ℝ := ∑ i : Fin 3, |h i| * Real.sqrt (∫ x, g i x ^ 2)
  have hC_nonneg : 0 ≤ C := Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  -- Schritt A: Für jedes `φ ∈ C_c^∞(ℝ³)` gilt `|∫ (f(x-h) - f x) φ x| ≤ C * ‖φ‖₂`.
  have htest_bound : ∀ (φ : Space → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      |∫ x, (f (x - h) - f x) * φ x| ≤ C * Real.sqrt (∫ x, φ x ^ 2) := by
    intro φ hφ hsupp
    have hφ_mem : MemLp φ 2 volume := hφ.continuous.memLp_of_hasCompactSupport hsupp
    have hf_sub : ∫ x, (f (x - h) - f x) * φ x = ∫ x, f x * (φ (x + h) - φ x) := by
      have h1 : Integrable (fun x => f (x - h) * φ x) := (memLp_comp_sub hf h).integrable_mul hφ_mem
      have h2 : Integrable (fun x => f x * φ x) := hf.integrable_mul hφ_mem
      have h3 : Integrable (fun x => f x * φ (x + h)) := hf.integrable_mul (memLp_comp_add hφ_mem h)
      calc ∫ x, (f (x - h) - f x) * φ x
          = ∫ x, (f (x - h) * φ x - f x * φ x) := by
            refine integral_congr_ae (Eventually.of_forall fun x => ?_); ring
        _ = (∫ x, f (x - h) * φ x) - ∫ x, f x * φ x := integral_sub h1 h2
        _ = (∫ x, f x * φ (x + h)) - ∫ x, f x * φ x := by rw [integral_mul_comp_add_eq hf hφ_mem h]
        _ = ∫ x, (f x * φ (x + h) - f x * φ x) := (integral_sub h3 h2).symm
        _ = ∫ x, f x * (φ (x + h) - φ x) := by
            refine integral_congr_ae (Eventually.of_forall fun x => ?_); ring
    rw [hf_sub]
    -- Ersetze `φ(x + h) - φ x` durch `∫₀¹ ∑ᵢ hᵢ ∂ᵢφ(x + t • h) dt`
    have heq_int : ∫ x, f x * (φ (x + h) - φ x) =
        ∫ x, ∫ t in Set.Ioc (0 : ℝ) 1,
          f x * (∑ i : Fin 3, h i * (fderiv ℝ φ (x + t • h)) (Pi.single i (1 : ℝ))) := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [test_sub_eq_intervalIntegral hφ x h, intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      exact (integral_const_mul _ _).symm
    let F : Space → ℝ → ℝ := fun x t =>
      f x * (∑ i : Fin 3, h i * (fderiv ℝ φ (x + t • h)) (Pi.single i (1 : ℝ)))
    have hF_int : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
      obtain ⟨R₀, hR₀⟩ := (hsupp.fderiv ℝ).isBounded.subset_closedBall 0
      let R : ℝ := max R₀ 0 + ‖h‖ + 1
      have hsupp_ball : ∀ x t, t ∈ Set.Ioc (0 : ℝ) 1 → x ∉ closedBall (0 : Space) R →
          fderiv ℝ φ (x + t • h) = 0 := by
        intro x t ht hx
        by_contra hne
        have hmem : x + t • h ∈ tsupport (fderiv ℝ φ) := subset_tsupport _ hne
        have h1 : dist (x + t • h) 0 ≤ max R₀ 0 :=
          (closedBall_subset_closedBall (le_max_left _ _)) (hR₀ hmem)
        have ht1 : |t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
        have h2 : dist x 0 ≤ max R₀ 0 + ‖h‖ := by
          calc dist x 0 = ‖x‖ := dist_zero_right x
            _ = ‖(x + t • h) - t • h‖ := by simp
            _ ≤ ‖x + t • h‖ + ‖t • h‖ := norm_sub_le _ _
            _ = dist (x + t • h) 0 + |t| * ‖h‖ := by rw [dist_zero_right, norm_smul, Real.norm_eq_abs]
            _ ≤ max R₀ 0 + 1 * ‖h‖ := add_le_add h1 (mul_le_mul_of_nonneg_right ht1 (norm_nonneg _))
            _ = max R₀ 0 + ‖h‖ := by ring
        exact hx (mem_closedBall.mpr (by dsimp [R]; linarith))
      obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ y : Space,
          |∑ i : Fin 3, h i * (fderiv ℝ φ y) (Pi.single i (1 : ℝ))| ≤ M := by
        have hcont_g : Continuous (fun y => |∑ i : Fin 3, h i * (fderiv ℝ φ y) (Pi.single i (1 : ℝ))|) :=
          Continuous.abs <| continuous_finsetSum Finset.univ fun i _ =>
            continuous_const.mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
        obtain ⟨M₀, hM₀⟩ := isCompact_closedBall (0 : Space) (max R₀ 0) |>.exists_bound_of_continuousOn
          hcont_g.continuousOn
        refine ⟨max M₀ 0, fun y => ?_⟩
        by_cases hy : y ∈ closedBall (0 : Space) (max R₀ 0)
        · have hb := hM₀ y hy
          rw [Real.norm_of_nonneg (abs_nonneg _)] at hb
          exact hb.trans (le_max_left _ _)
        · have hy0 : fderiv ℝ φ y = 0 := by
            by_contra hne
            exact hy (closedBall_subset_closedBall (le_max_left _ _) (hR₀ (subset_tsupport _ hne)))
          simp [hy0]
      have hdom_x : Integrable (fun x => M * |f x| * (closedBall (0 : Space) R).indicator (fun _ => (1 : ℝ)) x) volume := by
        have h1 : Integrable (fun x => (closedBall (0 : Space) R).indicator (fun _ => (1 : ℝ)) x * (M * |f x|)) volume := by
          have hmem_ind : MemLp ((closedBall (0 : Space) R).indicator (fun _ => (1 : ℝ))) 2 volume := by
            have hind_int : Integrable (fun x => ((closedBall (0 : Space) R).indicator (fun _ => (1 : ℝ)) x) ^ 2) volume := by
              have : (fun x => ((closedBall (0 : Space) R).indicator (fun _ => (1 : ℝ)) x) ^ 2) =
                  (closedBall (0 : Space) R).indicator (fun _ => (1 : ℝ)) := by
                ext x; by_cases hx : x ∈ closedBall 0 R <;> simp [hx]
              rw [this]
              exact integrableOn_const (hs := measure_closedBall_lt_top.ne) |>.integrable_indicator measurableSet_closedBall
            exact (memLp_two_iff_integrable_sq (aestronglyMeasurable_const.indicator measurableSet_closedBall)).mpr hind_int
          exact hmem_ind.integrable_mul (hf.norm.const_mul M)
        refine h1.congr (Eventually.of_forall fun x => ?_); ring
      have hdom_prod : Integrable (fun p : Space × ℝ =>
          M * |f p.1| * (closedBall (0 : Space) R).indicator (fun _ => (1 : ℝ)) p.1)
          (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
        have h1 : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        simpa using hdom_x.mul_prod h1
      have hF_aem : AEStronglyMeasurable (Function.uncurry F) (volume.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))) := by
        have hcd : Continuous (fun p : Space × ℝ =>
            ∑ i : Fin 3, h i * (fderiv ℝ φ (p.1 + p.2 • h)) (Pi.single i (1 : ℝ))) :=
          continuous_finsetSum Finset.univ fun i _ => continuous_const.mul
            (((hφ.continuous_fderiv (by simp)).comp (continuous_fst.add (continuous_snd.smul continuous_const))).clm_apply continuous_const)
        exact (hf.aestronglyMeasurable.comp_fst).mul hcd.aestronglyMeasurable
      refine hdom_prod.mono' hF_aem ?_
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)] with p hp
      dsimp only [Function.uncurry, F]
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hx : p.1 ∈ closedBall (0 : Space) R
      · simp only [Set.indicator_of_mem hx, mul_one]
        rw [mul_comm M]
        exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
      · have h0 := hsupp_ball p.1 p.2 hp hx
        simp [h0, Set.indicator_of_notMem hx]
    rw [heq_int, integral_integral_swap hF_int]
    have ht_bound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        |∫ x, F x t| ≤ C * Real.sqrt (∫ x, φ x ^ 2) := by
      intro t _
      let φt : Space → ℝ := fun y => φ (y + t • h)
      have hφt_cd : ContDiff ℝ ∞ φt :=
        hφ.comp (contDiff_id.add contDiff_const)
      have hφt_supp : HasCompactSupport φt :=
        hsupp.comp_homeomorph (Homeomorph.addRight (t • h))
      have hφt_mem : MemLp φt 2 volume := hφt_cd.continuous.memLp_of_hasCompactSupport hφt_supp
      have hsum_x : (fun x => F x t) =
          fun x => ∑ i : Fin 3, h i * (f x * (fderiv ℝ φt x) (Pi.single i (1 : ℝ))) := by
        ext x
        dsimp [F]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hfd : fderiv ℝ φt x = fderiv ℝ φ (x + t • h) := by
          have h1 : HasFDerivAt φ (fderiv ℝ φ (x + t • h)) (x + t • h) :=
            (hφ.differentiable (by simp)).differentiableAt.hasFDerivAt
          have h2 : HasFDerivAt (fun y => y + t • h) (ContinuousLinearMap.id ℝ Space) x :=
            (hasFDerivAt_id x).add_const (t • h)
          exact (h1.comp x h2).fderiv
        rw [hfd]
        ring
      have hint_term : ∀ i : Fin 3,
          Integrable (fun x => h i * (f x * (fderiv ℝ φt x) (Pi.single i (1 : ℝ)))) volume := by
        intro i
        have hd_mem : MemLp (fun x => (fderiv ℝ φt x) (Pi.single i (1 : ℝ))) 2 volume := by
          have hc : Continuous (fun x => (fderiv ℝ φt x) (Pi.single i (1 : ℝ))) :=
            ((hφt_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
          have hs : HasCompactSupport (fun x => (fderiv ℝ φt x) (Pi.single i (1 : ℝ))) := by
            change HasCompactSupport ((fun L : Space →L[ℝ] ℝ => L (Pi.single i (1 : ℝ))) ∘ fderiv ℝ φt)
            exact (hφt_supp.fderiv ℝ).comp_left rfl
          exact hc.memLp_of_hasCompactSupport hs
        exact (hf.integrable_mul hd_mem).const_mul (h i)
      rw [hsum_x, integral_finsetSum Finset.univ fun i _ => hint_term i]
      have hweak_term : ∀ i : Fin 3,
          ∫ x, h i * (f x * (fderiv ℝ φt x) (Pi.single i (1 : ℝ))) =
          -(h i * ∫ x, g i x * φt x) := by
        intro i
        rw [integral_const_mul, hw i φt hφt_cd hφt_supp]
        ring
      simp_rw [hweak_term, Finset.sum_neg_distrib, abs_neg]
      calc |∑ i : Fin 3, h i * ∫ x, g i x * φt x|
          ≤ ∑ i : Fin 3, |h i * ∫ x, g i x * φt x| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin 3, |h i| * |∫ x, g i x * φt x| := by
            refine Finset.sum_congr rfl fun i _ => abs_mul _ _
        _ ≤ ∑ i : Fin 3, |h i| * (Real.sqrt (∫ x, g i x ^ 2) * Real.sqrt (∫ x, φt x ^ 2)) := by
            refine Finset.sum_le_sum fun i _ =>
              mul_le_mul_of_nonneg_left (l2_inner_le_sqrt_mul_sqrt (hg i) hφt_mem) (abs_nonneg _)
        _ = (∑ i : Fin 3, |h i| * Real.sqrt (∫ x, g i x ^ 2)) * Real.sqrt (∫ x, φt x ^ 2) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => by ring
        _ = C * Real.sqrt (∫ x, φ x ^ 2) := by
            congr 2
            exact integral_add_right_eq_self (fun y => φ y ^ 2) (t • h)
    have hnorm_Ioc : ‖∫ t in Set.Ioc (0 : ℝ) 1, ∫ x, F x t‖ ≤
        ∫ _ in Set.Ioc (0 : ℝ) 1, C * Real.sqrt (∫ x, φ x ^ 2) := by
      refine norm_integral_le_of_norm_le (integrableOn_const (hs := measure_Ioc_lt_top.ne)) ?_
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards with t ht
      rw [Real.norm_eq_abs]
      exact ht_bound t ht
    simpa [Real.norm_eq_abs, Measure.real, smul_eq_mul] using hnorm_Ioc
  -- Schritt B: Dichtheit von `C_c^∞` liefert `∫ (f(x-h) - f x)² ≤ C²`
  let u : Space → ℝ := fun x => f (x - h) - f x
  have hu_mem : MemLp u 2 volume := (memLp_comp_sub hf h).sub hf
  have hu_int : Integrable (fun x => u x ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using hu_mem.integrable_sq
  let Nu : ℝ := Real.sqrt (∫ x, u x ^ 2)
  have hNu_nonneg : 0 ≤ Nu := Real.sqrt_nonneg _
  have hNu_sq : Nu ^ 2 = ∫ x, u x ^ 2 := Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
  suffices hNu_le : Nu ≤ C by
    rw [← hNu_sq]
    exact pow_le_pow_left₀ hNu_nonneg hNu_le 2
  by_contra hlt
  push Not at hlt
  have hdiff : 0 < Nu - C := sub_pos.mpr hlt
  have hNu_pos : 0 < Nu := lt_of_le_of_lt hC_nonneg hlt
  let δ : ℝ := min 1 ((Nu * (Nu - C)) / (2 * (C + Nu + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos (mul_pos hNu_pos hdiff) (by positivity))
  obtain ⟨φ, hφ_cd, hφ_supp, hφ_close⟩ := exists_smooth_compact_L2_close hu_mem (ε := δ ^ 2) (sq_pos_of_pos hδ)
  have hφ_mem : MemLp φ 2 volume := hφ_cd.continuous.memLp_of_hasCompactSupport hφ_supp
  have hNu_sub : Real.sqrt (∫ x, (u x - φ x) ^ 2) ≤ δ := by
    calc Real.sqrt (∫ x, (u x - φ x) ^ 2) ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt hφ_close
      _ = δ := Real.sqrt_sq hδ.le
  have hφ_norm : Real.sqrt (∫ x, φ x ^ 2) ≤ Nu + δ := by
    have htri : Real.sqrt (∫ x, φ x ^ 2) = ‖hφ_mem.toLp _‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [hφ_mem.coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx, sq]
    have htri_u : Nu = ‖hu_mem.toLp _‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
      dsimp [Nu]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [hu_mem.coeFn_toLp] with x hx
      simp only [conj_trivial]; rw [hx, sq]
    have htri_d : Real.sqrt (∫ x, (u x - φ x) ^ 2) = ‖hu_mem.toLp _ - hφ_mem.toLp _‖ := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (hu_mem.toLp _) (hφ_mem.toLp _), hu_mem.coeFn_toLp, hφ_mem.coeFn_toLp]
        with x hx hx1 hx2
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx, Pi.sub_apply, hx1, hx2]; ring
    rw [htri]
    calc ‖hφ_mem.toLp _‖ = ‖hu_mem.toLp _ - (hu_mem.toLp _ - hφ_mem.toLp _)‖ := by congr 1; abel
      _ ≤ ‖hu_mem.toLp _‖ + ‖hu_mem.toLp _ - hφ_mem.toLp _‖ := norm_sub_le _ _
      _ = Nu + Real.sqrt (∫ x, (u x - φ x) ^ 2) := by rw [← htri_u, ← htri_d]
      _ ≤ Nu + δ := add_le_add le_rfl hNu_sub
  have hu_split : Nu ^ 2 = (∫ x, u x * φ x) + ∫ x, u x * (u x - φ x) := by
    rw [hNu_sq]
    calc ∫ x, u x ^ 2 = ∫ x, (u x * φ x + u x * (u x - φ x)) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_); ring
      _ = (∫ x, u x * φ x) + ∫ x, u x * (u x - φ x) :=
          integral_add (hu_mem.integrable_mul hφ_mem) (hu_mem.integrable_mul (hu_mem.sub hφ_mem))
  have ht1 : ∫ x, u x * φ x ≤ C * (Nu + δ) :=
    (le_abs_self _).trans ((htest_bound φ hφ_cd hφ_supp).trans
      (mul_le_mul_of_nonneg_left hφ_norm hC_nonneg))
  have ht2 : ∫ x, u x * (u x - φ x) ≤ Nu * δ :=
    (le_abs_self _).trans ((l2_inner_le_sqrt_mul_sqrt hu_mem (hu_mem.sub hφ_mem)).trans
      (mul_le_mul_of_nonneg_left hNu_sub hNu_nonneg))
  have hineq : Nu ^ 2 ≤ C * Nu + (C + Nu) * δ := by linarith
  have hδ_le : (C + Nu) * δ ≤ (Nu * (Nu - C)) / 2 := by
    have h1 : δ ≤ (Nu * (Nu - C)) / (2 * (C + Nu + 1)) := min_le_right _ _
    have h2 : (C + Nu) * δ ≤ (C + Nu) * ((Nu * (Nu - C)) / (2 * (C + Nu + 1))) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : (C + Nu) / (2 * (C + Nu + 1)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h4 : (C + Nu) * ((Nu * (Nu - C)) / (2 * (C + Nu + 1))) =
        ((C + Nu) / (2 * (C + Nu + 1))) * (Nu * (Nu - C)) := by ring
    rw [h4] at h2
    calc (C + Nu) * δ ≤ ((C + Nu) / (2 * (C + Nu + 1))) * (Nu * (Nu - C)) := h2
      _ ≤ (1 / 2) * (Nu * (Nu - C)) := mul_le_mul_of_nonneg_right h3 (mul_nonneg hNu_nonneg hdiff.le)
      _ = (Nu * (Nu - C)) / 2 := by ring
  have hcontra : Nu ^ 2 < Nu ^ 2 := by
    have : Nu * (Nu - C) > 0 := mul_pos hNu_pos hdiff
    nlinarith
  exact lt_irrefl _ hcontra

/-! ### 3. Glättung und konkrete `H¹`-Kompaktheit (`h1_tight_weak_implies_strong_L2`) -/

noncomputable def mollify (ρ u : Space → ℝ) (x : Space) : ℝ :=
  ∫ h, ρ h * u (x - h)

private theorem mollify_cs_sq {ρ v : Space → ℝ}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_nn : ∀ h, 0 ≤ ρ h) (hρ_int1 : ∫ h, ρ h = 1)
    (hv_aem : AEStronglyMeasurable v volume)
    (hv_int : Integrable (fun h => ρ h * v h ^ 2) volume) :
    (∫ h, ρ h * v h) ^ 2 ≤ ∫ h, ρ h * v h ^ 2 := by
  have hρ_int : Integrable ρ volume := hρ_cont.integrable_of_hasCompactSupport hρ_supp
  have hsq1 : MemLp (fun h => Real.sqrt (ρ h)) 2 volume := by
    have ha : AEStronglyMeasurable (fun h => Real.sqrt (ρ h)) volume :=
      (Real.continuous_sqrt.comp hρ_cont).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq ha).mpr ?_
    refine hρ_int.congr (Eventually.of_forall fun h => ?_)
    exact (Real.sq_sqrt (hρ_nn h)).symm
  have hsq2 : MemLp (fun h => Real.sqrt (ρ h) * v h) 2 volume := by
    have ha : AEStronglyMeasurable (fun h => Real.sqrt (ρ h) * v h) volume :=
      ((Real.continuous_sqrt.comp hρ_cont).aestronglyMeasurable).mul hv_aem
    refine (memLp_two_iff_integrable_sq ha).mpr ?_
    refine hv_int.congr (Eventually.of_forall fun h => ?_)
    dsimp only
    rw [mul_pow, Real.sq_sqrt (hρ_nn h)]
  have hcs := l2_inner_le_sqrt_mul_sqrt hsq1 hsq2
  have hprod : (fun h => Real.sqrt (ρ h) * (Real.sqrt (ρ h) * v h)) = fun h => ρ h * v h := by
    ext h; rw [← mul_assoc, Real.mul_self_sqrt (hρ_nn h)]
  have hs1 : ∫ h, (Real.sqrt (ρ h)) ^ 2 = 1 := by
    rw [← hρ_int1]
    exact integral_congr_ae (Eventually.of_forall fun h => Real.sq_sqrt (hρ_nn h))
  have hs2 : ∫ h, (Real.sqrt (ρ h) * v h) ^ 2 = ∫ h, ρ h * v h ^ 2 := by
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    dsimp only
    rw [mul_pow, Real.sq_sqrt (hρ_nn h)]
  rw [hprod, hs1, hs2, Real.sqrt_one, one_mul] at hcs
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
  rw [sq_abs, Real.sq_sqrt (integral_nonneg fun h => mul_nonneg (hρ_nn h) (sq_nonneg _))] at hsq
  exact hsq

private theorem integrable_mul_sq_of_compact_bound {ρ w : Space → ℝ}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_nn : ∀ h, 0 ≤ ρ h) (hw : MemLp w 2 volume) :
    Integrable (fun h => ρ h * w h ^ 2) volume := by
  obtain ⟨R₀, hR₀⟩ := hρ_supp.isBounded.subset_closedBall 0
  obtain ⟨M₀, hM₀⟩ := isCompact_closedBall (0 : Space) (max R₀ 0) |>.exists_bound_of_continuousOn
    hρ_cont.continuousOn
  let M : ℝ := max M₀ 0
  have hM : ∀ h : Space, ρ h ≤ M := by
    intro h
    by_cases hh : h ∈ closedBall (0 : Space) (max R₀ 0)
    · have hb := hM₀ h hh
      rw [Real.norm_of_nonneg (hρ_nn h)] at hb
      exact hb.trans (le_max_left _ _)
    · have hh0 : ρ h = 0 := by
        by_contra hne
        exact hh (closedBall_subset_closedBall (le_max_left _ _) (hR₀ (subset_tsupport _ hne)))
      simp [hh0, M]
  have hw2 : Integrable (fun h => M * w h ^ 2) volume :=
    hw.integrable_sq.const_mul M
  refine hw2.mono' (hρ_cont.aestronglyMeasurable.mul (hw.aestronglyMeasurable.pow 2))
    (Eventually.of_forall fun h => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hρ_nn h) (sq_nonneg _))]
  exact mul_le_mul_of_nonneg_right (hM h) (sq_nonneg _)

private theorem mollify_prod_integrable {ρ u : Space → ℝ}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_nn : ∀ h, 0 ≤ ρ h) (hu : MemLp u 2 volume) :
    Integrable (fun p : Space × Space => ρ p.2 * u (p.1 - p.2) ^ 2) (volume.prod volume) := by
  have hρ_int : Integrable ρ volume := hρ_cont.integrable_of_hasCompactSupport hρ_supp
  have hae : AEStronglyMeasurable (fun p : Space × Space => ρ p.2 * u (p.1 - p.2) ^ 2)
      (volume.prod volume) := by
    have hq : QuasiMeasurePreserving (fun p : Space × Space => p.1 - p.2) (volume.prod volume) volume :=
      Measure.quasiMeasurePreserving_fst.comp (measurePreserving_sub_prod volume volume).quasiMeasurePreserving
    have hsub : AEStronglyMeasurable (fun p : Space × Space => u (p.1 - p.2)) (volume.prod volume) :=
      hu.aestronglyMeasurable.comp_quasiMeasurePreserving hq
    exact (hρ_cont.aestronglyMeasurable.comp_snd).mul (hsub.pow 2)
  rw [integrable_prod_iff' hae]
  refine ⟨Eventually.of_forall fun h => ?_, ?_⟩
  · have hu2h : Integrable (fun x => u (x - h) ^ 2) volume :=
      (memLp_comp_sub hu h).integrable_sq
    exact hu2h.const_mul (ρ h)
  · have heq : (fun h => ∫ x, ‖ρ h * u (x - h) ^ 2‖) = fun h => (∫ x, u x ^ 2) * ρ h := by
      ext h
      have hnn : ∀ x, ‖ρ h * u (x - h) ^ 2‖ = ρ h * u (x - h) ^ 2 := fun x =>
        Real.norm_of_nonneg (mul_nonneg (hρ_nn h) (sq_nonneg _))
      simp_rw [hnn, integral_const_mul, integral_sub_right_eq_self (fun y => u y ^ 2) h, mul_comm]
    rw [heq]
    exact hρ_int.const_mul _

private theorem mollify_aestronglyMeasurable {ρ u : Space → ℝ}
    (hρ_cont : Continuous ρ) (_hρ_supp : HasCompactSupport ρ)
    (_hρ_nn : ∀ h, 0 ≤ ρ h) (hu : MemLp u 2 volume) :
    AEStronglyMeasurable (mollify ρ u) volume := by
  have hq : QuasiMeasurePreserving (fun p : Space × Space => p.1 - p.2) (volume.prod volume) volume :=
    Measure.quasiMeasurePreserving_fst.comp (measurePreserving_sub_prod volume volume).quasiMeasurePreserving
  have hsub : AEStronglyMeasurable (fun p : Space × Space => u (p.1 - p.2)) (volume.prod volume) :=
    hu.aestronglyMeasurable.comp_quasiMeasurePreserving hq
  have hprod : AEStronglyMeasurable (fun p : Space × Space => ρ p.2 * u (p.1 - p.2)) (volume.prod volume) :=
    (hρ_cont.aestronglyMeasurable.comp_snd).mul hsub
  exact hprod.integral_prod_right'

private theorem memLp_sub_left {u : Space → ℝ} (hu : MemLp u 2 volume) (x : Space) :
    MemLp (fun h => u (x - h)) 2 volume := by
  have hmp : MeasurePreserving (fun h : Space => x - h) volume volume := by
    have heq : (fun h : Space => x - h) = (fun y => x + y) ∘ Neg.neg := by
      ext h; simp [sub_eq_add_neg]
    rw [heq]
    exact (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
  exact hu.comp_measurePreserving hmp

theorem mollify_L2_le {ρ u : Space → ℝ}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_nn : ∀ h, 0 ≤ ρ h) (hρ_int1 : ∫ h, ρ h = 1)
    (hu : MemLp u 2 volume) :
    MemLp (mollify ρ u) 2 volume ∧ ∫ x, mollify ρ u x ^ 2 ≤ ∫ x, u x ^ 2 := by
  have hprod_int := mollify_prod_integrable hρ_cont hρ_supp hρ_nn hu
  have hmaj_int : Integrable (fun x => ∫ h, ρ h * u (x - h) ^ 2) volume :=
    hprod_int.integral_prod_left
  have hae : AEStronglyMeasurable (mollify ρ u) volume :=
    mollify_aestronglyMeasurable hρ_cont hρ_supp hρ_nn hu
  have hpt : ∀ x, mollify ρ u x ^ 2 ≤ ∫ h, ρ h * u (x - h) ^ 2 := fun x =>
    mollify_cs_sq hρ_cont hρ_supp hρ_nn hρ_int1 (memLp_sub_left hu x).aestronglyMeasurable
      (integrable_mul_sq_of_compact_bound hρ_cont hρ_supp hρ_nn (memLp_sub_left hu x))
  have hm2 : Integrable (fun x => mollify ρ u x ^ 2) volume := by
    refine hmaj_int.mono' (hae.pow 2) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt x
  refine ⟨(memLp_two_iff_integrable_sq hae).mpr hm2, ?_⟩
  calc ∫ x, mollify ρ u x ^ 2
      ≤ ∫ x, ∫ h, ρ h * u (x - h) ^ 2 := integral_mono hm2 hmaj_int hpt
    _ = ∫ h, ∫ x, ρ h * u (x - h) ^ 2 := integral_integral_swap hprod_int
    _ = ∫ h, ρ h * ∫ x, u x ^ 2 := by
        refine integral_congr_ae (Eventually.of_forall fun h => ?_)
        dsimp only
        rw [integral_const_mul, integral_sub_right_eq_self (fun y => u y ^ 2) h]
    _ = ∫ x, u x ^ 2 := by rw [integral_mul_const, hρ_int1, one_mul]

private theorem mollify_L2_sub_le_of_weakGradient {ρ f : Space → ℝ} {g : Fin 3 → Space → ℝ}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_nn : ∀ h, 0 ≤ ρ h) (hρ_int1 : ∫ h, ρ h = 1)
    {δ : ℝ} (_hδ : 0 < δ) (hρ_ball : ∀ h, h ∉ ball (0 : Space) δ → ρ h = 0)
    (hf : MemLp f 2 volume) (hg : ∀ i, MemLp (g i) 2 volume) (hw : WeakGradient f g) :
    ∫ x, (mollify ρ f x - f x) ^ 2 ≤ 9 * δ ^ 2 * (∑ i : Fin 3, ∫ x, g i x ^ 2) := by
  have hm_mem : MemLp (mollify ρ f) 2 volume :=
    (mollify_L2_le hρ_cont hρ_supp hρ_nn hρ_int1 hf).1
  have hsub_int : Integrable (fun x => (mollify ρ f x - f x) ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using (hm_mem.sub hf).integrable_sq
  have hρ_int : Integrable ρ volume := hρ_cont.integrable_of_hasCompactSupport hρ_supp
  have hprod_sub : Integrable (fun p : Space × Space => ρ p.2 * (f (p.1 - p.2) - f p.1) ^ 2)
      (volume.prod volume) := by
    have h1 := mollify_prod_integrable hρ_cont hρ_supp hρ_nn hf
    have hf2 : Integrable (fun x => f x ^ 2) volume := by
      simpa [Real.norm_eq_abs, sq_abs] using hf.integrable_sq
    have h2 : Integrable (fun p : Space × Space => ρ p.2 * f p.1 ^ 2) (volume.prod volume) := by
      simpa [mul_comm] using hf2.mul_prod hρ_int
    have hae : AEStronglyMeasurable (fun p : Space × Space => ρ p.2 * (f (p.1 - p.2) - f p.1) ^ 2)
        (volume.prod volume) := by
      have hq : QuasiMeasurePreserving (fun p : Space × Space => p.1 - p.2) (volume.prod volume) volume :=
        Measure.quasiMeasurePreserving_fst.comp (measurePreserving_sub_prod volume volume).quasiMeasurePreserving
      have hsub : AEStronglyMeasurable (fun p : Space × Space => f (p.1 - p.2)) (volume.prod volume) :=
        hf.aestronglyMeasurable.comp_quasiMeasurePreserving hq
      exact (hρ_cont.aestronglyMeasurable.comp_snd).mul ((hsub.sub hf.aestronglyMeasurable.comp_fst).pow 2)
    refine ((h1.add h2).const_mul 2).mono' hae (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hρ_nn p.2) (sq_nonneg _))]
    have hsq : (f (p.1 - p.2) - f p.1) ^ 2 ≤ 2 * (f (p.1 - p.2) ^ 2 + f p.1 ^ 2) := by
      nlinarith [sq_nonneg (f (p.1 - p.2) + f p.1)]
    have hle := mul_le_mul_of_nonneg_left hsq (hρ_nn p.2)
    have hsum : 2 * (ρ p.2 * f (p.1 - p.2) ^ 2 + ρ p.2 * f p.1 ^ 2) =
        ρ p.2 * (2 * (f (p.1 - p.2) ^ 2 + f p.1 ^ 2)) := by ring
    change ρ p.2 * (f (p.1 - p.2) - f p.1) ^ 2 ≤ 2 * (ρ p.2 * f (p.1 - p.2) ^ 2 + ρ p.2 * f p.1 ^ 2)
    linarith
  have hmaj_int : Integrable (fun x => ∫ h, ρ h * (f (x - h) - f x) ^ 2) volume :=
    hprod_sub.integral_prod_left
  have hpt : ∀ x, (mollify ρ f x - f x) ^ 2 ≤ ∫ h, ρ h * (f (x - h) - f x) ^ 2 := by
    intro x
    have hρf_int : Integrable (fun h => ρ h * f (x - h)) volume :=
      (hρ_cont.memLp_of_hasCompactSupport (p := 2) hρ_supp).integrable_mul (memLp_sub_left hf x)
    have hfx_int : Integrable (fun h => ρ h * f x) volume := hρ_int.mul_const (f x)
    have heq : mollify ρ f x - f x = ∫ h, ρ h * (f (x - h) - f x) := by
      calc mollify ρ f x - f x
          = (∫ h, ρ h * f (x - h)) - (∫ h, ρ h) * f x := by rw [hρ_int1, one_mul]; rfl
        _ = (∫ h, ρ h * f (x - h)) - ∫ h, ρ h * f x := by rw [integral_mul_const]
        _ = ∫ h, (ρ h * f (x - h) - ρ h * f x) := (integral_sub hρf_int hfx_int).symm
        _ = ∫ h, ρ h * (f (x - h) - f x) := by
            refine integral_congr_ae (Eventually.of_forall fun h => ?_); ring
    rw [heq]
    have hv_aem : AEStronglyMeasurable (fun h => f (x - h) - f x) volume :=
      (memLp_sub_left hf x).aestronglyMeasurable.sub aestronglyMeasurable_const
    have hv_int : Integrable (fun h => ρ h * (f (x - h) - f x) ^ 2) volume := by
      have h1 := integrable_mul_sq_of_compact_bound hρ_cont hρ_supp hρ_nn (memLp_sub_left hf x)
      have h2 : Integrable (fun h => ρ h * f x ^ 2) volume := hρ_int.mul_const _
      refine ((h1.add h2).const_mul 2).mono'
        (hρ_cont.aestronglyMeasurable.mul (hv_aem.pow 2)) (Eventually.of_forall fun h => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hρ_nn h) (sq_nonneg _))]
      have hsq : (f (x - h) - f x) ^ 2 ≤ 2 * (f (x - h) ^ 2 + f x ^ 2) := by
        nlinarith [sq_nonneg (f (x - h) + f x)]
      have hle := mul_le_mul_of_nonneg_left hsq (hρ_nn h)
      change ρ h * (f (x - h) - f x) ^ 2 ≤ 2 * (ρ h * f (x - h) ^ 2 + ρ h * f x ^ 2)
      linarith
    exact mollify_cs_sq hρ_cont hρ_supp hρ_nn hρ_int1 hv_aem hv_int
  have htr_le : ∀ h, ρ h * ∫ x, (f (x - h) - f x) ^ 2 ≤
      ρ h * (9 * δ ^ 2 * ∑ i : Fin 3, ∫ x, g i x ^ 2) := by
    intro h
    by_cases hh : h ∈ ball (0 : Space) δ
    · have hh_norm : ‖h‖ < δ := by simpa [mem_ball, dist_zero_right] using hh
      have hcoord : ∀ i : Fin 3, |h i| ≤ δ := fun i =>
        (norm_le_pi_norm h i).trans hh_norm.le
      have hL := L2_translate_le_of_weakGradient hf hg hw h
      have hcs_sum : (∑ i : Fin 3, |h i| * Real.sqrt (∫ x, g i x ^ 2)) ^ 2 ≤
          3 * ∑ i : Fin 3, (|h i| * Real.sqrt (∫ x, g i x ^ 2)) ^ 2 := by
        have h3 := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun i : Fin 3 => |h i| * Real.sqrt (∫ x, g i x ^ 2))
        simpa using h3
      have hsum_le : 3 * ∑ i : Fin 3, (|h i| * Real.sqrt (∫ x, g i x ^ 2)) ^ 2 ≤
          3 * ∑ i : Fin 3, δ ^ 2 * ∫ x, g i x ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
        rw [mul_pow, sq_abs, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _), ← sq_abs (h i)]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2)
          (integral_nonneg fun _ => sq_nonneg _)
      have hfin : 3 * ∑ i : Fin 3, δ ^ 2 * ∫ x, g i x ^ 2 ≤
          9 * δ ^ 2 * ∑ i : Fin 3, ∫ x, g i x ^ 2 := by
        rw [← Finset.mul_sum]
        have hnn : 0 ≤ δ ^ 2 * ∑ i : Fin 3, ∫ x, g i x ^ 2 :=
          mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _)
        linarith
      exact mul_le_mul_of_nonneg_left (hL.trans (hcs_sum.trans (hsum_le.trans hfin))) (hρ_nn h)
    · simp [hρ_ball h hh]
  calc ∫ x, (mollify ρ f x - f x) ^ 2
      ≤ ∫ x, ∫ h, ρ h * (f (x - h) - f x) ^ 2 := integral_mono hsub_int hmaj_int hpt
    _ = ∫ h, ∫ x, ρ h * (f (x - h) - f x) ^ 2 := integral_integral_swap hprod_sub
    _ = ∫ h, ρ h * ∫ x, (f (x - h) - f x) ^ 2 := by
        refine integral_congr_ae (Eventually.of_forall fun h => ?_)
        dsimp only
        rw [integral_const_mul]
    _ ≤ ∫ h, ρ h * (9 * δ ^ 2 * ∑ i : Fin 3, ∫ x, g i x ^ 2) := by
        refine integral_mono ?_ (hρ_int.mul_const _) htr_le
        exact hprod_sub.integral_prod_right |>.congr (Eventually.of_forall fun h => by
          dsimp only; rw [integral_const_mul])
    _ = 9 * δ ^ 2 * ∑ i : Fin 3, ∫ x, g i x ^ 2 := by
        rw [integral_mul_const, hρ_int1, one_mul]

private theorem esq_triangle_sub {x h : Space} :
    Real.sqrt (Esq x) ≤ Real.sqrt (Esq (x - h)) + Real.sqrt (Esq h) := by
  have hnn : ∀ z : Space, 0 ≤ Esq z := fun z => by
    unfold Esq; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  suffices hsq : Esq x ≤ (Real.sqrt (Esq (x - h)) + Real.sqrt (Esq h)) ^ 2 by
    calc Real.sqrt (Esq x) ≤ Real.sqrt ((Real.sqrt (Esq (x - h)) + Real.sqrt (Esq h)) ^ 2) :=
          Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (Esq (x - h)) + Real.sqrt (Esq h) := Real.sqrt_sq (by positivity)
  have hcs : (∑ i : Fin 3, (x i - h i) * h i) ^ 2 ≤ Esq (x - h) * Esq h := by
    simpa [Esq] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
      (fun i => x i - h i) (fun i => h i)
  have hcross : ∑ i : Fin 3, (x i - h i) * h i ≤ Real.sqrt (Esq (x - h)) * Real.sqrt (Esq h) := by
    rw [← Real.sqrt_mul (hnn (x - h))]
    calc ∑ i : Fin 3, (x i - h i) * h i ≤ |∑ i : Fin 3, (x i - h i) * h i| := le_abs_self _
      _ ≤ Real.sqrt (Esq (x - h) * Esq h) := by
          rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]; exact Real.sqrt_le_sqrt hcs
  have hid : Esq x = Esq (x - h) + 2 * (∑ i : Fin 3, (x i - h i) * h i) + Esq h := by
    unfold Esq
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply]; ring
  rw [hid, add_sq, Real.sq_sqrt (hnn (x - h)), Real.sq_sqrt (hnn h)]
  linarith

private theorem mollify_exterior_le {ρ u : Space → ℝ}
    (hρ_cont : Continuous ρ) (hρ_supp : HasCompactSupport ρ)
    (hρ_nn : ∀ h, 0 ≤ ρ h) (hρ_int1 : ∫ h, ρ h = 1)
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) (hρ_ball : ∀ h, h ∉ ball (0 : Space) (δ / 2) → ρ h = 0)
    (hu : MemLp u 2 volume) :
    ∫ x in (EuBall 0 (R + δ))ᶜ, mollify ρ u x ^ 2 ≤ ∫ x in (EuBall 0 R)ᶜ, u x ^ 2 := by
  have hρ_int : Integrable ρ volume := hρ_cont.integrable_of_hasCompactSupport hρ_supp
  have hm_mem := (mollify_L2_le hρ_cont hρ_supp hρ_nn hρ_int1 hu).1
  have hm2 : Integrable (fun x => mollify ρ u x ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using hm_mem.integrable_sq
  have hu2 : Integrable (fun x => u x ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using hu.integrable_sq
  have hmeas_R : MeasurableSet (EuBall 0 R) := by
    unfold EuBall Esq; exact measurableSet_lt (by fun_prop) measurable_const
  have hmeas_Rd : MeasurableSet (EuBall 0 (R + δ)) := by
    unfold EuBall Esq; exact measurableSet_lt (by fun_prop) measurable_const
  have hprod_int := mollify_prod_integrable hρ_cont hρ_supp hρ_nn hu
  let G : Space × Space → ℝ := fun p =>
    (EuBall 0 (R + δ))ᶜ.indicator (fun _ => (1 : ℝ)) p.1 * (ρ p.2 * u (p.1 - p.2) ^ 2)
  have hG_int : Integrable G (volume.prod volume) := by
    have hG_aem : AEStronglyMeasurable G (volume.prod volume) :=
      ((aestronglyMeasurable_const.indicator hmeas_Rd.compl).comp_fst).mul hprod_int.aestronglyMeasurable
    refine hprod_int.mono' hG_aem (Eventually.of_forall fun p => ?_)
    by_cases hp : p.1 ∈ (EuBall 0 (R + δ))ᶜ
    · simp [G, hp, Real.norm_of_nonneg (mul_nonneg (hρ_nn p.2) (sq_nonneg _))]
    · simp [G, hp, mul_nonneg (hρ_nn p.2) (sq_nonneg _)]
  have hpt : ∀ x, (EuBall 0 (R + δ))ᶜ.indicator (fun x => mollify ρ u x ^ 2) x ≤
      ∫ h, G (x, h) := by
    intro x
    by_cases hx : x ∈ (EuBall 0 (R + δ))ᶜ
    · simp only [Set.indicator_of_mem hx, G, one_mul]
      exact mollify_cs_sq hρ_cont hρ_supp hρ_nn hρ_int1 (memLp_sub_left hu x).aestronglyMeasurable
        (integrable_mul_sq_of_compact_bound hρ_cont hρ_supp hρ_nn (memLp_sub_left hu x))
    · simp only [Set.indicator_of_notMem hx, G, zero_mul, integral_zero, le_refl]
  have hG_x : ∀ h, ∫ x, G (x, h) ≤ ρ h * ∫ x in (EuBall 0 R)ᶜ, u x ^ 2 := by
    intro h
    by_cases hh : h ∈ ball (0 : Space) (δ / 2)
    · have hh_norm : ‖h‖ < δ / 2 := by simpa [mem_ball, dist_zero_right] using hh
      have hEsq_h : Real.sqrt (Esq h) < δ := by
        have hsum : Esq h < δ ^ 2 := by
          unfold Esq
          have h3 : ∑ i : Fin 3, h i ^ 2 ≤ 3 * (δ / 2) ^ 2 := by
            calc ∑ i : Fin 3, h i ^ 2 ≤ ∑ _ : Fin 3, (δ / 2) ^ 2 := by
                  refine Finset.sum_le_sum fun i _ => ?_
                  rw [← sq_abs (h i)]
                  exact pow_le_pow_left₀ (abs_nonneg _) ((norm_le_pi_norm h i).trans hh_norm.le) 2
              _ = 3 * (δ / 2) ^ 2 := by simp
          nlinarith [sq_pos_of_pos hδ]
        calc Real.sqrt (Esq h) < Real.sqrt (δ ^ 2) := Real.sqrt_lt_sqrt (by unfold Esq; positivity) hsum
          _ = δ := Real.sqrt_sq hδ.le
      have hsub_mem : ∀ x, x ∈ (EuBall 0 (R + δ))ᶜ → x - h ∈ (EuBall 0 R)ᶜ := by
        intro x hx
        simp only [Set.mem_compl_iff, EuBall, Set.mem_ofPred_eq, sub_zero, not_lt] at hx ⊢
        have hx_sqrt : R + δ ≤ Real.sqrt (Esq x) := by
          calc R + δ = Real.sqrt ((R + δ) ^ 2) := (Real.sqrt_sq (by linarith)).symm
            _ ≤ Real.sqrt (Esq x) := Real.sqrt_le_sqrt hx
        have hxh_sqrt : R ≤ Real.sqrt (Esq (x - h)) := by
          linarith [esq_triangle_sub (x := x) (h := h)]
        calc R ^ 2 ≤ (Real.sqrt (Esq (x - h))) ^ 2 := pow_le_pow_left₀ hR.le hxh_sqrt 2
          _ = Esq (x - h) := Real.sq_sqrt (by unfold Esq; positivity)
      have hpt_x : ∀ x, G (x, h) ≤ ρ h * (EuBall 0 R)ᶜ.indicator (fun y => u y ^ 2) (x - h) := by
        intro x
        dsimp [G]
        by_cases hx : x ∈ (EuBall 0 (R + δ))ᶜ
        · rw [Set.indicator_of_mem hx, one_mul, Set.indicator_of_mem (hsub_mem x hx)]
        · rw [Set.indicator_of_notMem hx, zero_mul]
          exact mul_nonneg (hρ_nn h) (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)
      have hint_L : Integrable (fun x => G (x, h)) volume := by
        have h1 : Integrable (fun x => ρ h * u (x - h) ^ 2) volume :=
          (memLp_comp_sub hu h).integrable_sq.const_mul (ρ h)
        have h2 := h1.indicator hmeas_Rd.compl
        refine h2.congr (Eventually.of_forall fun x => ?_)
        by_cases hx : x ∈ (EuBall 0 (R + δ))ᶜ <;> simp [G, hx]
      have hint_R : Integrable (fun x => ρ h * (EuBall 0 R)ᶜ.indicator (fun y => u y ^ 2) (x - h)) volume := by
        have h1 : Integrable (fun y => (EuBall 0 R)ᶜ.indicator (fun z => u z ^ 2) y) volume :=
          (hu2.integrableOn).integrable_indicator hmeas_R.compl
        have hmp := measurePreserving_sub_right volume h
        exact ((hmp.integrable_comp_emb (Homeomorph.subRight h).measurableEmbedding).mpr h1).const_mul (ρ h)
      have hmono := integral_mono hint_L hint_R hpt_x
      rw [integral_const_mul, integral_sub_right_eq_self (fun y => (EuBall 0 R)ᶜ.indicator (fun z => u z ^ 2) y) h,
        integral_indicator hmeas_R.compl] at hmono
      exact hmono
    · have h0 : ρ h = 0 := hρ_ball h hh
      simp [G, h0]
  calc ∫ x in (EuBall 0 (R + δ))ᶜ, mollify ρ u x ^ 2
      = ∫ x, (EuBall 0 (R + δ))ᶜ.indicator (fun x => mollify ρ u x ^ 2) x :=
        (integral_indicator hmeas_Rd.compl).symm
    _ ≤ ∫ x, ∫ h, G (x, h) :=
        integral_mono ((hm2.integrableOn).integrable_indicator hmeas_Rd.compl) hG_int.integral_prod_left hpt
    _ = ∫ h, ∫ x, G (x, h) := integral_integral_swap hG_int
    _ ≤ ∫ h, ρ h * ∫ x in (EuBall 0 R)ᶜ, u x ^ 2 :=
        integral_mono hG_int.integral_prod_right (hρ_int.mul_const _) hG_x
    _ = ∫ x in (EuBall 0 R)ᶜ, u x ^ 2 := by rw [integral_mul_const, hρ_int1, one_mul]

theorem mollify_L2_sub_tendsto_zero {f : Space → ℝ} (hf : MemLp f 2 volume)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (bump : ContDiffBump (0 : Space)), bump.rOut ≤ δ / 2 →
      ∫ x, (mollify (bump.normed volume) f x - f x) ^ 2 ≤ ε := by
  have hη : 0 < ε / 9 := by linarith
  obtain ⟨φ, hφ_cd, hφ_supp, hφ_close⟩ := exists_smooth_compact_L2_close hf hη
  have hφ_mem : MemLp φ 2 volume := hφ_cd.continuous.memLp_of_hasCompactSupport hφ_supp
  obtain ⟨Rφ, hRφ⟩ := hφ_supp.isBounded.subset_closedBall 0
  let R := max Rφ 0 + 1
  have hR1 : 0 < R + 1 := by dsimp [R]; linarith [le_max_right Rφ 0]
  have hvol : 0 < (volume (closedBall (0 : Space) (R + 1))).toReal := by
    have hpos : 0 < volume (closedBall (0 : Space) (R + 1)) :=
      Measure.measure_pos_of_nonempty_interior _ ⟨0, by
        rw [interior_closedBall 0 hR1.ne']
        exact mem_ball_self hR1⟩
    exact ENNReal.toReal_pos hpos.ne' (measure_closedBall_lt_top).ne
  have hφ_uc : UniformContinuous φ := hφ_supp.uniformContinuous_of_continuous hφ_cd.continuous
  let η₂ : ℝ := Real.sqrt (ε / (9 * (volume (closedBall (0 : Space) (R + 1))).toReal))
  have hη₂ : 0 < η₂ := Real.sqrt_pos.mpr (div_pos hε (mul_pos (by norm_num) hvol))
  obtain ⟨δ₀, hδ₀, hφδ⟩ := Metric.uniformContinuous_iff.mp hφ_uc η₂ hη₂
  refine ⟨min (2 * δ₀) 2, lt_min (by linarith) (by norm_num), fun bump hrout => ?_⟩
  have hρ_cont : Continuous (bump.normed volume) := (bump.contDiff_normed (n := 0)).continuous
  have hρ_supp : HasCompactSupport (bump.normed volume) := bump.hasCompactSupport_normed
  have hρ_nn : ∀ h, 0 ≤ bump.normed volume h := bump.nonneg_normed
  have hρ_int1 : ∫ h, bump.normed volume h = 1 := bump.integral_normed
  have hρ_ball : ∀ h, h ∉ ball (0 : Space) (δ₀) → bump.normed volume h = 0 := by
    intro h hh
    by_contra hne
    have hmem : h ∈ Function.support (bump.normed volume) := hne
    rw [bump.support_normed_eq, mem_ball, dist_zero_right] at hmem
    have hle : bump.rOut ≤ δ₀ := hrout.trans (by linarith [min_le_left (2 * δ₀) 2])
    exact hh (by simpa [mem_ball, dist_zero_right] using hmem.trans_le hle)
  have hφ_moll_le : ∫ x, (mollify (bump.normed volume) φ x - φ x) ^ 2 ≤ ε / 9 := by
    have hm_mem := (mollify_L2_le hρ_cont hρ_supp hρ_nn hρ_int1 hφ_mem).1
    have hsub_int : Integrable (fun x => (mollify (bump.normed volume) φ x - φ x) ^ 2) volume := by
      simpa [Real.norm_eq_abs, sq_abs] using (hm_mem.sub hφ_mem).integrable_sq
    have hpt : ∀ x, |mollify (bump.normed volume) φ x - φ x| ≤ η₂ := by
      intro x
      have heq : mollify (bump.normed volume) φ x - φ x =
          ∫ h, bump.normed volume h * (φ (x - h) - φ x) := by
        have h1 : Integrable (fun h => bump.normed volume h * φ (x - h)) volume :=
          (hρ_cont.memLp_of_hasCompactSupport (p := 2) hρ_supp).integrable_mul (memLp_sub_left hφ_mem x)
        have h2 : Integrable (fun h => bump.normed volume h * φ x) volume :=
          (hρ_cont.integrable_of_hasCompactSupport hρ_supp).mul_const (φ x)
        calc mollify (bump.normed volume) φ x - φ x
            = (∫ h, bump.normed volume h * φ (x - h)) - (∫ h, bump.normed volume h) * φ x := by
              rw [hρ_int1, one_mul]; rfl
          _ = (∫ h, bump.normed volume h * φ (x - h)) - ∫ h, bump.normed volume h * φ x := by
              rw [integral_mul_const]
          _ = ∫ h, bump.normed volume h * (φ (x - h) - φ x) := by
              rw [← integral_sub h1 h2]
              refine integral_congr_ae (Eventually.of_forall fun h => ?_); ring
      rw [heq]
      have hbd : ∀ h, ‖bump.normed volume h * (φ (x - h) - φ x)‖ ≤ bump.normed volume h * η₂ := by
        intro h
        by_cases hh : h ∈ ball (0 : Space) δ₀
        · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn h)]
          have hd : dist (x - h) x < δ₀ := by simpa [dist_eq_norm, mem_ball, dist_zero_right] using hh
          exact mul_le_mul_of_nonneg_left ((Real.dist_eq _ _).symm ▸ (hφδ hd).le) (hρ_nn h)
        · simp [hρ_ball h hh]
      calc |∫ h, bump.normed volume h * (φ (x - h) - φ x)|
          = ‖∫ h, bump.normed volume h * (φ (x - h) - φ x)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ h, ‖bump.normed volume h * (φ (x - h) - φ x)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ h, bump.normed volume h * η₂ := by
            refine integral_mono ?_ ((hρ_cont.integrable_of_hasCompactSupport hρ_supp).mul_const _) hbd
            have h1 : Integrable (fun h => bump.normed volume h * φ (x - h)) volume :=
              (hρ_cont.memLp_of_hasCompactSupport (p := 2) hρ_supp).integrable_mul (memLp_sub_left hφ_mem x)
            have h2 : Integrable (fun h => bump.normed volume h * φ x) volume :=
              (hρ_cont.integrable_of_hasCompactSupport hρ_supp).mul_const (φ x)
            exact ((h1.sub h2).congr (Eventually.of_forall fun h => by simp [Pi.sub_apply]; ring)).norm
        _ = η₂ := by rw [integral_mul_const, hρ_int1, one_mul]
    have hzero : ∀ x ∉ closedBall (0 : Space) (R + 1), mollify (bump.normed volume) φ x - φ x = 0 := by
      intro x hx
      have hxφ : φ x = 0 := by
        by_contra hne
        have := hRφ (subset_tsupport φ hne)
        exact hx (closedBall_subset_closedBall (by dsimp [R]; linarith [le_max_left Rφ 0]) this)
      have hxm : mollify (bump.normed volume) φ x = 0 := by
        dsimp [mollify]
        have hzero_h : ∀ h, bump.normed volume h * φ (x - h) = 0 := by
          intro h
          by_cases hh : h ∈ ball (0 : Space) 1
          · have hx_sub : φ (x - h) = 0 := by
              by_contra hne
              have h1 : ‖x - h‖ ≤ max Rφ 0 := by
                rw [← dist_zero_right]
                exact (closedBall_subset_closedBall (le_max_left _ _)) (hRφ (subset_tsupport _ hne))
              have hh1 : ‖h‖ < 1 := by simpa [mem_ball, dist_zero_right] using hh
              have hx1 : dist x 0 ≤ R + 1 := by
                calc dist x 0 = ‖x‖ := dist_zero_right x
                  _ = ‖(x - h) + h‖ := by simp
                  _ ≤ ‖x - h‖ + ‖h‖ := norm_add_le _ _
                  _ ≤ max Rφ 0 + 1 := add_le_add h1 hh1.le
                  _ ≤ R + 1 := by dsimp [R]; linarith
              exact hx hx1
            simp [hx_sub]
          · have h0 : bump.normed volume h = 0 := by
              by_contra hne
              have hmem : h ∈ Function.support (bump.normed volume) := hne
              rw [bump.support_normed_eq, mem_ball, dist_zero_right] at hmem
              have hle : bump.rOut ≤ 1 := hrout.trans (by linarith [min_le_right (2 * δ₀) 2])
              exact hh (by simpa [mem_ball, dist_zero_right] using hmem.trans_le hle)
            simp [h0]
        simp [hzero_h]
      simp [hxφ, hxm]
    have hind : (fun x => (mollify (bump.normed volume) φ x - φ x) ^ 2) =
        (closedBall (0 : Space) (R + 1)).indicator
          (fun x => (mollify (bump.normed volume) φ x - φ x) ^ 2) := by
      ext x
      by_cases hx : x ∈ closedBall (0 : Space) (R + 1)
      · simp [Set.indicator_of_mem hx]
      · simp [Set.indicator_of_notMem hx, hzero x hx]
    rw [hind, integral_indicator measurableSet_closedBall]
    have hconst : IntegrableOn (fun _ : Space => η₂ ^ 2) (closedBall (0 : Space) (R + 1)) volume :=
      integrableOn_const (hs := measure_closedBall_lt_top.ne)
    calc ∫ x in closedBall (0 : Space) (R + 1), (mollify (bump.normed volume) φ x - φ x) ^ 2
        ≤ ∫ _ in closedBall (0 : Space) (R + 1), η₂ ^ 2 := by
          refine setIntegral_mono_on hsub_int.integrableOn hconst measurableSet_closedBall ?_
          intro x _
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hpt x) 2
      _ = (volume (closedBall (0 : Space) (R + 1))).toReal * η₂ ^ 2 := by
          simp [Measure.real, smul_eq_mul]
      _ = ε / 9 := by
          dsimp [η₂]
          rw [Real.sq_sqrt (div_pos hε (mul_pos (by norm_num) hvol)).le]
          have hne : (volume (closedBall (0 : Space) (R + 1))).toReal ≠ 0 := hvol.ne'
          field_simp
  -- Dreiecksungleichung in `L²`: `mollify ρ f - f = mollify ρ (f - φ) + (mollify ρ φ - φ) + (φ - f)`
  have hm_f := (mollify_L2_le hρ_cont hρ_supp hρ_nn hρ_int1 hf).1
  have hm_φ := (mollify_L2_le hρ_cont hρ_supp hρ_nn hρ_int1 hφ_mem).1
  have hm_sub := mollify_L2_le hρ_cont hρ_supp hρ_nn hρ_int1 (hf.sub hφ_mem)
  have heq_m : mollify (bump.normed volume) (f - φ) =
      fun x => mollify (bump.normed volume) f x - mollify (bump.normed volume) φ x := by
    ext x
    dsimp [mollify]
    have h1 : Integrable (fun h => bump.normed volume h * f (x - h)) volume :=
      (hρ_cont.memLp_of_hasCompactSupport (p := 2) hρ_supp).integrable_mul (memLp_sub_left hf x)
    have h2 : Integrable (fun h => bump.normed volume h * φ (x - h)) volume :=
      (hρ_cont.memLp_of_hasCompactSupport (p := 2) hρ_supp).integrable_mul (memLp_sub_left hφ_mem x)
    calc ∫ h, bump.normed volume h * (f (x - h) - φ (x - h))
        = ∫ h, (bump.normed volume h * f (x - h) - bump.normed volume h * φ (x - h)) := by
          refine integral_congr_ae (Eventually.of_forall fun h => ?_); ring
      _ = (∫ h, bump.normed volume h * f (x - h)) - ∫ h, bump.normed volume h * φ (x - h) :=
          integral_sub h1 h2
  have hI1 : Integrable (fun x => (mollify (bump.normed volume) f x - mollify (bump.normed volume) φ x) ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using (hm_f.sub hm_φ).integrable_sq
  have hI2 : Integrable (fun x => (mollify (bump.normed volume) φ x - φ x) ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using (hm_φ.sub hφ_mem).integrable_sq
  have hI3 : Integrable (fun x => (f x - φ x) ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using (hf.sub hφ_mem).integrable_sq
  have hI0 : Integrable (fun x => (mollify (bump.normed volume) f x - f x) ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using (hm_f.sub hf).integrable_sq
  have hsum12 : Integrable (fun x => 3 * (mollify (bump.normed volume) f x - mollify (bump.normed volume) φ x) ^ 2 +
      3 * (mollify (bump.normed volume) φ x - φ x) ^ 2) volume :=
    (hI1.const_mul 3).add (hI2.const_mul 3)
  have htri : ∫ x, (mollify (bump.normed volume) f x - f x) ^ 2 ≤
      ∫ x, ((3 * (mollify (bump.normed volume) f x - mollify (bump.normed volume) φ x) ^ 2 +
        3 * (mollify (bump.normed volume) φ x - φ x) ^ 2) + 3 * (f x - φ x) ^ 2) := by
    refine integral_mono hI0 (hsum12.add (hI3.const_mul 3)) fun x => ?_
    nlinarith [sq_nonneg ((mollify (bump.normed volume) f x - mollify (bump.normed volume) φ x) -
      (mollify (bump.normed volume) φ x - φ x)),
      sq_nonneg ((mollify (bump.normed volume) f x - mollify (bump.normed volume) φ x) + (f x - φ x)),
      sq_nonneg ((mollify (bump.normed volume) φ x - φ x) + (f x - φ x))]
  rw [integral_add hsum12 (hI3.const_mul 3),
    integral_add (hI1.const_mul 3) (hI2.const_mul 3),
    integral_const_mul, integral_const_mul, integral_const_mul] at htri
  have hI1_le : ∫ x, (mollify (bump.normed volume) f x - mollify (bump.normed volume) φ x) ^ 2 ≤ ε / 9 := by
    have hle := hm_sub.2
    rw [heq_m] at hle
    exact hle.trans hφ_close
  linarith

theorem h1_tight_weak_implies_strong_L2
    (fn : ℕ → Space → ℝ) (gn : ℕ → Fin 3 → Space → ℝ) (f : Space → ℝ)
    (hfn : ∀ n, MemLp (fn n) 2 volume) (hgn : ∀ n i, MemLp (gn n i) 2 volume)
    (hf : MemLp f 2 volume) (hw : ∀ n, WeakGradient (fn n) (gn n))
    (hbd_f : ∃ Mf : ℝ, ∀ n, ∫ x, fn n x ^ 2 ≤ Mf)
    (hbd_g : ∃ Mg : ℝ, ∀ n i, ∫ x, gn n i x ^ 2 ≤ Mg)
    (htight : ∀ ε > 0, ∃ R > 0, ∀ n, ∫ x in (EuBall 0 R)ᶜ, fn n x ^ 2 < ε)
    (hweak : ∀ v : Lp ℝ 2 (volume : Measure Space),
      Tendsto (fun n => ⟪(hfn n).toLp _, v⟫_ℝ) atTop (𝓝 ⟪hf.toLp _, v⟫_ℝ)) :
    Tendsto (fun n => ∫ x, (fn n x - f x) ^ 2) atTop (𝓝 0) := by
  obtain ⟨Mf, hMf⟩ := hbd_f
  obtain ⟨Mg, hMg⟩ := hbd_g
  have hMf0 : 0 ≤ Mf := (integral_nonneg fun _ => sq_nonneg _).trans (hMf 0)
  have hMg0 : 0 ≤ Mg := (integral_nonneg fun _ => sq_nonneg _).trans (hMg 0 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hη : 0 < ε / 64 := by linarith
  obtain ⟨δ₁, hδ₁, hmoll_f⟩ := mollify_L2_sub_tendsto_zero hf hη
  let δ : ℝ := min δ₁ (Real.sqrt (ε / (64 * (27 * max Mg 1))))
  have hδ : 0 < δ := lt_min hδ₁ (Real.sqrt_pos.mpr (div_pos hε (mul_pos (by norm_num) (by positivity))))
  let bump : ContDiffBump (0 : Space) := ⟨δ / 4, δ / 2, by linarith, by linarith⟩
  let ρ : Space → ℝ := bump.normed volume
  have hρ_cont : Continuous ρ := (bump.contDiff_normed (n := 0)).continuous
  have hρ_supp : HasCompactSupport ρ := bump.hasCompactSupport_normed
  have hρ_nn : ∀ h, 0 ≤ ρ h := bump.nonneg_normed
  have hρ_int1 : ∫ h, ρ h = 1 := bump.integral_normed
  have hρ_mem : MemLp ρ 2 volume := hρ_cont.memLp_of_hasCompactSupport hρ_supp
  have hρ_ball : ∀ h, h ∉ ball (0 : Space) (δ / 2) → ρ h = 0 := by
    intro h hh
    by_contra hne
    have hmem : h ∈ Function.support ρ := hne
    rw [bump.support_normed_eq] at hmem
    exact hh hmem
  -- 1. `∫ (mollify ρ f - f)² ≤ ε / 64`
  have hf_moll : ∫ x, (mollify ρ f x - f x) ^ 2 ≤ ε / 64 :=
    hmoll_f bump (by dsimp [bump]; linarith [min_le_left δ₁ (Real.sqrt (ε / (64 * (27 * max Mg 1))))])
  -- 2. `∀ n, ∫ (mollify ρ (fn n) - fn n)² ≤ ε / 64`
  have hfn_moll : ∀ n, ∫ x, (mollify ρ (fn n) x - fn n x) ^ 2 ≤ ε / 64 := by
    intro n
    have h1 := mollify_L2_sub_le_of_weakGradient hρ_cont hρ_supp hρ_nn hρ_int1
      (by linarith : 0 < δ / 2) hρ_ball (hfn n) (hgn n) (hw n)
    have hsum_le : ∑ i : Fin 3, ∫ x, gn n i x ^ 2 ≤ 3 * max Mg 1 := by
      calc ∑ i : Fin 3, ∫ x, gn n i x ^ 2 ≤ ∑ _ : Fin 3, max Mg 1 :=
            Finset.sum_le_sum fun i _ => (hMg n i).trans (le_max_left _ _)
        _ = 3 * max Mg 1 := by simp
    have hδ_le : δ ^ 2 ≤ ε / (64 * (27 * max Mg 1)) := by
      have hmin := min_le_right δ₁ (Real.sqrt (ε / (64 * (27 * max Mg 1))))
      have hsq := pow_le_pow_left₀ hδ.le hmin 2
      rwa [Real.sq_sqrt (div_pos hε (mul_pos (by norm_num) (by positivity))).le] at hsq
    calc ∫ x, (mollify ρ (fn n) x - fn n x) ^ 2
        ≤ 9 * (δ / 2) ^ 2 * ∑ i : Fin 3, ∫ x, gn n i x ^ 2 := h1
      _ ≤ 9 * δ ^ 2 * (3 * max Mg 1) := by
          have hsq : (δ / 2) ^ 2 ≤ δ ^ 2 := by nlinarith
          exact mul_le_mul (mul_le_mul_of_nonneg_left hsq (by norm_num)) hsum_le
            (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) (by positivity)
      _ = (27 * max Mg 1) * δ ^ 2 := by ring
      _ ≤ (27 * max Mg 1) * (ε / (64 * (27 * max Mg 1))) :=
          mul_le_mul_of_nonneg_left hδ_le (by positivity)
      _ = ε / 64 := by
          have hne : (27 * max Mg 1) ≠ 0 := by positivity
          field_simp
  -- 3. `R` für gemeinsame Tightness + Grenz-Tightness wählen
  obtain ⟨R₁, hR₁_pos, hR₁⟩ := htight (ε / 64) hη
  have hm_f := (mollify_L2_le hρ_cont hρ_supp hρ_nn hρ_int1 hf).1
  have hm_f2 : Integrable (fun x => mollify ρ f x ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using hm_f.integrable_sq
  have hm_f_tail : Tendsto (fun k : ℕ => ∫ x in (EuBall 0 (k : ℝ))ᶜ, mollify ρ f x ^ 2) atTop (𝓝 0) := by
    have hdc : Tendsto (fun k : ℕ => ∫ x, (EuBall 0 (k : ℝ))ᶜ.indicator (fun y => mollify ρ f y ^ 2) x)
        atTop (𝓝 (∫ _ : Space, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun x => mollify ρ f x ^ 2) ?_ hm_f2 ?_ ?_
      · intro k
        have hmeas_k : MeasurableSet (EuBall 0 (k : ℝ)) := by
          unfold EuBall Esq; exact measurableSet_lt (by fun_prop) measurable_const
        exact hm_f2.aestronglyMeasurable.indicator hmeas_k.compl
      · intro k
        refine Eventually.of_forall fun x => ?_
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)]
        by_cases hx : x ∈ (EuBall 0 (k : ℝ))ᶜ
        · simp [Set.indicator_of_mem hx]
        · simp [Set.indicator_of_notMem hx, sq_nonneg]
      · refine Eventually.of_forall fun x => ?_
        have hmem_k : ∃ k₀ : ℕ, x ∈ EuBall 0 (k₀ : ℝ) := by
          obtain ⟨k₀, hk₀⟩ := exists_nat_gt (Esq x)
          refine ⟨k₀ + 1, ?_⟩
          have h1 : (k₀ : ℝ) ≤ ((k₀ + 1 : ℕ) : ℝ) ^ 2 := by
            have hk0 : (0 : ℝ) ≤ k₀ := Nat.cast_nonneg k₀
            push_cast; nlinarith
          simpa [EuBall] using hk₀.trans_le h1
        obtain ⟨k₀, hk₀⟩ := hmem_k
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨k₀, fun k hk => ?_⟩)
        have hsub : EuBall 0 (k₀ : ℝ) ⊆ EuBall 0 (k : ℝ) := by
          intro y hy
          unfold EuBall at hy ⊢
          have hk_le : (k₀ : ℝ) ≤ k := Nat.cast_le.mpr hk
          have hsq_le : (k₀ : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le 2
          exact hy.trans_le hsq_le
        have hx_in : x ∈ EuBall 0 (k : ℝ) := hsub hk₀
        simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx_in)]
    have heq_k : ∀ k : ℕ, ∫ x in (EuBall 0 (k : ℝ))ᶜ, mollify ρ f x ^ 2 =
        ∫ x, (EuBall 0 (k : ℝ))ᶜ.indicator (fun y => mollify ρ f y ^ 2) x := by
      intro k
      have hmeas_k : MeasurableSet (EuBall 0 (k : ℝ)) := by
        unfold EuBall Esq; exact measurableSet_lt (by fun_prop) measurable_const
      exact integral_indicator hmeas_k.compl |>.symm
    simp_rw [heq_k]
    simpa using hdc
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hm_f_tail) (ε / 64) hη
  let R : ℝ := max R₁ (K : ℝ)
  have hR_pos : 0 < R := lt_of_lt_of_le hR₁_pos (le_max_left _ _)
  have hfn_ext : ∀ n, ∫ x in (EuBall 0 (R + δ))ᶜ, mollify ρ (fn n) x ^ 2 < ε / 64 := by
    intro n
    have h1 := mollify_exterior_le hρ_cont hρ_supp hρ_nn hρ_int1 hδ hR_pos hρ_ball (hfn n)
    have hsub : (EuBall 0 R)ᶜ ⊆ (EuBall 0 R₁)ᶜ := by
      intro x hx
      simp only [Set.mem_compl_iff, EuBall, Set.mem_ofPred_eq, sub_zero, not_lt] at hx ⊢
      have hsq : R₁ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ hR₁_pos.le (le_max_left _ _) 2
      exact hsq.trans hx
    have h2 : ∫ x in (EuBall 0 R)ᶜ, fn n x ^ 2 ≤ ∫ x in (EuBall 0 R₁)ᶜ, fn n x ^ 2 := by
      refine setIntegral_mono_set ?_ (Eventually.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE
      simpa [Real.norm_eq_abs, sq_abs] using (hfn n).integrable_sq.integrableOn
    exact (h1.trans h2).trans_lt (hR₁ n)
  have hf_ext : ∫ x in (EuBall 0 (R + δ))ᶜ, mollify ρ f x ^ 2 < ε / 64 := by
    have hsub : (EuBall 0 (R + δ))ᶜ ⊆ (EuBall 0 (K : ℝ))ᶜ := by
      intro x hx
      simp only [Set.mem_compl_iff, EuBall, Set.mem_ofPred_eq, sub_zero, not_lt] at hx ⊢
      have hk_le : (K : ℝ) ≤ R + δ := (le_max_right R₁ (K : ℝ)).trans (by linarith)
      have hsq : (K : ℝ) ^ 2 ≤ (R + δ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hk_le 2
      exact hsq.trans hx
    have h1 : ∫ x in (EuBall 0 (R + δ))ᶜ, mollify ρ f x ^ 2 ≤
        ∫ x in (EuBall 0 (K : ℝ))ᶜ, mollify ρ f x ^ 2 :=
      setIntegral_mono_set hm_f2.integrableOn (Eventually.of_forall fun _ => sq_nonneg _) hsub.eventuallyLE
    have h2 := hK K le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg (by unfold EuBall Esq; exact (measurableSet_lt (by fun_prop) measurable_const).compl) fun _ _ => sq_nonneg _)] at h2
    exact h1.trans_lt h2
  -- 4. Dominierte Konvergenz auf `EuBall 0 (R + δ)`
  have hmeas_Rd : MeasurableSet (EuBall 0 (R + δ)) := by
    unfold EuBall Esq; exact measurableSet_lt (by fun_prop) measurable_const
  have hvol_Rd : volume (EuBall 0 (R + δ)) < ⊤ := by
    have hsub : EuBall 0 (R + δ) ⊆ closedBall (0 : Space) (R + δ) := by
      intro x hx
      unfold EuBall Esq at hx
      simp only [Set.mem_ofPred_eq, sub_zero] at hx
      rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by linarith)]
      intro i
      have h1 : x i ^ 2 ≤ ∑ j : Fin 3, x j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (x j)) (Finset.mem_univ i)
      have h2 : |x i| ≤ Real.sqrt ((R + δ) ^ 2) := by
        rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
        exact Real.sqrt_le_sqrt (h1.trans hx.le)
      rwa [Real.sqrt_sq (by linarith)] at h2
    exact (measure_mono hsub).trans_lt measure_closedBall_lt_top
  have hm_fn : ∀ n, MemLp (mollify ρ (fn n)) 2 volume := fun n =>
    (mollify_L2_le hρ_cont hρ_supp hρ_nn hρ_int1 (hfn n)).1
  have hρ_norm2 : ℝ := ∫ h, ρ h ^ 2
  let B : ℝ := 2 * (∫ h, ρ h ^ 2) * (Mf + ∫ x, f x ^ 2)
  have hf2_int : Integrable (fun x => f x ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using hf.integrable_sq
  have hB_nn : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ => sq_nonneg _))
    (add_nonneg hMf0 (integral_nonneg fun _ => sq_nonneg _))
  have hm_fn_ball : Tendsto (fun n => ∫ x in EuBall 0 (R + δ), (mollify ρ (fn n) x - mollify ρ f x) ^ 2)
      atTop (𝓝 0) := by
    have hdc : Tendsto (fun n => ∫ x, (EuBall 0 (R + δ)).indicator
        (fun y => (mollify ρ (fn n) y - mollify ρ f y) ^ 2) x) atTop (𝓝 (∫ _ : Space, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun x => (EuBall 0 (R + δ)).indicator (fun _ => B) x) ?_ ?_ ?_ ?_
      · intro n
        have hsub : Integrable (fun x => (mollify ρ (fn n) x - mollify ρ f x) ^ 2) volume := by
          simpa [Real.norm_eq_abs, sq_abs] using ((hm_fn n).sub hm_f).integrable_sq
        exact hsub.aestronglyMeasurable.indicator hmeas_Rd
      · exact integrableOn_const (hs := hvol_Rd.ne) |>.integrable_indicator hmeas_Rd
      · intro n
        refine Eventually.of_forall fun x => ?_
        rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ => sq_nonneg _) _)]
        by_cases hx : x ∈ EuBall 0 (R + δ)
        · simp only [Set.indicator_of_mem hx]
          have hn_bd : mollify ρ (fn n) x ^ 2 ≤ (∫ h, ρ h ^ 2) * Mf := by
            have hcs := l2_inner_le_sqrt_mul_sqrt hρ_mem (memLp_sub_left (hfn n) x)
            have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
            rw [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
              Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
              integral_sub_left_eq_self (fun z => fn n z ^ 2) volume x] at hsq
            exact hsq.trans (mul_le_mul_of_nonneg_left (hMf n) (integral_nonneg fun _ => sq_nonneg _))
          have hf_bd : mollify ρ f x ^ 2 ≤ (∫ h, ρ h ^ 2) * ∫ y, f y ^ 2 := by
            have hcs := l2_inner_le_sqrt_mul_sqrt hρ_mem (memLp_sub_left hf x)
            have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
            rw [sq_abs, mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
              Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
              integral_sub_left_eq_self (fun z => f z ^ 2) volume x] at hsq
            exact hsq
          have h2 : (mollify ρ (fn n) x - mollify ρ f x) ^ 2 ≤ 2 * (mollify ρ (fn n) x ^ 2 + mollify ρ f x ^ 2) := by
            nlinarith [sq_nonneg (mollify ρ (fn n) x + mollify ρ f x)]
          dsimp [B]
          linarith
        · simp [Set.indicator_of_notMem hx]
      · refine Eventually.of_forall fun x => ?_
        by_cases hx : x ∈ EuBall 0 (R + δ)
        · simp only [Set.indicator_of_mem hx]
          have hρx : MemLp (fun y => ρ (x - y)) 2 volume := memLp_sub_left hρ_mem x
          have hmoll_eq : ∀ (u : Space → ℝ) (hu : MemLp u 2 volume),
              mollify ρ u x = ⟪hu.toLp _, hρx.toLp _⟫_ℝ := by
            intro u hu
            dsimp [mollify]
            have hsub : ∫ h, ρ h * u (x - h) = ∫ y, u y * ρ (x - y) := by
              rw [← integral_sub_left_eq_self (fun z => u z * ρ (x - z)) volume x]
              refine integral_congr_ae (Eventually.of_forall fun h => ?_)
              simp [sub_sub_cancel, mul_comm]
            rw [hsub, L2.inner_def]
            refine (integral_congr_ae ?_).symm
            filter_upwards [hu.coeFn_toLp, hρx.coeFn_toLp] with y hy1 hy2
            simp only [RCLike.inner_apply, conj_trivial]; rw [hy1, hy2]; ring
          have hpt_x : Tendsto (fun n => mollify ρ (fn n) x) atTop (𝓝 (mollify ρ f x)) := by
            simp_rw [hmoll_eq (fn _) (hfn _), hmoll_eq f hf]
            exact hweak (hρx.toLp _)
          simpa using (hpt_x.sub (tendsto_const_nhds (x := mollify ρ f x))).pow 2
        · simp [Set.indicator_of_notMem hx]
    have heq_ball : ∀ n, ∫ x in EuBall 0 (R + δ), (mollify ρ (fn n) x - mollify ρ f x) ^ 2 =
        ∫ x, (EuBall 0 (R + δ)).indicator (fun y => (mollify ρ (fn n) y - mollify ρ f y) ^ 2) x := by
      intro n
      exact (integral_indicator hmeas_Rd).symm
    simp_rw [heq_ball]
    simpa using hdc
  -- 5. Schluss über Dreiecksungleichung in `L²`
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hm_fn_ball) (ε / 64) hη
  refine ⟨N, fun n hn => ?_⟩
  have hball_n : ∫ x in EuBall 0 (R + δ), (mollify ρ (fn n) x - mollify ρ f x) ^ 2 < ε / 64 := by
    have := hN n hn
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg hmeas_Rd fun _ _ => sq_nonneg _)] at this
  have hm_diff2 : Integrable (fun x => (mollify ρ (fn n) x - mollify ρ f x) ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using ((hm_fn n).sub hm_f).integrable_sq
  have hm_fn2 : Integrable (fun x => mollify ρ (fn n) x ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using (hm_fn n).integrable_sq
  have hsplit_m : ∫ x, (mollify ρ (fn n) x - mollify ρ f x) ^ 2 =
      (∫ x in EuBall 0 (R + δ), (mollify ρ (fn n) x - mollify ρ f x) ^ 2) +
      (∫ x in (EuBall 0 (R + δ))ᶜ, (mollify ρ (fn n) x - mollify ρ f x) ^ 2) :=
    (integral_add_compl hmeas_Rd hm_diff2).symm
  have hext_m : ∫ x in (EuBall 0 (R + δ))ᶜ, (mollify ρ (fn n) x - mollify ρ f x) ^ 2 ≤
      2 * (∫ x in (EuBall 0 (R + δ))ᶜ, mollify ρ (fn n) x ^ 2) +
      2 * (∫ x in (EuBall 0 (R + δ))ᶜ, mollify ρ f x ^ 2) := by
    have h1 : ∫ x in (EuBall 0 (R + δ))ᶜ, (mollify ρ (fn n) x - mollify ρ f x) ^ 2 ≤
        ∫ x in (EuBall 0 (R + δ))ᶜ, (2 * mollify ρ (fn n) x ^ 2 + 2 * mollify ρ f x ^ 2) := by
      refine setIntegral_mono_on hm_diff2.integrableOn
        ((hm_fn2.const_mul 2).add (hm_f2.const_mul 2)).integrableOn hmeas_Rd.compl fun x _ => ?_
      nlinarith [sq_nonneg (mollify ρ (fn n) x + mollify ρ f x)]
    rw [integral_add (hm_fn2.const_mul 2).integrableOn (hm_f2.const_mul 2).integrableOn,
      integral_const_mul, integral_const_mul] at h1
    exact h1
  have hm_diff_le : ∫ x, (mollify ρ (fn n) x - mollify ρ f x) ^ 2 < 5 * (ε / 64) := by
    have := hfn_ext n
    linarith
  have hfn_sub_int : Integrable (fun x => (fn n x - f x) ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using ((hfn n).sub hf).integrable_sq
  have h1_int : Integrable (fun x => (mollify ρ (fn n) x - fn n x) ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using ((hm_fn n).sub (hfn n)).integrable_sq
  have h3_int : Integrable (fun x => (mollify ρ f x - f x) ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using (hm_f.sub hf).integrable_sq
  have htri_fin : ∫ x, (fn n x - f x) ^ 2 ≤
      3 * (∫ x, (mollify ρ (fn n) x - fn n x) ^ 2) +
      3 * (∫ x, (mollify ρ (fn n) x - mollify ρ f x) ^ 2) +
      3 * (∫ x, (mollify ρ f x - f x) ^ 2) := by
    have hsum12 : Integrable (fun x => 3 * (mollify ρ (fn n) x - fn n x) ^ 2 +
        3 * (mollify ρ (fn n) x - mollify ρ f x) ^ 2) volume :=
      (h1_int.const_mul 3).add (hm_diff2.const_mul 3)
    have hle : ∫ x, (fn n x - f x) ^ 2 ≤
        ∫ x, ((3 * (mollify ρ (fn n) x - fn n x) ^ 2 +
          3 * (mollify ρ (fn n) x - mollify ρ f x) ^ 2) + 3 * (mollify ρ f x - f x) ^ 2) := by
      refine integral_mono hfn_sub_int (hsum12.add (h3_int.const_mul 3)) fun x => ?_
      have hsq1 : (mollify ρ (fn n) x - fn n x) ^ 2 = (fn n x - mollify ρ (fn n) x) ^ 2 := by ring
      nlinarith [sq_nonneg ((fn n x - mollify ρ (fn n) x) - (mollify ρ (fn n) x - mollify ρ f x)),
        sq_nonneg ((fn n x - mollify ρ (fn n) x) - (mollify ρ f x - f x)),
        sq_nonneg ((mollify ρ (fn n) x - mollify ρ f x) - (mollify ρ f x - f x))]
    rw [integral_add hsum12 (h3_int.const_mul 3),
      integral_add (h1_int.const_mul 3) (hm_diff2.const_mul 3),
      integral_const_mul, integral_const_mul, integral_const_mul] at hle
    exact hle
  have hnn_fin : 0 ≤ ∫ x, (fn n x - f x) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_fin]
  have := hfn_moll n
  linarith

end

end SSZ.M1

#print axioms SSZ.M1.exists_smooth_compact_L2_close
#print axioms SSZ.M1.L2_translate_le_of_weakGradient
#print axioms SSZ.M1.h1_tight_weak_implies_strong_L2
