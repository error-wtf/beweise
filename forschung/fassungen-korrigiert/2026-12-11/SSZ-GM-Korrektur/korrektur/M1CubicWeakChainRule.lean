/-
  M1CubicWeakChainRule.lean — Schwache Kettenregel für die kubische Feldtransformation `z = y³`

  Beweist:
  1. `smooth_ibp`: Glatte partielle Integration für `ψ ∈ C^∞`, `test ∈ C_c^∞`.
  2. `mollify_smooth_grad_eq`: `∂ᵢ (ρ ⋆ y) = ρ ⋆ ∂ᵢ y` (im schwachen Sinn).
  3. `cubicField_weakGradient`: Ist `SafeField y`, so gilt
     `WeakGradient (fun x => y.y x ^ 3) (fun i x => 3 * y.y x ^ 2 * y.grad i x)`.
-/

import korrektur.M1H1Compactness
import korrektur.M1CubicFieldCompactness
import Mathlib.Analysis.Calculus.MeanValue

namespace SSZ.M1

open SSZPaper.Korrektur.Analytic
open MeasureTheory Filter Topology Metric
open scoped InnerProductSpace ContDiff Convolution

noncomputable section

/-! ### 1. Glatte partielle Integration -/

private theorem smooth_compact_integral_partial_eq_zero
    {F : Space → ℝ} (hF : ContDiff ℝ ∞ F) (hsupp : HasCompactSupport F) (i : Fin 3) :
    ∫ x, (fderiv ℝ F x) (Pi.single i (1 : ℝ)) = 0 := by
  let e : Space := Pi.single i (1 : ℝ)
  let fn : ℕ → Space → ℝ := fun n x => ((n : ℝ) + 1) * (F (x + (((n : ℝ) + 1)⁻¹) • e) - F x)
  have hfn_int0 : ∀ n : ℕ, ∫ x, fn n x = 0 := by
    intro n
    have hF_int : Integrable F volume := hF.continuous.integrable_of_hasCompactSupport hsupp
    have hFs_int : Integrable (fun x => F (x + (((n : ℝ) + 1)⁻¹) • e)) volume :=
      ((measurePreserving_add_right volume ((((n : ℝ) + 1)⁻¹) • e)).integrable_comp_emb
        (Homeomorph.addRight _).measurableEmbedding).mpr hF_int
    dsimp [fn]
    rw [integral_const_mul, integral_sub hFs_int hF_int, integral_add_right_eq_self F _]
    simp
  obtain ⟨R₀, hR₀⟩ := hsupp.isBounded.subset_closedBall 0
  let R : ℝ := max R₀ 0 + ‖e‖ + 2
  have hR_pos : 0 < R := by dsimp [R]; positivity
  obtain ⟨M₀, hM₀⟩ := isCompact_closedBall (0 : Space) (max R₀ 0) |>.exists_bound_of_continuousOn
    (hF.continuous_fderiv (by simp)).continuousOn
  let M : ℝ := max M₀ 0
  have hM : ∀ y : Space, ‖fderiv ℝ F y‖ ≤ M := by
    intro y
    by_cases hy : y ∈ closedBall (0 : Space) (max R₀ 0)
    · exact (hM₀ y hy).trans (le_max_left _ _)
    · have hy_fd : fderiv ℝ F y = 0 := by
        by_contra hne
        have hmem : y ∈ tsupport (fderiv ℝ F) := subset_tsupport _ hne
        have hsub : tsupport (fderiv ℝ F) ⊆ tsupport F := tsupport_fderiv_subset ℝ
        exact hy (closedBall_subset_closedBall (le_max_left _ _) (hR₀ (hsub hmem)))
      simp [hy_fd, M]
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hdom_int : Integrable ((closedBall (0 : Space) R).indicator (fun _ => M * ‖e‖)) volume :=
    integrableOn_const (hs := measure_closedBall_lt_top.ne) |>.integrable_indicator measurableSet_closedBall
  have hfn_aem : ∀ n : ℕ, AEStronglyMeasurable (fn n) volume := fun n =>
    (continuous_const.mul ((hF.continuous.comp (continuous_id.add continuous_const)).sub hF.continuous)).aestronglyMeasurable
  have hfn_bound : ∀ n : ℕ, ∀ᵐ x ∂volume, ‖fn n x‖ ≤ (closedBall (0 : Space) R).indicator (fun _ => M * ‖e‖) x := by
    intro n
    refine Eventually.of_forall fun x => ?_
    let t : ℝ := ((n : ℝ) + 1)⁻¹
    have ht_pos : 0 < t := by positivity
    have ht_le1 : t ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
    by_cases hx : x ∈ closedBall (0 : Space) R
    · rw [Set.indicator_of_mem hx]
      have hmv : ‖F (x + t • e) - F x‖ ≤ M * ‖(x + t • e) - x‖ :=
        Convex.norm_image_sub_le_of_norm_fderiv_le
          (fun z _ => (hF.differentiable (by simp)).differentiableAt)
          (fun z _ => hM z) convex_univ (Set.mem_univ _) (Set.mem_univ _)
      have hdiff : (x + t • e) - x = t • e := by abel
      rw [hdiff, norm_smul, Real.norm_of_nonneg ht_pos.le] at hmv
      dsimp [fn, t] at *
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) + 1)]
      have hmul : ((n : ℝ) + 1) * |F (x + ((n : ℝ) + 1)⁻¹ • e) - F x| ≤ ((n : ℝ) + 1) * (M * (((n : ℝ) + 1)⁻¹ * ‖e‖)) :=
        mul_le_mul_of_nonneg_left hmv (by positivity)
      have hid : ((n : ℝ) + 1) * (M * (t * ‖e‖)) = M * ‖e‖ := by
        dsimp [t]
        have hne : (n : ℝ) + 1 ≠ 0 := by positivity
        field_simp
      exact hmul.trans_eq hid
    · rw [Set.indicator_of_notMem hx]
      have hx0 : F x = 0 := by
        by_contra hne
        exact hx (closedBall_subset_closedBall (by dsimp [R]; linarith [norm_nonneg e])
          (closedBall_subset_closedBall (le_max_left _ _) (hR₀ (subset_tsupport _ hne))))
      have hx_s : F (x + t • e) = 0 := by
        by_contra hne
        have h1 : dist (x + t • e) 0 ≤ max R₀ 0 :=
          (closedBall_subset_closedBall (le_max_left _ _)) (hR₀ (subset_tsupport _ hne))
        have h2 : dist x 0 ≤ R := by
          calc dist x 0 = ‖x‖ := dist_zero_right x
            _ = ‖(x + t • e) - t • e‖ := by simp
            _ ≤ ‖x + t • e‖ + ‖t • e‖ := norm_sub_le _ _
            _ = dist (x + t • e) 0 + t * ‖e‖ := by
                rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le]
            _ ≤ max R₀ 0 + 1 * ‖e‖ := add_le_add h1 (mul_le_mul_of_nonneg_right ht_le1 (norm_nonneg _))
            _ ≤ R := by dsimp [R]; linarith
        exact hx (mem_closedBall.mpr h2)
      dsimp [fn]
      change ‖((n : ℝ) + 1) * (F (x + t • e) - F x)‖ ≤ 0
      rw [hx0, hx_s, sub_zero, mul_zero, norm_zero]
  have hfn_tend : ∀ᵐ x ∂volume, Tendsto (fun n => fn n x) atTop (𝓝 ((fderiv ℝ F x) e)) := by
    refine Eventually.of_forall fun x => ?_
    have hline : HasDerivAt (fun s : ℝ => x + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x
    have hF1 : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • e) := by
      simpa using (hF.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hder : HasDerivAt (fun s : ℝ => F (x + s • e)) ((fderiv ℝ F x) e) 0 :=
      hF1.comp_hasDerivAt 0 hline
    have hslope := hasDerivAt_iff_tendsto_slope.mp hder
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n => inv_ne_zero (by positivity))
      exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hcomp := hslope.comp hinv
    refine hcomp.congr fun n => ?_
    dsimp [fn, slope]
    simp [inv_inv]
  have hdc := tendsto_integral_of_dominated_convergence
    ((closedBall (0 : Space) R).indicator (fun _ => M * ‖e‖)) hfn_aem hdom_int hfn_bound hfn_tend
  simp_rw [hfn_int0] at hdc
  exact tendsto_nhds_unique hdc tendsto_const_nhds

theorem smooth_ibp {ψ test : Space → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (htest : ContDiff ℝ ∞ test) (hsupp : HasCompactSupport test)
    (i : Fin 3) :
    ∫ x, ψ x * (fderiv ℝ test x) (Pi.single i (1 : ℝ)) =
      - ∫ x, (fderiv ℝ ψ x) (Pi.single i (1 : ℝ)) * test x := by
  let F : Space → ℝ := fun x => ψ x * test x
  have hF : ContDiff ℝ ∞ F := hψ.mul htest
  have hF_supp : HasCompactSupport F := hsupp.mul_left
  have h0 := smooth_compact_integral_partial_eq_zero hF hF_supp i
  have hid : (fun x => (fderiv ℝ F x) (Pi.single i (1 : ℝ))) =
      fun x => ψ x * (fderiv ℝ test x) (Pi.single i (1 : ℝ)) +
        (fderiv ℝ ψ x) (Pi.single i (1 : ℝ)) * test x := by
    ext x
    have h1 : HasFDerivAt ψ (fderiv ℝ ψ x) x := (hψ.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt test (fderiv ℝ test x) x := (htest.differentiable (by simp)).differentiableAt.hasFDerivAt
    have hmul := (h1.mul h2).fderiv
    change fderiv ℝ F x = _ at hmul
    rw [hmul]
    simp [smul_eq_mul]
    ring
  have hint1 : Integrable (fun x => ψ x * (fderiv ℝ test x) (Pi.single i (1 : ℝ))) volume := by
    have hc : Continuous (fun x => ψ x * (fderiv ℝ test x) (Pi.single i (1 : ℝ))) :=
      hψ.continuous.mul ((htest.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hs : HasCompactSupport (fun x => ψ x * (fderiv ℝ test x) (Pi.single i (1 : ℝ))) := by
      have hs1 : HasCompactSupport (fun x => (fderiv ℝ test x) (Pi.single i (1 : ℝ))) := by
        change HasCompactSupport ((fun L : Space →L[ℝ] ℝ => L (Pi.single i (1 : ℝ))) ∘ fderiv ℝ test)
        exact (hsupp.fderiv ℝ).comp_left rfl
      exact hs1.mul_left
    exact hc.integrable_of_hasCompactSupport hs
  have hint2 : Integrable (fun x => (fderiv ℝ ψ x) (Pi.single i (1 : ℝ)) * test x) volume := by
    have hc : Continuous (fun x => (fderiv ℝ ψ x) (Pi.single i (1 : ℝ)) * test x) :=
      ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).mul htest.continuous
    exact hc.integrable_of_hasCompactSupport hsupp.mul_left
  rw [hid, integral_add hint1 hint2] at h0
  linarith

/-! ### 2. Schwache Ableitung der Glättung und kubische Kettenregel -/

private theorem mollify_smooth_grad_eq (y : SegmentProfile)
    (bump : ContDiffBump (0 : Space)) (i : Fin 3) (x : Space) :
    (fderiv ℝ (bump.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] y.y) x)
      (Pi.single i (1 : ℝ)) = mollify (bump.normed volume) (y.grad i) x := by
  let ρ := bump.normed volume
  have hy_loc : LocallyIntegrable y.y volume := y.yL6.locallyIntegrable (by norm_num)
  have hρ_cd : ContDiff ℝ ∞ ρ := bump.contDiff_normed
  have hρ_supp : HasCompactSupport ρ := bump.hasCompactSupport_normed
  have hfd := hρ_supp.hasFDerivAt_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (hρ_cd.of_le (by simp)) hy_loc x
  rw [hfd.fderiv, convolution_def]
  have hint_clm : Integrable (fun h =>
      (((ContinuousLinearMap.lsmul ℝ ℝ).precompL Space : _ →L[ℝ] _) (fderiv ℝ ρ h)) (y.y (x - h))) volume :=
    (hρ_supp.fderiv ℝ).convolutionExists_left _
      (hρ_cd.continuous_fderiv (by simp)) hy_loc x
  rw [ContinuousLinearMap.integral_apply hint_clm]
  have heq1 : (fun h => ((((ContinuousLinearMap.lsmul ℝ ℝ).precompL Space : _ →L[ℝ] _) (fderiv ℝ ρ h))
      (y.y (x - h))) (Pi.single i (1 : ℝ))) =
      fun h => (fderiv ℝ ρ h) (Pi.single i (1 : ℝ)) * y.y (x - h) := by
    ext h; simp [mul_comm]
  rw [heq1]
  -- Wende `y.weak` auf `φ z := ρ (x - z)` an:
  let φ : Space → ℝ := fun z => ρ (x - z)
  have hφ_cd : ContDiff ℝ ∞ φ := hρ_cd.comp (contDiff_const.sub contDiff_id)
  have hφ_supp : HasCompactSupport φ := by
    have heq_φ : φ = ρ ∘ (fun z => (-1 : ℝ) • (z - x)) := by
      ext z; simp [φ, sub_eq_add_neg, add_comm]
    exact hρ_supp.comp_homeomorph (Homeomorph.subLeft x)
  have hφ_fderiv : ∀ z, (fderiv ℝ φ z) (Pi.single i (1 : ℝ)) =
      -(fderiv ℝ ρ (x - z)) (Pi.single i (1 : ℝ)) := by
    intro z
    have h1 : HasFDerivAt ρ (fderiv ℝ ρ (x - z)) (x - z) :=
      (hρ_cd.differentiable (by simp)).differentiableAt.hasFDerivAt
    have h2 : HasFDerivAt (fun w : Space => x - w) (-(ContinuousLinearMap.id ℝ Space)) z := by
      simpa [zero_sub] using (hasFDerivAt_const (𝕜 := ℝ) x z).sub (hasFDerivAt_id (𝕜 := ℝ) z)
    have hcomp : HasFDerivAt φ ((fderiv ℝ ρ (x - z)).comp (-(ContinuousLinearMap.id ℝ Space))) z :=
      h1.comp z h2
    rw [hcomp.fderiv]
    simp
  have hw := y.weak i φ hφ_cd hφ_supp
  simp_rw [hφ_fderiv] at hw
  have hneg : ∫ z, (fderiv ℝ ρ (x - z)) (Pi.single i (1 : ℝ)) * y.y z =
      ∫ z, ρ (x - z) * y.grad i z := by
    have hl : (∫ z, y.y z * -((fderiv ℝ ρ (x - z)) (Pi.single i (1 : ℝ)))) =
        -(∫ z, (fderiv ℝ ρ (x - z)) (Pi.single i (1 : ℝ)) * y.y z) := by
      rw [← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_); ring
    have hr : (∫ z, y.grad i z * φ z) = ∫ z, ρ (x - z) * y.grad i z := by
      refine integral_congr_ae (Eventually.of_forall fun z => ?_); simp [φ, mul_comm]
    linarith
  -- Umparametrisierung `z ↦ x - z` für `mollify ρ (y.grad i) x`:
  have hmoll : mollify ρ (y.grad i) x = ∫ z, ρ (x - z) * y.grad i z := by
    dsimp [mollify]
    rw [← integral_sub_left_eq_self (fun z => ρ (x - z) * y.grad i z) volume x]
    refine integral_congr_ae (Eventually.of_forall fun h => ?_)
    simp [sub_sub_cancel]
  rw [← hmoll] at hneg
  -- `heq2` ist unnötig, da `integral_sub_left_eq_self` auf `fun z => ...` direkt `(x - (x - h))` hat:
  calc ∫ h, (fderiv ℝ ρ h) (Pi.single i (1 : ℝ)) * y.y (x - h)
      = ∫ z, (fderiv ℝ ρ (x - z)) (Pi.single i (1 : ℝ)) * y.y z := by
          rw [← integral_sub_left_eq_self (fun z => (fderiv ℝ ρ (x - z)) (Pi.single i (1 : ℝ)) * y.y z) volume x]
          refine integral_congr_ae (Eventually.of_forall fun h => ?_)
          simp [sub_sub_cancel]
    _ = mollify ρ (y.grad i) x := hneg

theorem cubicField_weakGradient (y : SegmentProfile) (hSafe : SafeField y) :
    WeakGradient (fun x => y.y x ^ 3) (fun i x => 3 * y.y x ^ 2 * y.grad i x) := by
  intro i test htest hsupp
  let bump : ℕ → ContDiffBump (0 : Space) := fun k =>
    ⟨1 / (2 * ((k : ℝ) + 1)), 1 / ((k : ℝ) + 1), by positivity,
      div_lt_div_of_pos_left one_pos (by positivity) (by linarith)⟩
  let ρ : ℕ → Space → ℝ := fun k => (bump k).normed volume
  let yk : ℕ → Space → ℝ := fun k => ρ k ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] y.y
  have hy_loc : LocallyIntegrable y.y volume := y.yL6.locallyIntegrable (by norm_num)
  have hy_ae_bd : ∀ᵐ z ∂volume, |y.y z| ≤ Real.log 4 := by
    filter_upwards [hSafe] with z hz
    have h1 := Real.log_le_log (by positivity) hz.1
    have h2 := Real.log_le_log (Real.exp_pos _) hz.2
    rw [Real.log_exp] at h1 h2
    have h4 : Real.log (1 / 4 : ℝ) = -Real.log 4 := by
      rw [one_div, Real.log_inv]
    rw [abs_le]; constructor <;> linarith
  -- `|yk k x| ≤ log 4` überall
  have hyk_bd : ∀ k x, |yk k x| ≤ Real.log 4 := by
    intro k x
    have hρ_int : Integrable (ρ k) volume := ((bump k).contDiff_normed (n := (0 : ℕ∞))).continuous.integrable_of_hasCompactSupport
      (bump k).hasCompactSupport_normed
    have hρ_nn : ∀ h, 0 ≤ ρ k h := (bump k).nonneg_normed
    have hρ_int1 : ∫ h, ρ k h = 1 := (bump k).integral_normed
    have hconv : yk k x = ∫ h, ρ k h * y.y (x - h) := by
      dsimp [yk, ρ]
      rw [convolution_def]
      rfl
    rw [hconv]
    have hbd_ae : ∀ᵐ h ∂volume, ‖ρ k h * y.y (x - h)‖ ≤ ρ k h * Real.log 4 := by
      have hsub_ae : ∀ᵐ h ∂volume, |y.y (x - h)| ≤ Real.log 4 := by
        have hmp : MeasurePreserving (fun h : Space => x - h) volume volume := by
          have heq : (fun h : Space => x - h) = (fun z => x + z) ∘ Neg.neg := by
            ext h; simp [sub_eq_add_neg]
          rw [heq]
          exact (measurePreserving_add_left volume x).comp (Measure.measurePreserving_neg volume)
        exact hmp.quasiMeasurePreserving.ae hy_ae_bd
      filter_upwards [hsub_ae] with h hh
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hρ_nn h)]
      exact mul_le_mul_of_nonneg_left hh (hρ_nn h)
    have hint_l : Integrable (fun h => ρ k h * y.y (x - h)) volume := by
      have h1 := ((bump k).hasCompactSupport_normed).convolutionExists_left
        (ContinuousLinearMap.lsmul ℝ ℝ) ((bump k).contDiff_normed (μ := volume) (n := (0 : ℕ∞))).continuous hy_loc x
      exact h1
    calc |∫ h, ρ k h * y.y (x - h)|
        = ‖∫ h, ρ k h * y.y (x - h)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ h, ‖ρ k h * y.y (x - h)‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ h, ρ k h * Real.log 4 :=
          integral_mono_ae hint_l.norm (hρ_int.mul_const _) hbd_ae
      _ = Real.log 4 := by rw [integral_mul_const, hρ_int1, one_mul]
  -- `yk k x → y.y x` fast überall
  have hyk_ae : ∀ᵐ x ∂volume, Tendsto (fun k => yk k x) atTop (𝓝 (y.y x)) := by
    refine ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (l := atTop) (K := 3) ?_ ?_ hy_loc
    · have hrout : (fun k : ℕ => (bump k).rOut) = fun k : ℕ => 1 / ((k : ℝ) + 1) := rfl
      rw [hrout]
      exact (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).congr (fun k => (one_div _).symm)
    · refine Eventually.of_forall fun k => ?_
      dsimp [bump]
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have h1 : 1 / ((k : ℝ) + 1) = 2 * (1 / (2 * ((k : ℝ) + 1))) := by field_simp
      linarith [div_pos one_pos (show (0 : ℝ) < 2 * ((k : ℝ) + 1) by positivity)]
  -- Glatte IBP für `yk k ^ 3`
  have hibp_k : ∀ k : ℕ, ∫ x, yk k x ^ 3 * (fderiv ℝ test x) (Pi.single i (1 : ℝ)) =
      - ∫ x, 3 * yk k x ^ 2 * mollify (ρ k) (y.grad i) x * test x := by
    intro k
    have hyk_cd : ContDiff ℝ ∞ (yk k) :=
      (bump k).hasCompactSupport_normed.contDiff_convolution_left _ (bump k).contDiff_normed hy_loc
    have hψ_cd : ContDiff ℝ ∞ (fun x => yk k x ^ 3) := hyk_cd.pow 3
    have hsm := smooth_ibp hψ_cd htest hsupp i
    have hfd_cube : ∀ x, (fderiv ℝ (fun z => yk k z ^ 3) x) (Pi.single i (1 : ℝ)) =
        3 * yk k x ^ 2 * mollify (ρ k) (y.grad i) x := by
      intro x
      have h1 : HasFDerivAt (yk k) (fderiv ℝ (yk k) x) x :=
        (hyk_cd.differentiable (by simp)).differentiableAt.hasFDerivAt
      have h3 := h1.pow 3
      rw [h3.fderiv]
      simp only [smul_apply, smul_eq_mul]
      rw [mollify_smooth_grad_eq y (bump k) i x]
      ring
    simp_rw [hfd_cube] at hsm
    exact hsm
  -- Grenzübergang `k → ∞` auf der linken Seite (dominierte Konvergenz)
  let dtest : Space → ℝ := fun x => (fderiv ℝ test x) (Pi.single i (1 : ℝ))
  have hdtest_supp : HasCompactSupport dtest := by
    change HasCompactSupport ((fun L : Space →L[ℝ] ℝ => L (Pi.single i (1 : ℝ))) ∘ fderiv ℝ test)
    exact (hsupp.fderiv ℝ).comp_left rfl
  have hdtest_int : Integrable (fun x => (Real.log 4) ^ 3 * |dtest x|) volume :=
    (((htest.continuous_fderiv (by simp)).clm_apply continuous_const).abs.integrable_of_hasCompactSupport
      hdtest_supp.norm).const_mul _
  have hlhs_tend : Tendsto (fun k => ∫ x, yk k x ^ 3 * dtest x) atTop
      (𝓝 (∫ x, y.y x ^ 3 * dtest x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => (Real.log 4) ^ 3 * |dtest x|) ?_ hdtest_int ?_ ?_
    · intro k
      have hyk_cd : ContDiff ℝ ∞ (yk k) :=
        (bump k).hasCompactSupport_normed.contDiff_convolution_left _ (bump k).contDiff_normed hy_loc
      exact ((hyk_cd.continuous.pow 3).mul
        ((htest.continuous_fderiv (by simp)).clm_apply continuous_const)).aestronglyMeasurable
    · intro k
      refine Eventually.of_forall fun x => ?_
      rw [Real.norm_eq_abs, abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hyk_bd k x) 3) (abs_nonneg _)
    · filter_upwards [hyk_ae] with x hx
      exact ((hx.pow 3).mul tendsto_const_nhds)
  -- Grenzübergang `k → ∞` auf der rechten Seite:
  have hmoll_L2 : Tendsto (fun k => ∫ x, (mollify (ρ k) (y.grad i) x - y.grad i x) ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hδ_le⟩ := mollify_L2_sub_tendsto_zero (y.gradL2 i) (half_pos hε)
    obtain ⟨K, hK⟩ := exists_nat_gt (2 / δ)
    refine ⟨K, fun k hk => ?_⟩
    have hrout : (bump k).rOut ≤ δ / 2 := by
      dsimp [bump]
      have hk_gt : 2 / δ < (k : ℝ) + 1 := by
        have h1 : (K : ℝ) ≤ k := Nat.cast_le.mpr hk
        linarith
      rw [one_div, inv_le_iff_one_le_mul₀ (by positivity)]
      have h2 : 1 < (δ / 2) * ((k : ℝ) + 1) := by
        have := mul_lt_mul_of_pos_left hk_gt (by positivity : 0 < δ / 2)
        have hid : (δ / 2) * (2 / δ) = 1 := by field_simp
        linarith
      linarith
    have hle := hδ_le (bump k) hrout
    have hnn : 0 ≤ ∫ x, (mollify (ρ k) (y.grad i) x - y.grad i x) ^ 2 :=
      integral_nonneg fun _ => sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact hle.trans_lt (half_lt_self hε)
  -- 2) `3 * yk k ^ 2 * test → 3 * y.y ^ 2 * test` in `L²` (dominierte Konvergenz)
  have htest2_int : Integrable (fun x => (6 * (Real.log 4) ^ 2 * |test x|) ^ 2) volume := by
    have hc : Continuous (fun x => (6 * (Real.log 4) ^ 2 * |test x|) ^ 2) :=
      (continuous_const.mul htest.continuous.abs).pow 2
    have hs : HasCompactSupport (fun x => (6 * (Real.log 4) ^ 2 * |test x|) ^ 2) := by
      change HasCompactSupport ((fun r : ℝ => (6 * (Real.log 4) ^ 2 * |r|) ^ 2) ∘ test)
      exact hsupp.comp_left (by simp)
    exact hc.integrable_of_hasCompactSupport hs
  have htest_L2 : Tendsto (fun k => ∫ x, (3 * yk k x ^ 2 * test x - 3 * y.y x ^ 2 * test x) ^ 2)
      atTop (𝓝 0) := by
    have hdc : Tendsto (fun k => ∫ x, (3 * yk k x ^ 2 * test x - 3 * y.y x ^ 2 * test x) ^ 2)
        atTop (𝓝 (∫ _ : Space, (0 : ℝ))) :=
      tendsto_integral_of_dominated_convergence
        (fun x => (6 * (Real.log 4) ^ 2 * |test x|) ^ 2) ?_ htest2_int ?_ ?_
    · simpa using hdc
    · intro k
      have hyk_cd : ContDiff ℝ ∞ (yk k) :=
        (bump k).hasCompactSupport_normed.contDiff_convolution_left _ (bump k).contDiff_normed hy_loc
      have ha1 : AEStronglyMeasurable (fun x => 3 * yk k x ^ 2 * test x) volume :=
        ((continuous_const.mul (hyk_cd.continuous.pow 2)).mul htest.continuous).aestronglyMeasurable
      have ha2 : AEStronglyMeasurable (fun x => 3 * y.y x ^ 2 * test x) volume :=
        ((aestronglyMeasurable_const.mul (y.yL6.aestronglyMeasurable.pow 2)).mul
          htest.continuous.aestronglyMeasurable)
      exact (ha1.sub ha2).pow 2
    · intro k
      filter_upwards [hy_ae_bd] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : |yk k x ^ 2| ≤ (Real.log 4) ^ 2 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hyk_bd k x) 2
      have h2 : |y.y x ^ 2| ≤ (Real.log 4) ^ 2 := by
        rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
      have hdiff : |3 * yk k x ^ 2 * test x - 3 * y.y x ^ 2 * test x| ≤ 6 * (Real.log 4) ^ 2 * |test x| := by
        have hid : 3 * yk k x ^ 2 * test x - 3 * y.y x ^ 2 * test x =
            3 * (yk k x ^ 2 - y.y x ^ 2) * test x := by ring
        rw [hid, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
        have hsub : |yk k x ^ 2 - y.y x ^ 2| ≤ 2 * (Real.log 4) ^ 2 := by
          calc |yk k x ^ 2 - y.y x ^ 2| ≤ |yk k x ^ 2| + |y.y x ^ 2| := abs_sub _ _
            _ ≤ (Real.log 4) ^ 2 + (Real.log 4) ^ 2 := add_le_add h1 h2
            _ = 2 * (Real.log 4) ^ 2 := by ring
        calc 3 * |yk k x ^ 2 - y.y x ^ 2| * |test x|
            ≤ 3 * (2 * (Real.log 4) ^ 2) * |test x| :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsub (by norm_num)) (abs_nonneg _)
          _ = 6 * (Real.log 4) ^ 2 * |test x| := by ring
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    · filter_upwards [hyk_ae] with x hx
      have hlim : Tendsto (fun n => (3 * yk n x ^ 2 * test x - 3 * y.y x ^ 2 * test x) ^ 2)
          atTop (𝓝 ((3 * y.y x ^ 2 * test x - 3 * y.y x ^ 2 * test x) ^ 2)) :=
        (((hx.pow 2).const_mul 3 |>.mul tendsto_const_nhds).sub tendsto_const_nhds).pow 2
      simpa using hlim
  -- 3) Kombination der beiden `L²`-Konvergenzen auf der rechten Seite
  have hrhs_tend : Tendsto (fun k => - ∫ x, 3 * yk k x ^ 2 * mollify (ρ k) (y.grad i) x * test x)
      atTop (𝓝 (- ∫ x, 3 * y.y x ^ 2 * y.grad i x * test x)) := by
    refine Tendsto.neg ?_
    have htest_mem : MemLp test 2 volume := htest.continuous.memLp_of_hasCompactSupport hsupp
    have htest_sq_bd : ∃ Mt : ℝ, ∀ k, ∫ x, (3 * yk k x ^ 2 * test x) ^ 2 ≤ Mt := by
      refine ⟨(3 * (Real.log 4) ^ 2) ^ 2 * ∫ x, test x ^ 2, fun k => ?_⟩
      have hint_l : Integrable (fun x => (3 * yk k x ^ 2 * test x) ^ 2) volume := by
        have hyk_cd : ContDiff ℝ ∞ (yk k) :=
          (bump k).hasCompactSupport_normed.contDiff_convolution_left _ (bump k).contDiff_normed hy_loc
        have hc : Continuous (fun x => (3 * yk k x ^ 2 * test x) ^ 2) :=
          ((continuous_const.mul (hyk_cd.continuous.pow 2)).mul htest.continuous).pow 2
        have hs : HasCompactSupport (fun x => (3 * yk k x ^ 2 * test x) ^ 2) := by
          change HasCompactSupport ((fun r : ℝ => r ^ 2) ∘ fun x => 3 * yk k x ^ 2 * test x)
          exact hsupp.mul_left.comp_left (by simp)
        exact hc.integrable_of_hasCompactSupport hs
      have hint_r : Integrable (fun x => (3 * (Real.log 4) ^ 2) ^ 2 * test x ^ 2) volume :=
        htest_mem.integrable_sq.const_mul _
      rw [← integral_const_mul]
      refine integral_mono hint_l hint_r fun x => ?_
      have h1 : |3 * yk k x ^ 2| ≤ 3 * (Real.log 4) ^ 2 := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_pow]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hyk_bd k x) 2) (by norm_num)
      rw [mul_pow, ← sq_abs (3 * yk k x ^ 2)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h1 2) (sq_nonneg _)
    obtain ⟨Mt, hMt⟩ := htest_sq_bd
    have hMt0 : 0 ≤ Mt := (integral_nonneg fun _ => sq_nonneg _).trans (hMt 0)
    have hsplit : ∀ k, (∫ x, 3 * yk k x ^ 2 * mollify (ρ k) (y.grad i) x * test x) -
        ∫ x, 3 * y.y x ^ 2 * y.grad i x * test x =
        (∫ x, (3 * yk k x ^ 2 * test x) * (mollify (ρ k) (y.grad i) x - y.grad i x)) +
        (∫ x, (3 * yk k x ^ 2 * test x - 3 * y.y x ^ 2 * test x) * y.grad i x) := by
      intro k
      have hmk_mem : MemLp (mollify (ρ k) (y.grad i)) 2 volume :=
        (mollify_L2_le ((bump k).contDiff_normed (n := (0 : ℕ∞))).continuous (bump k).hasCompactSupport_normed
          (bump k).nonneg_normed (bump k).integral_normed (y.gradL2 i)).1
      have hpsi_k : MemLp (fun x => 3 * yk k x ^ 2 * test x) 2 volume := by
        have hyk_cd : ContDiff ℝ ∞ (yk k) :=
          (bump k).hasCompactSupport_normed.contDiff_convolution_left _ (bump k).contDiff_normed hy_loc
        have hc : Continuous (fun x => 3 * yk k x ^ 2 * test x) :=
          (continuous_const.mul (hyk_cd.continuous.pow 2)).mul htest.continuous
        exact hc.memLp_of_hasCompactSupport hsupp.mul_left
      have hpsi_lim : MemLp (fun x => 3 * y.y x ^ 2 * test x) 2 volume := by
        have ha : AEStronglyMeasurable (fun x => 3 * y.y x ^ 2 * test x) volume :=
          (aestronglyMeasurable_const.mul (y.yL6.aestronglyMeasurable.pow 2)).mul
            htest.continuous.aestronglyMeasurable
        refine (htest_mem.norm.const_mul (3 * (Real.log 4) ^ 2)).mono' ha ?_
        filter_upwards [hy_ae_bd] with x hx
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_pow,
          Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx 2) (by norm_num)) (abs_nonneg _)
      have hi1 : Integrable (fun x => (3 * yk k x ^ 2 * test x) * mollify (ρ k) (y.grad i) x) volume :=
        hpsi_k.integrable_mul hmk_mem
      have hi2 : Integrable (fun x => (3 * y.y x ^ 2 * test x) * y.grad i x) volume :=
        hpsi_lim.integrable_mul (y.gradL2 i)
      have hi_a : Integrable (fun x => (3 * yk k x ^ 2 * test x) * (mollify (ρ k) (y.grad i) x - y.grad i x)) volume :=
        hpsi_k.integrable_mul (hmk_mem.sub (y.gradL2 i))
      have hi_b : Integrable (fun x => (3 * yk k x ^ 2 * test x - 3 * y.y x ^ 2 * test x) * y.grad i x) volume :=
        (hpsi_k.sub hpsi_lim).integrable_mul (y.gradL2 i)
      rw [← integral_add hi_a hi_b]
      have hl_eq : ∫ x, 3 * yk k x ^ 2 * mollify (ρ k) (y.grad i) x * test x =
          ∫ x, (3 * yk k x ^ 2 * test x) * mollify (ρ k) (y.grad i) x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_); ring
      have hr_eq : ∫ x, 3 * y.y x ^ 2 * y.grad i x * test x =
          ∫ x, (3 * y.y x ^ 2 * test x) * y.grad i x := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_); ring
      rw [hl_eq, hr_eq, ← integral_sub hi1 hi2]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_); ring
    rw [Metric.tendsto_atTop]
    intro ε hε
    let Mg : ℝ := max (∫ x, y.grad i x ^ 2) 1
    let Mt1 : ℝ := max Mt 1
    have hMg : 0 < Mg := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hMt1 : 0 < Mt1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hmoll_L2) ((ε / (2 * Real.sqrt Mt1)) ^ 2) (by positivity)
    obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp htest_L2) ((ε / (2 * Real.sqrt Mg)) ^ 2) (by positivity)
    refine ⟨max N1 N2, fun k hk => ?_⟩
    rw [Real.dist_eq, hsplit k]
    have hmk_mem : MemLp (mollify (ρ k) (y.grad i)) 2 volume :=
      (mollify_L2_le ((bump k).contDiff_normed (n := (0 : ℕ∞))).continuous (bump k).hasCompactSupport_normed
        (bump k).nonneg_normed (bump k).integral_normed (y.gradL2 i)).1
    have hpsi_k : MemLp (fun x => 3 * yk k x ^ 2 * test x) 2 volume := by
      have hyk_cd : ContDiff ℝ ∞ (yk k) :=
        (bump k).hasCompactSupport_normed.contDiff_convolution_left _ (bump k).contDiff_normed hy_loc
      have hc : Continuous (fun x => 3 * yk k x ^ 2 * test x) :=
        (continuous_const.mul (hyk_cd.continuous.pow 2)).mul htest.continuous
      exact hc.memLp_of_hasCompactSupport hsupp.mul_left
    have hpsi_lim : MemLp (fun x => 3 * y.y x ^ 2 * test x) 2 volume := by
      have ha : AEStronglyMeasurable (fun x => 3 * y.y x ^ 2 * test x) volume :=
        (aestronglyMeasurable_const.mul (y.yL6.aestronglyMeasurable.pow 2)).mul
          htest.continuous.aestronglyMeasurable
      refine (htest_mem.norm.const_mul (3 * (Real.log 4) ^ 2)).mono' ha ?_
      filter_upwards [hy_ae_bd] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_pow,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx 2) (by norm_num)) (abs_nonneg _)
    have ht1 : |∫ x, (3 * yk k x ^ 2 * test x) * (mollify (ρ k) (y.grad i) x - y.grad i x)| < ε / 2 := by
      have hcs := l2_inner_le_sqrt_mul_sqrt hpsi_k (hmk_mem.sub (y.gradL2 i))
      have h1 : Real.sqrt (∫ x, (3 * yk k x ^ 2 * test x) ^ 2) ≤ Real.sqrt Mt1 :=
        Real.sqrt_le_sqrt ((hMt k).trans (le_max_left _ _))
      have h2lt : ∫ x, (mollify (ρ k) (y.grad i) x - y.grad i x) ^ 2 < (ε / (2 * Real.sqrt Mt1)) ^ 2 := by
        have := hN1 k (le_trans (le_max_left _ _) hk)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at this
      have h2 : Real.sqrt (∫ x, (mollify (ρ k) (y.grad i) x - y.grad i x) ^ 2) < ε / (2 * Real.sqrt Mt1) := by
        calc Real.sqrt (∫ x, (mollify (ρ k) (y.grad i) x - y.grad i x) ^ 2)
            < Real.sqrt ((ε / (2 * Real.sqrt Mt1)) ^ 2) := Real.sqrt_lt_sqrt (integral_nonneg fun _ => sq_nonneg _) h2lt
          _ = ε / (2 * Real.sqrt Mt1) := Real.sqrt_sq (by positivity)
      calc |∫ x, (3 * yk k x ^ 2 * test x) * (mollify (ρ k) (y.grad i) x - y.grad i x)|
          ≤ Real.sqrt (∫ x, (3 * yk k x ^ 2 * test x) ^ 2) *
              Real.sqrt (∫ x, (mollify (ρ k) (y.grad i) x - y.grad i x) ^ 2) := hcs
        _ ≤ Real.sqrt Mt1 * Real.sqrt (∫ x, (mollify (ρ k) (y.grad i) x - y.grad i x) ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        _ < Real.sqrt Mt1 * (ε / (2 * Real.sqrt Mt1)) :=
            mul_lt_mul_of_pos_left h2 (Real.sqrt_pos.mpr hMt1)
        _ = ε / 2 := by
            have hne : Real.sqrt Mt1 ≠ 0 := (Real.sqrt_pos.mpr hMt1).ne'
            field_simp
    have ht2 : |∫ x, (3 * yk k x ^ 2 * test x - 3 * y.y x ^ 2 * test x) * y.grad i x| < ε / 2 := by
      have hcs := l2_inner_le_sqrt_mul_sqrt (hpsi_k.sub hpsi_lim) (y.gradL2 i)
      have h2 : Real.sqrt (∫ x, y.grad i x ^ 2) ≤ Real.sqrt Mg :=
        Real.sqrt_le_sqrt (le_max_left _ _)
      have h1lt : ∫ x, (3 * yk k x ^ 2 * test x - 3 * y.y x ^ 2 * test x) ^ 2 < (ε / (2 * Real.sqrt Mg)) ^ 2 := by
        have := hN2 k (le_trans (le_max_right _ _) hk)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at this
      have h1 : Real.sqrt (∫ x, (3 * yk k x ^ 2 * test x - 3 * y.y x ^ 2 * test x) ^ 2) < ε / (2 * Real.sqrt Mg) := by
        calc Real.sqrt (∫ x, (3 * yk k x ^ 2 * test x - 3 * y.y x ^ 2 * test x) ^ 2)
            < Real.sqrt ((ε / (2 * Real.sqrt Mg)) ^ 2) := Real.sqrt_lt_sqrt (integral_nonneg fun _ => sq_nonneg _) h1lt
          _ = ε / (2 * Real.sqrt Mg) := Real.sqrt_sq (by positivity)
      calc |∫ x, (3 * yk k x ^ 2 * test x - 3 * y.y x ^ 2 * test x) * y.grad i x|
          ≤ Real.sqrt (∫ x, (3 * yk k x ^ 2 * test x - 3 * y.y x ^ 2 * test x) ^ 2) *
              Real.sqrt (∫ x, y.grad i x ^ 2) := hcs
        _ ≤ Real.sqrt (∫ x, (3 * yk k x ^ 2 * test x - 3 * y.y x ^ 2 * test x) ^ 2) * Real.sqrt Mg :=
            mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
        _ < (ε / (2 * Real.sqrt Mg)) * Real.sqrt Mg :=
            mul_lt_mul_of_pos_right h1 (Real.sqrt_pos.mpr hMg)
        _ = ε / 2 := by
            have hne : Real.sqrt Mg ≠ 0 := (Real.sqrt_pos.mpr hMg).ne'
            field_simp
    calc |(∫ x, (3 * yk k x ^ 2 * test x) * (mollify (ρ k) (y.grad i) x - y.grad i x)) +
            (∫ x, (3 * yk k x ^ 2 * test x - 3 * y.y x ^ 2 * test x) * y.grad i x)|
        ≤ |∫ x, (3 * yk k x ^ 2 * test x) * (mollify (ρ k) (y.grad i) x - y.grad i x)| +
          |∫ x, (3 * yk k x ^ 2 * test x - 3 * y.y x ^ 2 * test x) * y.grad i x| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add ht1 ht2
      _ = ε := add_halves ε
  have hlhs' := hlhs_tend.congr fun k => hibp_k k
  exact tendsto_nhds_unique hlhs' hrhs_tend

end

end SSZ.M1

#print axioms SSZ.M1.smooth_ibp
#print axioms SSZ.M1.cubicField_weakGradient
