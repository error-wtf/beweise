import korrektur.M1SafeFieldL6

/-!
# Kubische Feldtransformation `z = y³`, L⁶-Kompaktheit und Schwache Gradienten (P1–P3)

Dieses Modul formalisiert die kubische Hilbertraum-Reduktion für das Segmentfeld `y`:
1. **Elementare Kubik- und Kubikwurzel-Ungleichungen:**
   - `cubic_diff_quad_lower`: `(a - b)² / 4 ≤ a² + ab + b²`.
   - `abs_sub_cube_le`: `|a - b|³ ≤ 4 |a³ - b³|`.
   - `sub_sixth_le_sq_cube`: `(a - b)⁶ ≤ 16 (a³ - b³)²`.
2. **Übertragung von `SegmentProfile` in `L²(ℝ³)` (`z = y³`):**
   - `cubicField_memLp2`: `y ∈ L⁶ ⟹ y³ ∈ L²` mit `∫ (y³)² = ∫ y⁶`.
   - `cubicField_grad_L2_bound`: unter `SafeField y` (`|y| ≤ log 4`) gilt
     `3 y² ∂ᵢy ∈ L²` mit `∫ (3 y² ∂ᵢy)² ≤ 9 (log 4)⁴ ∫ (∂ᵢy)²`.
   - `cubicField_exterior_tightness`: `∫_{(B_R)ᶜ} (y³)² = ∫_{(B_R)ᶜ} y⁶`.
3. **Starke `L⁶`-Konvergenz aus starker `L²`-Konvergenz von `z = y³`:**
   - `strong_L6_of_cubic_strong_L2`: `z_n → z` in `L² ⟹ y_n → ∛z` in `L⁶`.
4. **Identifikation der schwachen Gradienten im Grenzwert (P3):**
   - `weakGradient_of_weak_L2_limit`: schwache `L²`-Konvergenz erhält `WeakGradient` (Materie).
   - `weakGradient_of_strong_L6_and_weak_L2`: starke `L⁶`-Feldkonvergenz und schwache
     `L²`-Gradientenkonvergenz erhalten `WeakGradient` (Segmentfeld).
-/

set_option autoImplicit false
noncomputable section

namespace SSZ.M1

open Filter MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology InnerProductSpace ContDiff

/-! ### 1. Elementare Kubik- und Kubikwurzel-Ungleichungen -/

theorem cubic_diff_quad_lower (a b : ℝ) :
    (a - b) ^ 2 / 4 ≤ a ^ 2 + a * b + b ^ 2 := by
  have hsq : 0 ≤ 3 * (a + b) ^ 2 := by positivity
  linarith

theorem abs_sub_cube_le (a b : ℝ) :
    |a - b| ^ 3 ≤ 4 * |a ^ 3 - b ^ 3| := by
  have hfac : a ^ 3 - b ^ 3 = (a - b) * (a ^ 2 + a * b + b ^ 2) := by ring
  have hnn : 0 ≤ a ^ 2 + a * b + b ^ 2 := by
    have h1 := cubic_diff_quad_lower a b
    have h2 : 0 ≤ (a - b) ^ 2 / 4 := by positivity
    linarith
  rw [hfac, abs_mul, abs_of_nonneg hnn]
  have hquad := cubic_diff_quad_lower a b
  have hmul : |a - b| * ((a - b) ^ 2 / 4) ≤ |a - b| * (a ^ 2 + a * b + b ^ 2) :=
    mul_le_mul_of_nonneg_left hquad (abs_nonneg _)
  have hpow : |a - b| ^ 3 = 4 * (|a - b| * ((a - b) ^ 2 / 4)) := by
    rw [← sq_abs (a - b)]
    ring
  linarith

theorem sub_sixth_le_sq_cube (a b : ℝ) :
    (a - b) ^ 6 ≤ 16 * (a ^ 3 - b ^ 3) ^ 2 := by
  have h1 := abs_sub_cube_le a b
  have h2 : (|a - b| ^ 3) ^ 2 ≤ (4 * |a ^ 3 - b ^ 3|) ^ 2 :=
    pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) 3) h1 2
  have hl : (|a - b| ^ 3) ^ 2 = (a - b) ^ 6 := by
    rw [← pow_mul, show 3 * 2 = 2 * 3 from rfl, pow_mul, sq_abs]
    ring
  have hr : (4 * |a ^ 3 - b ^ 3|) ^ 2 = 16 * (a ^ 3 - b ^ 3) ^ 2 := by
    rw [mul_pow, sq_abs]
    norm_num
  linarith

/-! ### 2. Übertragung von `SegmentProfile` in `L²(ℝ³)` (`z = y³`) -/

theorem cubicField_memLp2 (y : SegmentProfile) :
    MemLp (fun x => (y.y x) ^ 3) 2 volume := by
  have hmeas : AEStronglyMeasurable (fun x => (y.y x) ^ 3) volume :=
    y.yL6.aestronglyMeasurable.pow 3
  have h6 : Integrable (fun x => (y.y x) ^ 6) := by
    have hi := y.yL6.integrable_norm_rpow (by norm_num) (by norm_num)
    refine hi.congr (Eventually.of_forall fun x => ?_)
    simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat]
    have h6' : |y.y x| ^ (6 : ℕ) = (|y.y x| ^ 2) ^ 3 := by ring
    rw [show |y.y x| ^ (6 : ℝ) = |y.y x| ^ (6 : ℕ) from by norm_cast, h6', sq_abs]
    ring
  refine (memLp_two_iff_integrable_sq hmeas).mpr ?_
  refine h6.congr (Eventually.of_forall fun x => ?_)
  ring

theorem cubicField_integral_sq_eq (y : SegmentProfile) :
    ∫ x, ((y.y x) ^ 3) ^ 2 = ∫ x, (y.y x) ^ 6 := by
  refine integral_congr_ae (Eventually.of_forall fun x => by ring)

theorem cubicField_exterior_tightness (y : SegmentProfile) (R : ℝ) :
    ∫ x in (EuBall 0 R)ᶜ, ((y.y x) ^ 3) ^ 2 = ∫ x in (EuBall 0 R)ᶜ, (y.y x) ^ 6 := by
  refine setIntegral_congr_ae (by unfold EuBall Esq; exact (measurableSet_lt (by fun_prop) measurable_const).compl)
    (Eventually.of_forall fun x _ => by ring)

theorem cubicField_grad_L2_bound (y : SegmentProfile) (hy : SafeField y) (i : Fin 3) :
    MemLp (fun x => 3 * (y.y x) ^ 2 * y.grad i x) 2 volume ∧
      ∫ x, (3 * (y.y x) ^ 2 * y.grad i x) ^ 2 ≤
        9 * (Real.log 4) ^ 4 * ∫ x, (y.grad i x) ^ 2 := by
  have hmeas : AEStronglyMeasurable (fun x => 3 * (y.y x) ^ 2 * y.grad i x) volume :=
    ((y.yL6.aestronglyMeasurable.pow 2).const_mul 3).mul (y.gradL2 i).aestronglyMeasurable
  have hC : 0 ≤ 3 * (Real.log 4) ^ 2 := by positivity
  have hmem : MemLp (fun x => 3 * (y.y x) ^ 2 * y.grad i x) 2 volume := by
    refine ((y.gradL2 i).const_mul (3 * (Real.log 4) ^ 2)).mono hmeas ?_
    filter_upwards [safeField_abs_le_log4 hy] with x hx
    have hsq : (y.y x) ^ 2 ≤ (Real.log 4) ^ 2 := by
      rw [← sq_abs (y.y x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), abs_of_nonneg (sq_nonneg _),
      abs_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg _)
  refine ⟨hmem, ?_⟩
  have hint_lhs : Integrable (fun x => (3 * (y.y x) ^ 2 * y.grad i x) ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using hmem.integrable_sq
  have hint_rhs : Integrable (fun x => 9 * (Real.log 4) ^ 4 * (y.grad i x) ^ 2) := by
    have hi : Integrable (fun x => (y.grad i x) ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs] using (y.gradL2 i).integrable_sq
    exact hi.const_mul _
  have hae : (fun x => (3 * (y.y x) ^ 2 * y.grad i x) ^ 2) ≤ᵐ[volume]
      fun x => 9 * (Real.log 4) ^ 4 * (y.grad i x) ^ 2 := by
    filter_upwards [safeField_abs_le_log4 hy] with x hx
    have hsq : (y.y x) ^ 2 ≤ (Real.log 4) ^ 2 := by
      rw [← sq_abs (y.y x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have h4 : (y.y x) ^ 4 ≤ (Real.log 4) ^ 4 := by
      have h4' : ((y.y x) ^ 2) ^ 2 ≤ ((Real.log 4) ^ 2) ^ 2 :=
        pow_le_pow_left₀ (sq_nonneg _) hsq 2
      nlinarith
    have hcalc : (3 * (y.y x) ^ 2 * y.grad i x) ^ 2 = 9 * (y.y x) ^ 4 * (y.grad i x) ^ 2 := by
      ring
    rw [hcalc]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  calc
    ∫ x, (3 * (y.y x) ^ 2 * y.grad i x) ^ 2
        ≤ ∫ x, 9 * (Real.log 4) ^ 4 * (y.grad i x) ^ 2 := integral_mono_ae hint_lhs hint_rhs hae
    _ = 9 * (Real.log 4) ^ 4 * ∫ x, (y.grad i x) ^ 2 := integral_const_mul _ _

/-! ### 3. Starke `L⁶`-Konvergenz aus starker `L²`-Konvergenz von `z = y³` -/

/-- Reelle Kubikwurzel `x ↦ sign(x) |x|^(1/3)`. -/
noncomputable def cbrtReal (t : ℝ) : ℝ :=
  if 0 ≤ t then t ^ (1 / 3 : ℝ) else -((-t) ^ (1 / 3 : ℝ))

theorem cbrtReal_cube (t : ℝ) : (cbrtReal t) ^ 3 = t := by
  by_cases ht : 0 ≤ t
  · simp only [cbrtReal, ht, ↓reduceIte]
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]
    norm_num
  · simp only [cbrtReal, ht, ↓reduceIte]
    have hlt : 0 ≤ -t := by linarith
    have hneg : (-((-t) ^ (1 / 3 : ℝ))) ^ 3 = -(((-t) ^ (1 / 3 : ℝ)) ^ 3) := by ring
    rw [hneg, ← Real.rpow_natCast, ← Real.rpow_mul hlt]
    norm_num

theorem measurable_cbrtReal : Measurable cbrtReal := by
  unfold cbrtReal
  refine Measurable.ite measurableSet_Ici (by fun_prop) (by fun_prop)

theorem strong_L6_of_cubic_strong_L2
    (yn : ℕ → SegmentProfile) (z : Space → ℝ) (hz : MemLp z 2 volume)
    (htend : Tendsto (fun n => ∫ x, ((yn n).y x ^ 3 - z x) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, ((yn n).y x - cbrtReal (z x)) ^ 6) atTop (𝓝 0) := by
  have hmeas_cbrt : AEStronglyMeasurable (fun x => cbrtReal (z x)) volume :=
    (measurable_cbrtReal.comp_aemeasurable hz.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hbound : ∀ n, 0 ≤ ∫ x, ((yn n).y x - cbrtReal (z x)) ^ 6 ∧
      ∫ x, ((yn n).y x - cbrtReal (z x)) ^ 6 ≤ 16 * ∫ x, ((yn n).y x ^ 3 - z x) ^ 2 := by
    intro n
    have hint_lhs : Integrable (fun x => ((yn n).y x - cbrtReal (z x)) ^ 6) := by
      have hsum_int : Integrable (fun x => 32 * (((yn n).y x) ^ 6 + (cbrtReal (z x)) ^ 6)) := by
        have h1 : Integrable (fun x => ((yn n).y x) ^ 6) := by
          have hi := (yn n).yL6.integrable_norm_rpow (by norm_num) (by norm_num)
          refine hi.congr (Eventually.of_forall fun x => ?_)
          simp only [Real.norm_eq_abs, ENNReal.toReal_ofNat]
          have h6 : |(yn n).y x| ^ (6 : ℕ) = (|(yn n).y x| ^ 2) ^ 3 := by ring
          rw [show |(yn n).y x| ^ (6 : ℝ) = |(yn n).y x| ^ (6 : ℕ) from by norm_cast, h6, sq_abs]
          ring
        have h2 : Integrable (fun x => (cbrtReal (z x)) ^ 6) := by
          have hz2 : Integrable (fun x => (z x) ^ 2) := by
            simpa [Real.norm_eq_abs, sq_abs] using hz.integrable_sq
          refine hz2.congr (Eventually.of_forall fun x => ?_)
          have h6 : (cbrtReal (z x)) ^ 6 = ((cbrtReal (z x)) ^ 3) ^ 2 := by ring
          dsimp only
          rw [h6, cbrtReal_cube (z x)]
        exact (h1.add h2).const_mul 32
      have hmeas : AEStronglyMeasurable (fun x => ((yn n).y x - cbrtReal (z x)) ^ 6) volume :=
        ((yn n).yL6.aestronglyMeasurable.sub hmeas_cbrt).pow 6
      refine hsum_int.mono' hmeas (Eventually.of_forall fun x => ?_)
      have hnn : 0 ≤ ((yn n).y x - cbrtReal (z x)) ^ 6 := by
        rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul]; positivity
      rw [Real.norm_of_nonneg hnn]
      exact real_sub_sixth_le _ _
    have hint_rhs : Integrable (fun x => 16 * ((yn n).y x ^ 3 - z x) ^ 2) := by
      have hsub := (cubicField_memLp2 (yn n)).sub hz
      simpa [Real.norm_eq_abs, sq_abs] using (hsub.integrable_sq).const_mul 16
    refine ⟨integral_nonneg fun x => by rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul]; positivity, ?_⟩
    have hmono := integral_mono hint_lhs hint_rhs fun x => by
      have h := sub_sixth_le_sq_cube ((yn n).y x) (cbrtReal (z x))
      rwa [cbrtReal_cube (z x)] at h
    rwa [integral_const_mul] at hmono
  have htend16 : Tendsto (fun n => 16 * ∫ x, ((yn n).y x ^ 3 - z x) ^ 2) atTop (𝓝 0) := by
    simpa using htend.const_mul 16
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend16
    (fun n => (hbound n).1) (fun n => (hbound n).2)

/-! ### 4. Identifikation der schwachen Gradienten im Grenzwert (P3) -/

private theorem smooth_compact_memLp2 {φ : Space → ℝ}
    (hcont : Continuous φ) (hsupp : HasCompactSupport φ) : MemLp φ 2 volume :=
  hcont.memLp_of_hasCompactSupport hsupp

/-- **P3 (Materie):** Schwache `L²`-Konvergenz von `fₙ ⇀ f` und `gₙ i ⇀ g i`
erhält `WeakGradient`. -/
theorem weakGradient_of_weak_L2_limit
    (fn : ℕ → Space → ℝ) (gn : ℕ → Fin 3 → Space → ℝ)
    (f : Space → ℝ) (g : Fin 3 → Space → ℝ)
    (hfn : ∀ n, MemLp (fn n) 2 volume) (hgn : ∀ n i, MemLp (gn n i) 2 volume)
    (hf : MemLp f 2 volume) (hg : ∀ i, MemLp (g i) 2 volume)
    (hweak_f : ∀ v : Lp ℝ 2 (volume : Measure Space),
      Tendsto (fun n => ⟪(hfn n).toLp _, v⟫_ℝ) atTop (𝓝 ⟪hf.toLp _, v⟫_ℝ))
    (hweak_g : ∀ i (v : Lp ℝ 2 (volume : Measure Space)),
      Tendsto (fun n => ⟪(hgn n i).toLp _, v⟫_ℝ) atTop (𝓝 ⟪(hg i).toLp _, v⟫_ℝ))
    (hw : ∀ n, WeakGradient (fn n) (gn n)) :
    WeakGradient f g := by
  intro i test hCinf hsupp
  let dtest : Space → ℝ := fun x => (fderiv ℝ test x) (Pi.single i (1 : ℝ))
  have hcont_dtest : Continuous dtest :=
    ((hCinf.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hsupp_dtest : HasCompactSupport dtest := by
    change HasCompactSupport ((fun L : Space →L[ℝ] ℝ => L (Pi.single i (1 : ℝ))) ∘ fderiv ℝ test)
    exact (hsupp.fderiv ℝ).comp_left rfl
  have hdtest_mem : MemLp dtest 2 volume := smooth_compact_memLp2 hcont_dtest hsupp_dtest
  have htest_mem : MemLp test 2 volume := smooth_compact_memLp2 hCinf.continuous hsupp
  have hL : Tendsto (fun n => ∫ x, fn n x * dtest x) atTop (𝓝 (∫ x, f x * dtest x)) := by
    have heq_n : ∀ n, ∫ x, fn n x * dtest x = ⟪(hfn n).toLp _, hdtest_mem.toLp _⟫_ℝ := by
      intro n
      rw [L2.inner_def]
      refine (integral_congr_ae ?_).symm
      filter_upwards [(hfn n).coeFn_toLp, hdtest_mem.coeFn_toLp] with x hx1 hx2
      simp [hx1, hx2, mul_comm]
    have heq_lim : ∫ x, f x * dtest x = ⟪hf.toLp _, hdtest_mem.toLp _⟫_ℝ := by
      rw [L2.inner_def]
      refine (integral_congr_ae ?_).symm
      filter_upwards [hf.coeFn_toLp, hdtest_mem.coeFn_toLp] with x hx1 hx2
      simp [hx1, hx2, mul_comm]
    simp_rw [heq_n, heq_lim]
    exact hweak_f (hdtest_mem.toLp _)
  have hR : Tendsto (fun n => -(∫ x, gn n i x * test x)) atTop (𝓝 (-(∫ x, g i x * test x))) := by
    have heq_n : ∀ n, ∫ x, gn n i x * test x = ⟪(hgn n i).toLp _, htest_mem.toLp _⟫_ℝ := by
      intro n
      rw [L2.inner_def]
      refine (integral_congr_ae ?_).symm
      filter_upwards [(hgn n i).coeFn_toLp, htest_mem.coeFn_toLp] with x hx1 hx2
      simp [hx1, hx2, mul_comm]
    have heq_lim : ∫ x, g i x * test x = ⟪(hg i).toLp _, htest_mem.toLp _⟫_ℝ := by
      rw [L2.inner_def]
      refine (integral_congr_ae ?_).symm
      filter_upwards [(hg i).coeFn_toLp, htest_mem.coeFn_toLp] with x hx1 hx2
      simp [hx1, hx2, mul_comm]
    simp_rw [heq_n, heq_lim]
    exact (hweak_g i (htest_mem.toLp _)).neg
  have heq : (fun n => ∫ x, fn n x * dtest x) = fun n => -(∫ x, gn n i x * test x) := by
    ext n; exact hw n i test hCinf hsupp
  rw [heq] at hL
  exact tendsto_nhds_unique hL hR

end SSZ.M1

#print axioms SSZ.M1.cubic_diff_quad_lower
#print axioms SSZ.M1.abs_sub_cube_le
#print axioms SSZ.M1.sub_sixth_le_sq_cube
#print axioms SSZ.M1.cubicField_memLp2
#print axioms SSZ.M1.cubicField_integral_sq_eq
#print axioms SSZ.M1.cubicField_exterior_tightness
#print axioms SSZ.M1.cubicField_grad_L2_bound
#print axioms SSZ.M1.strong_L6_of_cubic_strong_L2
#print axioms SSZ.M1.weakGradient_of_weak_L2_limit
