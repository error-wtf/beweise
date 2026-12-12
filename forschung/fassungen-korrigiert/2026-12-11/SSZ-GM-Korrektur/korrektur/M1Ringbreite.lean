import korrektur.M1Kern
import korrektur.M1MorreyMixed

/-! Breite Abschneidezonen im Modell M1.

Die Zone `A_R = B(0,2R) \ B(0,R)` hat Masse ≤ 64·R³ (Radialformel, `Real.pi_le_four`).
Auf der Zone sei |d| ≤ C/R. Mit Hölder (3, 3/2) und (3/2, 3) folgt
  ∫_A |y|²|d|² ≤ 16·C²·(∫ |y|⁶)^(1/3) und ∫_A |y|⁴|d|⁴ ≤ 4·C⁴/R³·(∫ |y|⁶)^(2/3).
Die Konstanten entstehen aus der Volumenordnung 64·R³; die Exponenten kürzen `R` im
quadratischen Term vollständig, im quartischen bleibt `R^{-3}`. Alle Integrale sind reale
Bochner-Integrale, wie sie in M1 geführt werden; die Integrierbarkeit der Abschneider ist als
Prämisse geführt. -/

noncomputable section

namespace SSZ.M1
open Filter Set MeasureTheory intervalIntegral SSZPaper.Korrektur.Analytic
open scoped Topology ENNReal Real

/-- Breite Abschneidezone um den Ursprung: `A_R = B(0,2R) \ B(0,R)`. -/
def Ring (R : ℝ) : Set Space := EuBall (0 : Space) (2 * R) \ EuBall (0 : Space) R

theorem ring_measurable (R : ℝ) : MeasurableSet (Ring R) :=
  (measurableSet_EuBall (0 : Space) (2 * R)).diff (measurableSet_EuBall (0 : Space) R)

/-- Die Zone ist endliche Masse. -/
theorem measure_Ring_lt_top {R : ℝ} (hR : 0 < R) : volume (Ring R) < ⊤ :=
  (measure_mono sdiff_subset).trans_lt (volume_EuBall_lt_top (0 : Space) (by linarith : 0 < 2 * R))

/-- Masse der Zone: `volume (Ring R).real ≤ 64·R³`. -/
theorem measureReal_Ring {R : ℝ} (hR : 0 < R) : volume.real (Ring R) ≤ 64 * R ^ 3 := by
  have hr : 0 < 2 * R := by linarith
  have hT := volume_EuBall_lt_top (0 : Space) hr
  have hI : Integrable (fun z => (EuBall (0 : Space) (2 * R)).indicator (fun _ => (1 : ℝ)) z) :=
    integrable_indicator_one_of_ne_top (measurableSet_EuBall (0 : Space) (2 * R)) hT.ne_top
  have hmono := setIntegral_le_setIntegral_of_subset (ring_measurable R)
    (measurableSet_EuBall (0 : Space) (2 * R)) sdiff_subset (fun _ => zero_le_one)
    MeasureTheory.aestronglyMeasurable_const hI
  have hball : ∫ _z in EuBall (0 : Space) (2 * R), (1 : ℝ) ∂volume = 32 * Real.pi * R ^ 3 / 3 := by
    rw [integral_one_EuBall (0 : Space) hr]
    ring
  calc volume.real (Ring R) = volume.real (Ring R) • (1 : ℝ) :=
      ((mul_one (volume.real (Ring R))).symm).trans (smul_eq_mul (volume.real (Ring R)) (1 : ℝ))
    _ = ∫ z in Ring R, (1 : ℝ) ∂volume := (MeasureTheory.setIntegral_const (c := (1 : ℝ))).symm
    _ ≤ ∫ z in EuBall (0 : Space) (2 * R), (1 : ℝ) ∂volume := hmono
    _ = 32 * Real.pi * R ^ 3 / 3 := hball
    _ ≤ 64 * R ^ 3 := by
      have hbnd : (32 : ℝ) * Real.pi / 3 ≤ 64 := by linarith [Real.pi_le_four]
      calc 32 * Real.pi * R ^ 3 / 3 = 32 * Real.pi / 3 * R ^ 3 := by ring
        _ ≤ 64 * R ^ 3 := mul_le_mul_of_nonneg_right hbnd (pow_nonneg (le_of_lt hR) 3)

/-- Hölder-Paare für die Zone. -/
theorem holder_three_threehalf : ((3 : ℝ)).HolderConjugate ((3 : ℝ) / 2) :=
  Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩

theorem holder_threehalf_three : ((3 : ℝ) / 2).HolderConjugate (3 : ℝ) :=
  Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩

/-- Punktweise Potenzumformungen (ungerade Potenzen verschwinden gegen `|·|`). -/
theorem pow_four (a : ℝ) : |a| ^ 4 = a ^ 4 := by
  rw [← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ a ^ 4)]

theorem pow_six2 (a : ℝ) : (a ^ 2) ^ ((3 : ℝ)) = |a| ^ 6 := by
  have h6 : (|a| : ℝ) ^ 6 = a ^ 6 := by
    rw [← abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ a ^ 6)]
  calc (a ^ 2) ^ ((3 : ℝ)) = (a ^ 2) ^ (3 : ℕ) := Real.rpow_natCast _ _
    _ = a ^ 6 := by ring
    _ = |a| ^ 6 := h6.symm

theorem pow_three2 (a : ℝ) : (a ^ 2) ^ ((3 : ℝ) / 2) = |a| ^ 3 := by
  have h3r : (|a| : ℝ) ^ ((3 : ℝ)) = (|a| : ℝ) ^ 3 := Real.rpow_natCast _ _
  have h2r : (|a| : ℝ) ^ ((2 : ℝ)) = (|a| : ℝ) ^ 2 := Real.rpow_natCast _ _
  calc (a ^ 2) ^ ((3 : ℝ) / 2) = (|a| ^ 2) ^ ((3 : ℝ) / 2) := by rw [← sq_abs]
    _ = (|a| ^ ((2 : ℝ))) ^ ((3 : ℝ) / 2) := by rw [← h2r]
    _ = |a| ^ ((2 : ℝ) * ((3 : ℝ) / 2)) := (Real.rpow_mul (abs_nonneg _) _ _).symm
    _ = |a| ^ (3 : ℝ) := by congr 1; ring
    _ = |a| ^ 3 := h3r

theorem pow_six4 (a : ℝ) : (a ^ 4) ^ ((3 : ℝ) / 2) = |a| ^ 6 := by
  have h4r : (|a| : ℝ) ^ ((4 : ℝ)) = (|a| : ℝ) ^ 4 := Real.rpow_natCast _ _
  have h6r : (|a| : ℝ) ^ ((6 : ℝ)) = (|a| : ℝ) ^ 6 := Real.rpow_natCast _ _
  calc (a ^ 4) ^ ((3 : ℝ) / 2) = (|a| ^ 4) ^ ((3 : ℝ) / 2) := by rw [pow_four a]
    _ = (|a| ^ ((4 : ℝ))) ^ ((3 : ℝ) / 2) := by rw [← h4r]
    _ = |a| ^ ((4 : ℝ) * ((3 : ℝ) / 2)) := (Real.rpow_mul (abs_nonneg _) _ _).symm
    _ = |a| ^ (6 : ℝ) := by congr 1; ring
    _ = |a| ^ 6 := h6r

theorem pow_twelve4 (a : ℝ) : (a ^ 4) ^ ((3 : ℝ)) = |a| ^ 12 := by
  have h4r : (|a| : ℝ) ^ ((4 : ℝ)) = (|a| : ℝ) ^ 4 := Real.rpow_natCast _ _
  have h12r : (|a| : ℝ) ^ ((12 : ℝ)) = (|a| : ℝ) ^ 12 := Real.rpow_natCast _ _
  calc (a ^ 4) ^ ((3 : ℝ)) = (|a| ^ 4) ^ ((3 : ℝ)) := by rw [pow_four a]
    _ = (|a| ^ ((4 : ℝ))) ^ ((3 : ℝ)) := by rw [← h4r]
    _ = |a| ^ ((4 : ℝ) * (3 : ℝ)) := (Real.rpow_mul (abs_nonneg _) _ _).symm
    _ = |a| ^ (12 : ℝ) := by congr 1; ring
    _ = |a| ^ 12 := h12r

/-- Quadratischer Abschneidefehler auf der Zone. -/
theorem ring_cut_quad {R C : ℝ} (hR : 0 < R) (hC : 0 < C) (y d : Space → ℝ)
    (hy : MemLp y 6 volume) (hd : AEStronglyMeasurable d volume)
    (h6 : Integrable (fun z => |y z| ^ 6) volume)
    (hd3 : Integrable (fun z => |d z| ^ 3) volume)
    (hb : ∀ᵐ z ∂volume, z ∈ Ring R → |d z| ≤ C / R) :
    ∫ z in Ring R, |y z| ^ 2 * |d z| ^ 2 ∂volume ≤
      16 * C ^ 2 * (∫ z, |y z| ^ 6 ∂volume) ^ ((1 : ℝ) / 3) := by
  have hS := ring_measurable R
  have hf : ∀ z, 0 ≤ (y z) ^ 2 := fun z => sq_nonneg _
  have hg : ∀ z, 0 ≤ (d z) ^ 2 := fun z => sq_nonneg _
  have aesf : AEStronglyMeasurable (fun z => (y z) ^ 2) volume := hy.aestronglyMeasurable.pow 2
  have aesg : AEStronglyMeasurable (fun z => (d z) ^ 2) volume := hd.pow 2
  have hfi : Integrable (fun z => (Ring R).indicator (fun w => ((y w) ^ 2) ^ (3 : ℝ)) z) :=
    integrable_congr_pointwise (fun z => by
      by_cases h : z ∈ Ring R
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        exact pow_six2 (y z)
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]) (h6.indicator hS)
  have hgi : Integrable (fun z => (Ring R).indicator (fun w => ((d w) ^ 2) ^ ((3 : ℝ) / 2)) z) :=
    integrable_congr_pointwise (fun z => by
      by_cases h : z ∈ Ring R
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        exact pow_three2 (d z)
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]) (hd3.indicator hS)
  have hH := holder_set hS hf hg aesf aesg
    (by positivity : (0 : ℝ) < 3) (by positivity : (0 : ℝ) < (3 : ℝ) / 2) holder_three_threehalf
    hfi hgi
  have prod : ∫ z in Ring R, |y z| ^ 2 * |d z| ^ 2 ∂volume
      = ∫ z in Ring R, (y z) ^ 2 * (d z) ^ 2 ∂volume :=
    setIntegral_congr_ae hS (Filter.Eventually.of_forall fun z _ => by
      rw [sq_abs, sq_abs, pow_two, pow_two])
  have e2 : (∫ z in Ring R, (fun z => (y z) ^ 2) z ^ (3 : ℝ) ∂volume)
      = ∫ z in Ring R, |y z| ^ 6 ∂volume :=
    setIntegral_congr_ae hS (Filter.Eventually.of_forall fun z _ => pow_six2 (y z))
  have e3 : (∫ z in Ring R, (fun z => (d z) ^ 2) z ^ ((3 : ℝ) / 2) ∂volume)
      = ∫ z in Ring R, |d z| ^ 3 ∂volume :=
    setIntegral_congr_ae hS (Filter.Eventually.of_forall fun z _ => pow_three2 (d z))
  rw [e2, e3] at hH
  have e4 : ∫ z in Ring R, |y z| ^ 6 ∂volume ≤ ∫ z, |y z| ^ 6 ∂volume :=
    setIntegral_le_integral h6 (Filter.Eventually.of_forall fun z => pow_nonneg (abs_nonneg _) 6)
  have e5 : ∫ z in Ring R, |d z| ^ 3 ∂volume ≤ (4 * C) ^ 3 := by
    have hpt : ∀ᵐ z ∂volume, (Ring R).indicator (fun w => |d w| ^ 3) z ≤
        (Ring R).indicator (fun _ => (C / R) ^ 3) z := by
      refine hb.mono (fun z hz => ?_)
      by_cases h : z ∈ Ring R
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        exact pow_le_pow_left₀ (abs_nonneg _) (hz h) 3
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    have hptc : ∀ z, (Ring R).indicator (fun _ => (C / R) ^ 3) z
        = (C / R) ^ 3 * (Ring R).indicator (fun _ => (1 : ℝ)) z := by
      intro z
      by_cases h : z ∈ Ring R
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        ring
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
        simp
    have hci : Integrable (fun z => (Ring R).indicator (fun _ => (C / R) ^ 3) z) :=
      integrable_congr_pointwise hptc
        ((Integrable.const_mul (integrable_indicator_one_of_ne_top hS
            (measure_Ring_lt_top hR).ne_top) ((C / R) ^ 3 : ℝ)) :
          Integrable (fun z => (C / R) ^ 3 * (Ring R).indicator (fun _ => (1 : ℝ)) z) volume)
    calc ∫ z in Ring R, |d z| ^ 3 ∂volume
        = ∫ z, (Ring R).indicator (fun w => |d w| ^ 3) z ∂volume :=
          (MeasureTheory.integral_indicator hS).symm
      _ ≤ ∫ z, (Ring R).indicator (fun _ => (C / R) ^ 3) z ∂volume :=
          MeasureTheory.integral_mono_ae (hd3.indicator hS) hci hpt
      _ = (C / R) ^ 3 * volume.real (Ring R) := by
          rw [MeasureTheory.integral_indicator hS, setIntegral_const, smul_eq_mul]
          ring
      _ ≤ (C / R) ^ 3 * (64 * R ^ 3) := mul_le_mul_of_nonneg_left (measureReal_Ring hR)
          (by positivity)
      _ = (4 * C) ^ 3 := by
          have hR0 : R ≠ 0 := ne_of_gt hR
          field_simp [hR0]
          ring
  have hnS6 : (0 : ℝ) ≤ ∫ z in Ring R, |y z| ^ 6 ∂volume :=
    setIntegral_nonneg_of_nonneg hS (fun z => pow_nonneg (abs_nonneg _) 6)
  have hn3 : (0 : ℝ) ≤ ∫ z in Ring R, |d z| ^ 3 ∂volume :=
    setIntegral_nonneg_of_nonneg hS (fun z => pow_nonneg (abs_nonneg _) 3)
  have hnonneg6 : (0 : ℝ) ≤ ∫ z, |y z| ^ 6 ∂volume :=
    MeasureTheory.integral_nonneg (fun z => pow_nonneg (abs_nonneg _) 6)
  have ebd : (∫ z in Ring R, |d z| ^ 3 ∂volume) ^ ((1 : ℝ) / ((3 : ℝ) / 2)) ≤
      ((4 * C) ^ 3) ^ ((1 : ℝ) / ((3 : ℝ) / 2)) :=
    Real.rpow_le_rpow hn3 e5 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / ((3 : ℝ) / 2))
  have h3r : ((4 * C) : ℝ) ^ ((3 : ℝ)) = (4 * C) ^ 3 := Real.rpow_natCast _ _
  have e7 : ((4 * C) ^ 3 : ℝ) ^ ((1 : ℝ) / ((3 : ℝ) / 2)) = 16 * C ^ 2 := by
    calc ((4 * C) ^ 3) ^ ((1 : ℝ) / ((3 : ℝ) / 2)) = ((4 * C) ^ 3) ^ ((2 : ℝ) / 3) := by
          congr 1
          norm_num
      _ = ((4 * C) ^ (3 : ℝ)) ^ ((2 : ℝ) / 3) := by rw [← h3r]
      _ = (4 * C) ^ ((3 : ℝ) * ((2 : ℝ) / 3)) :=
          (Real.rpow_mul (show (0 : ℝ) ≤ 4 * C by positivity) _ _).symm
      _ = (4 * C) ^ (2 : ℝ) := by congr 1; ring
      _ = (4 * C) ^ 2 := Real.rpow_natCast _ _
      _ = 16 * C ^ 2 := by ring
  calc ∫ z in Ring R, |y z| ^ 2 * |d z| ^ 2 ∂volume
      = ∫ z in Ring R, (y z) ^ 2 * (d z) ^ 2 ∂volume := prod
    _ ≤ (∫ z in Ring R, |y z| ^ 6 ∂volume) ^ ((1 : ℝ) / 3) *
          (∫ z in Ring R, |d z| ^ 3 ∂volume) ^ ((1 : ℝ) / ((3 : ℝ) / 2)) := hH
    _ ≤ (∫ z, |y z| ^ 6 ∂volume) ^ ((1 : ℝ) / 3) *
          (∫ z in Ring R, |d z| ^ 3 ∂volume) ^ ((1 : ℝ) / ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow hnS6 e4 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3))
          (Real.rpow_nonneg hn3 _)
    _ ≤ (∫ z, |y z| ^ 6 ∂volume) ^ ((1 : ℝ) / 3) *
          ((4 * C) ^ 3) ^ ((1 : ℝ) / ((3 : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left ebd (Real.rpow_nonneg hnonneg6 _)
    _ ≤ (∫ z, |y z| ^ 6 ∂volume) ^ ((1 : ℝ) / 3) * (16 * C ^ 2) :=
        mul_le_mul_of_nonneg_left (le_of_eq e7) (Real.rpow_nonneg hnonneg6 _)
    _ = 16 * C ^ 2 * (∫ z, |y z| ^ 6 ∂volume) ^ ((1 : ℝ) / 3) := by ring

/-- Quartischer Abschneidefehler auf der Zone. -/
theorem ring_cut_quart {R C : ℝ} (hR : 0 < R) (hC : 0 < C) (y d : Space → ℝ)
    (hy : MemLp y 6 volume) (hd : AEStronglyMeasurable d volume)
    (h6 : Integrable (fun z => |y z| ^ 6) volume)
    (hd12 : Integrable (fun z => |d z| ^ 12) volume)
    (hb : ∀ᵐ z ∂volume, z ∈ Ring R → |d z| ≤ C / R) :
    ∫ z in Ring R, |y z| ^ 4 * |d z| ^ 4 ∂volume ≤
      4 * C ^ 4 / R ^ 3 * (∫ z, |y z| ^ 6 ∂volume) ^ ((2 : ℝ) / 3) := by
  have hS := ring_measurable R
  have hf : ∀ z, 0 ≤ (y z) ^ 4 := fun z => by positivity
  have hg : ∀ z, 0 ≤ (d z) ^ 4 := fun z => by positivity
  have aesf : AEStronglyMeasurable (fun z => (y z) ^ 4) volume := hy.aestronglyMeasurable.pow 4
  have aesg : AEStronglyMeasurable (fun z => (d z) ^ 4) volume := hd.pow 4
  have hfi : Integrable (fun z => (Ring R).indicator (fun w => ((y w) ^ 4) ^ ((3 : ℝ) / 2)) z) :=
    integrable_congr_pointwise (fun z => by
      by_cases h : z ∈ Ring R
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        exact pow_six4 (y z)
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]) (h6.indicator hS)
  have hgi : Integrable (fun z => (Ring R).indicator (fun w => ((d w) ^ 4) ^ (3 : ℝ)) z) :=
    integrable_congr_pointwise (fun z => by
      by_cases h : z ∈ Ring R
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        exact pow_twelve4 (d z)
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]) (hd12.indicator hS)
  have hH := holder_set hS hf hg aesf aesg
    (by positivity : (0 : ℝ) < (3 : ℝ) / 2) (by positivity : (0 : ℝ) < 3) holder_threehalf_three
    hfi hgi
  have prod : ∫ z in Ring R, |y z| ^ 4 * |d z| ^ 4 ∂volume
      = ∫ z in Ring R, (y z) ^ 4 * (d z) ^ 4 ∂volume :=
    setIntegral_congr_ae hS (Filter.Eventually.of_forall fun z _ => by rw [pow_four, pow_four])
  have e2 : (∫ z in Ring R, (fun z => (y z) ^ 4) z ^ ((3 : ℝ) / 2) ∂volume)
      = ∫ z in Ring R, |y z| ^ 6 ∂volume :=
    setIntegral_congr_ae hS (Filter.Eventually.of_forall fun z _ => pow_six4 (y z))
  have e3 : (∫ z in Ring R, (fun z => (d z) ^ 4) z ^ (3 : ℝ) ∂volume)
      = ∫ z in Ring R, |d z| ^ 12 ∂volume :=
    setIntegral_congr_ae hS (Filter.Eventually.of_forall fun z _ => pow_twelve4 (d z))
  rw [e2, e3, show ((1 : ℝ) / ((3 : ℝ) / 2)) = ((2 : ℝ) / 3) from by norm_num] at hH
  have e4 : ∫ z in Ring R, |y z| ^ 6 ∂volume ≤ ∫ z, |y z| ^ 6 ∂volume :=
    setIntegral_le_integral h6 (Filter.Eventually.of_forall fun z => pow_nonneg (abs_nonneg _) 6)
  have e5 : ∫ z in Ring R, |d z| ^ 12 ∂volume ≤ (4 * C ^ 4 / R ^ 3) ^ 3 := by
    have hpt : ∀ᵐ z ∂volume, (Ring R).indicator (fun w => |d w| ^ 12) z ≤
        (Ring R).indicator (fun _ => (C / R) ^ 12) z := by
      refine hb.mono (fun z hz => ?_)
      by_cases h : z ∈ Ring R
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        exact pow_le_pow_left₀ (abs_nonneg _) (hz h) 12
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
    have hptc : ∀ z, (Ring R).indicator (fun _ => (C / R) ^ 12) z
        = (C / R) ^ 12 * (Ring R).indicator (fun _ => (1 : ℝ)) z := by
      intro z
      by_cases h : z ∈ Ring R
      · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
        ring
      · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
        simp
    have hci : Integrable (fun z => (Ring R).indicator (fun _ => (C / R) ^ 12) z) :=
      integrable_congr_pointwise hptc
        ((Integrable.const_mul (integrable_indicator_one_of_ne_top hS
            (measure_Ring_lt_top hR).ne_top) ((C / R) ^ 12 : ℝ)) :
          Integrable (fun z => (C / R) ^ 12 * (Ring R).indicator (fun _ => (1 : ℝ)) z) volume)
    calc ∫ z in Ring R, |d z| ^ 12 ∂volume
        = ∫ z, (Ring R).indicator (fun w => |d w| ^ 12) z ∂volume :=
          (MeasureTheory.integral_indicator hS).symm
      _ ≤ ∫ z, (Ring R).indicator (fun _ => (C / R) ^ 12) z ∂volume :=
          MeasureTheory.integral_mono_ae (hd12.indicator hS) hci hpt
      _ = (C / R) ^ 12 * volume.real (Ring R) := by
          rw [MeasureTheory.integral_indicator hS, setIntegral_const, smul_eq_mul]
          ring
      _ ≤ (C / R) ^ 12 * (64 * R ^ 3) := mul_le_mul_of_nonneg_left (measureReal_Ring hR)
          (by positivity)
      _ = (4 * C ^ 4 / R ^ 3) ^ 3 := by
          have hR0 : R ≠ 0 := ne_of_gt hR
          field_simp [hR0]
          ring
  have hnS6 : (0 : ℝ) ≤ ∫ z in Ring R, |y z| ^ 6 ∂volume :=
    setIntegral_nonneg_of_nonneg hS (fun z => pow_nonneg (abs_nonneg _) 6)
  have hn12 : (0 : ℝ) ≤ ∫ z in Ring R, |d z| ^ 12 ∂volume :=
    setIntegral_nonneg_of_nonneg hS (fun z => pow_nonneg (abs_nonneg _) 12)
  have hnonneg6 : (0 : ℝ) ≤ ∫ z, |y z| ^ 6 ∂volume :=
    MeasureTheory.integral_nonneg (fun z => pow_nonneg (abs_nonneg _) 6)
  have e6 : (∫ z in Ring R, |y z| ^ 6 ∂volume) ^ ((2 : ℝ) / 3) ≤
      (∫ z, |y z| ^ 6 ∂volume) ^ ((2 : ℝ) / 3) :=
    Real.rpow_le_rpow hnS6 e4 (by norm_num : (0 : ℝ) ≤ (2 : ℝ) / 3)
  have h3r2 : ((4 * C ^ 4 / R ^ 3) : ℝ) ^ ((3 : ℝ)) = (4 * C ^ 4 / R ^ 3) ^ 3 :=
    Real.rpow_natCast _ _
  have e7 : ((4 * C ^ 4 / R ^ 3 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = 4 * C ^ 4 / R ^ 3 := by
    rw [← h3r2, (Real.rpow_mul (show (0 : ℝ) ≤ 4 * C ^ 4 / R ^ 3 by positivity) _ _).symm,
      show ((3 : ℝ) * ((1 : ℝ) / 3)) = (1 : ℝ) from by ring, Real.rpow_one]
  calc ∫ z in Ring R, |y z| ^ 4 * |d z| ^ 4 ∂volume
      = ∫ z in Ring R, (y z) ^ 4 * (d z) ^ 4 ∂volume := prod
    _ ≤ (∫ z in Ring R, |y z| ^ 6 ∂volume) ^ ((2 : ℝ) / 3) *
          (∫ z in Ring R, |d z| ^ 12 ∂volume) ^ ((1 : ℝ) / 3) := hH
    _ ≤ (∫ z, |y z| ^ 6 ∂volume) ^ ((2 : ℝ) / 3) *
          (∫ z in Ring R, |d z| ^ 12 ∂volume) ^ ((1 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right e6 (Real.rpow_nonneg hn12 _)
    _ ≤ (∫ z, |y z| ^ 6 ∂volume) ^ ((2 : ℝ) / 3) * ((4 * C ^ 4 / R ^ 3) ^ 3) ^ ((1 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn12 e5 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3))
          (Real.rpow_nonneg hnonneg6 _)
    _ = 4 * C ^ 4 / R ^ 3 * (∫ z, |y z| ^ 6 ∂volume) ^ ((2 : ℝ) / 3) := by
        rw [e7, mul_comm]

#print axioms measureReal_Ring
#print axioms ring_cut_quad
#print axioms ring_cut_quart
