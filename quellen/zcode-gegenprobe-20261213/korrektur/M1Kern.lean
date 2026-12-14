import korrektur.M1Kette

/-! T06, Stufe R: euklidische Kugeln auf `Space = Fin 3 → ℝ` und radiale Integrale.

    `Space` trägt die Supremumsnorm; die euklidische Norm wird explizit eingeführt (`Esq`, Quadrat
    der euklidischen Norm). Inhalt:
    1. Maßtreue Übertragung von Integralen nach `EuclideanSpace ℝ (Fin 3)` (Mathlib:
       `PiLp.volume_preserving_toLp`).
    2. Radialformel ∫ f(‖z − c‖) dz = 4π ∫₀^∞ ρ² f(ρ) dρ (Mathlib: `integral_fun_norm_addHaar`,
       `EuclideanSpace.volume_ball_fin_three`; Translation: `integral_add_right_eq_self`).
    3. Integrale über euklidische Kugeln und deren Komplement; die drei benötigten
       eindimensionalen Integrale; die Kernnormen des Newtonpotentials.
    Herleitung: HERLEITUNGEN/M1_T06_MorreyMixed.md, Abschnitt 2. Kein sorry, kein Axiom. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Metric ContinuousLinearMap SSZPaper.Korrektur.Analytic
open scoped ContDiff Topology NNReal ENNReal

namespace SSZ.M1

/-! ### 1. Quadrat der euklidischen Norm -/

/-- Quadrat der euklidischen Norm von `y` (in Koordinaten). -/
def Esq (y : Space) : ℝ := ∑ i, (y i)^2

theorem Esq_nonneg (y : Space) : 0 ≤ Esq y := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem continuous_Esq : Continuous (Esq : Space → ℝ) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2

/-- Die euklidische Norm ist die Norm von `toLp 2` (Mathlib: `PiLp.norm_eq_sum`). -/
theorem measurable_Esq : Measurable (Esq : Space → ℝ) := continuous_Esq.measurable

theorem euc_norm (z : Space) :
    ‖(MeasurableEquiv.toLp (2:ℝ≥0∞) Space z : EuclideanSpace ℝ (Fin 3))‖ = Real.sqrt (Esq z) := by
  rw [PiLp.norm_eq_sum (p := 2) (by norm_num), Real.sqrt_eq_rpow]
  congr 1
  simp [Esq]

/-- Integraltransfer nach `EuclideanSpace ℝ (Fin 3)` (maßtreu). -/
theorem integral_euclid (F : EuclideanSpace ℝ (Fin 3) → ℝ) :
    ∫ y, F y ∂volume = ∫ z, F (MeasurableEquiv.toLp (2:ℝ≥0∞) Space z) ∂volume := by
  have h := (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp'
    (G := ℝ) (fun z : Space => F (MeasurableEquiv.toLp (2:ℝ≥0∞) Space z))
  rw [show (∫ (y : EuclideanSpace ℝ (Fin 3)), (fun z : Space => F (MeasurableEquiv.toLp (2:ℝ≥0∞) Space z))
      ((MeasurableEquiv.toLp (2:ℝ≥0∞) (Fin 3 → ℝ)).symm y) ∂volume) = ∫ y, F y ∂volume from by simp] at h
  exact h

/-! ### 2. Radialformel -/

/-- Radialformel um den Ursprung (Mathlib: `integral_fun_norm_addHaar`, Kugelvolumen 4π/3). -/
theorem integral_radial_zero (f : ℝ → ℝ) :
    ∫ z, f (Real.sqrt (Esq z)) ∂volume = (4 * Real.pi) • ∫ t in Ioi (0:ℝ), t ^ (2:ℝ) • f t := by
  rw [show (fun z : Space => f (Real.sqrt (Esq z))) =
      fun z => f ‖(MeasurableEquiv.toLp (2:ℝ≥0∞) Space z : EuclideanSpace ℝ (Fin 3))‖ from
        funext fun z => by rw [euc_norm]]
  rw [← integral_euclid (fun y => f ‖y‖)]
  rw [MeasureTheory.integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3))) f]
  rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
  norm_num [finrank_euclideanSpace, Fintype.card_fin]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Radialformel um einen beliebigen Mittelpunkt. -/
theorem integral_radial (c : Space) (f : ℝ → ℝ) :
    ∫ z, f (Real.sqrt (Esq (z - c))) ∂volume
      = (4 * Real.pi) • ∫ t in Ioi (0:ℝ), t ^ (2:ℝ) • f t := by
  simp only [sub_eq_add_neg]
  rw [integral_add_right_eq_self (fun z : Space => f (Real.sqrt (Esq z))) (-c)]
  exact integral_radial_zero f

/-- Offene euklidische Kugel mit Mittelpunkt `c` und Radius `r`. -/
def EuBall (c : Space) (r : ℝ) : Set Space := {z | Esq (z - c) < r ^ 2}

/-- Indicator-Identität: `1_{S ∩ T}·(a • f) = 1_S·(a • (1_T·f))`. -/
theorem indicator_inter_smul (S T : Set ℝ) (a f : ℝ → ℝ) (x : ℝ) :
    (S ∩ T).indicator (fun t => a t • f t) x = S.indicator (fun t => a t • T.indicator f t) x := by
  by_cases hx : x ∈ S ∩ T
  · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hx.1, Set.indicator_of_mem hx.2]
  · rw [Set.indicator_of_notMem hx]
    by_cases h1 : x ∈ S
    · rw [Set.indicator_of_mem h1, Set.indicator_of_notMem (fun h2 => hx ⟨h1, h2⟩), smul_zero]
    · rw [Set.indicator_of_notMem h1]

theorem measurableSet_EuBall (c : Space) (r : ℝ) : MeasurableSet (EuBall c r) :=
  measurableSet_lt (measurable_Esq.comp (continuous_id.sub continuous_const).measurable) measurable_const

/-- Mitgliedschaft in der euklidischen Kugel: über die Wurzel. -/
theorem mem_EuBall_iff_sqrt {c : Space} {r : ℝ} (hr : 0 < r) {z : Space} :
    z ∈ EuBall c r ↔ Real.sqrt (Esq (z - c)) < r := by
  unfold EuBall
  rw [Set.mem_ofPred_eq, Real.sqrt_lt' hr]

/-- Radialformel über der euklidischen Kugel. -/
theorem integral_EuBall_radial (c : Space) {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ z in EuBall c r, f (Real.sqrt (Esq (z - c))) ∂volume
      = (4 * Real.pi) • ∫ t in Ioo (0:ℝ) r, t ^ (2:ℝ) • f t := by
  rw [← MeasureTheory.integral_indicator (measurableSet_EuBall c r)]
  have h1 : (EuBall c r).indicator (fun z => f (Real.sqrt (Esq (z - c))))
      = fun z => (Iio r).indicator f (Real.sqrt (Esq (z - c))) := by
    funext z
    by_cases h : z ∈ EuBall c r
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (Set.mem_Iio.2 (mem_EuBall_iff_sqrt hr |>.1 h))]
    · rw [Set.indicator_of_notMem h,
        Set.indicator_of_notMem (fun hc => h (mem_EuBall_iff_sqrt hr |>.2 (Set.mem_Iio.1 hc)))]
  rw [h1, integral_radial c ((Iio r).indicator f)]
  rw [← MeasureTheory.integral_indicator (measurableSet_Ioi (a := (0:ℝ)))]
  conv_rhs => rw [← MeasureTheory.integral_indicator (measurableSet_Ioo (b := r)), ← Set.Ioi_inter_Iio]
  exact congrArg (fun I : ℝ => (4 * Real.pi) • I) (integral_congr_ae (Eventually.of_forall fun x =>
    (indicator_inter_smul (Ioi (0:ℝ)) (Iio r) (fun t => t ^ (2:ℝ)) f x).symm))

/-- Radialformel über dem Komplement der euklidischen Kugel. -/
theorem integral_compl_EuBall_radial (c : Space) {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ z in (EuBall c r)ᶜ, f (Real.sqrt (Esq (z - c))) ∂volume
      = (4 * Real.pi) • ∫ t in Ioi r, t ^ (2:ℝ) • f t := by
  rw [← MeasureTheory.integral_indicator ((measurableSet_EuBall c r).compl)]
  have h1 : (EuBall c r)ᶜ.indicator (fun z => f (Real.sqrt (Esq (z - c))))
      = fun z => (Ici r).indicator f (Real.sqrt (Esq (z - c))) := by
    funext z
    by_cases h : z ∈ EuBall c r
    · rw [Set.indicator_of_notMem (fun hz => (Set.mem_compl_iff _ _ |>.1 hz) h),
        Set.indicator_of_notMem (fun hc => not_lt.2 (Set.mem_Ici.1 hc) (mem_EuBall_iff_sqrt hr |>.1 h))]
    · rw [Set.indicator_of_mem h,
        Set.indicator_of_mem (Set.mem_Ici.2 (not_lt.1 (mt (mem_EuBall_iff_sqrt hr).mpr h)))]
  rw [h1, integral_radial c ((Ici r).indicator f)]
  have hset : (Ioi (0:ℝ)) ∩ (Ici r) = Ici r := by
    ext t
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ici]
    constructor
    · rintro ⟨-, ht⟩; exact ht
    · intro ht; exact ⟨hr.trans_le ht, ht⟩
  conv_rhs => rw [← MeasureTheory.integral_Ici_eq_integral_Ioi,
    ← MeasureTheory.integral_indicator (measurableSet_Ici (a := r)), ← hset]
  rw [← MeasureTheory.integral_indicator (measurableSet_Ioi (a := (0:ℝ)))]
  exact congrArg (fun I : ℝ => (4 * Real.pi) • I) (integral_congr_ae (Eventually.of_forall fun x =>
    (indicator_inter_smul (Ioi (0:ℝ)) (Ici r) (fun t => t ^ (2:ℝ)) f x).symm))

/-! ### Eindimensionale Integrale -/

/-- Umrechnung `Ioo → Ioc → Intervallintegral` (Mathlib: `integral_Ioo_eq_integral_Ioc`,
    `intervalIntegral_eq_integral_uIoc`, `uIoc_of_lt`). -/
theorem intervalIntegral_eq_integral_Ioo {f : ℝ → ℝ} {a b : ℝ} (hab : a < b) :
    ∫ t in a..b, f t ∂volume = ∫ t in Ioo a b, f t ∂volume := by
  rw [intervalIntegral.intervalIntegral_eq_integral_uIoc, uIoc_of_le hab.le]
  simp only [hab.le, ite_true, one_smul]
  exact integral_Ioc_eq_integral_Ioo

/-- R1 (eindimensional): `∫₀^r ρ^{-2/3} dρ = 3 r^{1/3}` (Mathlib: `integral_rpow`). -/
theorem integral_Ioo_rpow_neg_two_thirds {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioo (0:ℝ) r, t ^ (-((2:ℝ) / 3)) ∂volume = 3 * r ^ ((1:ℝ) / 3) := by
  calc ∫ t in Ioo (0:ℝ) r, t ^ (-((2:ℝ) / 3)) ∂volume
      = ∫ t in (0:ℝ)..r, t ^ (-((2:ℝ) / 3)) ∂volume := (intervalIntegral_eq_integral_Ioo hr).symm
    _ = 3 * r ^ ((1:ℝ) / 3) := by
      rw [integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num), sub_zero]
      have e : (-((2:ℝ) / 3) + 1) = (1:ℝ) / 3 := by norm_num
      rw [e, div_eq_iff (by norm_num)]
      ring

/-- R2 (eindimensional): `∫_r^∞ ρ^{-2} dρ = 1/r` (Mathlib: `integral_Ioi_rpow_of_lt`). -/
theorem integral_Ioi_rpow_neg_two {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioi r, t ^ (-(2:ℝ)) ∂volume = 1 / r := by
  rw [integral_Ioi_rpow_of_lt (by norm_num) hr,
    show (-(2:ℝ) + 1) = -(1:ℝ) from by norm_num, Real.rpow_neg_one]
  ring

/-- Masse des unskalierten Kegelkerns: `∫₀^1 ρ² (1 − ρ²) dρ = 2/15` (Mathlib: `integral_pow`). -/
theorem integral_Ioo_cone_mass :
    ∫ t in Ioo (0:ℝ) 1, t ^ (2:ℝ) * (1 - t ^ (2:ℝ)) ∂volume = 2 / 15 := by
  calc ∫ t in Ioo (0:ℝ) 1, t ^ (2:ℝ) * (1 - t ^ (2:ℝ)) ∂volume
      = ∫ t in (0:ℝ)..1, t ^ (2:ℝ) * (1 - t ^ (2:ℝ)) ∂volume :=
        (intervalIntegral_eq_integral_Ioo (by norm_num)).symm
    _ = 2 / 15 := by
      simp only [Real.rpow_two]
      have hd : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t => t ^ (3:ℕ) / 3 - t ^ (5:ℕ) / 5)
          (t ^ (2:ℕ) * (1 - t ^ (2:ℕ))) t := by
        intro t _
        convert ((hasDerivAt_pow 3 t).div_const 3).sub ((hasDerivAt_pow 5 t).div_const 5) using 1
        ring
      have hcont : Continuous (fun t : ℝ => t ^ (2:ℕ) * (1 - t ^ (2:ℕ))) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable (μ := volume) 0 1)]
      norm_num

/-! ### Kernnormen -/

/-- Radialformel über der Kugel, in Multiplikationsform. -/
theorem integral_EuBall_radial_mul (c : Space) {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ z in EuBall c r, f (Real.sqrt (Esq (z - c))) ∂volume
      = 4 * Real.pi * ∫ t in Ioo (0:ℝ) r, t ^ (2:ℝ) * f t ∂volume := by
  simpa only [smul_eq_mul] using integral_EuBall_radial c hr f

/-- Radialformel über dem Komplement der Kugel, in Multiplikationsform. -/
theorem integral_compl_EuBall_radial_mul (c : Space) {r : ℝ} (hr : 0 < r) (f : ℝ → ℝ) :
    ∫ z in (EuBall c r)ᶜ, f (Real.sqrt (Esq (z - c))) ∂volume
      = 4 * Real.pi * ∫ t in Ioi r, t ^ (2:ℝ) * f t ∂volume := by
  simpa only [smul_eq_mul] using integral_compl_EuBall_radial c hr f

/-- Kernnorm R1: `∫_{B(c,r)} |z − c|^{-8/3} dz = 12π r^{1/3}`. -/
theorem integral_EuBall_kernel (c : Space) {r : ℝ} (hr : 0 < r) :
    ∫ z in EuBall c r, (Esq (z - c)) ^ (-((4:ℝ) / 3)) ∂volume = 12 * Real.pi * r ^ ((1:ℝ) / 3) := by
  have hid : ∀ z : Space, (Esq (z - c)) ^ (-((4:ℝ) / 3))
      = (Real.sqrt (Esq (z - c))) ^ (-((8:ℝ) / 3)) := by
    intro z
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Esq_nonneg _)]
    congr 1
    ring
  rw [setIntegral_congr_ae (measurableSet_EuBall c r) (Eventually.of_forall fun z _ => hid z),
    integral_EuBall_radial_mul c hr (fun ρ => ρ ^ (-((8:ℝ) / 3)))]
  show 4 * Real.pi * ∫ t in Ioo (0:ℝ) r, t ^ (2:ℝ) * t ^ (-((8:ℝ) / 3)) ∂volume
    = 12 * Real.pi * r ^ ((1:ℝ) / 3)
  have hstep : ∫ t in Ioo (0:ℝ) r, t ^ (2:ℝ) * t ^ (-((8:ℝ) / 3)) ∂volume
      = ∫ t in Ioo (0:ℝ) r, t ^ (-((2:ℝ) / 3)) ∂volume :=
    setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun t ht => by
      rw [← Real.rpow_add (Set.mem_Ioo.mp ht).1]
      congr 1
      ring)
  rw [hstep, integral_Ioo_rpow_neg_two_thirds hr]
  ring

/-- Kernnorm R2: `∫_{B(c,r)^c} |z − c|^{-4} dz = 4π / r`. -/
theorem integral_compl_EuBall_kernel (c : Space) {r : ℝ} (hr : 0 < r) :
    ∫ z in (EuBall c r)ᶜ, (Esq (z - c)) ^ (-(2:ℝ)) ∂volume = 4 * Real.pi / r := by
  have hid : ∀ z : Space, (Esq (z - c)) ^ (-(2:ℝ))
      = (Real.sqrt (Esq (z - c))) ^ (-(4:ℝ)) := by
    intro z
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Esq_nonneg _)]
    congr 1
    ring
  rw [setIntegral_congr_ae ((measurableSet_EuBall c r).compl)
      (Eventually.of_forall fun z _ => hid z),
    integral_compl_EuBall_radial_mul c hr (fun ρ => ρ ^ (-(4:ℝ)))]
  show 4 * Real.pi * ∫ t in Ioi r, t ^ (2:ℝ) * t ^ (-(4:ℝ)) ∂volume = 4 * Real.pi / r
  have hstep : ∫ t in Ioi r, t ^ (2:ℝ) * t ^ (-(4:ℝ)) ∂volume
      = ∫ t in Ioi r, t ^ (-(2:ℝ)) ∂volume :=
    setIntegral_congr_ae measurableSet_Ioi (Eventually.of_forall fun t ht => by
      rw [← Real.rpow_add (x := t) (hr.trans (Set.mem_Ioi.mp ht))]
      congr 1
      ring)
  rw [hstep, integral_Ioi_rpow_neg_two hr]
  ring

end SSZ.M1

#print axioms SSZ.M1.Esq_nonneg
#print axioms SSZ.M1.continuous_Esq
#print axioms SSZ.M1.measurable_Esq
#print axioms SSZ.M1.euc_norm
#print axioms SSZ.M1.integral_euclid
#print axioms SSZ.M1.integral_radial_zero
#print axioms SSZ.M1.integral_radial
#print axioms SSZ.M1.indicator_inter_smul
#print axioms SSZ.M1.measurableSet_EuBall
#print axioms SSZ.M1.mem_EuBall_iff_sqrt
#print axioms SSZ.M1.integral_EuBall_radial
#print axioms SSZ.M1.integral_compl_EuBall_radial
#print axioms SSZ.M1.intervalIntegral_eq_integral_Ioo
#print axioms SSZ.M1.integral_Ioo_rpow_neg_two_thirds
#print axioms SSZ.M1.integral_Ioi_rpow_neg_two
#print axioms SSZ.M1.integral_Ioo_cone_mass
#print axioms SSZ.M1.integral_EuBall_radial_mul
#print axioms SSZ.M1.integral_compl_EuBall_radial_mul
#print axioms SSZ.M1.integral_EuBall_kernel
#print axioms SSZ.M1.integral_compl_EuBall_kernel
