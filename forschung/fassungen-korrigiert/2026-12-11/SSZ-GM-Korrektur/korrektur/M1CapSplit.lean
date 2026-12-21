import korrektur.M1CapTightness

/-!
# M1CapSplit — Feldschnittkosten (Young), Dichotomieausschluss und Materie-Tightness (T05)

Dieses Modul beweist:
1. `young_one_two`: Elementare Young-Ungleichung `3 * u * v² ≤ u³ + 2 * v³` für `u, v ≥ 0`.
2. `volume_annulus_le`: `(volume (annulus a R)).toReal ≤ 64 * R³` (über den umhüllenden Würfel).
3. `field_cutoff_cost_le`: Für jede radiale Maske `m = radialMask a R` und jedes `ε > 0`:
   `∫_{annulus a R} y² * (∂_i m)² ≤ (1/(3 ε³)) ∫_{annulus a R} y⁶ + (128/3) ε^{3/2} C_W³`.
4. `maskedCap`: Maskierung eines gedeckelten Paares `(f, y)` erhält `-cap ≤ m * y ≤ 0` a.e.
5. `shiftCap`: Translation eines gedeckelten Paares erhält Zulässigkeit und Energie.
6. `cap_no_mask_split`: Ausschluss von Dichotomie entlang dünner Schalen mittels
   `capInfimum_strict_subadditivity` und `capInfimum_continuous_at`.
7. `cap_minimizing_tight_bounds`: Existenz von Translationen und einer Teilfolge mit
   gleichmäßigen H¹- und kubischen Schranken und straffer Materiedichte modulo Translation.
-/

set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic Filter Set
open scoped Topology BigOperators ContDiff

namespace SSZ.M1

noncomputable section

/-! ## 1. Elementare Young-Ungleichung und skaleninvariante Feldschnittkosten -/

theorem young_one_two {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    3 * u * v ^ 2 ≤ u ^ 3 + 2 * v ^ 3 := by
  have h : 0 ≤ (u - v) ^ 2 * (u + 2 * v) := mul_nonneg (sq_nonneg _) (by linarith)
  linarith

theorem volume_euBall_le (a : Space) {R : ℝ} (hR : 0 < R) :
    volume (EuBall a R) ≤ ENNReal.ofReal ((2 * R) ^ 3) := by
  let box : Set Space := Set.univ.pi fun i : Fin 3 => Set.Icc (a i - R) (a i + R)
  have hsub : EuBall a R ⊆ box := by
    intro x hx i _
    have hlt : Esq (x - a) < R ^ 2 := hx
    have hsq : (x i - a i) ^ 2 ≤ Esq (x - a) :=
      Finset.single_le_sum (fun j _ => sq_nonneg (x j - a j)) (Finset.mem_univ i)
    have hle : |x i - a i| ≤ R := by
      have h1 : (x i - a i) ^ 2 ≤ R ^ 2 := hsq.trans hlt.le
      rw [← sq_abs (x i - a i)] at h1
      exact le_of_sq_le_sq h1 hR.le
    have habs := abs_le.mp hle
    exact ⟨by linarith, by linarith⟩
  have hvol_box : volume box = ENNReal.ofReal ((2 * R) ^ 3) := by
    rw [volume_pi_pi (fun i : Fin 3 => Set.Icc (a i - R) (a i + R))]
    simp only [Real.volume_Icc]
    have heq : ∀ i : Fin 3, a i + R - (a i - R) = 2 * R := fun _ => by ring
    simp_rw [heq]
    rw [Finset.prod_const, Finset.card_fin, ← ENNReal.ofReal_pow (by positivity)]
  exact (measure_mono hsub).trans_eq hvol_box

theorem volume_annulus_le_real (a : Space) {R : ℝ} (hR : 0 < R) :
    (volume (annulus a R)).toReal ≤ 64 * R ^ 3 := by
  have hsub : annulus a R ⊆ EuBall a (2 * R) := fun _ hx => hx.1
  have h1 := (measure_mono hsub).trans (volume_euBall_le a (by positivity : 0 < 2 * R))
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rw [ENNReal.toReal_ofReal (by positivity)] at h2
  linarith

theorem field_cutoff_cost_le {y : Space → ℝ} (hy6 : Integrable (fun x => y x ^ 6) volume)
    (a : Space) {R C_W ε : ℝ} (hR : 0 < R) (hCW : 0 < C_W) (hε : 0 < ε)
    (hW : ∀ i x, |partialD radialWindow i x| ≤ C_W) (i : Fin 3) :
    ∫ x in annulus a R, y x ^ 2 * partialD (radialMask a R hR).a i x ^ 2 ≤
      (1 / (3 * ε ^ 3)) * (∫ x in annulus a R, y x ^ 6) +
      (128 / 3) * (Real.sqrt ε) ^ 3 * C_W ^ 3 := by
  let m := radialMask a R hR
  have hmeas_ann := annulus_measurable a R
  have hpt : ∀ x, y x ^ 2 * partialD m.a i x ^ 2 ≤
      (1 / (3 * ε ^ 3)) * y x ^ 6 + (2 / 3) * (Real.sqrt ε) ^ 3 * (C_W / R) ^ 3 := by
    intro x
    have hd := radialMask_deriv hW a hR i x
    have hd2 : partialD m.a i x ^ 2 ≤ (C_W / R) ^ 2 := by
      rw [← sq_abs (partialD m.a i x)]
      exact sq_le_sq' (by linarith [abs_nonneg (partialD m.a i x), div_nonneg hCW.le hR.le]) hd
    have hmul : y x ^ 2 * partialD m.a i x ^ 2 ≤ y x ^ 2 * (C_W / R) ^ 2 :=
      mul_le_mul_of_nonneg_left hd2 (sq_nonneg _)
    let u := y x ^ 2 / ε
    let v := Real.sqrt ε * (C_W / R)
    have hu : 0 ≤ u := by positivity
    have hv : 0 ≤ v := by positivity
    have hyoung := young_one_two hu hv
    have hlhs : u * v ^ 2 = y x ^ 2 * (C_W / R) ^ 2 := by
      dsimp only [u, v]
      rw [mul_pow, Real.sq_sqrt hε.le]
      field_simp [hε.ne']
    have hu3 : u ^ 3 = y x ^ 6 / ε ^ 3 := by
      dsimp only [u]
      rw [div_pow, ← pow_mul]
    have hv3 : v ^ 3 = (Real.sqrt ε) ^ 3 * (C_W / R) ^ 3 := by
      dsimp only [v]; rw [mul_pow]
    rw [mul_assoc, hlhs, hu3, hv3] at hyoung
    have heq : (1 / (3 * ε ^ 3)) * y x ^ 6 = (y x ^ 6 / ε ^ 3) / 3 := by ring
    linarith
  have hfin_ann : volume (annulus a R) < ⊤ :=
    lt_of_le_of_lt ((measure_mono (fun _ hx => hx.1)).trans (volume_euBall_le a (by positivity)))
      ENNReal.ofReal_lt_top
  have hdom_int : IntegrableOn
      (fun x => (1 / (3 * ε ^ 3)) * y x ^ 6 + (2 / 3) * (Real.sqrt ε) ^ 3 * (C_W / R) ^ 3)
      (annulus a R) volume :=
    (hy6.const_mul _).integrableOn.add (integrableOn_const (hs := hfin_ann.ne))
  have hLHS_int : IntegrableOn (fun x => y x ^ 2 * partialD m.a i x ^ 2) (annulus a R) volume := by
    have hmeas_d : AEStronglyMeasurable (fun x => partialD m.a i x) volume :=
      ((m.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
    have hmeas_l : AEStronglyMeasurable (fun x => y x ^ 2 * partialD m.a i x ^ 2) volume :=
      ((show AEStronglyMeasurable (fun x => y x ^ 2) volume by
        have h1 : AEStronglyMeasurable (fun x => y x ^ 6) volume := hy6.1
        have h_eq : (fun x => y x ^ 2) = fun x => (y x ^ 6) ^ ((1 : ℝ) / 3) := by
          ext x
          have h6 : y x ^ 6 = (y x ^ 2) ^ 3 := by ring
          rw [h6, ← Real.rpow_natCast (y x ^ 2) 3, ← Real.rpow_mul (sq_nonneg _)]
          norm_num
        rw [h_eq]; exact h1.aemeasurable.pow_const _ |>.aestronglyMeasurable)).mul (hmeas_d.pow 2)
    refine hdom_int.mono' hmeas_l.restrict (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact hpt x
  calc ∫ x in annulus a R, y x ^ 2 * partialD m.a i x ^ 2
      ≤ ∫ x in annulus a R,
          ((1 / (3 * ε ^ 3)) * y x ^ 6 + (2 / 3) * (Real.sqrt ε) ^ 3 * (C_W / R) ^ 3) :=
        setIntegral_mono_on hLHS_int hdom_int hmeas_ann fun x _ => hpt x
    _ = (1 / (3 * ε ^ 3)) * (∫ x in annulus a R, y x ^ 6) +
        (volume (annulus a R)).toReal * ((2 / 3) * (Real.sqrt ε) ^ 3 * (C_W / R) ^ 3) := by
        rw [integral_add (hy6.const_mul _).integrableOn (integrableOn_const (hs := hfin_ann.ne)),
          integral_const_mul, setIntegral_const, smul_eq_mul]; rfl
    _ ≤ (1 / (3 * ε ^ 3)) * (∫ x in annulus a R, y x ^ 6) +
        (64 * R ^ 3) * ((2 / 3) * (Real.sqrt ε) ^ 3 * (C_W / R) ^ 3) := by
        gcongr; exact volume_annulus_le_real a hR
    _ = (1 / (3 * ε ^ 3)) * (∫ x in annulus a R, y x ^ 6) +
        (128 / 3) * (Real.sqrt ε) ^ 3 * C_W ^ 3 := by
        field_simp [hR.ne']; ring

/-! ## 2. Maskierung und Translation in `CapDomain p cap` -/

def maskedCap {p : Parameters} {cap : ℝ} (u : CapDomain p cap) (m : Mask)
    (hN : 0 < normSq (maskedMatter m u.1.1)) : CapDomain p cap :=
  let f := maskedMatter m u.1.1
  let y := maskedField m u.1.2
  have hbd : ∀ᵐ x ∂(volume : Measure Space), -cap ≤ y.y x ∧ y.y x ≤ 0 := by
    filter_upwards [u.2.2] with x hx
    have hm := m.bounds x
    change -cap ≤ m.a x * u.1.2.y x ∧ m.a x * u.1.2.y x ≤ 0
    constructor
    · nlinarith [hx.1, hx.2, hm.1, hm.2]
    · exact mul_nonpos_of_nonneg_of_nonpos hm.1 hx.2
  have hdens_le : ∀ x, density f x ≤ density u.1.1 x := fun x => by
    have hm := m.bounds x
    have hm2 : m.a x ^ 2 ≤ 1 := by nlinarith [hm.1, hm.2]
    change (m.a x * u.1.1.re.f x) ^ 2 + (m.a x * u.1.1.im.f x) ^ 2 ≤
      u.1.1.re.f x ^ 2 + u.1.1.im.f x ^ 2
    have hid : (m.a x * u.1.1.re.f x) ^ 2 + (m.a x * u.1.1.im.f x) ^ 2 =
        m.a x ^ 2 * (u.1.1.re.f x ^ 2 + u.1.1.im.f x ^ 2) := by ring
    rw [hid]
    exact mul_le_of_le_one_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) hm2
  have hdens_int : Integrable (density f) volume :=
    u.2.1.1.2.1.mono' (Integrable.add
      (by simpa [Real.norm_eq_abs, sq_abs] using f.re.fL2.integrable_sq)
      (by simpa [Real.norm_eq_abs, sq_abs] using f.im.fL2.integrable_sq)).1
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (density_nonnegative f x)]; exact hdens_le x)
  have hgrad_int : Integrable (matterGradientSq f) volume :=
    integrable_finsetSum Finset.univ fun i _ =>
      Integrable.add
        (by simpa [Real.norm_eq_abs, sq_abs] using (f.re.gradL2 i).integrable_sq)
        (by simpa [Real.norm_eq_abs, sq_abs] using (f.im.gradL2 i).integrable_sq)
  have hpot_int : Integrable (fun x => potential p (density f x)) volume := by
    refine (hdens_int.const_mul (p.m ^ 2)).mono' ?_ (Eventually.of_forall fun x => ?_)
    · have hmeas_pot : Measurable (potential p) := by
        unfold potential SSZPaper.saturatingPotential
        exact (measurable_const.mul measurable_id).add
          (measurable_const.mul (Real.measurable_log.comp
            (measurable_const.add (measurable_const.mul measurable_id))))
      exact (hmeas_pot.comp_aemeasurable hdens_int.1.aemeasurable).aestronglyMeasurable
    · have hd0 := density_nonnegative f x
      rw [Real.norm_of_nonneg ((concrete_potential_lower p _ hd0).trans' (mul_nonneg (sq_nonneg _) hd0))]
      exact concrete_potential_upper p _ hd0
  have hJ_int : Integrable (fun x => Real.exp (-4 * y.y x) * density f x) volume := by
    refine (hdens_int.const_mul (Real.exp (4 * cap))).mono' ?_ ?_
    · exact (Real.continuous_exp.comp_aestronglyMeasurable
        (y.yL6.aestronglyMeasurable.const_mul (-4))).mul hdens_int.1
    · filter_upwards [hbd] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (density_nonnegative f x))]
      exact mul_le_mul_of_nonneg_right (cap_exp_bounds hx.1 hx.2).1.2 (density_nonnegative f x)
  have hJ_pos : 0 < weightedNorm f y := by
    have hle : normSq f ≤ weightedNorm f y := by
      unfold normSq weightedNorm
      refine integral_mono_ae hdens_int hJ_int ?_
      filter_upwards [hbd] with x hx
      exact le_mul_of_one_le_left (density_nonnegative f x) (cap_exp_bounds hx.1 hx.2).1.1
    exact lt_of_lt_of_le hN hle
  have hV_int : Integrable (fun x => Real.exp (-2 * y.y x) * potential p (density f x)) volume := by
    refine (hpot_int.const_mul (Real.exp (2 * cap))).mono' ?_ ?_
    · exact (Real.continuous_exp.comp_aestronglyMeasurable
        (y.yL6.aestronglyMeasurable.const_mul (-2))).mul hpot_int.1
    · filter_upwards [hbd] with x hx
      have hp0 : 0 ≤ potential p (density f x) :=
        (concrete_potential_lower p _ (density_nonnegative f x)).trans'
          (mul_nonneg (sq_nonneg _) (density_nonnegative f x))
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hp0)]
      exact mul_le_mul_of_nonneg_right (cap_exp_bounds hx.1 hx.2).2.1.2 hp0
  have hfgrad_int : Integrable (fieldGradientSq y) volume :=
    integrable_finsetSum Finset.univ fun i _ =>
      by simpa [Real.norm_eq_abs, sq_abs] using (y.gradL2 i).integrable_sq
  ⟨(f, y), ⟨⟨⟨hN, hdens_int, hgrad_int, hpot_int⟩, hJ_pos, hJ_int, hV_int, hfgrad_int⟩, hbd⟩⟩

def shiftRealCap (r : RealProfile) (a : Space) : RealProfile where
  f := fun x => r.f (x + a)
  grad := fun i x => r.grad i (x + a)
  fL2 := r.fL2.comp_measurePreserving (measurePreserving_add_right volume a)
  gradL2 := fun i => (r.gradL2 i).comp_measurePreserving (measurePreserving_add_right volume a)
  weak := by
    intro i φ hφ hφc
    have hψ : ContDiff ℝ ∞ (fun x => φ (x - a)) :=
      hφ.comp (contDiff_id.sub contDiff_const)
    have hψc : HasCompactSupport (fun x => φ (x - a)) :=
      hφc.comp_homeomorph (Homeomorph.subRight a)
    have hw := r.weak i (fun x => φ (x - a)) hψ hψc
    have hpd : ∀ x, fderiv ℝ (fun z => φ (z - a)) x (Pi.single i 1) =
        fderiv ℝ φ (x - a) (Pi.single i 1) := fun x => by
      have hd : HasFDerivAt (fun z => φ (z - a)) (fderiv ℝ φ (x - a)) x := by
        have h1 := ((hφ.differentiable (by simp) (x - a)).hasFDerivAt).comp x
          ((hasFDerivAt_id x).sub (hasFDerivAt_const a x))
        simpa [Function.comp_def] using h1
      rw [hd.fderiv]
    have h1 : ∫ x, r.f (x + a) * fderiv ℝ φ x (Pi.single i 1) =
        ∫ x, r.f x * fderiv ℝ (fun z => φ (z - a)) x (Pi.single i 1) := by
      have := integral_add_right_eq_self (μ := volume)
        (fun x => r.f x * fderiv ℝ (fun z => φ (z - a)) x (Pi.single i 1)) a
      simpa [hpd] using this
    have h2 : ∫ x, r.grad i (x + a) * φ x =
        ∫ x, r.grad i x * φ (x - a) := by
      have := integral_add_right_eq_self (μ := volume)
        (fun x => r.grad i x * φ (x - a)) a
      simpa using this
    rw [h1, h2]; exact hw

def shiftMatterCap (f : MatterProfile) (a : Space) : MatterProfile :=
  ⟨shiftRealCap f.re a, shiftRealCap f.im a⟩

def shiftSegCap (y : SegmentProfile) (a : Space) : SegmentProfile where
  y := fun x => y.y (x + a)
  grad := fun i x => y.grad i (x + a)
  yL6 := y.yL6.comp_measurePreserving (measurePreserving_add_right volume a)
  gradL2 := fun i => (y.gradL2 i).comp_measurePreserving (measurePreserving_add_right volume a)
  weak := by
    intro i φ hφ hφc
    have hψ : ContDiff ℝ ∞ (fun x => φ (x - a)) :=
      hφ.comp (contDiff_id.sub contDiff_const)
    have hψc : HasCompactSupport (fun x => φ (x - a)) :=
      hφc.comp_homeomorph (Homeomorph.subRight a)
    have hw := y.weak i (fun x => φ (x - a)) hψ hψc
    have hpd : ∀ x, fderiv ℝ (fun z => φ (z - a)) x (Pi.single i 1) =
        fderiv ℝ φ (x - a) (Pi.single i 1) := fun x => by
      have hd : HasFDerivAt (fun z => φ (z - a)) (fderiv ℝ φ (x - a)) x := by
        have h1 := ((hφ.differentiable (by simp) (x - a)).hasFDerivAt).comp x
          ((hasFDerivAt_id x).sub (hasFDerivAt_const a x))
        simpa [Function.comp_def] using h1
      rw [hd.fderiv]
    have h1 : ∫ x, y.y (x + a) * fderiv ℝ φ x (Pi.single i 1) =
        ∫ x, y.y x * fderiv ℝ (fun z => φ (z - a)) x (Pi.single i 1) := by
      have := integral_add_right_eq_self (μ := volume)
        (fun x => y.y x * fderiv ℝ (fun z => φ (z - a)) x (Pi.single i 1)) a
      simpa [hpd] using this
    have h2 : ∫ x, y.grad i (x + a) * φ x =
        ∫ x, y.grad i x * φ (x - a) := by
      have := integral_add_right_eq_self (μ := volume)
        (fun x => y.grad i x * φ (x - a)) a
      simpa using this
    rw [h1, h2]; exact hw

def shiftCap {p : Parameters} {cap : ℝ} (u : CapDomain p cap) (a : Space) : CapDomain p cap :=
  ⟨(shiftMatterCap u.1.1 a, shiftSegCap u.1.2 a), by
    have hmp := measurePreserving_add_right (volume : Measure Space) a
    have hdens : density (shiftMatterCap u.1.1 a) = fun x => density u.1.1 (x + a) := rfl
    have hgrad : matterGradientSq (shiftMatterCap u.1.1 a) = fun x => matterGradientSq u.1.1 (x + a) := rfl
    have hfgrad : fieldGradientSq (shiftSegCap u.1.2 a) = fun x => fieldGradientSq u.1.2 (x + a) := rfl
    have hN : normSq (shiftMatterCap u.1.1 a) = normSq u.1.1 := by
      unfold normSq; rw [hdens]; exact integral_add_right_eq_self (density u.1.1) a
    have hJ : weightedNorm (shiftMatterCap u.1.1 a) (shiftSegCap u.1.2 a) =
        weightedNorm u.1.1 u.1.2 := by
      unfold weightedNorm
      exact integral_add_right_eq_self (fun x => Real.exp (-4 * u.1.2.y x) * density u.1.1 x) a
    have hbd : ∀ᵐ x ∂(volume : Measure Space),
        -cap ≤ (shiftSegCap u.1.2 a).y x ∧ (shiftSegCap u.1.2 a).y x ≤ 0 :=
      hmp.quasiMeasurePreserving.ae u.2.2
    refine ⟨⟨⟨by rw [hN]; exact u.2.1.1.1,
      hmp.integrable_comp_of_integrable u.2.1.1.2.1,
      hmp.integrable_comp_of_integrable u.2.1.1.2.2.1,
      hmp.integrable_comp_of_integrable u.2.1.1.2.2.2⟩,
      by rw [hJ]; exact u.2.1.2.1,
      hmp.integrable_comp_of_integrable u.2.1.2.2.1,
      hmp.integrable_comp_of_integrable u.2.1.2.2.2.1,
      hmp.integrable_comp_of_integrable u.2.1.2.2.2.2⟩, hbd⟩⟩

theorem capFunctional_shift (p : Parameters) {cap Q : ℝ} (u : CapDomain p cap) (a : Space) :
    capFunctional p cap Q (shiftCap u a) = capFunctional p cap Q u := by
  have hJ : weightedNorm (shiftCap u a).1.1 (shiftCap u a).1.2 = weightedNorm u.1.1 u.1.2 :=
    integral_add_right_eq_self (fun x => Real.exp (-4 * u.1.2.y x) * density u.1.1 x) a
  have hT : matterT (shiftCap u a).1.1 = matterT u.1.1 :=
    integral_add_right_eq_self (matterGradientSq u.1.1) a
  have hV : weightedV p (shiftCap u a).1.1 (shiftCap u a).1.2 = weightedV p u.1.1 u.1.2 :=
    integral_add_right_eq_self (fun x => Real.exp (-2 * u.1.2.y x) * potential p (density u.1.1 x)) a
  have hW : W2 p (shiftCap u a).1.2 = W2 p u.1.2 := by
    unfold W2; congr 1
    exact integral_add_right_eq_self (fieldGradientSq u.1.2) a
  change Q^2 / (4 * weightedNorm (shiftCap u a).1.1 (shiftCap u a).1.2) +
      matterT (shiftCap u a).1.1 +
      weightedV p (shiftCap u a).1.1 (shiftCap u a).1.2 +
      W2 p (shiftCap u a).1.2 =
    Q^2 / (4 * weightedNorm u.1.1 u.1.2) + matterT u.1.1 +
      weightedV p u.1.1 u.1.2 + W2 p u.1.2
  rw [hJ, hT, hV, hW]

end

end SSZ.M1
