import korrektur.M1TranslierteSchranken
import korrektur.M1Gewinn
import korrektur.M1Materieskalierung
import korrektur.M1Bindung

/-!
# Kompaktheitsbausteine für das flache Modell (T04)

Beweist für `flatFunctional`:
1. Gleichmäßige H¹-Schranken und Integrierbarkeit von `shellData (flatToQuartic p f)`.
2. Skalierung, strikte Skalierung unterhalb der Schwelle `p.m * Q` und strikte Subadditivität.
3. Lokale Materiekonzentration (Nichtverschwinden) unterhalb `p.m * Q`.
4. Ausschluss von Dichotomie und gemeinsame Tightness modulo Translationen.
-/

set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic Filter Set
open scoped Topology BigOperators

namespace SSZ.M1

noncomputable section

/-! ## 1. H¹-Schranken und Dichte-Integrierbarkeit im flachen Modell -/

theorem vacuum_safe : SafeField vacuum := by
  refine Eventually.of_forall fun x => ?_
  simp only [vacuum, Real.exp_zero]
  norm_num

theorem flat_nonempty (p : Parameters) : Nonempty (FlatDomain p) := by
  obtain ⟨u, _⟩ := trial_profile p kollapsDaten (fun _ => ΘBump.nonneg) one_pos (le_refl 0) one_pos 1
  exact ⟨⟨u.1.1, u.2.1.1⟩⟩

theorem flat_shell_integrable (p : Parameters) (f : FlatDomain p) :
    Integrable (shellData (flatToQuartic p f)) := by
  have hre : Integrable (fun x => f.1.re.f x ^ 2) :=
    by simpa [Real.norm_eq_abs, sq_abs] using f.1.re.fL2.integrable_sq
  have him : Integrable (fun x => f.1.im.f x ^ 2) :=
    by simpa [Real.norm_eq_abs, sq_abs] using f.1.im.fL2.integrable_sq
  have heq : shellData (flatToQuartic p f) =
      fun x => (f.1.re.f x ^ 2 + f.1.im.f x ^ 2) +
        (∑ i : Fin 3, (f.1.re.grad i x ^ 2 + f.1.im.grad i x ^ 2)) := by
    ext x
    simp only [shellData, flatToQuartic, density, matterGradientSq, fieldGradientSq, vacuum,
      Finset.sum_const_zero, add_zero, zero_pow (by decide : 2 ≠ 0)]
    ring
  rw [heq]
  refine (hre.add him).add (integrable_finsetSum _ fun i _ => ?_)
  exact Integrable.add
    (by simpa [Real.norm_eq_abs, sq_abs] using (f.1.re.gradL2 i).integrable_sq)
    (by simpa [Real.norm_eq_abs, sq_abs] using (f.1.im.gradL2 i).integrable_sq)

theorem flat_shell_integral (p : Parameters) (f : FlatDomain p) :
    ∫ x, shellData (flatToQuartic p f) x = normSq f.1 + matterT f.1 := by
  have hre : Integrable (fun x => f.1.re.f x ^ 2) :=
    by simpa [Real.norm_eq_abs, sq_abs] using f.1.re.fL2.integrable_sq
  have him : Integrable (fun x => f.1.im.f x ^ 2) :=
    by simpa [Real.norm_eq_abs, sq_abs] using f.1.im.fL2.integrable_sq
  have hd : Integrable (density f.1) := hre.add him
  have hm : Integrable (matterGradientSq f.1) :=
    integrable_finsetSum _ fun i _ =>
      Integrable.add
        (by simpa [Real.norm_eq_abs, sq_abs] using (f.1.re.gradL2 i).integrable_sq)
        (by simpa [Real.norm_eq_abs, sq_abs] using (f.1.im.gradL2 i).integrable_sq)
  have heq : shellData (flatToQuartic p f) = fun x => density f.1 x + matterGradientSq f.1 x := by
    ext x
    simp [shellData, flatToQuartic, fieldGradientSq, vacuum]
    ring
  rw [heq, integral_add hd hm]
  unfold normSq matterT
  ring

theorem flat_bounds_of_le (p : Parameters) {Q E : ℝ} (hQ : 0 < Q)
    (f : FlatDomain p) (hE : flatFunctional p Q f ≤ E) :
    0 < normSq f.1 ∧
    normSq f.1 ≤ E / (mstar p) ^ 2 ∧
    Q ^ 2 / (4 * E) ≤ normSq f.1 ∧
    matterT f.1 ≤ E - mstar p * Q ∧
    ∫ x, shellData (flatToQuartic p f) x ≤ E / (mstar p) ^ 2 + (E - mstar p * Q) := by
  have hNpos : 0 < normSq f.1 := f.2.1
  have hmstar : 0 < mstar p := mstar_positive p
  have hlow : mstar p * Q + matterT f.1 ≤ flatFunctional p Q f := by
    linarith [flat_functional_coercive p Q f]
  have hEpos : 0 < E := by
    have hT : 0 ≤ matterT f.1 := matterT_nonnegative f.1
    nlinarith [hlow.trans hE]
  have hV_low : (mstar p) ^ 2 * normSq f.1 ≤ matterV p f.1 := flat_integrated_lower p f.1 f.2
  have hT_nn : 0 ≤ matterT f.1 := matterT_nonnegative f.1
  have hq_nn : 0 ≤ Q ^ 2 / (4 * normSq f.1) := by positivity
  have hV_le : matterV p f.1 ≤ E := by
    have heq : flatFunctional p Q f = Q ^ 2 / (4 * normSq f.1) + matterT f.1 + matterV p f.1 := rfl
    linarith
  have hN_ub : normSq f.1 ≤ E / (mstar p) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hmstar)]
    nlinarith [hV_low, hV_le]
  have hq_le : Q ^ 2 / (4 * normSq f.1) ≤ E := by
    have hV_nn : 0 ≤ matterV p f.1 := (mul_nonneg (sq_nonneg _) hNpos.le).trans hV_low
    have heq : flatFunctional p Q f = Q ^ 2 / (4 * normSq f.1) + matterT f.1 + matterV p f.1 := rfl
    linarith
  have hN_lb : Q ^ 2 / (4 * E) ≤ normSq f.1 := by
    rw [div_le_iff₀ (by positivity)]
    have := (div_le_iff₀ (by positivity)).mp hq_le
    linarith
  have hT_ub : matterT f.1 ≤ E - mstar p * Q := by linarith
  refine ⟨hNpos, hN_ub, hN_lb, hT_ub, ?_⟩
  rw [flat_shell_integral]
  linarith

theorem flat_density_sq_integrable (p : Parameters) (f : FlatDomain p) :
    Integrable (fun x => density f.1 x ^ 2) :=
  rho2_integrable (flatToQuartic p f) vacuum_safe

theorem flat_density_cube_bound (p : Parameters) (f : FlatDomain p) {B : ℝ}
    (hb : 0 ≤ B) (hN : normSq f.1 ≤ B) (hT : matterT f.1 ≤ B) :
    Integrable (fun x => density f.1 x ^ 3) ∧
    ∫ x, density f.1 x ^ 3 ≤ 8 * (sobBound B ^ 6).toReal := by
  have hre_f : ∫ x, f.1.re.f x ^ 2 ≤ B := by
    have h1 : ∫ x, f.1.re.f x ^ 2 ≤ normSq f.1 := by
      have hi1 : Integrable (fun x => f.1.re.f x ^ 2) :=
        by simpa [Real.norm_eq_abs, sq_abs] using f.1.re.fL2.integrable_sq
      have hi2 : Integrable (fun x => f.1.im.f x ^ 2) :=
        by simpa [Real.norm_eq_abs, sq_abs] using f.1.im.fL2.integrable_sq
      change _ ≤ ∫ x, (f.1.re.f x ^ 2 + f.1.im.f x ^ 2)
      rw [integral_add hi1 hi2]
      exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
    exact h1.trans hN
  have him_f : ∫ x, f.1.im.f x ^ 2 ≤ B := by
    have h1 : ∫ x, f.1.im.f x ^ 2 ≤ normSq f.1 := by
      have hi1 : Integrable (fun x => f.1.re.f x ^ 2) :=
        by simpa [Real.norm_eq_abs, sq_abs] using f.1.re.fL2.integrable_sq
      have hi2 : Integrable (fun x => f.1.im.f x ^ 2) :=
        by simpa [Real.norm_eq_abs, sq_abs] using f.1.im.fL2.integrable_sq
      change _ ≤ ∫ x, (f.1.re.f x ^ 2 + f.1.im.f x ^ 2)
      rw [integral_add hi1 hi2]
      exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
    exact h1.trans hN
  have hre_g : ∀ i : Fin 3, ∫ x, f.1.re.grad i x ^ 2 ≤ B := by
    intro i
    have hi : ∀ j : Fin 3, Integrable (fun x => f.1.re.grad j x ^ 2 + f.1.im.grad j x ^ 2) := fun j =>
      Integrable.add
        (by simpa [Real.norm_eq_abs, sq_abs] using (f.1.re.gradL2 j).integrable_sq)
        (by simpa [Real.norm_eq_abs, sq_abs] using (f.1.im.gradL2 j).integrable_sq)
    have h1 : ∫ x, f.1.re.grad i x ^ 2 ≤
        ∫ x, (f.1.re.grad i x ^ 2 + f.1.im.grad i x ^ 2) := by
      rw [integral_add
        (by simpa [Real.norm_eq_abs, sq_abs] using (f.1.re.gradL2 i).integrable_sq)
        (by simpa [Real.norm_eq_abs, sq_abs] using (f.1.im.gradL2 i).integrable_sq)]
      exact le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)
    have h2 : ∫ x, (f.1.re.grad i x ^ 2 + f.1.im.grad i x ^ 2) ≤ matterT f.1 := by
      change _ ≤ ∫ x, ∑ j : Fin 3, (f.1.re.grad j x ^ 2 + f.1.im.grad j x ^ 2)
      rw [integral_finsetSum Finset.univ fun j _ => hi j]
      refine Finset.single_le_sum (f := fun j : Fin 3 => ∫ x, (f.1.re.grad j x ^ 2 + f.1.im.grad j x ^ 2))
        (fun j _ => integral_nonneg fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
    exact (h1.trans h2).trans hT
  have him_g : ∀ i : Fin 3, ∫ x, f.1.im.grad i x ^ 2 ≤ B := by
    intro i
    have hi : ∀ j : Fin 3, Integrable (fun x => f.1.re.grad j x ^ 2 + f.1.im.grad j x ^ 2) := fun j =>
      Integrable.add
        (by simpa [Real.norm_eq_abs, sq_abs] using (f.1.re.gradL2 j).integrable_sq)
        (by simpa [Real.norm_eq_abs, sq_abs] using (f.1.im.gradL2 j).integrable_sq)
    have h1 : ∫ x, f.1.im.grad i x ^ 2 ≤
        ∫ x, (f.1.re.grad i x ^ 2 + f.1.im.grad i x ^ 2) := by
      rw [integral_add
        (by simpa [Real.norm_eq_abs, sq_abs] using (f.1.re.gradL2 i).integrable_sq)
        (by simpa [Real.norm_eq_abs, sq_abs] using (f.1.im.gradL2 i).integrable_sq)]
      exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
    have h2 : ∫ x, (f.1.re.grad i x ^ 2 + f.1.im.grad i x ^ 2) ≤ matterT f.1 := by
      change _ ≤ ∫ x, ∑ j : Fin 3, (f.1.re.grad j x ^ 2 + f.1.im.grad j x ^ 2)
      rw [integral_finsetSum Finset.univ fun j _ => hi j]
      refine Finset.single_le_sum (f := fun j : Fin 3 => ∫ x, (f.1.re.grad j x ^ 2 + f.1.im.grad j x ^ 2))
        (fun j _ => integral_nonneg fun x => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
    exact (h1.trans h2).trans hT
  obtain ⟨h6re_int, h6re_le⟩ := realProfile_six f.1.re hb hre_f hre_g
  obtain ⟨h6im_int, h6im_le⟩ := realProfile_six f.1.im hb him_f him_g
  have hsum_int : Integrable (fun x => 4 * (f.1.re.f x ^ 6 + f.1.im.f x ^ 6)) :=
    (h6re_int.add h6im_int).const_mul 4
  have hmeas : AEStronglyMeasurable (fun x => density f.1 x ^ 3) volume :=
    ((f.1.re.fL2.aestronglyMeasurable.pow 2).add (f.1.im.fL2.aestronglyMeasurable.pow 2)).pow 3
  have hpt : ∀ x, density f.1 x ^ 3 ≤ 4 * (f.1.re.f x ^ 6 + f.1.im.f x ^ 6) := by
    intro x
    change (f.1.re.f x ^ 2 + f.1.im.f x ^ 2) ^ 3 ≤ 4 * (f.1.re.f x ^ 6 + f.1.im.f x ^ 6)
    nlinarith [sq_nonneg (f.1.re.f x ^ 2 - f.1.im.f x ^ 2),
      mul_nonneg (sq_nonneg (f.1.re.f x)) (sq_nonneg (f.1.im.f x))]
  have h3_int : Integrable (fun x => density f.1 x ^ 3) :=
    hsum_int.mono_nonneg hmeas (Eventually.of_forall fun x => pow_nonneg (density_nonnegative f.1 x) 3)
      (Eventually.of_forall hpt)
  refine ⟨h3_int, ?_⟩
  have hi := integral_mono h3_int hsum_int hpt
  rw [integral_const_mul, integral_add h6re_int h6im_int] at hi
  linarith

/-! ## 2. Skalierung, strikte Skalierung und strikte Subadditivität -/

def flatGain (p : Parameters) (f : MatterProfile) (x : Space) : ℝ :=
  p.m ^ 2 * density f x - potential p (density f x)

def flatDefect (p : Parameters) (t : ℝ) (f : MatterProfile) (x : Space) : ℝ :=
  t * potential p (density f x) - potential p (t * density f x)

theorem flatGain_nn (p : Parameters) (f : MatterProfile) (x : Space) : 0 ≤ flatGain p f x :=
  sub_nonneg.mpr (concrete_potential_upper p _ (density_nonnegative f x))

theorem flatGain_le_linear (p : Parameters) (f : MatterProfile) (x : Space) :
    flatGain p f x ≤ p.lam * density f x := by
  have hp := concrete_potential_lower p (density f x) (density_nonnegative f x)
  rw [mstar_square] at hp
  unfold flatGain
  linarith

theorem flatGain_integrable (p : Parameters) (f : FlatDomain p) :
    Integrable (flatGain p f.1) := by
  have hd : Integrable (fun x => p.lam * density f.1 x) :=
    Integrable.add
      (by simpa [Real.norm_eq_abs, sq_abs] using f.1.re.fL2.integrable_sq)
      (by simpa [Real.norm_eq_abs, sq_abs] using f.1.im.fL2.integrable_sq) |>.const_mul p.lam
  have hm : AEStronglyMeasurable (flatGain p f.1) volume :=
    (aestronglyMeasurable_const.mul f.2.2.1.aestronglyMeasurable).sub
      f.2.2.2.2.aestronglyMeasurable
  exact hd.mono_nonneg hm (Eventually.of_forall (flatGain_nn p f.1))
    (Eventually.of_forall (flatGain_le_linear p f.1))

theorem flatGain_lower (p : Parameters) (Q : ℝ) (f : FlatDomain p) :
    p.m * Q ≤ flatFunctional p Q f + ∫ x, flatGain p f.1 x := by
  have hN : 0 < normSq f.1 := f.2.1
  have hV : p.m ^ 2 * normSq f.1 = matterV p f.1 + ∫ x, flatGain p f.1 x := by
    rw [normSq, matterV, ← integral_const_mul, ← integral_add f.2.2.2.2 (flatGain_integrable p f)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    unfold flatGain
    ring
  have ham : p.m * Q ≤ Q ^ 2 / (4 * normSq f.1) + p.m ^ 2 * normSq f.1 := by
    have hsq : 0 ≤ (Q / (2 * Real.sqrt (normSq f.1)) - p.m * Real.sqrt (normSq f.1)) ^ 2 :=
      sq_nonneg _
    have hns : (Real.sqrt (normSq f.1)) ^ 2 = normSq f.1 := Real.sq_sqrt hN.le
    have hsr : 0 < Real.sqrt (normSq f.1) := Real.sqrt_pos.mpr hN
    have hexp : Q ^ 2 / (4 * normSq f.1) + p.m ^ 2 * normSq f.1 - p.m * Q =
        (Q / (2 * Real.sqrt (normSq f.1)) - p.m * Real.sqrt (normSq f.1)) ^ 2 := by
      field_simp [hN.ne', hsr.ne']
      rw [hns]
      ring
    linarith
  have hT : 0 ≤ matterT f.1 := matterT_nonnegative f.1
  have heq : flatFunctional p Q f = Q ^ 2 / (4 * normSq f.1) + matterT f.1 + matterV p f.1 := rfl
  linarith

theorem logGain_le_sq {u : ℝ} (hu : 0 ≤ u) : logGain u ≤ u ^ 2 / 2 := by
  unfold logGain
  have h1 : Real.log (1 + u) ≥ u - u ^ 2 / 2 := by
    have hd : ∀ t ∈ Icc 0 u, HasDerivAt (fun x => Real.log (1 + x) - (x - x ^ 2 / 2))
        (1 / (1 + t) - (1 - t)) t := by
      intro t ht
      have hpos : 0 < 1 + t := by linarith [ht.1]
      have hL : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
        simpa using ((hasDerivAt_id t).const_add 1).log hpos.ne'
      have hR : HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - t) t :=
        ((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2)).congr_deriv
          (by simp only [id_eq]; ring)
      exact hL.sub hR
    have hmono : MonotoneOn (fun x => Real.log (1 + x) - (x - x ^ 2 / 2)) (Icc 0 u) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
      · exact ContinuousOn.sub
          (Real.continuousOn_log.comp (continuousOn_const.add continuousOn_id)
            fun t ht => ne_of_gt (by linarith [ht.1]))
          (continuousOn_id.sub ((continuousOn_id.pow 2).div_const 2))
      · intro t ht
        exact (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt
      · intro t ht
        have hmem := interior_subset ht
        rw [(hd t hmem).deriv]
        have hpos : 0 < 1 + t := by linarith [hmem.1]
        rw [sub_nonneg, le_div_iff₀ hpos]
        nlinarith [hmem.1]
    have h0 := hmono (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
    simp only [add_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, sub_zero] at h0
    linarith
  linarith

theorem flatGain_le_sq (p : Parameters) (f : MatterProfile) (x : Space) :
    flatGain p f x ≤ (p.lam * p.b / 2) * density f x ^ 2 := by
  have hr : 0 ≤ density f x := density_nonnegative f x
  have hb : 0 < p.b := p.bPos
  have hl : 0 < p.lam := p.lamPos
  have hg : flatGain p f x = p.lam / p.b * logGain (p.b * density f x) := by
    unfold flatGain potential SSZPaper.saturatingPotential logGain
    field_simp [hb.ne']
    ring
  rw [hg]
  have h1 := mul_le_mul_of_nonneg_left (logGain_le_sq (mul_nonneg hb.le hr)) (div_nonneg hl.le hb.le)
  refine h1.trans_eq ?_
  field_simp [hb.ne']

theorem flatDefect_nn (p : Parameters) {t : ℝ} (ht : 1 < t) (f : MatterProfile) (x : Space) :
    0 ≤ flatDefect p t f x :=
  sub_nonneg.mpr (potential_scale_le p ht (density_nonnegative f x))

def scaleFlat (p : Parameters) {t : ℝ} (ht : 1 < t) (f : FlatDomain p) : FlatDomain p :=
  ⟨scaleMatter t f.1, (scale_admissible p ht (flatToQuartic p f)).1.1⟩

theorem flatDefect_integrable (p : Parameters) {t : ℝ} (ht : 1 < t) (f : FlatDomain p) :
    Integrable (flatDefect p t f.1) := by
  have h1 : Integrable (fun x => t * potential p (density f.1 x)) :=
    f.2.2.2.2.const_mul t
  have h2 : Integrable (fun x => potential p (t * density f.1 x)) := by
    have hs := (scaleFlat p ht f).2.2.2.2
    simpa [scaleFlat, scale_density (by linarith : 0 ≤ t) f.1] using hs
  exact h1.sub h2

theorem flat_scale_eq (p : Parameters) {Q t : ℝ} (ht : 1 < t) (f : FlatDomain p) :
    flatFunctional p (t * Q) (scaleFlat p ht f) =
      t * flatFunctional p Q f - ∫ x, flatDefect p t f.1 x := by
  have ht0 : 0 ≤ t := by linarith
  have hN : normSq (scaleMatter t f.1) = t * normSq f.1 := by
    simp only [normSq, scale_density ht0 f.1, integral_const_mul]
  have hT : matterT (scaleMatter t f.1) = t * matterT f.1 := by
    simp only [matterT, scale_gradient ht0 f.1, integral_const_mul]
  have hV : matterV p (scaleMatter t f.1) = t * matterV p f.1 - ∫ x, flatDefect p t f.1 x := by
    have h1 : Integrable (fun x => t * potential p (density f.1 x)) := f.2.2.2.2.const_mul t
    have h2 : Integrable (fun x => potential p (t * density f.1 x)) := by
      simpa [scaleFlat, scale_density ht0 f.1] using (scaleFlat p ht f).2.2.2.2
    unfold matterV flatDefect
    simp only [scale_density ht0 f.1]
    rw [integral_sub h1 h2, integral_const_mul]
    ring
  have hNpos : normSq f.1 ≠ 0 := f.2.1.ne'
  have htne : t ≠ 0 := by linarith
  change (t * Q) ^ 2 / (4 * normSq (scaleMatter t f.1)) + matterT (scaleMatter t f.1) +
      matterV p (scaleMatter t f.1) =
    t * (Q ^ 2 / (4 * normSq f.1) + matterT f.1 + matterV p f.1) - ∫ x, flatDefect p t f.1 x
  rw [hN, hT, hV]
  field_simp [hNpos, htne]
  ring

theorem flat_scale_le (p : Parameters) {Q t : ℝ} (ht : 1 < t) (f : FlatDomain p) :
    flatFunctional p (t * Q) (scaleFlat p ht f) ≤ t * flatFunctional p Q f := by
  rw [flat_scale_eq p ht f]
  exact sub_le_self _ (integral_nonneg (flatDefect_nn p ht f.1))

theorem flat_strict_scaling_of_gap (p : Parameters) {Q t δ : ℝ} (hQ : 0 < Q) (ht : 1 < t)
    (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ f : FlatDomain p, flatFunctional p Q f ≤ p.m * Q - δ →
      flatFunctional p (t * Q) (scaleFlat p ht f) ≤ t * flatFunctional p Q f - c := by
  have hm_pos : 0 < p.m := p.mPos
  have hl_pos : 0 < p.lam := p.lamPos
  let B := max (p.m * Q / (mstar p) ^ 2) (p.m * Q - mstar p * Q)
  have hB : 0 ≤ B := le_max_of_le_left (div_nonneg (mul_nonneg hm_pos.le hQ.le) (sq_nonneg _))
  let M3 := max 1 (8 * (sobBound B ^ 6).toReal)
  have hM3_pos : 0 < M3 := by positivity
  let R := Real.sqrt (2 * p.lam * M3 / δ)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos (by norm_num) hl_pos) hM3_pos) hδ)
  have hR2 : R ^ 2 = 2 * p.lam * M3 / δ :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hl_pos.le) hM3_pos.le) hδ.le)
  have hcoeff_pos : 0 < coeff p t R := by unfold coeff; have := p.bPos; positivity
  refine ⟨δ / (2 * coeff p t R), div_pos hδ (mul_pos (by norm_num) hcoeff_pos), fun f hf => ?_⟩
  have hE : flatFunctional p Q f ≤ p.m * Q := by linarith
  obtain ⟨_, hN_ub, _, hT_ub, _⟩ := flat_bounds_of_le p hQ f hE
  have hNB : normSq f.1 ≤ B := hN_ub.trans (le_max_left _ _)
  have hTB : matterT f.1 ≤ B := hT_ub.trans (le_max_right _ _)
  obtain ⟨h3_int, h3_le⟩ := flat_density_cube_bound p f hB hNB hTB
  have hgain_lb : δ ≤ ∫ x, flatGain p f.1 x := by
    have := flatGain_lower p Q f
    linarith
  have hpt : ∀ x, flatGain p f.1 x ≤
      coeff p t R * flatDefect p t f.1 x + p.lam / R ^ 2 * density f.1 x ^ 3 := by
    intro x
    let r := density f.1 x
    have hr : 0 ≤ r := density_nonnegative f.1 x
    have hb := p.bPos
    have hl := p.lamPos
    by_cases h : r ≤ R
    · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (pow_nonneg hr 3))
      have hg : flatGain p f.1 x = p.lam / p.b * logGain (p.b * r) := by
        unfold flatGain potential SSZPaper.saturatingPotential logGain
        dsimp only [r]
        field_simp [hb.ne']
        ring
      have hd_eq : flatDefect p t f.1 x = p.lam / p.b * logDefect t (p.b * r) := by
        unfold flatDefect potential SSZPaper.saturatingPotential logDefect
        dsimp only [r]
        field_simp [hb.ne']
        ring
      have hc : logGain (p.b * r) ≤ coeff p t R * logDefect t (p.b * r) := by
        rw [coeff, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
        exact logGain_le_defect ht (by positivity) (mul_le_mul_of_nonneg_left h hb.le)
      rw [hg, hd_eq]
      convert mul_le_mul_of_nonneg_left hc (div_nonneg hl.le hb.le) using 1
      ring
    · refine le_add_of_nonneg_of_le
        (mul_nonneg (by unfold coeff; positivity) (flatDefect_nn p ht f.1 x)) ?_
      have hgl := flatGain_le_linear p f.1 x
      have hr_gt : R ≤ r := le_of_not_ge h
      rw [div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hR_pos)]
      nlinarith [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR_pos.le hr_gt 2)
        (mul_nonneg hl.le hr)]
  have hi_def := (flatDefect_integrable p ht f).const_mul (coeff p t R)
  have hi_cub := h3_int.const_mul (p.lam / R ^ 2)
  have hint := integral_mono (flatGain_integrable p f) (hi_def.add hi_cub) hpt
  simp only [Pi.add_apply, integral_add hi_def hi_cub, integral_const_mul] at hint
  have hcub_half : p.lam / R ^ 2 * ∫ x, density f.1 x ^ 3 ≤ δ / 2 := by
    have h3M : ∫ x, density f.1 x ^ 3 ≤ M3 := h3_le.trans (le_max_right _ _)
    calc p.lam / R ^ 2 * ∫ x, density f.1 x ^ 3
        ≤ p.lam / R ^ 2 * M3 := mul_le_mul_of_nonneg_left h3M (div_nonneg hl_pos.le (sq_nonneg _))
      _ = δ / 2 := by rw [hR2]; field_simp [hl_pos.ne', hM3_pos.ne', hδ.ne']
  have hcoeff_pos : 0 < coeff p t R := by unfold coeff; have := p.bPos; positivity
  have hdef_lb : δ / (2 * coeff p t R) ≤ ∫ x, flatDefect p t f.1 x := by
    rw [div_le_iff₀ (mul_pos (by norm_num) hcoeff_pos)]
    linarith
  rw [flat_scale_eq p ht f]
  linarith

noncomputable def flatInfimum (p : Parameters) (Q : ℝ) : ℝ :=
  if _h : 0 < Q then
    Classical.choose (flat_infimum_lower p Q (flat_nonempty p))
  else 0

theorem flatInfimum_witness (p : Parameters) {Q : ℝ} (hQ : 0 < Q) :
    SSZPaper.InfimumWitness (flatFunctional p Q) (flatInfimum p Q) := by
  unfold flatInfimum
  split_ifs
  exact (Classical.choose_spec (flat_infimum_lower p Q (flat_nonempty p))).2

theorem flatInfimum_eq_of_witness (p : Parameters) {Q e : ℝ} (hQ : 0 < Q)
    (he : SSZPaper.InfimumWitness (flatFunctional p Q) e) :
    e = flatInfimum p Q := by
  have hw := flatInfimum_witness p hQ
  refine le_antisymm ?_ ?_
  · exact le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨f, hf⟩ := hw.2 ε hε
      linarith [he.1 f]
  · exact le_of_forall_pos_le_add fun ε hε => by
      obtain ⟨f, hf⟩ := he.2 ε hε
      linarith [hw.1 f]

theorem scaleMatter_flatAdmissible (p : Parameters) {t : ℝ} (ht : 0 < t) (f : FlatDomain p) :
    FlatAdmissible p (scaleMatter t f.1) := by
  have hN : 0 < normSq (scaleMatter t f.1) := by
    rw [normSq, scale_density ht.le f.1, integral_const_mul]
    exact mul_pos ht f.2.1
  have hd : Integrable (density (scaleMatter t f.1)) := by
    rw [scale_density ht.le f.1]
    exact Integrable.add
      (by simpa [Real.norm_eq_abs, sq_abs] using f.1.re.fL2.integrable_sq)
      (by simpa [Real.norm_eq_abs, sq_abs] using f.1.im.fL2.integrable_sq) |>.const_mul t
  have hm : Integrable (matterGradientSq (scaleMatter t f.1)) := by
    rw [scale_gradient ht.le f.1]
    exact (integrable_finsetSum Finset.univ fun i _ =>
      Integrable.add
        (by simpa [Real.norm_eq_abs, sq_abs] using (f.1.re.gradL2 i).integrable_sq)
        (by simpa [Real.norm_eq_abs, sq_abs] using (f.1.im.gradL2 i).integrable_sq)).const_mul t
  have hV : Integrable (fun x => potential p (density (scaleMatter t f.1) x)) :=
    (hd.const_mul (p.m ^ 2)).mono_nonneg (potential_meas p _)
      (Eventually.of_forall fun x => concrete_potential_nonnegative p _ (density_nonnegative _ x))
      (Eventually.of_forall fun x => concrete_potential_upper p _ (density_nonnegative _ x))
  exact ⟨hN, hd, hm, hV⟩

theorem flatInfimum_le_mQ (p : Parameters) {Q : ℝ} (hQ : 0 < Q) :
    flatInfimum p Q ≤ p.m * Q := by
  have hw := flatInfimum_witness p hQ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  let D := kollapsDaten
  let I := ∫ x, D.h x ^ 2
  let T := ∫ x, gradSq D.h x
  have hI : 0 < I := integral_square_pos D.hSmooth.continuous D.hSupp D.hEins
  have hT : 0 ≤ T := integral_nonneg (gradSq_nonneg _)
  let R := max 1 (Q * T / (p.m * I * ε))
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let N := Q / (2 * p.m)
  have hm := p.mPos
  have hN : 0 < N := by positivity
  let t := N / (R ^ 3 * I)
  have ht : 0 < t := by positivity
  let hf0 : FlatDomain p := ⟨kollapsMatter D R hR, (kollaps_admissible p D hR 0).1⟩
  let f : FlatDomain p := ⟨scaleMatter t hf0.1, scaleMatter_flatAdmissible p ht hf0⟩
  have hNf : normSq f.1 = N := by
    rw [normSq, scale_density ht.le hf0.1, integral_const_mul, ← normSq]
    change t * normSq (kollapsMatter D R hR) = N
    rw [kollapsMatter_normSq D hR]
    dsimp only [t, I]
    field_simp [hI.ne']
    rw [div_self hI.ne']
  have hTf : matterT f.1 = N * T / (R ^ 2 * I) := by
    rw [matterT, scale_gradient ht.le hf0.1, integral_const_mul, ← matterT]
    change t * matterT (kollapsMatter D R hR) = N * T / (R ^ 2 * I)
    rw [kollapsMatter_matterT D hR]
    dsimp only [t, I, T]
    field_simp [hI.ne']
  have hVf : matterV p f.1 ≤ p.m ^ 2 * N := by
    rw [← hNf, normSq, matterV, ← integral_const_mul]
    exact integral_mono f.2.2.2.2 (f.2.2.1.const_mul _) fun x =>
      concrete_potential_upper p _ (density_nonnegative _ x)
  have hTf_lt : matterT f.1 < ε := by
    rw [hTf]
    have hR_ge : Q * T / (p.m * I * ε) ≤ R := le_max_right _ _
    have h1 : N * T / (R ^ 2 * I) ≤ (Q * T / (2 * p.m * I)) / R := by
      have : R ≤ R ^ 2 := le_self_pow₀ (le_max_left _ _) (by decide)
      calc N * T / (R ^ 2 * I)
          = (Q * T / (2 * p.m * I)) / R ^ 2 := by dsimp only [N]; ring
        _ ≤ (Q * T / (2 * p.m * I)) / R :=
            div_le_div_of_nonneg_left (by positivity) hR this
    have h2 : (Q * T / (2 * p.m * I)) / R ≤ ε / 2 := by
      rw [div_le_iff₀ hR, div_le_iff₀ (by positivity)]
      have h3 := (div_le_iff₀ (by positivity : 0 < p.m * I * ε)).mp hR_ge
      nlinarith
    linarith
  have hE_lt : flatFunctional p Q f < p.m * Q + ε := by
    have heq : flatFunctional p Q f = Q ^ 2 / (4 * normSq f.1) + matterT f.1 + matterV p f.1 := rfl
    rw [heq, hNf]
    have hbal : Q ^ 2 / (4 * N) + p.m ^ 2 * N = p.m * Q := by
      dsimp only [N]; field_simp [hm.ne']; ring
    linarith
  exact (hw.1 f).trans hE_lt.le

/-! ## 3. Strikte Skalierung, strikte Subadditivität und Nichtverschwinden -/

theorem flatInfimum_scale_le (p : Parameters) {Q t : ℝ} (hQ : 0 < Q) (ht : 1 ≤ t) :
    flatInfimum p (t * Q) ≤ t * flatInfimum p Q := by
  rcases eq_or_lt_of_le ht with rfl | ht_gt
  · simp
  have hwt := flatInfimum_witness p (mul_pos (by linarith) hQ)
  have hw := flatInfimum_witness p hQ
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨f, hf⟩ := hw.2 (ε / t) (div_pos hε (by linarith))
  have h1 := hwt.1 (scaleFlat p ht_gt f)
  have h2 := flat_scale_le p (Q := Q) ht_gt f
  have h3 : t * flatFunctional p Q f ≤ t * (flatInfimum p Q + ε / t) :=
    mul_le_mul_of_nonneg_left hf.le (by linarith)
  have h4 : t * (flatInfimum p Q + ε / t) = t * flatInfimum p Q + ε := by
    field_simp [(by linarith : t ≠ 0)]
  linarith

theorem flatInfimum_strict_scaling (p : Parameters) {Q t : ℝ} (hQ : 0 < Q) (ht : 1 < t)
    (hlt : flatInfimum p Q < p.m * Q) :
    flatInfimum p (t * Q) < t * flatInfimum p Q := by
  let δ := (p.m * Q - flatInfimum p Q) / 2
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨c, hc, hsc⟩ := flat_strict_scaling_of_gap p hQ ht hδ
  have hw := flatInfimum_witness p hQ
  let ε := min δ (c / (2 * t))
  have hε : 0 < ε := lt_min hδ (div_pos hc (by linarith))
  obtain ⟨f, hf⟩ := hw.2 ε hε
  have hf_gap : flatFunctional p Q f ≤ p.m * Q - δ := by
    have hεd : ε ≤ δ := min_le_left _ _
    have hd_eq : flatInfimum p Q + δ = p.m * Q - δ := by dsimp only [δ]; ring
    linarith
  have hwt := flatInfimum_witness p (mul_pos (by linarith : 0 < t) hQ)
  have h1 := hwt.1 (scaleFlat p ht f)
  have h2 := hsc f hf_gap
  have h3 : t * flatFunctional p Q f < t * flatInfimum p Q + c / 2 := by
    have hεc : ε ≤ c / (2 * t) := min_le_right _ _
    have hlt' : flatFunctional p Q f < flatInfimum p Q + c / (2 * t) := lt_of_lt_of_le hf (by linarith)
    have hmul := mul_lt_mul_of_pos_left hlt' (by linarith : 0 < t)
    have heq : t * (flatInfimum p Q + c / (2 * t)) = t * flatInfimum p Q + c / 2 := by
      field_simp [(by linarith : t ≠ 0)]
    linarith
  linarith

theorem flatInfimum_strict_subadditivity (p : Parameters) {q P : ℝ} (hq : 0 < q) (hP : 0 < P)
    (hlt : flatInfimum p (q + P) < p.m * (q + P)) :
    flatInfimum p (q + P) < flatInfimum p q + flatInfimum p P := by
  suffices h : ∀ a b : ℝ, 0 < a → 0 < b → a ≤ b → flatInfimum p (a + b) < p.m * (a + b) →
      flatInfimum p (a + b) < flatInfimum p a + flatInfimum p b by
    rcases le_total q P with hle | hle
    · exact h q P hq hP hle hlt
    · rw [add_comm q P] at hlt ⊢
      rw [add_comm (flatInfimum p q) (flatInfimum p P)]
      exact h P q hP hq hle hlt
  intro a b ha hb hab hlt_ab
  have hwa : flatInfimum p a ≤ p.m * a := flatInfimum_le_mQ p ha
  have hwb : flatInfimum p b ≤ p.m * b := flatInfimum_le_mQ p hb
  by_cases hb_eq : flatInfimum p b = p.m * b
  · have ha_eq : flatInfimum p a = p.m * a := by
      by_contra hne
      have ha_lt : flatInfimum p a < p.m * a := lt_of_le_of_ne hwa hne
      have hsc := flatInfimum_scale_le p ha (show 1 ≤ b / a by rw [one_le_div ha]; exact hab)
      rw [div_mul_cancel₀ _ ha.ne'] at hsc
      have hmul : (b / a) * flatInfimum p a < (b / a) * (p.m * a) :=
        mul_lt_mul_of_pos_left ha_lt (div_pos hb ha)
      have heq : (b / a) * (p.m * a) = p.m * b := by field_simp [ha.ne']
      linarith
    rw [ha_eq, hb_eq]
    linarith
  · have hb_lt : flatInfimum p b < p.m * b := lt_of_le_of_ne hwb hb_eq
    have ht : 1 < (a + b) / b := by rw [one_lt_div hb]; linarith
    have hsc1 := flatInfimum_strict_scaling p hb ht hb_lt
    rw [div_mul_cancel₀ _ hb.ne'] at hsc1
    have hsc2 := flatInfimum_scale_le p ha (show 1 ≤ b / a by rw [one_le_div ha]; exact hab)
    rw [div_mul_cancel₀ _ ha.ne'] at hsc2
    have hba : (a / b) * flatInfimum p b ≤ flatInfimum p a := by
      have h1 := mul_le_mul_of_nonneg_left hsc2 (div_nonneg ha.le hb.le)
      have heq1 : (a / b) * ((b / a) * flatInfimum p a) = flatInfimum p a := by
        field_simp [ha.ne', hb.ne']
      linarith
    have heq2 : (a + b) / b * flatInfimum p b = flatInfimum p b + (a / b) * flatInfimum p b := by
      field_simp [hb.ne']; ring
    linarith

theorem flatInfimum_continuous_at (p : Parameters) {q : ℝ} (hq : 0 < q) :
    ∀ ε > 0, ∃ δ > 0, ∀ q' : ℝ, 0 < q' → |q' - q| < δ →
      |flatInfimum p q' - flatInfimum p q| < ε := by
  intro ε hε
  let E' := p.m * (q + 1) + 1
  have hE' : 0 < E' := by unfold E'; have := p.mPos; positivity
  let cN := (q / 2) ^ 2 / (4 * E')
  have hcN : 0 < cN := by positivity
  let M := (2 * q + 1) / (4 * cN)
  have hM : 0 < M := by positivity
  let δ := min (min (q / 2) 1) (ε / (4 * M))
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, fun q' hq' hdist => ?_⟩
  have hq'_le : q' ≤ q + 1 := by
    have := (abs_lt.mp hdist).2
    have : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    linarith
  have hq'_ge : q / 2 ≤ q' := by
    have := (abs_lt.mp hdist).1
    have : δ ≤ q / 2 := (min_le_left _ _).trans (min_le_left _ _)
    linarith
  have habs : |q' ^ 2 - q ^ 2| ≤ (2 * q + 1) * |q' - q| := by
    rw [show q' ^ 2 - q ^ 2 = (q' + q) * (q' - q) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg (by positivity)]; linarith) (abs_nonneg _)
  have hMdist : M * |q' - q| < ε / 4 := by
    have hδM : δ ≤ ε / (4 * M) := min_le_right _ _
    calc M * |q' - q| < M * δ := mul_lt_mul_of_pos_left hdist hM
      _ ≤ M * (ε / (4 * M)) := mul_le_mul_of_nonneg_left hδM hM.le
      _ = ε / 4 := by field_simp [hM.ne']
  have hbound : ∀ (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (_h1 : a ≤ q + 1) (h2 : q / 2 ≤ a)
      (_hba : |b ^ 2 - a ^ 2| = |q' ^ 2 - q ^ 2|),
      flatInfimum p b ≤ flatInfimum p a + ε / 2 := by
    intro a b ha hb ha1 ha2 hba
    obtain ⟨f, hf⟩ := (flatInfimum_witness p ha).2 (min 1 (ε / 4)) (lt_min zero_lt_one (by linarith))
    have hfE : flatFunctional p a f ≤ E' := by
      have hinf := flatInfimum_le_mQ p ha
      have hm_le : p.m * a ≤ p.m * (q + 1) := mul_le_mul_of_nonneg_left ha1 p.mPos.le
      unfold E'
      linarith [min_le_left (1 : ℝ) (ε / 4)]
    have hNa : cN ≤ normSq f.1 := by
      have hlb := (flat_bounds_of_le p ha f hfE).2.2.1
      have hq2 : (q / 2) ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (by positivity) ha2 2
      exact (div_le_div_of_nonneg_right hq2 (by positivity)).trans hlb
    have hdiff : flatFunctional p b f - flatFunctional p a f =
        (b ^ 2 - a ^ 2) / (4 * normSq f.1) := by
      change (b ^ 2 / (4 * normSq f.1) + matterT f.1 + matterV p f.1) -
          (a ^ 2 / (4 * normSq f.1) + matterT f.1 + matterV p f.1) = _
      ring
    have hle : (b ^ 2 - a ^ 2) / (4 * normSq f.1) ≤ |b ^ 2 - a ^ 2| / (4 * cN) :=
      (div_le_div_of_nonneg_right (le_abs_self _) (by linarith [f.2.1])).trans
        (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos (by norm_num) hcN) (by linarith))
    have hle' : |b ^ 2 - a ^ 2| / (4 * cN) ≤ M * |q' - q| := by
      rw [hba]
      calc |q' ^ 2 - q ^ 2| / (4 * cN)
          ≤ ((2 * q + 1) * |q' - q|) / (4 * cN) := div_le_div_of_nonneg_right habs (by linarith [hcN])
        _ = M * |q' - q| := by unfold M; ring
    have hmin_e : flatFunctional p a f < flatInfimum p a + ε / 4 :=
      lt_of_lt_of_le hf (by linarith [min_le_right (1 : ℝ) (ε / 4)])
    have hwb := (flatInfimum_witness p hb).1 f
    linarith [hdiff, hle, hle', hMdist, hmin_e, hwb]
  have h1 := hbound q q' hq hq' (by linarith) (by linarith) rfl
  have h2 := hbound q' q hq' hq hq'_le hq'_ge (abs_sub_comm _ _)
  rw [abs_lt]; constructor <;> linarith

theorem flat_minimizing_local_mass (p : Parameters) {Q e : ℝ} (hQ : 0 < Q) (he : e < p.m * Q)
    (seq : ℕ → FlatDomain p) (hmin : MinimizingSequence (flatFunctional p Q) e seq) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∃ a : Space,
      c ≤ ∫ x in EuBall a 2, density (seq n).1 x := by
  let δ := (p.m * Q - e) / 2
  have hδ : 0 < δ := by unfold δ; linarith
  have hev : ∀ᶠ n in atTop, flatFunctional p Q (seq n) ≤ p.m * Q - δ := by
    have ht := hmin.2.eventually (eventually_lt_nhds (by unfold δ; linarith : e < p.m * Q - δ))
    exact ht.mono fun _ hn => hn.le
  let E := p.m * Q
  have hK_bd : ∀ᶠ n in atTop,
      ∫ x, shellData (flatToQuartic p (seq n)) x ≤ E / (mstar p) ^ 2 + (E - mstar p * Q) := by
    filter_upwards [hev] with n hn
    exact (flat_bounds_of_le p hQ (seq n) (hn.trans (by linarith))).2.2.2.2
  let K := max 0 (E / (mstar p) ^ 2 + (E - mstar p * Q))
  let δ2 := 2 * δ / (p.lam * p.b)
  have hδ2 : 0 < δ2 := div_pos (by linarith) (mul_pos p.lamPos p.bPos)
  obtain ⟨c, hc, hloc⟩ := local_mass_of_density_gap p K hδ2
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev, hK_bd] with n hn hKn
  have hgain : δ ≤ ∫ x, flatGain p (seq n).1 x := by
    have := flatGain_lower p Q (seq n)
    linarith
  have hsq_le : ∫ x, flatGain p (seq n).1 x ≤
      (p.lam * p.b / 2) * ∫ x, density (seq n).1 x ^ 2 := by
    have hi2 := (flat_density_sq_integrable p (seq n)).const_mul (p.lam * p.b / 2)
    rw [← integral_const_mul]
    exact integral_mono (flatGain_integrable p (seq n)) hi2 (flatGain_le_sq p (seq n).1)
  have hrho2 : δ2 ≤ ∫ x, rho2 (flatToQuartic p (seq n)) x := by
    change δ2 ≤ ∫ x, density (seq n).1 x ^ 2
    rw [show δ2 = 2 * δ / (p.lam * p.b) from rfl, div_le_iff₀ (mul_pos p.lamPos p.bPos)]
    linarith
  exact hloc (flatToQuartic p (seq n)) (flat_shell_integrable p (seq n))
    (hKn.trans (le_max_right _ _)) (flat_density_sq_integrable p (seq n)) hrho2

/-! ## 4. Dichotomieausschluss und gemeinsame Tightness modulo Translationen -/

theorem localPart_flatToQuartic (p : Parameters) (f : FlatDomain p) :
    localPart p (flatToQuartic p f) = matterT f.1 + matterV p f.1 := by
  unfold localPart
  change matterT f.1 + weightedV p f.1 vacuum + W2 p vacuum + W4 p vacuum = matterT f.1 + matterV p f.1
  rw [vacuum_weighted_potential, (vacuum_field_energy p).1, (vacuum_field_energy p).2]
  ring

theorem massJ_flatToQuartic (p : Parameters) (f : FlatDomain p) :
    massJ (flatToQuartic p f) = normSq f.1 := by
  unfold massJ
  exact vacuum_weighted_norm f.1

theorem localPart_localize_flat (p : Parameters) (f : FlatDomain p) (m : Mask)
    (h : Ready (flatToQuartic p f) m) :
    let fm : FlatDomain p := ⟨(localize (flatToQuartic p f) m h).1.1,
      (localize (flatToQuartic p f) m h).2.1.1⟩
    localPart p (localize (flatToQuartic p f) m h) = matterT fm.1 + matterV p fm.1 ∧
    massJ (localize (flatToQuartic p f) m h) = normSq fm.1 ∧
    (∀ q : ℝ, 0 < q → q ^ 2 / (4 * massJ (localize (flatToQuartic p f) m h)) +
      localPart p (localize (flatToQuartic p f) m h) = flatFunctional p q fm) := by
  intro fm
  have hy0 : ∀ x, (localize (flatToQuartic p f) m h).1.2.y x = 0 := fun x => by
    simp [localize, maskedField, flatToQuartic, vacuum]
  have hgy0 : ∀ i x, (localize (flatToQuartic p f) m h).1.2.grad i x = 0 := fun i x => by
    simp [localize, maskedField, flatToQuartic, vacuum]
  have hW2 : W2 p (localize (flatToQuartic p f) m h).1.2 = 0 := by
    simp [W2, fieldGradientSq, hgy0]
  have hW4 : W4 p (localize (flatToQuartic p f) m h).1.2 = 0 := by
    simp [W4, fieldGradientSq, hgy0]
  have hJ : massJ (localize (flatToQuartic p f) m h) = normSq fm.1 := by
    unfold massJ weightedNorm normSq
    simp [hy0]; rfl
  have hV : weightedV p (localize (flatToQuartic p f) m h).1.1
      (localize (flatToQuartic p f) m h).1.2 = matterV p fm.1 := by
    unfold weightedV matterV
    simp [hy0]; rfl
  have hloc : localPart p (localize (flatToQuartic p f) m h) = matterT fm.1 + matterV p fm.1 := by
    unfold localPart
    rw [hV, hW2, hW4]
    ring
  refine ⟨hloc, hJ, fun q _ => ?_⟩
  rw [hloc, hJ]
  change q ^ 2 / (4 * normSq fm.1) + (matterT fm.1 + matterV p fm.1) =
    q ^ 2 / (4 * normSq fm.1) + matterT fm.1 + matterV p fm.1
  ring

theorem flat_no_mask_split (p : Parameters) {Q e : ℝ} (hQ : 0 < Q) (he : e < p.m * Q)
    (seq : ℕ → FlatDomain p) (hmin : MinimizingSequence (flatFunctional p Q) e seq)
    (m k : ℕ → Mask) (α β : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (hm : Tendsto (fun n => maskJ (m n) (flatToQuartic p (seq n))) atTop (𝓝 α))
    (hk : Tendsto (fun n => maskJ (k n) (flatToQuartic p (seq n))) atTop (𝓝 β))
    (S : ℕ → Set Space) (r : ℕ → ℝ) (B : ℝ) (hB : 0 < B)
    (hd : Tendsto (fun n => ∫ x in S n, shellData (flatToQuartic p (seq n)) x) atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, MeasurableSet (S n) ∧ volume (S n) ≠ ⊤ ∧ 0 ≤ r n ∧ r n ≤ 1 ∧
      volume.real (S n) * (r n) ^ 3 ≤ B ∧ MaskPair (m n) (k n) (S n) (r n)) : False := by
  classical
  let s (n : ℕ) := flatToQuartic p (seq n)
  have he_eq : e = flatInfimum p Q := flatInfimum_eq_of_witness p hQ hmin.1
  have hE_ev : ∀ᶠ n in atTop, flatFunctional p Q (seq n) ≤ p.m * Q := by
    have ht := hmin.2.eventually (eventually_lt_nhds he)
    exact ht.mono fun _ hn => hn.le
  have hready : ∀ᶠ n in atTop, Ready (s n) (m n) ∧ Ready (s n) (k n) := by
    filter_upwards [hm.eventually (lt_mem_nhds hα), hk.eventually (lt_mem_nhds hβ)] with n h1 h2
    have hfg : Integrable (fun x => fieldGradientSq (s n).1.2 x ^ 2) := by
      simp [s, flatToQuartic, fieldGradientSq, vacuum]
    exact ⟨⟨vacuum_safe, hfg, h1⟩, ⟨vacuum_safe, hfg, h2⟩⟩
  let L (w : ℕ → Mask) (n : ℕ) := if h : Ready (s n) (w n) then localize (s n) (w n) h else s n
  let w (n : ℕ) := shellError (s n) (S n) (r n)
  have hw_int : ∀ᶠ n in atTop, Integrable (w n) := by
    filter_upwards [hc] with n hn
    exact shell_control (s n) hn.1 hn.2.1 (flat_shell_integrable p (seq n)).integrableOn
      hn.2.2.1 hn.2.2.2.1 (by norm_num : (0 : ℝ) < 1) |>.1
  have hw_tend : Tendsto (fun n => ∫ x, w n x) atTop (𝓝 0) := by
    apply shell_vanishes s S r hB hd
    filter_upwards [hc] with n hn
    exact ⟨hn.1, hn.2.1, (flat_shell_integrable p (seq n)).integrableOn, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1⟩
  have hcut : ∀ᶠ n in atTop, ShellCut p (s n) (L m n) (L k n) (S n) (r n) := by
    filter_upwards [hready, hc] with n hr hn
    simp only [L, dite_eq_left hr.1, dite_eq_left hr.2]
    exact localize_pair (s n) (m n) (k n) hr.1 hr.2 hn.2.2.2.2.2
  have hsplit : ∀ᶠ n in atTop,
      localPart p (L m n) + localPart p (L k n) ≤ localPart p (s n) + 2 * costFactor p * (∫ x, w n x) ∧
      |massJ (L m n) + massJ (L k n) - massJ (s n)| ≤ 512 * (∫ x, w n x) := by
    filter_upwards [hcut, hc, hw_int] with n hcn hn hwn
    refine split_estimate p (s n) (L m n) (L k n) hn.2.2.2.1 hwn vacuum_safe ?_
    exact shell_transition hcn
  have hJm : Tendsto (fun n => massJ (L m n)) atTop (𝓝 α) := by
    refine hm.congr' ?_
    filter_upwards [hready] with n hr
    simp only [L, dite_eq_left hr.1]; rfl
  have hJk : Tendsto (fun n => massJ (L k n)) atTop (𝓝 β) := by
    refine hk.congr' ?_
    filter_upwards [hready] with n hr
    simp only [L, dite_eq_left hr.2]; rfl
  have hJ_sum_diff : Tendsto (fun n => massJ (L m n) + massJ (L k n) - massJ (s n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    have hh := hw_tend.const_mul 512
    rw [mul_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => abs_nonneg _) (hsplit.mono fun _ hn => hn.2)
  have hJs : Tendsto (fun n => massJ (s n)) atTop (𝓝 (α + β)) := by
    have h1 := (hJm.add hJk).sub hJ_sum_diff
    simpa [sub_sub_cancel] using h1
  let q := Q * α / (α + β)
  have hq_pos : 0 < q := by positivity
  have hQ_q_pos : 0 < Q - q := by
    have : q < Q := by
      dsimp only [q]
      rw [div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  have hsub := flatInfimum_strict_subadditivity p hq_pos hQ_q_pos (by
    rw [add_sub_cancel, ← he_eq]; exact he)
  rw [add_sub_cancel] at hsub
  let δ := (flatInfimum p q + flatInfimum p (Q - q) - e) / 4
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨δq, hδq, hcont_q⟩ := flatInfimum_continuous_at p hq_pos δ hδ
  obtain ⟨δr, hδr, hcont_r⟩ := flatInfimum_continuous_at p hQ_q_pos δ hδ
  let qn (n : ℕ) := Q * massJ (L m n) / (massJ (L m n) + massJ (L k n))
  have hqn_tend : Tendsto qn atTop (𝓝 q) := by
    have hden : Tendsto (fun n => massJ (L m n) + massJ (L k n)) atTop (𝓝 (α + β)) := hJm.add hJk
    exact ((hJm.const_mul Q).div hden (by positivity))
  have hcharge_diff : Tendsto (fun n => Q ^ 2 / (4 * massJ (s n)) -
      (qn n ^ 2 / (4 * massJ (L m n)) + (Q - qn n) ^ 2 / (4 * massJ (L k n)))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => Q ^ 2 / (4 * massJ (s n))) atTop (𝓝 (Q ^ 2 / (4 * (α + β)))) :=
      tendsto_const_nhds.div (hJs.const_mul 4) (by positivity)
    have h2 : Tendsto (fun n => qn n ^ 2 / (4 * massJ (L m n)) +
        (Q - qn n) ^ 2 / (4 * massJ (L k n))) atTop (𝓝 (Q ^ 2 / (4 * (α + β)))) := by
      have heq : ∀ᶠ n in atTop, qn n ^ 2 / (4 * massJ (L m n)) +
          (Q - qn n) ^ 2 / (4 * massJ (L k n)) = Q ^ 2 / (4 * (massJ (L m n) + massJ (L k n))) := by
        filter_upwards [hJm.eventually (lt_mem_nhds hα), hJk.eventually (lt_mem_nhds hβ)] with n ha hb
        dsimp only [qn]
        have hsum_ne : massJ (L m n) + massJ (L k n) ≠ 0 := by linarith
        field_simp [ha.ne', hb.ne', hsum_ne]
        ring
      refine Tendsto.congr' (EventuallyEq.symm heq) ?_
      exact tendsto_const_nhds.div ((hJm.add hJk).const_mul 4) (by positivity)
    simpa using h1.sub h2
  have hcost_tend : Tendsto (fun n => 2 * costFactor p * ∫ x, w n x) atTop (𝓝 0) := by
    simpa using hw_tend.const_mul (2 * costFactor p)
  have hev_all : ∀ᶠ n in atTop,
      0 < massJ (L m n) ∧ 0 < massJ (L k n) ∧
      0 < qn n ∧ 0 < Q - qn n ∧
      |qn n - q| < δq ∧ |(Q - qn n) - (Q - q)| < δr ∧
      flatFunctional p Q (seq n) < e + δ ∧
      2 * costFactor p * ∫ x, w n x < δ / 2 ∧
      |Q ^ 2 / (4 * massJ (s n)) - (qn n ^ 2 / (4 * massJ (L m n)) +
        (Q - qn n) ^ 2 / (4 * massJ (L k n)))| < δ / 2 := by
    refine (hJm.eventually (lt_mem_nhds hα)).and ((hJk.eventually (lt_mem_nhds hβ)).and
      ((hqn_tend.eventually (lt_mem_nhds hq_pos)).and
      (((tendsto_const_nhds.sub hqn_tend).eventually (lt_mem_nhds hQ_q_pos)).and
      ((hqn_tend.eventually (Metric.ball_mem_nhds q hδq)).and
      (((tendsto_const_nhds.sub hqn_tend).eventually (Metric.ball_mem_nhds (Q - q) hδr)).and
      ((hmin.2.eventually (gt_mem_nhds (by linarith : e < e + δ))).and
      ((hcost_tend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < δ / 2))).and
      (hcharge_diff.eventually (Metric.ball_mem_nhds 0 (by linarith : 0 < δ / 2))))))))))
      |>.mono fun n hn => by
        rcases hn with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        rw [Real.dist_eq] at h5 h6
        rw [Real.dist_eq, sub_zero] at h9
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨n, hn, hr, hsp⟩ := (hev_all.and (hready.and hsplit)).exists
  rcases hn with ⟨_, _, hqn_p, hQqn_p, hdq, hdr, hfn, hcw, hcd⟩
  have hL1 := localPart_localize_flat p (seq n) (m n) hr.1
  have hL2 := localPart_localize_flat p (seq n) (k n) hr.2
  simp only [L, dite_eq_left hr.1, dite_eq_left hr.2] at hL1 hL2 hsp hcd ⊢
  have hinf1 : flatInfimum p (qn n) ≤
      (qn n) ^ 2 / (4 * massJ (localize (s n) (m n) hr.1)) +
        localPart p (localize (s n) (m n) hr.1) := by
    rw [hL1.2.2 (qn n) hqn_p]
    exact (flatInfimum_witness p hqn_p).1 _
  have hinf2 : flatInfimum p (Q - qn n) ≤
      (Q - qn n) ^ 2 / (4 * massJ (localize (s n) (k n) hr.2)) +
        localPart p (localize (s n) (k n) hr.2) := by
    rw [hL2.2.2 (Q - qn n) hQqn_p]
    exact (flatInfimum_witness p hQqn_p).1 _
  have hc1 := (abs_lt.mp (hcont_q (qn n) hqn_p hdq)).1
  have hc2 := (abs_lt.mp (hcont_r (Q - qn n) hQqn_p hdr)).1
  have hfn_eq : flatFunctional p Q (seq n) =
      Q ^ 2 / (4 * massJ (s n)) + localPart p (s n) := by
    rw [localPart_flatToQuartic, massJ_flatToQuartic]
    change Q ^ 2 / (4 * normSq (seq n).1) + matterT (seq n).1 + matterV p (seq n).1 =
      Q ^ 2 / (4 * normSq (seq n).1) + (matterT (seq n).1 + matterV p (seq n).1)
    ring
  have hcd_le : -(δ / 2) < Q ^ 2 / (4 * massJ (s n)) - (qn n ^ 2 / (4 * massJ (localize (s n) (m n) hr.1)) +
      (Q - qn n) ^ 2 / (4 * massJ (localize (s n) (k n) hr.2))) := (abs_lt.mp hcd).1
  have hδ_eq : 4 * δ = flatInfimum p q + flatInfimum p (Q - q) - e := by dsimp only [δ]; ring
  have hsum_inf : flatInfimum p (qn n) + flatInfimum p (Q - qn n) ≤
      (qn n ^ 2 / (4 * massJ (localize (s n) (m n) hr.1)) +
        (Q - qn n) ^ 2 / (4 * massJ (localize (s n) (k n) hr.2))) +
      (localPart p (localize (s n) (m n) hr.1) + localPart p (localize (s n) (k n) hr.2)) := by
    linarith [hinf1, hinf2]
  linarith [hsum_inf, hsp.1, hcw, hcd_le, hfn_eq, hfn, hc1, hc2, hδ_eq]

private lemma setIntegral_shift_add_right (f : Space → ℝ) (a : Space) (t : Set Space)
    (ht : MeasurableSet t) :
    ∫ x in (fun x : Space => x + a) ⁻¹' t, f (x + a) = ∫ x in t, f x := by
  have hpre : MeasurableSet ((fun x : Space => x + a) ⁻¹' t) :=
    ht.preimage (measurable_id.add_const a)
  rw [← integral_indicator hpre, ← integral_indicator ht]
  have hind : ((fun x : Space => x + a) ⁻¹' t).indicator (fun x => f (x + a)) =
      fun x => t.indicator f (x + a) := by
    ext x
    by_cases hx : x + a ∈ t <;> simp [Set.indicator, hx]
  rw [hind]
  exact integral_add_right_eq_self (t.indicator f) a

def shiftFlat (p : Parameters) (f : FlatDomain p) (a : Space) : FlatDomain p :=
  ⟨shiftMatter f.1 a, (shift_quarticAdmissible (flatToQuartic p f).2 a).1.1⟩

theorem flatFunctional_shift (p : Parameters) (Q : ℝ) (f : FlatDomain p) (a : Space) :
    flatFunctional p Q (shiftFlat p f a) = flatFunctional p Q f := by
  have hN : normSq (shiftMatter f.1 a) = normSq f.1 := by
    unfold normSq
    simpa [shift_density] using integral_add_right_eq_self (density f.1) a
  have hT : matterT (shiftMatter f.1 a) = matterT f.1 := by
    unfold matterT
    simpa [shift_matterGradientSq] using integral_add_right_eq_self (matterGradientSq f.1) a
  have hV : matterV p (shiftMatter f.1 a) = matterV p f.1 := by
    unfold matterV
    simpa [shift_density] using integral_add_right_eq_self (fun x => potential p (density f.1 x)) a
  change Q ^ 2 / (4 * normSq (shiftMatter f.1 a)) + matterT (shiftMatter f.1 a) +
      matterV p (shiftMatter f.1 a) =
    Q ^ 2 / (4 * normSq f.1) + matterT f.1 + matterV p f.1
  rw [hN, hT, hV]

theorem flat_outer_shell_vanishes (p : Parameters) {Q e : ℝ} (hQ : 0 < Q) (he : e < p.m * Q)
    (seq : ℕ → FlatDomain p) (hmin : MinimizingSequence (flatFunctional p Q) e seq)
    (a : ℕ → Space) (R : ℕ → ℝ) (hp : ∀ n, 0 < R n) (ht : Tendsto R atTop atTop)
    (hj : Tendsto (fun n => ∫ x in (EuBall (a n) (R n))ᶜ, density (seq n).1 x) atTop (𝓝 0))
    (hd : Tendsto (fun n => ∫ x in annulus (a n) (R n), shellData (flatToQuartic p (seq n)) x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in (EuBall (a n) (R n))ᶜ, shellData (flatToQuartic p (seq n)) x) atTop (𝓝 0) := by
  classical
  obtain ⟨C, hC, hW⟩ := radialWindow_bound
  let s (n : ℕ) := flatToQuartic p (seq n)
  let m (n : ℕ) := radialMask (a n) (R n) (hp n)
  let D (n : ℕ) := (EuBall (a n) (R n))ᶜ
  let S (n : ℕ) := annulus (a n) (R n)
  let r (n : ℕ) := C / R n
  let B := 32 * Real.pi * C ^ 3 / 3
  have hB : 0 < B := by unfold B; positivity
  have he_eq : e = flatInfimum p Q := flatInfimum_eq_of_witness p hQ hmin.1
  have hE_ev : ∀ᶠ n in atTop, flatFunctional p Q (seq n) ≤ p.m * Q + 1 := by
    have ht' := hmin.2.eventually (gt_mem_nhds (by linarith : e < p.m * Q + 1))
    exact ht'.mono fun _ hn => hn.le
  let cN := Q ^ 2 / (4 * (p.m * Q + 1))
  have hcN : 0 < cN := by unfold cN; have := p.mPos; positivity
  have hN_lb : ∀ᶠ n in atTop, cN ≤ massJ (s n) := by
    filter_upwards [hE_ev] with n hn
    rw [massJ_flatToQuartic]
    exact (flat_bounds_of_le p hQ (seq n) hn).2.2.1
  have hr_bd : ∀ᶠ n in atTop, MeasurableSet (D n) ∧ MeasurableSet (S n) ∧ volume (S n) ≠ ⊤ ∧
      0 ≤ r n ∧ r n ≤ 1 ∧ volume.real (S n) * (r n) ^ 3 ≤ B := by
    filter_upwards [ht.eventually (eventually_ge_atTop C)] with n hn
    have hu := hp n
    exact ⟨(measurableSet_EuBall _ _).compl, annulus_measurable _ _, annulus_finite _ hu,
      div_nonneg hC.le hu.le, (div_le_one hu).mpr hn, annulus_volume_cost _ hu hC⟩
  have hcomp_m : ∀ᶠ n in atTop,
      |maskJ (m n) (s n) - ∫ x in (D n)ᶜ, density (seq n).1 x| ≤
        256 * ∫ x in S n, shellData (s n) x := by
    filter_upwards [hr_bd] with n hn
    have hcmp := maskJ_compare (s n) (m n) vacuum_safe (flat_shell_integrable p (seq n))
      hn.1.compl hn.2.1 (fun x hx =>
        ⟨fun hDc => (radialMask_inside (hp n) (by simpa [D] using hDc)).1,
         fun hDc => (radialMask_outside (hp n) (fun h2 => hx ⟨h2, by simpa [D] using hDc⟩)).1⟩)
    simpa [s, jSite, flatToQuartic, vacuum] using hcmp
  have hJm_lb : ∀ᶠ n in atTop, cN / 2 ≤ maskJ (m n) (s n) := by
    filter_upwards [hr_bd, hcomp_m, hN_lb, hj.eventually (gt_mem_nhds (by linarith : 0 < cN / 4)),
      hd.eventually (gt_mem_nhds (by linarith : 0 < cN / (4 * 256)))] with n hn hcm hNn hj_lt hd_lt
    have h_int : Integrable (density (seq n).1) :=
      Integrable.add
        (by simpa [Real.norm_eq_abs, sq_abs] using (seq n).1.re.fL2.integrable_sq)
        (by simpa [Real.norm_eq_abs, sq_abs] using (seq n).1.im.fL2.integrable_sq)
    have hsplit_int : (∫ x in D n, density (seq n).1 x) + (∫ x in (D n)ᶜ, density (seq n).1 x) =
        massJ (s n) := by
      rw [massJ_flatToQuartic, normSq]
      convert integral_add_compl hn.1 h_int
    dsimp only [D, S] at hcm hsplit_int
    linarith [(abs_le.mp hcm).1]
  have hfg : ∀ n, Integrable (fun x => fieldGradientSq (s n).1.2 x ^ 2) := fun n => by
    simp [s, flatToQuartic, fieldGradientSq, vacuum]
  have hready_m : ∀ᶠ n in atTop, Ready (s n) (m n) := by
    filter_upwards [hJm_lb] with n hn
    exact ⟨vacuum_safe, hfg n, lt_of_lt_of_le (by positivity) hn⟩
  let Lm (n : ℕ) := if h : Ready (s n) (m n) then localize (s n) (m n) h else s n
  have hJm_diff : Tendsto (fun n => massJ (Lm n) - massJ (s n)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n => (∫ x in D n, density (seq n).1 x) + 256 * (∫ x in S n, shellData (s n) x))
        atTop (𝓝 0) := by
      dsimp only [D, S]
      simpa using hj.add (hd.const_mul 256)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [hr_bd, hcomp_m, hready_m] with n hn hcm hr
    simp only [Lm, dite_eq_left hr]
    have h_int : Integrable (density (seq n).1) :=
      Integrable.add
        (by simpa [Real.norm_eq_abs, sq_abs] using (seq n).1.re.fL2.integrable_sq)
        (by simpa [Real.norm_eq_abs, sq_abs] using (seq n).1.im.fL2.integrable_sq)
    have hsplit_int : (∫ x in D n, density (seq n).1 x) + (∫ x in (D n)ᶜ, density (seq n).1 x) =
        massJ (s n) := by
      rw [massJ_flatToQuartic, normSq]
      convert integral_add_compl hn.1 h_int
    have hJ_loc : massJ (localize (s n) (m n) hr) = maskJ (m n) (s n) := by
      simp only [localize, massJ, maskJ, maskedMatter, maskedReal]
    have hD_nn : 0 ≤ ∫ x in (EuBall (a n) (R n))ᶜ, density (seq n).1 x :=
      setIntegral_nonneg_of_ae (Eventually.of_forall fun x => density_nonnegative _ x)
    dsimp only [D, S] at hcm hsplit_int ⊢
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp hcm).1, (abs_le.mp hcm).2, hD_nn]
  have hQ_diff : Tendsto (fun n => Q ^ 2 / (4 * massJ (Lm n)) - Q ^ 2 / (4 * massJ (s n)))
      atTop (𝓝 0) := by
    have h_ev : ∀ᶠ n in atTop,
        |Q ^ 2 / (4 * massJ (Lm n)) - Q ^ 2 / (4 * massJ (s n))| ≤
          (Q ^ 2 / (2 * cN ^ 2)) * |massJ (Lm n) - massJ (s n)| := by
      filter_upwards [hN_lb, hJm_lb, hready_m] with n hNs hJm hr
      have hJm' : cN / 2 ≤ massJ (Lm n) := by
        simp only [Lm, dite_eq_left hr]; exact hJm
      have h1 : Q ^ 2 / (4 * massJ (Lm n)) - Q ^ 2 / (4 * massJ (s n)) =
          Q ^ 2 * (massJ (s n) - massJ (Lm n)) / (4 * massJ (Lm n) * massJ (s n)) := by
        have ha : massJ (Lm n) ≠ 0 := by linarith
        have hb : massJ (s n) ≠ 0 := by linarith
        field_simp [ha, hb]
      rw [h1, abs_div, abs_mul, abs_of_nonneg (sq_nonneg Q), abs_sub_comm]
      have hden : 2 * cN ^ 2 ≤ |4 * massJ (Lm n) * massJ (s n)| := by
        have hpos : 0 < 4 * massJ (Lm n) * massJ (s n) := by
          have h1' : 0 < massJ (Lm n) := by linarith
          have h2' : 0 < massJ (s n) := by linarith
          positivity
        rw [abs_of_pos hpos]
        nlinarith [sq_nonneg cN]
      calc Q ^ 2 * |massJ (Lm n) - massJ (s n)| / |4 * massJ (Lm n) * massJ (s n)|
          ≤ Q ^ 2 * |massJ (Lm n) - massJ (s n)| / (2 * cN ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        _ = (Q ^ 2 / (2 * cN ^ 2)) * |massJ (Lm n) - massJ (s n)| := by ring
    have h0 : Tendsto (fun n => (Q ^ 2 / (2 * cN ^ 2)) * |massJ (Lm n) - massJ (s n)|)
        atTop (𝓝 0) := by
      have := (tendsto_zero_iff_norm_tendsto_zero.mp hJm_diff).const_mul (Q ^ 2 / (2 * cN ^ 2))
      simpa [Real.norm_eq_abs] using this
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simp only [Real.norm_eq_abs]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.of_forall fun _ => abs_nonneg _) h_ev)
  have hgrad_DS : Tendsto (fun n => ∫ x in D n \ S n, matterGradientSq (seq n).1 x) atTop (𝓝 0) := by
    have h_ev : ∀ᶠ n in atTop,
        ∫ x in D n \ S n, matterGradientSq (seq n).1 x ≤
          (flatFunctional p Q (seq n) - flatInfimum p Q) +
          (Q ^ 2 / (4 * massJ (Lm n)) - Q ^ 2 / (4 * massJ (s n))) +
          16 * ∫ x in S n, shellData (s n) x := by
      filter_upwards [hr_bd, hready_m] with n hn hr
      have hLm_inf : flatInfimum p Q ≤
          Q ^ 2 / (4 * massJ (Lm n)) + localPart p (Lm n) := by
        simp only [Lm, dite_eq_left hr]
        rw [(localPart_localize_flat p (seq n) (m n) hr).2.2 Q hQ]
        exact (flatInfimum_witness p hQ).1 _
      have hloc_le : localPart p (Lm n) + ∫ x in D n \ S n, matterGradientSq (seq n).1 x ≤
          localPart p (s n) + 16 * ∫ x in S n, shellData (s n) x := by
        simp only [Lm, dite_eq_left hr]
        rw [localPart_flatToQuartic, (localPart_localize_flat p (seq n) (m n) hr).1]
        have hV_le : matterV p (localize (s n) (m n) hr).1.1 ≤ matterV p (seq n).1 := by
          refine integral_mono (localize (s n) (m n) hr).2.1.1.2.2.2 (seq n).2.2.2.2 fun x => ?_
          have hm01 : (m n).a x ^ 2 ≤ 1 := by
            have h1' := ((m n).bounds x).1
            have h2' := ((m n).bounds x).2
            nlinarith
          have hd_le : density (localize (s n) (m n) hr).1.1 x ≤ density (seq n).1 x := by
            change ((m n).a x * (seq n).1.re.f x) ^ 2 + ((m n).a x * (seq n).1.im.f x) ^ 2 ≤
              (seq n).1.re.f x ^ 2 + (seq n).1.im.f x ^ 2
            have : ((m n).a x * (seq n).1.re.f x) ^ 2 + ((m n).a x * (seq n).1.im.f x) ^ 2 =
                (m n).a x ^ 2 * ((seq n).1.re.f x ^ 2 + (seq n).1.im.f x ^ 2) := by ring
            rw [this]
            exact mul_le_of_le_one_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) hm01
          have h0d : 0 ≤ density (localize (s n) (m n) hr).1.1 x := density_nonnegative _ x
          unfold potential SSZPaper.saturatingPotential
          rw [← mstar_square]
          have hmst : 0 ≤ mstar p ^ 2 := sq_nonneg _
          have hlog : Real.log (1 + p.b * density (localize (s n) (m n) hr).1.1 x) ≤
              Real.log (1 + p.b * density (seq n).1 x) :=
            Real.log_le_log (by have := p.bPos; positivity)
              (by nlinarith [p.bPos])
          have hlam : 0 ≤ p.lam / p.b := div_nonneg p.lamPos.le p.bPos.le
          nlinarith
        have hmT_int : Integrable (matterGradientSq (seq n).1) :=
          integrable_finsetSum Finset.univ fun i _ =>
            Integrable.add
              (by simpa [Real.norm_eq_abs, sq_abs] using ((seq n).1.re.gradL2 i).integrable_sq)
              (by simpa [Real.norm_eq_abs, sq_abs] using ((seq n).1.im.gradL2 i).integrable_sq)
        have hmT_Lm : Integrable (matterGradientSq (localize (s n) (m n) hr).1.1) :=
          (localize (s n) (m n) hr).2.1.1.2.2.1
        have hT_split : matterT (seq n).1 =
            (∫ x in (D n)ᶜ, matterGradientSq (seq n).1 x) +
            (∫ x in D n \ S n, matterGradientSq (seq n).1 x) +
            (∫ x in D n ∩ S n, matterGradientSq (seq n).1 x) := by
          unfold matterT
          have h_union : (∫ x in D n \ S n, matterGradientSq (seq n).1 x) +
              (∫ x in D n ∩ S n, matterGradientSq (seq n).1 x) =
              ∫ x in D n, matterGradientSq (seq n).1 x := by
            rw [← setIntegral_union Set.disjoint_sdiff_inter (hn.1.inter hn.2.1)
              hmT_int.integrableOn hmT_int.integrableOn, Set.sdiff_union_inter]
          have h_compl : (∫ x in D n, matterGradientSq (seq n).1 x) +
              (∫ x in (D n)ᶜ, matterGradientSq (seq n).1 x) =
              ∫ x, matterGradientSq (seq n).1 x := by
            convert integral_add_compl hn.1 hmT_int
          linarith
        have hT_Lm_split : matterT (localize (s n) (m n) hr).1.1 =
            (∫ x in (D n)ᶜ, matterGradientSq (localize (s n) (m n) hr).1.1 x) +
            (∫ x in D n \ S n, matterGradientSq (localize (s n) (m n) hr).1.1 x) +
            (∫ x in D n ∩ S n, matterGradientSq (localize (s n) (m n) hr).1.1 x) := by
          unfold matterT
          have h_union : (∫ x in D n \ S n, matterGradientSq (localize (s n) (m n) hr).1.1 x) +
              (∫ x in D n ∩ S n, matterGradientSq (localize (s n) (m n) hr).1.1 x) =
              ∫ x in D n, matterGradientSq (localize (s n) (m n) hr).1.1 x := by
            rw [← setIntegral_union Set.disjoint_sdiff_inter (hn.1.inter hn.2.1)
              hmT_Lm.integrableOn hmT_Lm.integrableOn, Set.sdiff_union_inter]
          have h_compl : (∫ x in D n, matterGradientSq (localize (s n) (m n) hr).1.1 x) +
              (∫ x in (D n)ᶜ, matterGradientSq (localize (s n) (m n) hr).1.1 x) =
              ∫ x, matterGradientSq (localize (s n) (m n) hr).1.1 x := by
            convert integral_add_compl hn.1 hmT_Lm
          linarith
        have hDc_eq : ∫ x in (D n)ᶜ, matterGradientSq (localize (s n) (m n) hr).1.1 x =
            ∫ x in (D n)ᶜ, matterGradientSq (seq n).1 x := by
          refine setIntegral_congr_ae hn.1.compl (Eventually.of_forall fun x hDc => ?_)
          have h1 := radialMask_inside (hp n) (by simpa [D] using hDc)
          simp [localize, maskedMatter, maskedReal, matterGradientSq, s, flatToQuartic, m, h1.1, h1.2]
        have hDS_eq : ∫ x in D n \ S n, matterGradientSq (localize (s n) (m n) hr).1.1 x = 0 := by
          refine setIntegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x hDS => ?_)
          have h2 := radialMask_outside (hp n) (fun h2 => hDS.2 ⟨h2, hDS.1⟩)
          simp [localize, maskedMatter, maskedReal, matterGradientSq, s, flatToQuartic, m, h2.1, h2.2]
        have hS_le : ∫ x in D n ∩ S n, matterGradientSq (localize (s n) (m n) hr).1.1 x ≤
            16 * ∫ x in S n, shellData (s n) x := by
          have hpt : ∀ x ∈ D n ∩ S n,
              matterGradientSq (localize (s n) (m n) hr).1.1 x ≤ 16 * shellData (s n) x := by
            intro x _
            have hd_i : ∀ i, |partialD (m n).a i x| ≤ r n :=
              fun i => radialMask_deriv hW (a n) (hp n) i x
            have hr1 : r n ≤ 1 := hn.2.2.2.2.1
            have hcomp_i : ∀ (u : RealProfile) (i : Fin 3),
                ((m n).a x * u.grad i x + partialD (m n).a i x * u.f x) ^ 2 ≤
                  2 * (u.grad i x ^ 2 + u.f x ^ 2) := fun u i => by
              have h1 : ((m n).a x * u.grad i x) ^ 2 ≤ u.grad i x ^ 2 := by
                rw [mul_pow]
                exact mul_le_of_le_one_left (sq_nonneg _)
                  (by nlinarith [((m n).bounds x).1, ((m n).bounds x).2])
              have h2 : (partialD (m n).a i x * u.f x) ^ 2 ≤ u.f x ^ 2 := by
                rw [mul_pow]
                have hd1 : partialD (m n).a i x ^ 2 ≤ 1 := by
                  have := hd_i i
                  nlinarith [abs_nonneg (partialD (m n).a i x), sq_abs (partialD (m n).a i x)]
                exact mul_le_of_le_one_left (sq_nonneg _) hd1
              nlinarith [sq_nonneg ((m n).a x * u.grad i x - partialD (m n).a i x * u.f x)]
            change ∑ i : Fin 3, (((m n).a x * (seq n).1.re.grad i x + partialD (m n).a i x * (seq n).1.re.f x) ^ 2 +
                ((m n).a x * (seq n).1.im.grad i x + partialD (m n).a i x * (seq n).1.im.f x) ^ 2) ≤
              16 * shellData (s n) x
            have hsum : ∑ i : Fin 3, (((m n).a x * (seq n).1.re.grad i x + partialD (m n).a i x * (seq n).1.re.f x) ^ 2 +
                ((m n).a x * (seq n).1.im.grad i x + partialD (m n).a i x * (seq n).1.im.f x) ^ 2) ≤
                2 * matterGradientSq (seq n).1 x + 6 * density (seq n).1 x := by
              calc _ ≤ ∑ i : Fin 3, (2 * ((seq n).1.re.grad i x ^ 2 + (seq n).1.re.f x ^ 2) +
                    2 * ((seq n).1.im.grad i x ^ 2 + (seq n).1.im.f x ^ 2)) :=
                  Finset.sum_le_sum fun i _ => add_le_add (hcomp_i (seq n).1.re i) (hcomp_i (seq n).1.im i)
                _ = 2 * matterGradientSq (seq n).1 x + 6 * density (seq n).1 x := by
                  simp only [matterGradientSq, density, Fin.sum_univ_three]
                  ring
            have hshell_eq : shellData (s n) x = matterGradientSq (seq n).1 x + density (seq n).1 x := by
              simp [shellData, s, flatToQuartic, fieldGradientSq, vacuum]
            have hm_nn : 0 ≤ matterGradientSq (seq n).1 x :=
              Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
            linarith [hm_nn, density_nonnegative (seq n).1 x]
          have h_int_S : IntegrableOn (fun x => 16 * shellData (s n) x) (D n ∩ S n) :=
            ((flat_shell_integrable p (seq n)).const_mul 16).integrableOn
          have h1 := setIntegral_mono_on hmT_Lm.integrableOn h_int_S (hn.1.inter hn.2.1) hpt
          rw [integral_const_mul] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left
            (setIntegral_mono_set (flat_shell_integrable p (seq n)).integrableOn
              (ae_of_all _ fun x => (shell_positive (s n) x).1)
              (ae_of_all _ fun _ hx => hx.2)) (by norm_num))
        have hDS_nn : 0 ≤ ∫ x in D n ∩ S n, matterGradientSq (seq n).1 x :=
          setIntegral_nonneg_of_ae (Eventually.of_forall fun x =>
            Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _))
        linarith
      have hfn_eq : flatFunctional p Q (seq n) = Q ^ 2 / (4 * massJ (s n)) + localPart p (s n) := by
        rw [localPart_flatToQuartic, massJ_flatToQuartic]
        change Q ^ 2 / (4 * normSq (seq n).1) + matterT (seq n).1 + matterV p (seq n).1 =
          Q ^ 2 / (4 * normSq (seq n).1) + (matterT (seq n).1 + matterV p (seq n).1)
        ring
      linarith
    have h0 : Tendsto (fun n => (flatFunctional p Q (seq n) - flatInfimum p Q) +
        (Q ^ 2 / (4 * massJ (Lm n)) - Q ^ 2 / (4 * massJ (s n))) +
        16 * ∫ x in S n, shellData (s n) x) atTop (𝓝 0) := by
      have hmin0 : Tendsto (fun n => flatFunctional p Q (seq n) - flatInfimum p Q) atTop (𝓝 0) := by
        rw [← he_eq]; simpa using hmin.2.sub_const e
      simpa using (hmin0.add hQ_diff).add (hd.const_mul 16)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
      (Eventually.of_forall fun n => setIntegral_nonneg_of_ae
        (Eventually.of_forall fun x =>
          Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)))
      h_ev
  have h0 : Tendsto (fun n => (∫ x in D n, density (seq n).1 x) +
      ((∫ x in D n \ S n, matterGradientSq (seq n).1 x) + (∫ x in S n, shellData (s n) x)))
      atTop (𝓝 0) := by
    dsimp only [D, S]
    simpa using hj.add (hgrad_DS.add hd)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall fun n => setIntegral_nonneg_of_ae
      (Eventually.of_forall fun x => (shell_positive (s n) x).1)) ?_
  filter_upwards [hr_bd] with n hn
  have hmT_int : Integrable (matterGradientSq (seq n).1) :=
    integrable_finsetSum Finset.univ fun i _ =>
      Integrable.add
        (by simpa [Real.norm_eq_abs, sq_abs] using ((seq n).1.re.gradL2 i).integrable_sq)
        (by simpa [Real.norm_eq_abs, sq_abs] using ((seq n).1.im.gradL2 i).integrable_sq)
  have hd_int : Integrable (density (seq n).1) :=
    Integrable.add
      (by simpa [Real.norm_eq_abs, sq_abs] using (seq n).1.re.fL2.integrable_sq)
      (by simpa [Real.norm_eq_abs, sq_abs] using (seq n).1.im.fL2.integrable_sq)
  have hsh_eq : ∫ x in D n, shellData (s n) x =
      (∫ x in D n, density (seq n).1 x) + (∫ x in D n, matterGradientSq (seq n).1 x) := by
    have heq : shellData (s n) = fun x => density (seq n).1 x + matterGradientSq (seq n).1 x := by
      ext x; simp [shellData, s, flatToQuartic, fieldGradientSq, vacuum]; ring
    rw [heq, integral_add hd_int.integrableOn hmT_int.integrableOn]
  have hmT_split : ∫ x in D n, matterGradientSq (seq n).1 x =
      (∫ x in D n \ S n, matterGradientSq (seq n).1 x) +
      (∫ x in D n ∩ S n, matterGradientSq (seq n).1 x) := by
    rw [← setIntegral_union Set.disjoint_sdiff_inter (hn.1.inter hn.2.1)
      hmT_int.integrableOn hmT_int.integrableOn, Set.sdiff_union_inter]
  have hS_le : ∫ x in D n ∩ S n, matterGradientSq (seq n).1 x ≤ ∫ x in S n, shellData (s n) x := by
    have h1 : ∫ x in D n ∩ S n, matterGradientSq (seq n).1 x ≤
        ∫ x in D n ∩ S n, shellData (s n) x := by
      refine setIntegral_mono_on hmT_int.integrableOn (flat_shell_integrable p (seq n)).integrableOn
        (hn.1.inter hn.2.1) fun x _ => ?_
      have hsh : shellData (s n) x = matterGradientSq (seq n).1 x + density (seq n).1 x := by
        simp [shellData, s, flatToQuartic, fieldGradientSq, vacuum]
      linarith [density_nonnegative (seq n).1 x]
    exact h1.trans (setIntegral_mono_set (flat_shell_integrable p (seq n)).integrableOn
      (ae_of_all _ fun x => (shell_positive (s n) x).1)
      (ae_of_all _ fun _ hx => hx.2))
  dsimp only [D, S] at hsh_eq hmT_split hS_le ⊢
  linarith

theorem flat_outer_shell_subsequence (p : Parameters) {Q e : ℝ} (hQ : 0 < Q) (he : e < p.m * Q)
    (seq : ℕ → FlatDomain p) (hmin : MinimizingSequence (flatFunctional p Q) e seq)
    (a : ℕ → Space) (R : ℕ → ℝ) (hp : ∀ n, 0 < R n) (ht : Tendsto R atTop atTop)
    {c K : ℝ} (hc : 0 < c)
    (hm : ∀ᶠ n in atTop, c ≤ ∫ x in EuBall (a n) 2, density (seq n).1 x)
    (hk : ∀ᶠ n in atTop, ∫ x, shellData (flatToQuartic p (seq n)) x ≤ K)
    (hd : Tendsto (fun n => ∫ x in annulus (a n) (R n), shellData (flatToQuartic p (seq n)) x)
      atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => ∫ x in (EuBall (a (φ n)) (R (φ n)))ᶜ,
        shellData (flatToQuartic p (seq (φ n))) x) atTop (𝓝 0) := by
  let s (n : ℕ) := flatToQuartic p (seq n)
  have hs_ev : ∀ᶠ n in atTop, SafeField (s n).1.2 ∧
      Integrable (shellData (s n)) ∧ (∫ x, shellData (s n) x) ≤ K :=
    hk.mono fun n hn => ⟨vacuum_safe, flat_shell_integrable p (seq n), hn⟩
  obtain ⟨α, β, hα, hβ, φ, hφ, h₁, h₂⟩ :=
    radial_mask_subsequence s a R hp ht hc hm hs_ev
  have hφt := hφ.tendsto_atTop
  have hm' : MinimizingSequence (flatFunctional p Q) e (seq ∘ φ) := ⟨hmin.1, hmin.2.comp hφt⟩
  have hd' := hd.comp hφt
  obtain ⟨C, hC, hW⟩ := radialWindow_bound
  let m n := radialMask (a (φ n)) (R (φ n)) (hp (φ n))
  let k n := complementMask (m n)
  let S n := annulus (a (φ n)) (R (φ n))
  let r n := C / R (φ n)
  let B := 32 * Real.pi * C ^ 3 / 3
  have hB : 0 < B := by unfold B; positivity
  have hr : ∀ᶠ n in atTop, MeasurableSet (S n) ∧ volume (S n) ≠ ⊤ ∧
      0 ≤ r n ∧ r n ≤ 1 ∧ volume.real (S n) * (r n) ^ 3 ≤ B := by
    filter_upwards [(ht.comp hφt).eventually (eventually_ge_atTop C)] with n hn
    have hu := hp (φ n)
    exact ⟨annulus_measurable _ _, annulus_finite _ hu, div_nonneg hC.le hu.le,
      (div_le_one hu).mpr hn, annulus_volume_cost _ hu hC⟩
  rcases hβ.eq_or_lt with hz | hb
  · rw [← hz] at h₂
    have hj := outer_jsite_vanishes (s ∘ φ) (a ∘ φ) (R ∘ φ) (fun n => hp (φ n))
      ((hφt.eventually hs_ev).mono fun _ h => ⟨h.1, h.2.1⟩) hd' h₂
    have hj' : Tendsto (fun n => ∫ x in (EuBall (a (φ n)) (R (φ n)))ᶜ,
        density (seq (φ n)).1 x) atTop (𝓝 0) := by
      simpa [s, jSite, flatToQuartic, vacuum] using hj
    exact ⟨φ, hφ, flat_outer_shell_vanishes p hQ he (seq ∘ φ) hm' (a ∘ φ) (R ∘ φ)
      (fun n => hp (φ n)) (ht.comp hφt) hj' hd'⟩
  · exfalso
    refine flat_no_mask_split p hQ he (seq ∘ φ) hm' m k α β hα hb h₁ h₂ S r B hB hd' ?_
    filter_upwards [hr] with n hn
    exact ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2, radialMask_pair hW _ (hp (φ n))⟩

theorem flat_minimizing_tight_bounds (p : Parameters) {Q e : ℝ} (hQ : 0 < Q) (he : e < p.m * Q)
    (seq : ℕ → FlatDomain p) (hmin : MinimizingSequence (flatFunctional p Q) e seq) :
    ∃ (φ : ℕ → ℕ) (a : ℕ → Space) (u : ℕ → FlatDomain p),
      StrictMono φ ∧
      (∀ n, u n = shiftFlat p (seq (φ n)) (a n)) ∧
      MinimizingSequence (flatFunctional p Q) e u ∧
      (∃ c > 0, ∀ n, c ≤ ∫ x in EuBall 0 2, density (u n).1 x) ∧
      (∃ K : ℝ, ∀ n, ∫ x, shellData (flatToQuartic p (u n)) x ≤ K) ∧
      (∀ ε > 0, ∃ R > 0, ∀ n,
        ∫ x in (EuBall 0 R)ᶜ, shellData (flatToQuartic p (u n)) x < ε) := by
  classical
  obtain ⟨c, hc, hloc⟩ := flat_minimizing_local_mass p hQ he seq hmin
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hloc
  have hE_ev := hmin.2.eventually (gt_mem_nhds (by linarith : e < p.m * Q + 1))
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hE_ev
  let N := max N0 N1
  let seq' (n : ℕ) := seq (n + N)
  have hmin' : MinimizingSequence (flatFunctional p Q) e seq' :=
    ⟨hmin.1, hmin.2.comp (tendsto_add_atTop_nat N)⟩
  have hloc' : ∀ n, ∃ x, c ≤ ∫ y in EuBall x 2, density (seq' n).1 y :=
    fun n => hN0 (n + N) (le_trans (le_max_left _ _) (Nat.le_add_left N n))
  choose a' ha' using hloc'
  let K := (p.m * Q + 1) / (mstar p) ^ 2 + (p.m * Q + 1 - mstar p * Q)
  have hK' : ∀ n, ∫ x, shellData (flatToQuartic p (seq' n)) x ≤ K := fun n =>
    (flat_bounds_of_le p hQ (seq' n) (hN1 (n + N) (le_trans (le_max_right _ _)
      (Nat.le_add_left N n))).le).2.2.2.2
  have htight : JointTight (fun n => flatToQuartic p (seq' n)) a' := by
    by_contra hbad
    dsimp only [JointTight] at hbad
    simp only [not_forall, not_exists] at hbad
    obtain ⟨ε, hε, hbad'⟩ := hbad
    have bad (T : ℝ) (hT : 0 < T) :
        ∃ᶠ k in atTop, ε ≤ ∫ x in (EuBall (a' k) T)ᶜ, shellData (flatToQuartic p (seq' k)) x :=
      (not_eventually.mp (fun h' => hbad' T ⟨hT, h'⟩)).mono fun _ hk => le_of_not_gt hk
    let R (n : ℕ) := (n : ℝ) + 1
    have hp (n : ℕ) : 0 < R n := by unfold R; positivity
    have ht : Tendsto R atTop atTop := tendsto_atTop_mono
      (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
    obtain ⟨φ, hφ, hbad_φ⟩ := extraction_forall_of_frequently fun n =>
      bad (2 ^ (n + 1) * R n) (by have := hp n; positivity)
    have hi (n : ℕ) : Integrable (shellData (flatToQuartic p (seq' (φ n)))) :=
      flat_shell_integrable p (seq' (φ n))
    have hk (n : ℕ) : ∫ x, shellData (flatToQuartic p (seq' (φ n))) x ≤ K := hK' (φ n)
    obtain ⟨r, hr, hgap, hd⟩ := select_annuli (a' ∘ φ)
      (fun n => shellData (flatToQuartic p (seq' (φ n)))) hi
      (fun n x => (shell_positive _ x).1) hk R hp ht
    have hrp (n : ℕ) : 0 < r n := (hp n).trans_le (hgap n).1
    have hm' : MinimizingSequence (flatFunctional p Q) e (seq' ∘ φ) :=
      ⟨hmin'.1, hmin'.2.comp hφ.tendsto_atTop⟩
    obtain ⟨ψ, _, hzero⟩ := flat_outer_shell_subsequence p hQ he (seq' ∘ φ) hm'
      (a' ∘ φ) r hrp hr hc (Eventually.of_forall fun n => ha' (φ n))
      (Eventually.of_forall fun n => hK' (φ n)) hd
    obtain ⟨n, hn⟩ := (hzero.eventually (gt_mem_nhds hε)).exists
    have hle : r (ψ n) ≤ 2 ^ (ψ n + 1) * R (ψ n) := by
      linarith only [(hgap (ψ n)).2, hrp (ψ n)]
    have he' := (hbad_φ (ψ n)).trans
      (outer_shell_antitone _ (hi (ψ n)) _ (hrp (ψ n)).le hle)
    exact he'.not_gt hn
  -- Now translate `seq'` by `a'` to center at `0`!
  let φ (n : ℕ) := n + N
  have hφ : StrictMono φ := fun m n hmn => Nat.add_lt_add_right hmn N
  let u (n : ℕ) := shiftFlat p (seq (φ n)) (a' n)
  refine ⟨φ, a', u, hφ, fun _ => rfl, ?_, ⟨c, hc, fun n => ?_⟩, ⟨K, fun n => ?_⟩, ?_⟩
  · refine ⟨hmin.1, ?_⟩
    exact hmin'.2.congr fun n => (flatFunctional_shift p Q (seq' n) (a' n)).symm
  · have heq : ∫ x in EuBall 0 2, density (u n).1 x =
        ∫ x in EuBall (a' n) 2, density (seq' n).1 x := by
      have hpre : (fun x : Space => x + a' n) ⁻¹' EuBall (a' n) 2 = EuBall 0 2 := by
        ext x; simp [EuBall]
      rw [← hpre]
      simpa [u, shiftFlat, shift_density, seq', φ] using
        setIntegral_shift_add_right (density (seq' n).1) (a' n) (EuBall (a' n) 2)
          (measurableSet_EuBall _ _)
    rw [heq]; exact ha' n
  · have heq : ∫ x, shellData (flatToQuartic p (u n)) x =
        ∫ x, shellData (flatToQuartic p (seq' n)) x := by
      have heq_f : shellData (flatToQuartic p (u n)) =
          fun x => shellData (flatToQuartic p (seq' n)) (x + a' n) := by
        ext x
        simp [u, shiftFlat, flatToQuartic, shellData, shift_density, shift_matterGradientSq,
          fieldGradientSq, vacuum, seq', φ]
      rw [heq_f]
      exact integral_add_right_eq_self (shellData (flatToQuartic p (seq' n))) (a' n)
    rw [heq]; exact hK' n
  · intro ε hε
    obtain ⟨R0, hR0, htight0⟩ := htight ε hε
    obtain ⟨M, hM⟩ := eventually_atTop.mp htight0
    -- For the finite prefix `n < M`, enlarge `R` using `exterior_tendsto_zero`
    have hfin : ∀ k < M, ∃ Rk > 0,
        ∫ x in (EuBall 0 Rk)ᶜ, shellData (flatToQuartic p (u k)) x < ε := by
      intro k _
      have h0 := exterior_tendsto_zero (flat_shell_integrable p (u k)) (0 : Space)
      obtain ⟨Rk, hRk⟩ := (h0.eventually (gt_mem_nhds hε)).exists
      refine ⟨max 1 Rk, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
      exact (outer_shell_antitone _ (flat_shell_integrable p (u k)) 0
        (by positivity) (le_max_right _ _)).trans_lt hRk
    choose Rk hRk_pos hRk_lt using fun k : Fin M => hfin k.1 k.2
    by_cases hM0 : M = 0
    · refine ⟨R0, hR0, fun n => ?_⟩
      have hn : n ≥ M := by omega
      have heq : ∫ x in (EuBall 0 R0)ᶜ, shellData (flatToQuartic p (u n)) x =
          ∫ x in (EuBall (a' n) R0)ᶜ, shellData (flatToQuartic p (seq' n)) x := by
        have hpre : (fun x : Space => x + a' n) ⁻¹' (EuBall (a' n) R0)ᶜ = (EuBall 0 R0)ᶜ := by
          ext x; simp [EuBall]
        have heq_f : shellData (flatToQuartic p (u n)) =
            fun x => shellData (flatToQuartic p (seq' n)) (x + a' n) := by
          ext x
          simp [u, shiftFlat, flatToQuartic, shellData, shift_density, shift_matterGradientSq,
            fieldGradientSq, vacuum, seq', φ]
        rw [heq_f, ← hpre]
        exact setIntegral_shift_add_right (shellData (flatToQuartic p (seq' n))) (a' n)
          (EuBall (a' n) R0)ᶜ (measurableSet_EuBall _ _).compl
      rw [heq]; exact hM n hn
    · have : Nonempty (Fin M) := ⟨⟨0, Nat.pos_of_ne_zero hM0⟩⟩
      let R := max R0 (Finset.univ.sup' Finset.univ_nonempty Rk)
      refine ⟨R, lt_of_lt_of_le hR0 (le_max_left _ _), fun n => ?_⟩
      by_cases hn : M ≤ n
      · have heq : ∫ x in (EuBall 0 R)ᶜ, shellData (flatToQuartic p (u n)) x =
            ∫ x in (EuBall (a' n) R)ᶜ, shellData (flatToQuartic p (seq' n)) x := by
          have hpre : (fun x : Space => x + a' n) ⁻¹' (EuBall (a' n) R)ᶜ = (EuBall 0 R)ᶜ := by
            ext x; simp [EuBall]
          have heq_f : shellData (flatToQuartic p (u n)) =
              fun x => shellData (flatToQuartic p (seq' n)) (x + a' n) := by
            ext x
            simp [u, shiftFlat, flatToQuartic, shellData, shift_density, shift_matterGradientSq,
              fieldGradientSq, vacuum, seq', φ]
          rw [heq_f, ← hpre]
          exact setIntegral_shift_add_right (shellData (flatToQuartic p (seq' n))) (a' n)
            (EuBall (a' n) R)ᶜ (measurableSet_EuBall _ _).compl
        rw [heq]
        exact (outer_shell_antitone _ (flat_shell_integrable p (seq' n)) (a' n)
          hR0.le (le_max_left _ _)).trans_lt (hM n hn)
      · have hltM : n < M := lt_of_not_ge hn
        have hleR : Rk ⟨n, hltM⟩ ≤ R :=
          (Finset.le_sup' Rk (Finset.mem_univ ⟨n, hltM⟩)).trans (le_max_right _ _)
        exact (outer_shell_antitone _ (flat_shell_integrable p (u n)) 0
          (hRk_pos ⟨n, hltM⟩).le hleR).trans_lt (hRk_lt ⟨n, hltM⟩)

end

end SSZ.M1
