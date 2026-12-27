import V31Recovery
open MeasureTheory SSZPaper.Korrektur.Analytic SSZPaper.Korrektur.Plateau SSZ.M1 Filter
namespace SSZ.V31
noncomputable section
variable {a : ℝ} (ha : 0 < a)
include ha in
theorem lp_dilate {f : Space → ℝ} {k : ENNReal} (h : MemLp f k volume) :
    MemLp (fun x => f (a⁻¹ • x)) k volume := by
  have hm : MemLp f k (Measure.map (fun x : Space => a⁻¹ • x) volume) := by
    rw [Measure.map_addHaar_smul volume (inv_ne_zero ha.ne')]
    exact h.smul_measure ENNReal.ofReal_ne_top
  exact (memLp_map_measure_iff hm.aestronglyMeasurable
    (measurable_id.const_smul a⁻¹).aemeasurable).mp hm

include ha in
theorem int_dilate {f : Space → ℝ} (h : Integrable f) :
    Integrable (fun x => f (a⁻¹ • x)) :=
  memLp_one_iff_integrable.mp (lp_dilate ha (memLp_one_iff_integrable.mpr h))

include ha in
theorem weak_dilate {f : Space → ℝ} {g : Fin 3 → Space → ℝ} (h : WeakGradient f g) :
    WeakGradient (fun x => f (a⁻¹ • x)) (fun i x => a⁻¹*g i (a⁻¹ • x)) := by
  intro i φ hφ hc
  have hw := h i _ (contDiff_comp_smul hφ a) (hasCompactSupport_comp_smul hc ha.ne')
  change (∫ x, f x * partialD (fun z => φ (a • z)) i x) = _ at hw
  simp_rw [partialD_comp_smul hφ, mul_left_comm (f _) a] at hw
  rw [integral_const_mul] at hw
  have hi := integral_scale ha (fun x => f x * partialD φ i (a • x))
  have hj := integral_scale ha (fun x => g i x * φ (a • x))
  simp only [smul_inv_smul₀ ha.ne'] at hi hj
  change (∫ x, f (a⁻¹ • x) * partialD φ i x) = _
  simp_rw [mul_assoc a⁻¹]
  rw [hi,integral_const_mul,hj,← mul_neg,← mul_neg,← hw]
  field_simp

def realD (u : RealProfile) : RealProfile where
  f x := u.f (a⁻¹ • x)
  grad i x := a⁻¹*u.grad i (a⁻¹ • x)
  fL2 := lp_dilate ha u.fL2
  gradL2 i := (lp_dilate ha (u.gradL2 i)).const_mul _
  weak := weak_dilate ha u.weak

def segD (u : SegmentProfile) : SegmentProfile where
  y x := u.y (a⁻¹ • x)
  grad i x := a⁻¹*u.grad i (a⁻¹ • x)
  yL6 := lp_dilate ha u.yL6
  gradL2 i := (lp_dilate ha (u.gradL2 i)).const_mul _
  weak := weak_dilate ha u.weak

def matD (u : MatterProfile) : MatterProfile := ⟨realD ha u.re,realD ha u.im⟩

theorem grad_m (f : MatterProfile) (x : Space) :
    matterGradientSq (matD ha f) x = a⁻¹^2*matterGradientSq f (a⁻¹ • x) := by
  simp [matterGradientSq,matD,realD,mul_pow,Finset.mul_sum,mul_add]

theorem grad_y (y : SegmentProfile) (x : Space) :
    fieldGradientSq (segD ha y) x = a⁻¹^2*fieldGradientSq y (a⁻¹ • x) := by
  simp [fieldGradientSq,segD,mul_pow,Finset.mul_sum]

theorem quartic_site (y : SegmentProfile) (x : Space) :
    Real.exp (2*(segD ha y).y x)*(fieldGradientSq (segD ha y) x)^2 =
    a⁻¹^4*(Real.exp (2*y.y (a⁻¹ • x))*(fieldGradientSq y (a⁻¹ • x))^2) := by
  rw [grad_y]
  simp only [segD]
  ring

theorem transformed (p q : Parameters) (u : QuarticDomain p) :
    QuarticAdmissible q (matD ha u.1.1) (segD ha u.1.2) := by
  let f := matD ha u.1.1
  let y := segD ha u.1.2
  have hd : Integrable (density f) := int_dilate ha u.2.1.1.2.1
  have hj : Integrable (fun x => Real.exp (-4*y.y x)*density f x) := int_dilate ha u.2.1.2.2.1
  have hN : normSq f = a^3 * normSq u.1.1 := integral_scale ha (density u.1.1)
  have hJ : weightedNorm f y = a^3 * J4 p u := integral_scale ha
    (fun x => Real.exp (-4*u.1.2.y x)*density u.1.1 x)
  refine ⟨⟨⟨hN.symm ▸ mul_pos (pow_pos ha 3) u.2.1.1.1,hd,?_,?_⟩,
    hJ.symm ▸ mul_pos (pow_pos ha 3) (concrete_J_positive p u),hj,?_,?_⟩,?_⟩
  · simp_rw [show matterGradientSq (matD ha u.1.1) = _ from funext (grad_m ha u.1.1)]
    exact (int_dilate ha u.2.1.1.2.2.1).const_mul _
  · apply (hd.const_mul (q.m^2)).mono_nonneg (potential_meas q f)
    · exact Eventually.of_forall fun x => concrete_potential_nonnegative q _ (density_nonnegative f x)
    · exact Eventually.of_forall fun x => concrete_potential_upper q _ (density_nonnegative f x)
  · have hm : AEStronglyMeasurable (fun x => Real.exp (-2*y.y x)) volume :=
      Real.continuous_exp.comp_aestronglyMeasurable (y.yL6.aestronglyMeasurable.const_mul _)
    apply ((int_dilate ha (mass_integrable p u)).const_mul (q.m^2/p.m^2)).mono_nonneg
      (hm.mul (potential_meas q f))
    · exact Eventually.of_forall (weighted_integrand_nonnegative q _ _)
    · filter_upwards with x
      change Real.exp (-2*y.y x)*potential q (density f x) ≤
        q.m^2/p.m^2*(Real.exp (-2*y.y x)*(p.m^2*density f x))
      rw [mul_left_comm (q.m^2/p.m^2),← mul_assoc (q.m^2/p.m^2),div_mul_cancel₀ _ (pow_ne_zero _ p.mPos.ne')]
      exact mul_le_mul_of_nonneg_left (concrete_potential_upper q _ (density_nonnegative _ _)) (Real.exp_pos _).le
  · rw [show fieldGradientSq (segD ha u.1.2) = _ from funext (grad_y ha u.1.2)]
    exact (int_dilate ha u.2.1.2.2.2.2).const_mul _
  · simp_rw [quartic_site]
    exact (int_dilate ha u.2.2).const_mul _

def D (p q : Parameters) (u : QuarticDomain p) : QuarticDomain q :=
  ⟨(matD ha u.1.1,segD ha u.1.2),transformed ha p q u⟩

theorem dilation (p : Parameters) (y : SegmentProfile) :
    W2 p (segD ha y) = a*W2 p y ∧ W4 p (segD ha y) = a⁻¹*W4 p y := by
  constructor
  · unfold W2
    rw [show fieldGradientSq (segD ha y) = _ from funext (grad_y ha y),integral_const_mul,
      integral_scale ha (fieldGradientSq y)]
    field_simp
  · unfold W4
    simp_rw [quartic_site]
    rw [integral_const_mul, integral_scale ha (fun x => Real.exp (2*y.y x)*(fieldGradientSq y x)^2)]
    field_simp

theorem field_scale (p q : Parameters) (u : QuarticDomain p) (h : q.ell = a*p.ell) :
    field q (D ha p q u) = a*p.G/q.G*field p u := by
  change W2 q (segD ha u.1.2) + W4 q (segD ha u.1.2) = _
  rw [(dilation ha q _).1,(dilation ha q _).2]
  unfold field W2 W4
  rw [h]
  have hg := p.GPos
  have hg' := q.GPos
  field_simp

theorem ratio_scale (p q : Parameters) (u : QuarticDomain p) :
    ratio q (D ha p q u) ≤ (1/a^2+q.m^2/p.m^2)*ratio p u := by
  have hJ : J4 q (D ha p q u) = a^3 * J4 p u := integral_scale ha
    (fun x => Real.exp (-4*u.1.2.y x)*density u.1.1 x)
  have ht : matterT (D ha p q u).1.1 = a * matterT u.1.1 := by
    change matterT (matD ha u.1.1) = _
    unfold matterT
    rw [show matterGradientSq (matD ha u.1.1) = _ from funext (grad_m ha u.1.1),
      integral_const_mul, integral_scale ha (matterGradientSq u.1.1)]
    field_simp
  have hu : (∫ x, massSite q (D ha p q u) x) =
      q.m^2/p.m^2*(a^3*∫ x, massSite p u x) := by
    rw [← integral_scale ha (massSite p u),← integral_const_mul]
    congr 1
    funext x
    change Real.exp (-2*u.1.2.y (a⁻¹ • x))*(q.m^2*density u.1.1 (a⁻¹ • x)) = _
    unfold massSite
    rw [mul_left_comm (q.m^2/p.m^2),← mul_assoc (q.m^2/p.m^2),div_mul_cancel₀ _ (pow_ne_zero _ p.mPos.ne')]
  have hj := concrete_J_positive p u
  have hp := p.mPos
  have h0 : 0 ≤ ∫ x, massSite p u x := integral_nonneg fun x =>
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (sq_nonneg _) (density_nonnegative _ _))
  have h1 := matterT_nonnegative u.1.1
  unfold ratio linear
  rw [hJ,ht,hu]
  field_simp
  nlinarith [mul_nonneg (show 0 ≤ a^2*q.m^2 by positivity) h1, mul_nonneg (sq_nonneg p.m) h0]

theorem plateau_scale_le (p q : Parameters) :
    asymptoticPlateau q ≤ q.ell / p.ell * p.G / q.G * asymptoticPlateau p := by
  let r := q.ell / p.ell
  have hr : 0 < r := div_pos q.ellPos p.ellPos
  let b := r * p.G / q.G
  have hb : 0 < b := div_pos (mul_pos hr p.GPos) q.GPos
  let k := 1/r^2+q.m^2/p.m^2
  have hk : 0 < k := by unfold k; positivity
  apply plateau_le_recovery_level
  intro ε hε
  let t := min (ε/b) (ε/Real.sqrt k)
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  obtain ⟨u,hf,hu⟩ := (plateau_is_least_recovery_level p).1 t ht
  refine ⟨D hr p q u,?_,(ratio_scale hr p q u).trans ?_⟩
  · rw [field_scale hr p q u (div_mul_cancel₀ _ p.ellPos.ne').symm]
    change b*field p u ≤ b*asymptoticPlateau p + ε
    have h : t*b ≤ ε := (le_div_iff₀ hb).mp (min_le_left _ _)
    linarith [mul_le_mul_of_nonneg_left hf hb.le]
  · have h : t*Real.sqrt k ≤ ε := (le_div_iff₀ (Real.sqrt_pos.mpr hk)).mp (min_le_right _ _)
    have h2 := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow,Real.sq_sqrt hk.le,mul_comm] at h2
    exact (mul_le_mul_of_nonneg_left hu hk.le).trans h2

theorem universal_scaling (p q : Parameters) :
    p.G * asymptoticPlateau p / p.ell = q.G * asymptoticPlateau q / q.ell := by
  have hp := p.ellPos
  have hq := q.ellPos
  have hg := p.GPos
  have hh := q.GPos
  have h1 := plateau_scale_le p q
  have h2 := plateau_scale_le q p
  field_simp at h1 h2 ⊢
  linarith

theorem universal_constant : ∃ K : ℝ, 0 < K ∧ ∀ p : Parameters,
    asymptoticPlateau p = p.ell / p.G * K := by
  let q : Parameters := ⟨2,1,1,1,1,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num⟩
  refine ⟨_,div_pos (mul_pos q.GPos (asymptoticPlateau_pos q)) q.ellPos,fun p => ?_⟩
  rw [← universal_scaling p q]
  have hg := p.GPos
  have he := p.ellPos
  field_simp
end
end SSZ.V31
