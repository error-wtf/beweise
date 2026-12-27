import V30Mass
open MeasureTheory SSZPaper.Korrektur.Analytic SSZPaper.Korrektur.Plateau SSZ.M1 Filter
namespace SSZ.V31
noncomputable section
variable (p : Parameters)
def field (u : QuarticDomain p) := W2 p u.1.2 + W4 p u.1.2
def massSite (u : QuarticDomain p) (x : Space) :=
  Real.exp (-2*u.1.2.y x)*(p.m^2*density u.1.1 x)
def linear (u : QuarticDomain p) := matterT u.1.1 + ∫ x, massSite p u x
def ratio (u : QuarticDomain p) := linear p u / J4 p u

theorem mass_integrable (u : QuarticDomain p) : Integrable (massSite p u) := by
  have hp := Real.sqrt_pos.2 (sub_pos.mpr p.lamLt)
  have hm : 0 < mstar p := hp
  have he : AEStronglyMeasurable (fun x => Real.exp (-2*u.1.2.y x)) volume :=
    Real.continuous_exp.comp_aestronglyMeasurable (u.1.2.yL6.aestronglyMeasurable.const_mul _)
  apply (u.2.1.2.2.2.1.const_mul (p.m^2/mstar p^2)).mono_nonneg
    (he.mul (u.2.1.1.2.1.aestronglyMeasurable.const_mul _))
  · filter_upwards with x
    exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (sq_nonneg _) (density_nonnegative _ _))
  · filter_upwards with x
    simp only [Pi.mul_apply]
    rw [mul_left_comm (p.m^2/mstar p^2)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have h := mul_le_mul_of_nonneg_left (concrete_potential_lower p _ (density_nonnegative u.1.1 x))
      (show 0 ≤ p.m^2/mstar p^2 by positivity)
    rwa [← mul_assoc,div_mul_cancel₀ _ (by positivity : mstar p^2 ≠ 0)] at h

theorem positive_scale (u : QuarticDomain p) {t : ℝ} (ht : 0 < t) :
    QuarticAdmissible p (scaleMatter t u.1.1) u.1.2 ∧
    weightedV p (scaleMatter t u.1.1) u.1.2 ≤ t * ∫ x, massSite p u x := by
  have hm : AEStronglyMeasurable (fun x => Real.exp (-2*u.1.2.y x)) volume :=
    Real.continuous_exp.comp_aestronglyMeasurable (u.1.2.yL6.aestronglyMeasurable.const_mul _)
  have he : (fun x => Real.exp (-2*u.1.2.y x)*potential p (density (scaleMatter t u.1.1) x))
      ≤ᵐ[volume] (fun x => t * massSite p u x) := by
    filter_upwards with x
    unfold massSite
    rw [mul_left_comm t]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have h := concrete_potential_upper p _ (density_nonnegative (scaleMatter t u.1.1) x)
    rw [scale_density ht.le] at h ⊢
    rw [mul_left_comm (p.m^2)] at h
    exact h
  have hi := ((mass_integrable p u).const_mul t).mono_nonneg (hm.mul (potential_meas p _))
    (Eventually.of_forall (weighted_integrand_nonnegative p _ _)) he
  refine ⟨?_,by rw [weightedV,← integral_const_mul]; exact integral_mono_ae hi ((mass_integrable p u).const_mul _) he⟩
  obtain ⟨⟨⟨hn,hd,hg,_⟩,hj,hj',_,hy⟩,hw⟩ := u.2
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_,hi,hy⟩,hw⟩
  · rw [normSq,scale_density ht.le,integral_const_mul]; exact mul_pos ht hn
  · rw [scale_density ht.le]; exact hd.const_mul _
  · rw [scale_gradient ht.le]; exact hg.const_mul _
  · have hd' : Integrable (density (scaleMatter t u.1.1)) := by
      rw [scale_density ht.le]; exact hd.const_mul _
    apply (hd'.const_mul (p.m^2)).mono_nonneg (potential_meas p _)
    · exact Eventually.of_forall fun x => concrete_potential_nonnegative p _ (density_nonnegative _ x)
    · exact Eventually.of_forall fun x => concrete_potential_upper p _ (density_nonnegative _ x)
  · rw [scale_weightedNorm ht.le]; exact mul_pos ht hj
  · rw [scale_density ht.le]
    simp only [mul_left_comm (Real.exp _) t]
    exact hj'.const_mul _

theorem ratio_positive (u : QuarticDomain p) : 0 < ratio p u := by
  apply div_pos _ (concrete_J_positive p u)
  have hm := p.mPos
  have hn : 0 < ∫ x, massSite p u x := by
    by_contra! h
    have h0 := le_antisymm h (integral_nonneg (f:=massSite p u) fun x =>
      mul_nonneg (Real.exp_pos _).le (mul_nonneg (sq_nonneg _) (density_nonnegative _ _)))
    have he := (integral_eq_zero_iff_of_nonneg_ae
      (Eventually.of_forall fun x => show 0 ≤ massSite p u x from
        mul_nonneg (Real.exp_pos _).le (mul_nonneg (sq_nonneg _) (density_nonnegative _ _)))
      (mass_integrable p u)).mp h0
    apply (concrete_J_positive p u).ne'
    unfold J4 weightedNorm
    apply integral_eq_zero_of_ae
    filter_upwards [he] with x hx
    have hh := (mul_eq_zero.mp hx).resolve_left (Real.exp_pos _).ne'
    rw [(mul_eq_zero.mp hh).resolve_left (by positivity : p.m^2 ≠ 0),mul_zero]
    rfl
  exact add_pos_of_nonneg_of_pos (matterT_nonnegative _) hn

theorem general_recovery (u : QuarticDomain p) {Q : ℝ} (hQ : 0 < Q) :
    quarticInfimum p Q ≤ field p u + Q * Real.sqrt (ratio p u) := by
  let s := Real.sqrt (ratio p u)
  have hs : 0 < s := Real.sqrt_pos.2 (ratio_positive p u)
  have hj := concrete_J_positive p u
  let t := Q/(2*J4 p u*s)
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨had,hv⟩ := positive_scale p u ht
  let v : QuarticDomain p := ⟨(scaleMatter t u.1.1,u.1.2),had⟩
  apply ((quarticInfimum_witness p hQ).1 v).trans
  rw [concrete_energy_identity]
  have hid : J4 p v = t * J4 p u := scale_weightedNorm ht.le _ _
  have ht' : matterT v.1.1 = t * matterT u.1.1 := by
    change matterT (scaleMatter t u.1.1) = _
    rw [matterT,scale_gradient ht.le,integral_const_mul]; rfl
  have h1 : Q^2/(4*J4 p v) = Q*s/2 := by rw [hid]; unfold t; field_simp; norm_num
  have h2 : t * linear p u = Q*s/2 := by
    have hh : s^2 = linear p u / J4 p u := Real.sq_sqrt (ratio_positive p u).le
    rw [eq_div_iff hj.ne'] at hh
    rw [← hh]
    unfold t
    field_simp
  unfold energy H4
  rw [h1,ht']
  unfold linear at h2
  change Q*s/2 + (t*matterT u.1.1 + weightedV p (scaleMatter t u.1.1) u.1.2 +
    W2 p u.1.2 + W4 p u.1.2) ≤ field p u + Q*s
  unfold field
  linarith

theorem lapse_floor {Q c : ℝ} (u : QuarticDomain p)
    (hy : ∀ᵐ x, c ≤ u.1.2.y x) :
    mstar p * Real.exp c * Q ≤ quarticFunctional p Q u := by
  have hj := concrete_J_positive p u
  have hh : (mstar p*Real.exp c)^2 * J4 p u ≤ weightedV p u.1.1 u.1.2 := by
    unfold J4 weightedNorm weightedV
    rw [← integral_const_mul]
    apply integral_mono_ae (u.2.1.2.2.1.const_mul _) u.2.1.2.2.2.1
    filter_upwards [hy] with x hx
    rw [mul_pow,← Real.exp_nat_mul, mul_assoc,← mul_assoc (Real.exp _),← Real.exp_add,
        mul_left_comm (mstar p ^ 2)]
    exact mul_le_mul (Real.exp_le_exp.mpr (by norm_num; linarith))
      (concrete_potential_lower p _ (density_nonnegative _ _))
      (mul_nonneg (sq_nonneg _) (density_nonnegative _ _)) (Real.exp_pos _).le
  rw [concrete_energy_identity]
  unfold energy H4
  have hq : mstar p * Real.exp c * Q ≤ Q^2/(4*J4 p u) + (mstar p*Real.exp c)^2*J4 p u := by
    field_simp
    nlinarith [sq_nonneg (Q-2*(mstar p*Real.exp c)*J4 p u)]
  linarith only [hq,hh,matterT_nonnegative u.1.1,W2_nonnegative p u.1.2,W4_nonnegative p u.1.2]

theorem large_charge_forces_small_lapse {Q E c : ℝ} (u : QuarticDomain p)
    (he : quarticFunctional p Q u ≤ E) (hq : E < mstar p * Real.exp c * Q) :
    ¬ ∀ᵐ x, c ≤ u.1.2.y x :=
  fun h => (not_le.mpr hq) ((lapse_floor p u h).trans he)

def recoveryLevels : Set ℝ := {w | ∀ ε > 0, ∃ u : QuarticDomain p,
    field p u ≤ w + ε ∧ ratio p u ≤ ε^2}

theorem plateau_le_recovery_level {w : ℝ} (hw : w ∈ recoveryLevels p) :
    asymptoticPlateau p ≤ w := by
  unfold asymptoticPlateau
  apply csSup_le
  · exact ⟨_,1,one_pos,rfl⟩
  rintro _ ⟨Q,hQ,rfl⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  let a := ε/(1+Q)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨u,hf,hr⟩ := hw a ha
  have hh := Real.sqrt_le_sqrt hr
  rw [Real.sqrt_sq ha.le] at hh
  have he : a*(1+Q)=ε := div_mul_cancel₀ _ (by positivity)
  linarith [general_recovery p u hQ,mul_le_mul_of_nonneg_left hh hQ.le]

theorem linear_budget {Q E : ℝ} (u : QuarticDomain p) (h : quarticFunctional p Q u ≤ E) :
    linear p u ≤ (1+p.m^2/mstar p^2)*E ∧ Q^2 ≤ 4*J4 p u*E ∧ field p u ≤ E := by
  have hm : 0 < mstar p := Real.sqrt_pos.2 (sub_pos.mpr p.lamLt)
  have hc : 0 ≤ p.m^2/mstar p^2 := by positivity
  have hu : (∫ x, massSite p u x) ≤ p.m^2/mstar p^2 * weightedV p u.1.1 u.1.2 := by
    unfold weightedV
    rw [← integral_const_mul]
    apply integral_mono (mass_integrable p u) (u.2.1.2.2.2.1.const_mul _)
    intro x
    unfold massSite
    dsimp only
    rw [mul_left_comm (p.m^2/mstar p^2)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hh := mul_le_mul_of_nonneg_left (concrete_potential_lower p _ (density_nonnegative u.1.1 x)) hc
    rwa [← mul_assoc,div_mul_cancel₀ _ (by positivity : mstar p^2 ≠ 0)] at hh
  rw [concrete_energy_identity] at h
  unfold energy H4 at h
  have hj := concrete_J_positive p u
  have hn : 0 ≤ Q^2/(4*J4 p u) := by positivity
  have ht := matterT_nonnegative u.1.1
  have hv := weightedV_nonnegative p u.1.1 u.1.2
  have hw := W2_nonnegative p u.1.2
  have hw' := W4_nonnegative p u.1.2
  refine ⟨?_,?_,?_⟩
  · unfold linear
    have hV : weightedV p u.1.1 u.1.2 ≤ E := by linarith
    linarith [mul_le_mul_of_nonneg_left hV hc]
  · have hh : Q^2/(4*J4 p u) ≤ E := by linarith
    rwa [div_le_iff₀ (by positivity), mul_comm E] at hh
  · unfold field; linarith

theorem plateau_is_least_recovery_level : IsLeast (recoveryLevels p) (asymptoticPlateau p) := by
  refine ⟨?_,fun _ h => plateau_le_recovery_level p h⟩
  intro ε hε
  let E := asymptoticPlateau p + ε
  have he : 0 < E := add_pos (asymptoticPlateau_pos p) hε
  let A := 1+p.m^2/mstar p^2
  have ha : 0 < A := by unfold A; positivity
  let Q := 2*E*Real.sqrt A/ε
  have hq : 0 < Q := by unfold Q; positivity
  obtain ⟨u,hu⟩ := (quarticInfimum_witness p hq).2 ε hε
  have h : quarticFunctional p Q u ≤ E := hu.le.trans
    (add_le_add_left (quarticInfimum_le_asymptoticPlateau p hq) ε)
  obtain ⟨hl,hJ,hf⟩ := linear_budget p u h
  refine ⟨u,hf,(div_le_iff₀ (concrete_J_positive p u)).mpr (hl.trans ?_)⟩
  have hid : Q^2 * ε^2 = 4*E^2*A := by
    unfold Q
    rw [div_pow,div_mul_cancel₀ _ (by positivity),mul_pow,Real.sq_sqrt ha.le]
    ring
  apply le_of_mul_le_mul_left _ (show 0 < 4*E by positivity)
  change 4*E*(A*E) ≤ _
  linarith only [hid,mul_le_mul_of_nonneg_right hJ (sq_nonneg ε)]
end
end SSZ.V31
