import korrektur.M1Restenergie
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology ENNReal
noncomputable section
namespace SSZ.M1

def Erase (m : Mask) (D S : Set Space) (r : ℝ) :=
  ∀ᵐ x ∂volume, (x ∉ D → FlatMask m x 1) ∧ (x ∈ D → x ∉ S → FlatMask m x 0) ∧
    (x ∈ S → ∀ i, |partialD m.a i x| ≤ r)

theorem retained_mass {p : Parameters} (s : QuarticDomain p) (m : Mask)
    (hy : SafeField s.1.2) {D S : Set Space} {r : ℝ} (hD : MeasurableSet D)
    (hm : Erase m D S r) : massJ s - maskJ m s ≤ ∫ x in D, jSite s x := by
  let f := maskedMatter m s.1.1
  let y := maskedField m s.1.2
  have a : Integrable (jSite s) := s.2.1.2.2.1
  have b : Integrable (density f) := f.re.fL2.integrable_sq.add f.im.fL2.integrable_sq
  have c := (safe_weight (mask_safe m _ hy) b (density_nonnegative f)
    (a := -4) le_rfl (by norm_num)).1
  change (∫ x, jSite s x) - (∫ x, Real.exp (-4*y.y x)*density f x) ≤ _
  rw [← integral_indicator hD,← integral_sub a c]
  refine integral_mono_ae (a.sub c) (a.indicator hD) ?_
  filter_upwards [hm] with x hx
  by_cases h : x ∈ D
  · rw [indicator_of_mem h]
    exact sub_le_self _ (mul_nonneg (Real.exp_pos _).le (density_nonnegative f x))
  · have hh := (hx.1 h).1
    simp [indicator_of_notMem h,f,mask_density,maskedField,hh,jSite]

theorem erased_local_cost {p : Parameters} (s : QuarticDomain p) (m : Mask)
    (h : Ready s m) {D S : Set Space} {r : ℝ} (hD : MeasurableSet D)
    (hr : r ≤ 1) (hm : Erase m D S r) (hi : Integrable (shellError s S r)) :
    localPart p (localize s m h) + (∫ x in D, site p s x) ≤
      localPart p s + costFactor p * (∫ x, shellError s S r x) := by
  let u := localize s m h
  obtain ⟨a,ha⟩ := site_integral p s
  obtain ⟨b,hb⟩ := site_integral p u
  have hg := p.GPos
  have hc : 0 ≤ costFactor p := by unfold costFactor cTwo cFour; positivity
  change localPart p u + _ ≤ _
  rw [← ha,← hb,← integral_indicator hD,← integral_const_mul,← integral_add b (a.indicator hD),
    ← integral_add a (hi.const_mul _)]
  refine integral_mono_ae (b.add (a.indicator hD)) (a.add (hi.const_mul _)) ?_
  filter_upwards [hm,h.1] with x hx hy
  have hn : 0 ≤ shellError s S r x :=
    indicator_nonneg (fun z _ => add_nonneg (shell_positive s z).1 (by positivity)) x
  change site p u x + D.indicator (site p s) x ≤ site p s x + costFactor p * shellError s S r x
  by_cases hd : x ∈ D
  · rw [indicator_of_mem hd,add_comm]
    apply add_le_add le_rfl
    by_cases hs : x ∈ S
    · apply (cut_site_bound p s u x hr (localize_product s m h (hx.2.2 hs)) hy).trans
      apply mul_le_mul_of_nonneg_left _ hc
      rw [shellError,indicator_of_mem hs]
      unfold shellData transitionCost
      linarith only [Even.pow_nonneg (by decide : Even 6) (s.1.2.y x)]
    · have h0 : EmptySite u x := localize_zero s m h (hx.2.1 hd hs)
      obtain ⟨h1,h2,h3⟩ := h0
      have hh : site p u x = 0 := by simp [site,h1,h2,h3,potential_zero]
      rw [hh]; exact mul_nonneg hc hn
  · obtain ⟨h1,h2,h3,h4⟩ := show SameSite s u x from localize_one s m h (hx.1 hd)
    rw [indicator_of_notMem hd,add_zero]
    have hh : site p u x = site p s x := by simp [site,h1,h2,h3,h4]
    rw [hh]; exact le_add_of_nonneg_right (mul_nonneg hc hn)

theorem no_energy_only_piece (p : Parameters) :
    ∃ Q₀ > 0, ∀ Q : ℝ, 0 < Q → Q < Q₀ → ∀ e : ℝ, ∀ s : ℕ → QuarticDomain p,
    MinimizingSequence (quarticFunctional p Q) e s →
    ∀ (m : ℕ → Mask) (D S : ℕ → Set Space) (r : ℕ → ℝ) (B : ℝ), 0 < B →
    Tendsto (fun n => ∫ x in D n, jSite (s n) x) atTop (𝓝 0) →
    Tendsto (fun n => ∫ x in S n, shellData (s n) x) atTop (𝓝 0) →
    (∀ᶠ n in atTop, MeasurableSet (D n) ∧ MeasurableSet (S n) ∧ volume (S n) ≠ ⊤ ∧
      0 ≤ r n ∧ r n ≤ 1 ∧ volume.real (S n)*(r n)^3 ≤ B ∧ Erase (m n) (D n) (S n) (r n)) →
    Tendsto (fun n => ∫ x in D n, site p (s n) x) atTop (𝓝 0) := by
  classical
  obtain ⟨q,hq,k⟩ := small_charge_fourth p
  refine ⟨q,hq,?_⟩
  intro Q hQ hQq e s hs m D S r B hB hj hd hc
  obtain ⟨N,hN⟩ := k Q hQ hQq e s hs
  have hh : ∀ᶠ n in atTop, MeasurableSet (S n) ∧ volume (S n) ≠ ⊤ ∧
      IntegrableOn (shellData (s n)) (S n) ∧ 0 ≤ r n ∧ r n ≤ 1 ∧ volume.real (S n)*(r n)^3 ≤ B := by
    filter_upwards [hc,eventually_ge_atTop N] with n hn hnN
    obtain ⟨_,hm,hf,hr,hr1,hvol,_⟩ := hn
    refine ⟨hm,hf,Integrable.integrableOn ?_,hr,hr1,hvol⟩
    have H := (s n).2.1
    exact ((((H.1.2.2.1.add H.1.2.1).add H.2.2.2.2).add (hN n hnN).2.1).add
      (integrable_pow_six_of_memLp_six (s n).1.2.yL6))
  have he := (shell_vanishes s S r hB hd hh).const_mul (costFactor p)
  rw [mul_zero] at he
  let E := |e|+1
  have hE : 0 < E := by unfold E; positivity
  have hqf : 0 < chargeFloor Q E := by unfold chargeFloor; positivity
  let u (n : ℕ) := if h : Ready (s n) (m n) then localize (s n) (m n) h else s n
  apply removal_cost p hQ s u hs hj he
  filter_upwards [hh,hc,eventually_ge_atTop N,hj.eventually (gt_mem_nhds hqf),
    hs.2.eventually (gt_mem_nhds (show e < E by unfold E; linarith [le_abs_self e]))] with n hi hn hnN hJ hEn
  obtain ⟨hD,hS,hf,hr,hr1,_,hm⟩ := hn
  have hy : SafeField (s n).1.2 :=
    (hN n hnN).1.mono fun _ hx => ⟨hx.1,hx.2.trans (by norm_num)⟩
  have hret := retained_mass (s n) (m n) hy hD hm
  have hpos : 0 < maskJ (m n) (s n) := by
    have H := lt_of_lt_of_le hJ (mass_floor p hE (s n) (le_of_lt hEn))
    linarith
  have hrdy : Ready (s n) (m n) := ⟨hy,(hN n hnN).2.1,hpos⟩
  simp only [u,dite_eq_left hrdy]
  exact ⟨integral_nonneg (fun x => mul_nonneg (Real.exp_pos _).le (density_nonnegative _ _)),
    integral_nonneg (site_nn p _),hret,erased_local_cost _ _ hrdy hD hr1 hm
    (shell_control _ hS hf hi.2.2.1 hr hr1 one_pos).1⟩

end SSZ.M1
#print axioms SSZ.M1.retained_mass
#print axioms SSZ.M1.erased_local_cost
#print axioms SSZ.M1.no_energy_only_piece
