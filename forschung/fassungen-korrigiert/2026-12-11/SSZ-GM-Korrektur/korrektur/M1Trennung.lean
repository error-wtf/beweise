import korrektur.M1Schnittkosten
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology
noncomputable section
namespace SSZ.M1

def jSite {p : Parameters} (u : QuarticDomain p) (x : Space) :=
  Real.exp (-4*u.1.2.y x)*density u.1.1 x

theorem j_cut_bound (p : Parameters) (u v : QuarticDomain p) (x : Space) {r : ℝ}
    (hc : CutAt p u v x r) (hy : 1/4 ≤ Real.exp (u.1.2.y x)) :
    0 ≤ jSite v x ∧ jSite v x ≤ 256*transitionCost u r x := by
  obtain ⟨a,_,ha,ha1,_,hd,he,_⟩ := hc.product
  refine ⟨mul_nonneg (Real.exp_pos _).le (density_nonnegative _ _),?_⟩
  have h : 1/4 ≤ Real.exp (v.1.2.y x) := by
    rw [he]
    rcases le_total 0 (u.1.2.y x) with h|h
    · linarith [Real.one_le_exp_iff.mpr (mul_nonneg ha h)]
    · exact hy.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hw : Real.exp (-4*v.1.2.y x) ≤ 256 := by
    rw [neg_mul, Real.exp_neg, inv_eq_one_div, show (4:ℝ)*v.1.2.y x = ↑(4:ℕ)*v.1.2.y x by norm_num,
      Real.exp_nat_mul]
    exact (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < (1/4)^4)
      (pow_le_pow_left₀ (by norm_num) h 4)).trans (by norm_num)
  refine mul_le_mul hw ?_ (density_nonnegative _ _) (by norm_num)
  rw [hd]
  refine (mul_le_of_le_one_left (density_nonnegative _ _) (show a^2 ≤ 1 by nlinarith)).trans ?_
  have hT : 0 ≤ matterGradientSq u.1.1 x := by unfold matterGradientSq; positivity
  unfold transitionCost
  linarith [fieldGradient_nonnegative u.1.2 x,sq_nonneg (fieldGradientSq u.1.2 x),
    sq_nonneg (r*u.1.2.y x),Even.pow_nonneg (by decide : Even 4) (r*u.1.2.y x)]

def Transition (p : Parameters) (s u v : QuarticDomain p) (x : Space) (r w : ℝ) :=
  (site p u x + site p v x = site p s x ∧ jSite u x + jSite v x = jSite s x) ∨
    (CutAt p s u x r ∧ CutAt p s v x r ∧ transitionCost s r x ≤ w)

theorem split_estimate (p : Parameters) (s u v : QuarticDomain p) {r : ℝ} (hr : r ≤ 1)
    {w : Space → ℝ} (hw : Integrable w)
    (hy : ∀ᵐ x ∂volume, 1/4 ≤ Real.exp (s.1.2.y x) ∧ Real.exp (s.1.2.y x) ≤ 4)
    (ht : ∀ᵐ x ∂volume, 0 ≤ w x ∧ Transition p s u v x r (w x)) :
    localPart p u + localPart p v ≤ localPart p s + 2*costFactor p*(∫ x, w x) ∧
    |massJ u + massJ v - massJ s| ≤ 512*(∫ x, w x) := by
  have h0 := p.GPos
  have hc : 0 ≤ costFactor p := by unfold costFactor cTwo cFour; positivity
  obtain ⟨sa,ea⟩ := site_integral p s
  obtain ⟨sb,eb⟩ := site_integral p u
  obtain ⟨sc,ec⟩ := site_integral p v
  constructor
  · rw [← ea,← eb,← ec,← integral_add sb sc,← integral_const_mul,← integral_add sa (hw.const_mul _)]
    refine integral_mono_ae (sb.add sc) (sa.add (hw.const_mul _)) ?_
    filter_upwards [ht,hy] with x hx h
    rcases hx with ⟨hn,hx|⟨a,b,c⟩⟩
    · exact hx.1.le.trans (le_add_of_nonneg_right (by positivity))
    · have h1 := (cut_site_bound p s u x hr a h).trans (mul_le_mul_of_nonneg_left c hc)
      have h2 := (cut_site_bound p s v x hr b h).trans (mul_le_mul_of_nonneg_left c hc)
      change site p u x + site p v x ≤ site p s x + 2*costFactor p*w x
      linarith [site_nn p s x]
  · have ja : Integrable (jSite s) := s.2.1.2.2.1
    have jb : Integrable (jSite u) := u.2.1.2.2.1
    have jc : Integrable (jSite v) := v.2.1.2.2.1
    change |(∫ x, jSite u x)+(∫ x, jSite v x)-(∫ x, jSite s x)| ≤ _
    rw [← integral_add jb jc,← integral_sub (by exact jb.add jc) ja,← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans (integral_mono_ae
      ((jb.add jc).sub ja).abs (hw.const_mul _) ?_)
    filter_upwards [ht,hy] with x hx h
    change |jSite u x + jSite v x - jSite s x| ≤ 512*w x
    rcases hx with ⟨hn,hx|⟨a,b,c⟩⟩
    · rw [hx.2,sub_self,abs_zero]; positivity
    · obtain ⟨h1,h2⟩ := j_cut_bound p s u x a h.1
      obtain ⟨h3,h4⟩ := j_cut_bound p s v x b h.1
      have hr0 : 0 ≤ r := by
        obtain ⟨_,g,_,_,hg,_⟩ := a.product
        exact (abs_nonneg _).trans (hg 0)
      have idc : CutAt p s s x r := by
        refine ⟨1,fun _ => 0,zero_le_one,le_rfl,?_⟩
        simp [hr0]
      obtain ⟨h5,h6⟩ := j_cut_bound p s s x idc h.1
      rw [abs_le]
      constructor <;> linarith

theorem no_transition_split (p : Parameters) {Q e a b : ℝ} (hQ : 0 < Q)
    (ha : 0 < a) (hb : 0 < b) (s u v : ℕ → QuarticDomain p)
    (hs : MinimizingSequence (quarticFunctional p Q) e s)
    (hu : Tendsto (fun n => massJ (u n)) atTop (𝓝 a))
    (hv : Tendsto (fun n => massJ (v n)) atTop (𝓝 b))
    (r : ℕ → ℝ) (w : ℕ → Space → ℝ)
    (hw : Tendsto (fun n => ∫ x, w n x) atTop (𝓝 0))
    (hc : ∀ᶠ n in atTop, r n ≤ 1 ∧ Integrable (w n) ∧
      (∀ᵐ x ∂volume, 1/4 ≤ Real.exp ((s n).1.2.y x) ∧ Real.exp ((s n).1.2.y x) ≤ 4) ∧
      (∀ᵐ x ∂volume, 0 ≤ w n x ∧ Transition p (s n) (u n) (v n) x (r n) (w n x))) : False := by
  have he := hc.mono fun n hn => split_estimate p (s n) (u n) (v n) hn.1 hn.2.1 hn.2.2.1 hn.2.2.2
  have hd : Tendsto (fun n => massJ (u n) + massJ (v n) - massJ (s n)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    have hh := hw.const_mul 512
    rw [mul_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => abs_nonneg _) (he.mono fun _ hn => hn.2)
  have hj := (hu.add hv).sub hd
  simp only [sub_zero,sub_sub_cancel] at hj
  have hL := hw.const_mul (2*costFactor p)
  rw [mul_zero] at hL
  exact no_local_split p hQ ha hb s u v hs hj hu hv hL (he.mono fun _ hn => hn.1)

end SSZ.M1
#print axioms SSZ.M1.j_cut_bound
#print axioms SSZ.M1.split_estimate
#print axioms SSZ.M1.no_transition_split
