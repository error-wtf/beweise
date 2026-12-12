import korrektur.M1Mischterm
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology
noncomputable section
namespace SSZ.M1

def shellBudget (p : Parameters) (E : ℝ) :=
  E + E/((mstar p)^2/16) + E/cTwo p + 16*E/cFour p + fieldK*(E/cTwo p)^3

theorem rho2_integrable {p : Parameters} (s : QuarticDomain p) (hy : SafeField s.1.2) :
    Integrable (rho2 s) := by
  obtain ⟨_,_,hk⟩ := density_cube_bound p (abs_nonneg (quarticFunctional p 0 s))
  have a := (hk 0 s (le_abs_self _) (hy.mono fun _ hx => hx.2)).1
  have b := s.2.1.1.2.1
  refine (b.add a).mono_nonneg (b.aestronglyMeasurable.pow 2)
    (Eventually.of_forall fun _ => sq_nonneg _) ?_
  apply Eventually.of_forall
  intro x
  have h := density_nonnegative s.1.1 x
  change density s.1.1 x ^ 2 ≤ density s.1.1 x + density s.1.1 x ^ 3
  nlinarith only [mul_nonneg h (sq_nonneg (density s.1.1 x - 1)),sq_nonneg (density s.1.1 x)]

theorem norm_floors (p : Parameters) {Q E : ℝ} (hE : 0 < E)
    (s : QuarticDomain p) (he : quarticFunctional p Q s ≤ E) (hy : SafeField s.1.2) :
    chargeFloor Q E ≤ massJ s ∧ chargeFloor Q E/256 ≤ normSq s.1.1 := by
  have h := mass_floor p hE s he
  have j := (safe_weight hy s.2.1.1.2.1 (density_nonnegative s.1.1) (a := -4) le_rfl (by norm_num)).2
  change massJ s ≤ 256*normSq s.1.1 at j
  exact ⟨h,by linarith⟩

theorem diffuse_estimate (p : Parameters) {Q E a : ℝ} (ha : 0 < a)
    (s : QuarticDomain p) (he : quarticFunctional p Q s ≤ E) (hy : SafeField s.1.2)
    (h4 : Integrable (fun x => (fieldGradientSq s.1.2 x)^2)) :
    p.m*Q ≤ E + 512*p.m^2*a*shellBudget p E +
      (16*p.lam*p.b + 512*p.m^2*(1/a^5))*(∫ x, rho2 s x) := by
  obtain ⟨hi,hb⟩ := low_shell_mass p Q s he hy h4
  change (∫ x, shellData s x) ≤ shellBudget p E at hb
  have hr := rho2_integrable s hy
  obtain ⟨hm,hk⟩ := mix_integral s hi hr ha
  obtain ⟨_,_,hg,hv⟩ := mix_errors p s hy hm hr
  have hc := SSZPaper.charge_lower_bound Q (massJ s) p.m s.2.1.2.1
  rw [energy_parts,localPart] at he
  have ht := matterT_nonnegative s.1.1
  have h2 := W2_nonnegative p s.1.2
  have hq := W4_nonnegative p s.1.2
  have hh := hk.trans (add_le_add (mul_le_mul_of_nonneg_left hb ha.le) le_rfl)
  linarith only [hc,he,hv,hg,ht,h2,hq,mul_le_mul_of_nonneg_left hh (sq_nonneg p.m)]

theorem rho2_gap (p : Parameters) {Q E : ℝ} (hE : E < p.m*Q) :
    ∃ δ > 0, ∀ s : QuarticDomain p, quarticFunctional p Q s ≤ E → SafeField s.1.2 →
    Integrable (fun x => (fieldGradientSq s.1.2 x)^2) → δ ≤ ∫ x, rho2 s x := by
  have lim : Tendsto (fun a : ℝ => E + 512*p.m^2*a*shellBudget p E) (𝓝[>] 0) (𝓝 E) := by
    have hc : Continuous (fun a : ℝ => E + 512*p.m^2*a*shellBudget p E) := by fun_prop
    simpa using hc.continuousWithinAt (s := Ioi 0) (x := 0) |>.tendsto
  obtain ⟨a,ha,hh⟩ := ((eventually_mem_nhdsWithin).and (lim.eventually (gt_mem_nhds hE))).exists
  change 0 < a at ha
  change E + 512*p.m^2*a*shellBudget p E < p.m*Q at hh
  have hb := p.bPos
  have hl := p.lamPos
  let c := 16*p.lam*p.b + 512*p.m^2*(1/a^5)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨(p.m*Q-(E + 512*p.m^2*a*shellBudget p E))/c,div_pos (sub_pos.mpr hh) hc,?_⟩
  intro s he hy h4
  rw [div_le_iff₀ hc]
  unfold c
  linarith only [diffuse_estimate p ha s he hy h4]

theorem minimizing_rho2_gap (p : Parameters) :
    ∃ Q₀ > 0, ∀ Q : ℝ, 0 < Q → Q < Q₀ → ∃ δ > 0, ∀ e : ℝ, ∀ s : ℕ → QuarticDomain p,
    MinimizingSequence (quarticFunctional p Q) e s →
    ∀ᶠ n in atTop, Integrable (rho2 (s n)) ∧ δ ≤ ∫ x, rho2 (s n) x := by
  obtain ⟨q,hq,k⟩ := small_charge_fourth p
  refine ⟨q,hq,?_⟩
  intro Q hQ hQq
  obtain ⟨b,hb,_,hbind⟩ := quartic_strict_binding p hQ
  obtain ⟨E,h1,h2⟩ := exists_between hbind
  obtain ⟨δ,hδ,H⟩ := rho2_gap p h2
  refine ⟨δ,hδ,?_⟩
  intro e s hs
  obtain ⟨N,hN⟩ := k Q hQ hQq e s hs
  rw [SSZPaper.infimum_witness_unique _ b e hb hs.1] at h1
  filter_upwards [eventually_ge_atTop N,hs.2.eventually (gt_mem_nhds h1)] with n hn h
  have hy : SafeField (s n).1.2 :=
    (hN n hn).1.mono fun _ hx => ⟨hx.1,hx.2.trans (by norm_num)⟩
  exact ⟨rho2_integrable _ hy,H _ (le_of_lt h) hy (hN n hn).2.1⟩

end SSZ.M1
#print axioms SSZ.M1.rho2_integrable
#print axioms SSZ.M1.norm_floors
#print axioms SSZ.M1.diffuse_estimate
#print axioms SSZ.M1.rho2_gap
#print axioms SSZ.M1.minimizing_rho2_gap
