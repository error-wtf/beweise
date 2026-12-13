import korrektur.M1Restmasse
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology ENNReal
noncomputable section
namespace SSZ.M1

theorem shell_mass_removal (p : Parameters) :
    ∃ Q₀ > 0, ∀ Q : ℝ, 0 < Q → Q < Q₀ → ∀ e : ℝ, ∀ s : ℕ → QuarticDomain p,
    MinimizingSequence (quarticFunctional p Q) e s →
    ∀ (m k : ℕ → Mask) (D S : ℕ → Set Space) (r : ℕ → ℝ) (B : ℝ), 0 < B →
    Tendsto (fun n => ∫ x in D n, jSite (s n) x) atTop (𝓝 0) →
    Tendsto (fun n => ∫ x in S n, shellData (s n) x) atTop (𝓝 0) →
    (∀ᶠ n in atTop, MeasurableSet (D n) ∧ MeasurableSet (S n) ∧ volume (S n) ≠ ⊤ ∧
      0 ≤ r n ∧ r n ≤ 1 ∧ volume.real (S n)*(r n)^3 ≤ B ∧ Erase (m n) (D n) (S n) (r n) ∧
      (∀ᵐ x ∂volume,
        (x ∉ D n → FlatMask (k n) x 0) ∧ (x ∈ D n → x ∉ S n → FlatMask (k n) x 1) ∧
        (x ∈ S n → ∀ i, |partialD (k n).a i x| ≤ r n))) →
    Tendsto (fun n => ∫ x in D n, shellData (s n) x) atTop (𝓝 0) := by
  obtain ⟨q,hq,H⟩ := no_energy_only_piece p
  obtain ⟨q1,hq1,K⟩ := small_charge_fourth p
  refine ⟨min q q1,lt_min hq hq1,?_⟩
  intro Q hQ hQq e s hs m k D S r B hB hj hd hc
  obtain ⟨N,hN⟩ := K Q hQ (lt_min_iff.mp hQq).2 e s hs
  have he := H Q hQ (lt_min_iff.mp hQq).1 e s hs m D S r B hB hj hd (by
    filter_upwards [hc] with n hn
    obtain ⟨a,b,c,d,f,g,h,_⟩ := hn
    exact ⟨a,b,c,d,f,g,h⟩)
  have tail : ∀ᶠ n in atTop, SafeField (s n).1.2 ∧ Integrable (shellData (s n)) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hy : SafeField (s n).1.2 :=
      (hN n hn).1.mono fun _ hx => ⟨hx.1,hx.2.trans (by norm_num)⟩
    exact ⟨hy,(low_shell_mass p Q _ le_rfl hy (hN n hn).2.1).1⟩
  let w (n : ℕ) := shellError (s n) (S n) (r n)
  have hw : Tendsto (fun n => ∫ x, w n x) atTop (𝓝 0) := by
    apply shell_vanishes s S r hB hd
    filter_upwards [hc,tail] with n hn ht
    obtain ⟨_,a,b,c,d,f,_⟩ := hn
    exact ⟨a,b,ht.2.integrableOn,c,d,f⟩
  let y (n : ℕ) := maskedField (k n) (s n).1.2
  have ha := (he.add hj).const_mul (restK p)
  rw [zero_add,mul_zero] at ha
  have hlim := ha.add ((((ha.add (hw.const_mul 6)).pow 3).const_mul fieldK).add hw)
  simp only [mul_zero,add_zero,zero_pow (by decide : (3:ℕ) ≠ 0)] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun n => integral_nonneg fun x => (shell_positive (s n) x).1) ?_
  filter_upwards [hc,tail] with n hn ht
  obtain ⟨hD,hS,hf,hr,hr1,_,_,hk⟩ := hn
  have wi : Integrable (w n) := (shell_control _ hS hf ht.2.integrableOn hr hr1 one_pos).1
  have ji : Integrable (jSite (s n)) := (s n).2.1.2.2.1
  have si := (site_integral p (s n)).1
  have yi := integrable_pow_six_of_memLp_six (s n).1.2.yL6
  have fi := integrable_fieldGradientSq (s n).1.2
  have hrest := rest_gradient p (s n) (k n) hk
  let a := restK p*((∫ x in D n, site p (s n) x)+(∫ x in D n, jSite (s n) x))
  have hd0 : (∫ x in D n, shellData (s n) x) ≤ a + ∫ x in D n, (s n).1.2.y x ^ 6 := by
    unfold a
    rw [← integral_add si.integrableOn ji.integrableOn,← integral_const_mul,
      ← integral_add (by exact (si.add ji).integrableOn.const_mul _) yi.integrableOn]
    refine integral_mono_ae ht.2.integrableOn
      (((si.add ji).const_mul _).add yi).integrableOn ?_
    exact (ae_restrict_of_ae ht.1).mono fun x hx => site_dominates p _ x hx
  have hF : (∫ x in D n, fieldGradientSq (s n).1.2 x) ≤ a := by
    unfold a
    rw [← integral_add si.integrableOn ji.integrableOn,← integral_const_mul]
    refine integral_mono_ae fi.integrableOn ((si.add ji).const_mul _).integrableOn ?_
    filter_upwards [ae_restrict_of_ae ht.1] with x hx
    have hh := site_dominates p (s n) x hx
    unfold shellData at hh
    have hT : 0 ≤ matterGradientSq (s n).1.1 x := by unfold matterGradientSq; positivity
    change fieldGradientSq (s n).1.2 x ≤ restK p*(site p (s n) x+jSite (s n) x)
    linarith only [hh,hT,density_nonnegative (s n).1.1 x,sq_nonneg (fieldGradientSq (s n).1.2 x)]
  have gy : (∫ x, fieldGradientSq (y n) x) ≤ a+6*(∫ x, w n x) := by
    apply le_trans _ (add_le_add hF le_rfl)
    rw [← integral_indicator hD,← integral_const_mul,← integral_add (fi.indicator hD) (wi.const_mul _)]
    exact integral_mono_ae (integrable_fieldGradientSq _) ((fi.indicator hD).add (wi.const_mul _))
      (hrest.mono fun _ hx => hx.1)
  have hy : (∫ x in D n, (s n).1.2.y x ^ 6) ≤ (∫ x, (y n).y x ^ 6) + ∫ x, w n x := by
    have yy := integrable_pow_six_of_memLp_six (y n).yL6
    rw [← integral_indicator hD,← integral_add yy wi]
    exact integral_mono_ae (yi.indicator hD) (yy.add wi) (hrest.mono fun _ hx => hx.2)
  exact hd0.trans (add_le_add le_rfl (hy.trans (add_le_add
    ((homogeneous_field (y n)).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (integral_nonneg (fieldGradient_nonnegative _)) gy _)
      (by unfold fieldK; positivity))) le_rfl)))

end SSZ.M1
#print axioms SSZ.M1.shell_mass_removal
