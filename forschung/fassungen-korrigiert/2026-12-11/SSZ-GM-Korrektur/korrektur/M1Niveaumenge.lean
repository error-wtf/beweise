import korrektur.M1Nichtverschwinden
import korrektur.M1Nichtverschwunden

/-! A positive level and a strictly positive lower volume bound independent
of a minimizing sequence. Markov alone only supplies an upper bound. -/
set_option autoImplicit false
noncomputable section
namespace SSZ.M1
open Set Filter MeasureTheory SSZPaper.Korrektur.Analytic
open scoped ENNReal Topology

theorem level_estimate {p : Parameters} (s : QuarticDomain p)
    {t d : ℝ} (ht : 0 < t) (hd : 0 < d) (hi : Integrable (rho2 s))
    (hs : Integrable (shellData s)) (hc : Integrable (fun x => density s.1.1 x ^ 3)) :
    (∫ x, rho2 s x) ≤ t*(∫ x, shellData s x) + d*(∫ x, density s.1.1 x ^ 3) +
      volume.real {x | t^2 ≤ rho2 s x} * (d⁻¹)^2 := by
  let A := {x | t^2 ≤ rho2 s x}
  have hm : NullMeasurableSet A volume :=
    hi.aestronglyMeasurable.aemeasurable.nullMeasurable measurableSet_Ici
  have hf : volume A < ∞ := hi.measure_ge_lt_top (by positivity)
  have he : Integrable (A.indicator (fun _ => (d⁻¹)^2)) :=
    (integrableOn_const hf.ne).integrable_indicator₀ hm
  have h : (∫ x, rho2 s x) ≤ ∫ x, (t * shellData s x + d * density s.1.1 x ^ 3)
      + A.indicator (fun _ => (d⁻¹)^2) x := by
    refine integral_mono hi (((hs.const_mul t).add (hc.const_mul d)).add he) ?_
    intro x
    have hu := density_nonnegative s.1.1 x
    have h1 := mul_nonneg ht.le (shell_positive s x).1
    have h2 := mul_nonneg hd.le (pow_nonneg hu 3)
    have h3 := indicator_nonneg (s:=A) (f:=fun _ => (d⁻¹)^2) (fun _ _ => sq_nonneg _) x
    change density s.1.1 x ^ 2 ≤ t * shellData s x + d * density s.1.1 x ^ 3 +
      A.indicator (fun _ => (d⁻¹)^2) x
    rcases le_total (density s.1.1 x) t with h|h
    · have h4 := mul_le_mul h (matter_le_shell s x).1 hu ht.le
      linarith only [h4,h2,h3]
    rcases le_total (density s.1.1 x) d⁻¹ with h'|h'
    · have hx : x ∈ A := pow_le_pow_left₀ ht.le h 2
      rw [indicator_of_mem hx]
      linarith only [h1,h2,pow_le_pow_left₀ hu h' 2]
    · have h4 := mul_le_mul_of_nonneg_right ((inv_le_iff_one_le_mul₀ hd).mp h')
        (sq_nonneg (density s.1.1 x))
      linarith only [h1,h3,h4]
  rw [integral_add (f:=fun x => t * shellData s x + d * density s.1.1 x ^ 3) ((hs.const_mul t).add (hc.const_mul d)) he,
      integral_add (hs.const_mul t) (hc.const_mul d), integral_const_mul, integral_const_mul,
      integral_indicator₀ hm,setIntegral_const,smul_eq_mul] at h
  exact h

theorem level_parameter {δ : ℝ} (hδ : 0 < δ) (B : ℝ) :
    ∃ t > 0, t * B ≤ δ/4 := by
  have hp : 0 < |B| + 1 := by positivity
  refine ⟨(δ/4)/(|B|+1),by positivity,?_⟩
  exact le_trans (mul_le_mul_of_nonneg_left ((le_abs_self B).trans (by linarith : |B| ≤ |B|+1))
    (show 0 ≤ (δ/4)/(|B|+1) by positivity)) (div_mul_cancel₀ _ hp.ne').le

theorem minimizing_positive_level (p : Parameters) :
    ∃ Q₀ > 0, ∀ Q : ℝ, 0 < Q → Q < Q₀ → ∃ ε > 0, ∃ v > 0,
    ∀ e : ℝ, ∀ s : ℕ → QuarticDomain p, MinimizingSequence (quarticFunctional p Q) e s →
    ∀ᶠ n in atTop, v ≤ volume.real {x | ε ≤ rho2 (s n) x} ∧
      volume {x | ε ≤ rho2 (s n) x} < ∞ := by
  obtain ⟨q,hq,H⟩ := minimizing_uniform_shell p
  obtain ⟨r,hr,J⟩ := minimizing_rho2_gap p
  refine ⟨min q r,lt_min hq hr,?_⟩
  intro Q hQ hQq
  obtain ⟨δ,hδ,K⟩ := J Q hQ (lt_min_iff.mp hQq).2
  obtain ⟨B,_,L⟩ := density_cube_bound p (abs_nonneg (p.m*Q))
  obtain ⟨t,ht,ht'⟩ := level_parameter hδ (shellBudget p (p.m*Q))
  obtain ⟨d,hd,hd'⟩ := level_parameter hδ B
  refine ⟨t^2,by positivity,δ/2/(d⁻¹)^2,by positivity,?_⟩
  intro e s hs
  obtain ⟨b,hb,_,hbind⟩ := quartic_strict_binding p hQ
  rw [SSZPaper.infimum_witness_unique _ b e hb hs.1] at hbind
  filter_upwards [H Q hQ (lt_min_iff.mp hQq).1 e s hs, K e s hs,
    hs.2.eventually (gt_mem_nhds hbind)] with n hn hk he
  obtain ⟨hc,hl⟩ := L Q (s n) (he.le.trans (le_abs_self _)) (hn.1.mono fun _ hx => hx.2)
  refine ⟨(div_le_iff₀ (by positivity)).mpr ?_, hk.1.measure_ge_lt_top (by positivity)⟩
  have a := level_estimate (s n) ht hd hk.1 hn.2.2.1 hc
  linarith only [a,hk.2,ht',hd',mul_le_mul_of_nonneg_left hn.2.2.2 ht.le,
    mul_le_mul_of_nonneg_left hl hd.le]

end SSZ.M1

#print axioms SSZ.M1.level_estimate
#print axioms SSZ.M1.level_parameter
#print axioms SSZ.M1.minimizing_positive_level
