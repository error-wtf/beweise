import korrektur.M1Ringgeometrie

/-!
# Ausschluss einer äußeren Restmasse

Zunächst werden nur die beiden skalaren J-Massen entlang einer
gemeinsamen Teilfolge kompakt gemacht. Die innere bleibt positiv.
Eine positive äußere J-Masse widerspricht der strikten Subadditivität.
Bei verschwindender äußerer J-Masse entfernt die Restenergieabschätzung
auch die übrigen Anteile der äußeren Schalenmasse.
-/
set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic Filter Set
open scoped ContDiff ENNReal Convolution Topology
noncomputable section
namespace SSZ.M1

theorem radial_mask_subsequence {p : Parameters} (s : ℕ → QuarticDomain p)
    (a : ℕ → Space) (R : ℕ → ℝ) (hp : ∀ n, 0 < R n) (ht : Tendsto R atTop atTop)
    {c K : ℝ} (hc : 0 < c)
    (hm : ∀ᶠ n in atTop, c ≤ ∫ x in EuBall (a n) 2, density (s n).1.1 x)
    (hs : ∀ᶠ n in atTop, SafeField (s n).1.2 ∧
      Integrable (shellData (s n)) ∧ (∫ x, shellData (s n) x) ≤ K) :
    ∃ α β : ℝ, 0 < α ∧ 0 ≤ β ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => maskJ (radialMask (a (φ n)) (R (φ n)) (hp (φ n))) (s (φ n)))
        atTop (𝓝 α) ∧
      Tendsto (fun n => maskJ (complementMask (radialMask (a (φ n)) (R (φ n)) (hp (φ n))))
        (s (φ n))) atTop (𝓝 β) := by
  let m n := radialMask (a n) (R n) (hp n)
  let f (n : ℕ) := (maskJ (m n) (s n), maskJ (complementMask (m n)) (s n))
  have h : ∀ᶠ n in atTop, f n ∈ Icc ((1/256)*c) (256*K) ×ˢ Icc 0 (256*K) := by
    filter_upwards [hs, hm, ht.eventually (eventually_ge_atTop 2)] with n hn hm' hR
    have H (x : Space) (hx : x ∈ EuBall (a n) 2) : (m n).a x = 1 :=
      (radialMask_inside (hp n) (euBall_nested _ (by norm_num) hR hx)).1
    have hl := maskJ_floor (s n) (m n) hn.1 (measurableSet_EuBall _ _) H
    exact ⟨⟨(mul_le_mul_of_nonneg_left hm' (by norm_num : (0:ℝ) ≤ 1/256)).trans hl,
      (maskJ_range _ _ hn.1 hn.2.1 hn.2.2).2⟩,maskJ_range _ _ hn.1 hn.2.1 hn.2.2⟩
  obtain ⟨v,hv,φ,hφ,hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' h.frequently
  exact ⟨v.1,v.2,lt_of_lt_of_le (by positivity) hv.1.1,hv.2.1,φ,hφ,
    (continuous_fst.tendsto v).comp hlim, (continuous_snd.tendsto v).comp hlim⟩

theorem outer_jsite_vanishes {p : Parameters} (s : ℕ → QuarticDomain p)
    (a : ℕ → Space) (R : ℕ → ℝ) (hp : ∀ n, 0 < R n)
    (hs : ∀ᶠ n in atTop, SafeField (s n).1.2 ∧ Integrable (shellData (s n)))
    (hd : Tendsto (fun n => ∫ x in annulus (a n) (R n), shellData (s n) x) atTop (𝓝 0))
    (hk : Tendsto (fun n => maskJ (complementMask (radialMask (a n) (R n) (hp n))) (s n))
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x in (EuBall (a n) (R n))ᶜ, jSite (s n) x) atTop (𝓝 0) := by
  have hh := hk.add (hd.const_mul 256)
  rw [mul_zero,add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
    (Eventually.of_forall fun _ => integral_nonneg fun _ =>
      mul_nonneg (Real.exp_pos _).le (density_nonnegative _ _)) ?_
  filter_upwards [hs] with n hn
  have hj := (abs_sub_le_iff.mp
    (radial_maskJ_compare (s n) hn.1 hn.2 (a n) (hp n)).2).2
  exact sub_le_iff_le_add'.mp hj

end SSZ.M1
#print axioms SSZ.M1.radial_mask_subsequence
#print axioms SSZ.M1.outer_jsite_vanishes
