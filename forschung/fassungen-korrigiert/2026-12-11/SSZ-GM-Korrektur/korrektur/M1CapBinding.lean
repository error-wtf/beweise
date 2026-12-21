import korrektur.M1Bindung

/-!
# M1CapBinding — Nichtleerheit und strikte Bindung für das gedeckelte Modell (T03)

Dieses Modul beweist für jede positive Deckelschranke `cap > 0` und jede positive Ladung `Q > 0`:
1. `cap_nonempty`: `Nonempty (CapDomain p cap)` (Vakuum-Segment `y = 0` mit `kollapsDaten`).
2. `cap_strict_binding`: `∃ u : CapDomain p cap, capFunctional p cap Q u < p.m * Q`.
   Der Beweis verwendet exakt die bereits bewährte Testprofilfamilie aus `M1Bindung`
   (`R = t⁻³`, `a = -t⁴`) mit genügend kleinem `t > 0`, sodass `t⁴ ≤ cap` und damit
   `-cap ≤ -t⁴ * Θ(x/R) ≤ 0` überall gilt.
-/

namespace SSZ.M1

open MeasureTheory Filter SSZPaper.Korrektur.Analytic
open scoped Topology ContDiff

private theorem cap_binding_of_trial_family (p : Parameters) {cap Q A B : ℝ}
    (hcap : 0 < cap) (hQ : 0 < Q) (_hA : 0 ≤ A) (_hB : 0 ≤ B)
    (htrial : ∀ t : ℝ, 0 < t → t < 1 → t^4 ≤ cap →
      ∃ u : CapDomain p cap,
        capFunctional p cap Q u ≤ p.m * Q * Real.exp (-t^4) + A * t^6 + B * t^5) :
    ∃ u : CapDomain p cap, capFunctional p cap Q u < p.m * Q := by
  have hm := p.mPos
  have hL : Tendsto (fun t : ℝ => (1 - Real.exp (-t^4)) / t^4) (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun s : ℝ => Real.exp (-s)) (-1) 0 := by
      have h1 : HasDerivAt Real.exp (Real.exp (-0)) (-0) := Real.hasDerivAt_exp (-0)
      have h2 := h1.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
      simpa [Function.comp_def] using h2
    have hslope : Tendsto (fun s : ℝ => (1 - Real.exp (-s)) / s) (𝓝[≠] 0) (𝓝 1) := by
      have h := hd.tendsto_slope_zero
      have hneg := h.neg
      simp only [neg_neg, smul_eq_mul, Real.exp_zero, neg_zero] at hneg
      refine hneg.congr fun s => ?_
      ring
    have hpow : Tendsto (fun t : ℝ => t^4) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using ((continuous_pow 4).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
        (by filter_upwards [self_mem_nhdsWithin] with t ht; exact pow_ne_zero 4 (ne_of_gt ht))
    exact hslope.comp hpow
  have hR : Tendsto (fun t : ℝ => A * t^2 + B * t) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ => A * t^2 + B * t) := by fun_prop
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hev1 : ∀ᶠ t : ℝ in 𝓝[>] 0, p.m * Q / 2 < p.m * Q * ((1 - Real.exp (-t^4)) / t^4) := by
    have h := (hL.const_mul (p.m * Q))
    rw [mul_one] at h
    exact h.eventually (lt_mem_nhds (by linarith [mul_pos hm hQ] : p.m * Q / 2 < p.m * Q))
  have hev2 : ∀ᶠ t : ℝ in 𝓝[>] 0, A * t^2 + B * t < p.m * Q / 2 :=
    hR.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < p.m * Q / 2))
  have hev3 : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 ∧ t^4 ≤ cap := by
    filter_upwards [self_mem_nhdsWithin,
      (continuous_id.tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      ((continuous_pow 4).tendsto (0 : ℝ) |>.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (by simpa using hcap))] with t h1 h2 h3
    exact ⟨h1, h2, h3.le⟩
  obtain ⟨t, ht1, ht2, ht3⟩ := (hev1.and (hev2.and hev3)).exists
  obtain ⟨u, hu⟩ := htrial t ht3.1 ht3.2.1 ht3.2.2
  have ht4_pos : 0 < t^4 := pow_pos ht3.1 4
  have hmul := mul_lt_mul_of_pos_right (lt_trans ht2 ht1) ht4_pos
  have hsimp : p.m * Q * ((1 - Real.exp (-t^4)) / t^4) * t^4 =
      p.m * Q - p.m * Q * Real.exp (-t^4) := by
    rw [mul_assoc, div_mul_cancel₀ _ ht4_pos.ne']
    ring
  have hsimp2 : (A * t^2 + B * t) * t^4 = A * t^6 + B * t^5 := by ring
  rw [hsimp, hsimp2] at hmul
  exact ⟨u, by linarith⟩

/-- Nichtleerheit von `CapDomain p cap` für jedes `cap > 0` (Vakuum-Segment `y = 0`). -/
theorem cap_nonempty (p : Parameters) (cap : ℝ) (hcap : 0 < cap) :
    Nonempty (CapDomain p cap) := by
  let D := kollapsDaten
  have hadm := kollaps_admissible p D one_pos 0
  have hbd : ∀ᵐ x ∂(volume : Measure Space), -cap ≤ (kollapsSegment D 1 one_pos 0).y x ∧
      (kollapsSegment D 1 one_pos 0).y x ≤ 0 := by
    refine Filter.Eventually.of_forall fun x => ?_
    simp [kollapsSegment_y]
    linarith
  exact ⟨⟨(kollapsMatter D 1 one_pos, kollapsSegment D 1 one_pos 0), hadm, hbd⟩⟩

/-- Strikte Bindung im gedeckelten Modell für alle `cap > 0` und alle `Q > 0`:
    es existiert ein zulässiges Profil mit Energie strikt unterhalb `m * Q`. -/
theorem cap_strict_binding (p : Parameters) (cap : ℝ) (hcap : 0 < cap) (Q : ℝ) (hQ : 0 < Q) :
    ∃ u : CapDomain p cap, capFunctional p cap Q u < p.m * Q := by
  let D := kollapsDaten
  let I := ∫ x, D.h x ^ 2
  let T := ∫ x, gradSq D.h x
  let U := ∫ x, gradSq D.Θ x
  have hI : 0 < I := integral_square_pos D.hSmooth.continuous D.hSupp D.hEins
  have hT : 0 ≤ T := integral_nonneg (gradSq_nonneg _)
  have hU : 0 ≤ U := integral_nonneg (gradSq_nonneg _)
  have hm := p.mPos
  have hG := p.GPos
  apply cap_binding_of_trial_family p hcap hQ
    (A := Q / (2 * p.m) / I * T) (B := U / (8 * Real.pi * p.G))
    (by positivity) (by positivity)
  intro t ht _ htcap
  let R := (t^3)⁻¹
  let N := Q / (2 * p.m) * Real.exp (-3 * t^4)
  let c := Real.sqrt (N / (R^3 * I))
  have hR : 0 < R := by unfold R; positivity
  have hN : 0 < N := by unfold N; positivity
  have hc : 0 < c := by unfold c; positivity
  have hc2 : c^2 = N / (R^3 * I) := Real.sq_sqrt (by positivity)
  have heq : c^2 * (R^3 * I) = N := by rw [hc2]; field_simp
  let a := -(t^4)
  have ha : a ≤ 0 := neg_nonpos.mpr (by positivity)
  -- Skaliertes Materieprofil `f(x) = c * D.h(R⁻¹ • x)` und gedeckeltes Segmentfeld `y(x) = a * D.Θ(R⁻¹ • x)`
  let b : Space → ℝ := fun x => c * D.h (R⁻¹ • x)
  have hb_sm : ContDiff ℝ ∞ b := contDiff_const.mul (contDiff_comp_smul D.hSmooth R⁻¹)
  have hb_sp : HasCompactSupport b :=
    hasCompactSupport_const_mul (hasCompactSupport_comp_smul D.hSupp (inv_ne_zero hR.ne')) c
  let f : MatterProfile := bumpMatter b hb_sm hb_sp
  let y : SegmentProfile := kollapsSegment D R hR a
  have hdens : density f = fun x => c^2 * D.h (R⁻¹ • x) ^ 2 := by
    ext x
    change b x ^ 2 + 0 ^ 2 = c^2 * D.h (R⁻¹ • x) ^ 2
    simp [b, mul_pow]
  have hgrad : matterGradientSq f = fun x => c^2 * gradSq (fun z => D.h (R⁻¹ • z)) x := by
    ext x
    have hpt : ∀ i : Fin 3, partialD b i x = c * partialD (fun z => D.h (R⁻¹ • z)) i x := fun i => by
      have hd : HasFDerivAt b (c • fderiv ℝ (fun z => D.h (R⁻¹ • z)) x) x :=
        ((contDiff_comp_smul D.hSmooth R⁻¹).differentiable (by simp) x).hasFDerivAt.const_mul c
      have h := congrArg (fun L => L (Pi.single i 1)) hd.fderiv
      simpa [partialD, smul_apply] using h
    change ∑ i : Fin 3, (partialD b i x ^ 2 + (0 : ℝ) ^ 2) = c^2 * gradSq (fun z => D.h (R⁻¹ • z)) x
    simp only [gradSq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [hpt i]; ring
  have hN_eq : normSq f = N := by
    rw [normSq, hdens, integral_const_mul, integral_sq_comp_smul hR, ← heq]
  have hT_eq : matterT f = c^2 * (R * T) := by
    rw [matterT, hgrad, integral_const_mul, integral_gradSq_comp_smul D.hSmooth hR]
  have hJ_eq : weightedNorm f y = Real.exp (-4 * a) * N := by
    rw [weightedNorm, kollapsSegment_y, hdens]
    have hpt : (fun x => Real.exp (-4 * (a * D.Θ (R⁻¹ • x))) * (c^2 * D.h (R⁻¹ • x) ^ 2)) =
        (fun x => (Real.exp (-4 * a) * c^2) * D.h (R⁻¹ • x) ^ 2) := by
      ext x
      by_cases hx : D.h (R⁻¹ • x) = 0
      · simp [hx]
      · have hθ := D.ΘEins (R⁻¹ • x) hx; rw [hθ, mul_one]; ring
    rw [hpt, integral_const_mul, integral_sq_comp_smul hR, ← heq]; ring
  have hsupp_hR_sq : HasCompactSupport (fun x => D.h (R⁻¹ • x) ^ 2) :=
    (hasCompactSupport_comp_smul D.hSupp (inv_ne_zero hR.ne')).mono fun x hx h0 => hx (by simp [h0])
  have hsupp_b2 : HasCompactSupport (fun x => b x ^ 2) :=
    hb_sp.mono fun x hx h0 => hx (by simp [h0])
  have hsupp_pot : HasCompactSupport (fun x => potential p (b x ^ 2)) :=
    hsupp_b2.mono fun x hx h0 => hx (by simp [h0, potential_zero])
  have hcont_pot : Continuous (fun x => potential p (c^2 * D.h (R⁻¹ • x) ^ 2)) := by
    have h1 := continuous_potential_sq p hb_sm.continuous
    refine h1.congr fun x => by simp [b, mul_pow]
  have hcont_exp2 : Continuous (fun x => Real.exp (-2 * (a * D.Θ (R⁻¹ • x)))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul (contDiff_comp_smul D.ΘSmooth R⁻¹).continuous))
  have hcont_exp4 : Continuous (fun x => Real.exp (-4 * (a * D.Θ (R⁻¹ • x)))) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.mul (contDiff_comp_smul D.ΘSmooth R⁻¹).continuous))
  have hV_le : weightedV p f y ≤ Real.exp (-2 * a) * (p.m^2 * N) := by
    rw [weightedV, kollapsSegment_y, hdens]
    have hsupp_pot' : HasCompactSupport (fun x => potential p (c^2 * D.h (R⁻¹ • x) ^ 2)) :=
      hsupp_pot.mono fun x hx h0 => hx (by
        have h1 : c^2 * D.h (R⁻¹ • x) ^ 2 = b x ^ 2 := by simp [b, mul_pow]
        simpa [h1] using h0)
    have hpot_int : Integrable (fun x => Real.exp (-2 * (a * D.Θ (R⁻¹ • x))) *
        potential p (c^2 * D.h (R⁻¹ • x) ^ 2)) volume :=
      (hcont_exp2.mul hcont_pot).integrable_of_hasCompactSupport hsupp_pot'.mul_left
    have hdom_int : Integrable (fun x => (Real.exp (-2 * a) * p.m^2 * c^2) * D.h (R⁻¹ • x) ^ 2) volume :=
      (((contDiff_comp_smul D.hSmooth R⁻¹).continuous.pow 2).integrable_of_hasCompactSupport
        hsupp_hR_sq).const_mul _
    calc ∫ x, Real.exp (-2 * (a * D.Θ (R⁻¹ • x))) * potential p (c^2 * D.h (R⁻¹ • x) ^ 2)
        ≤ ∫ x, (Real.exp (-2 * a) * p.m^2 * c^2) * D.h (R⁻¹ • x) ^ 2 := by
          refine integral_mono hpot_int hdom_int fun x => ?_
          by_cases hx : D.h (R⁻¹ • x) = 0
          · simp [hx, potential_zero]
          · have hθ := D.ΘEins (R⁻¹ • x) hx
            rw [hθ, mul_one]
            have hpu := concrete_potential_upper p (c^2 * D.h (R⁻¹ • x) ^ 2) (by positivity)
            have := mul_le_mul_of_nonneg_left hpu (Real.exp_nonneg (-2 * a))
            linarith
      _ = (Real.exp (-2 * a) * p.m^2 * c^2) * (R^3 * I) := by
          rw [integral_const_mul, integral_sq_comp_smul hR]
      _ = Real.exp (-2 * a) * (p.m^2 * N) := by rw [← heq]; ring
  have hW2_eq : W2 p y = a^2 * R * U / (8 * Real.pi * p.G) := kollaps_W2 p D hR a
  have hbd : ∀ᵐ x ∂(volume : Measure Space), -cap ≤ y.y x ∧ y.y x ≤ 0 := by
    refine Filter.Eventually.of_forall fun x => ?_
    change -cap ≤ a * ΘBump (R⁻¹ • x) ∧ a * ΘBump (R⁻¹ • x) ≤ 0
    have hΘ0 : 0 ≤ ΘBump (R⁻¹ • x) := ΘBump.nonneg
    have hΘ1 : ΘBump (R⁻¹ • x) ≤ 1 := ΘBump.le_one
    constructor <;> nlinarith [pow_nonneg ht.le 4]
  have hadm : GravityAdmissible p f y := by
    have hbase := kollaps_admissible p D hR a
    have hdens_b : ∀ x, density f x = b x ^ 2 := fun x => by rw [hdens]; simp [b, mul_pow]
    have hsupp_pot' : HasCompactSupport (fun x => potential p (density f x)) :=
      hsupp_pot.mono fun x hx h0 => hx (by simpa [hdens_b x] using h0)
    have hsupp_dens : HasCompactSupport (density f) :=
      hsupp_b2.mono fun x hx h0 => hx (by simpa [hdens_b x] using h0)
    refine ⟨⟨by rw [hN_eq]; exact hN, ?_, ?_, ?_⟩, ?_, ?_, ?_, hbase.2.2.2.2⟩
    · rw [hdens]
      exact (((contDiff_comp_smul D.hSmooth R⁻¹).continuous.pow 2).integrable_of_hasCompactSupport
        hsupp_hR_sq).const_mul _
    · rw [hgrad]
      exact ((hbase.1.2.2.1.congr (ae_of_all _ fun x => by
        rw [kollapsMatter_gradientSq D hR]))).const_mul _
    · exact (by rw [hdens]; exact hcont_pot : Continuous (fun x => potential p (density f x)))
        |>.integrable_of_hasCompactSupport hsupp_pot'
    · rw [hJ_eq]; positivity
    · exact (by rw [kollapsSegment_y]; exact hcont_exp4.mul (by rw [hdens]; exact (continuous_const.mul ((contDiff_comp_smul D.hSmooth R⁻¹).continuous.pow 2))) :
          Continuous (fun x => Real.exp (-4 * y.y x) * density f x))
        |>.integrable_of_hasCompactSupport hsupp_dens.mul_left
    · exact (by rw [kollapsSegment_y, hdens]; exact hcont_exp2.mul hcont_pot :
          Continuous (fun x => Real.exp (-2 * y.y x) * potential p (density f x)))
        |>.integrable_of_hasCompactSupport hsupp_pot'.mul_left
  refine ⟨⟨(f, y), hadm, hbd⟩, ?_⟩
  change Q^2 / (4 * weightedNorm f y) + matterT f + weightedV p f y + W2 p y ≤ _
  rw [hJ_eq, hT_eq, hW2_eq]
  have hbal : Q^2 / (4 * (Real.exp (-4 * a) * N)) + Real.exp (-2 * a) * (p.m^2 * N) =
      p.m * Q * Real.exp (-t^4) := by
    simpa [a, N] using balanced_terms p.m Q (t^4) hm hQ
  have hT_ub : c^2 * (R * T) ≤ Q / (2 * p.m) / I * T * t^6 := by
    rw [hc2, show N / (R^3 * I) * (R * T) = N / I * T * t^6 by unfold R; field_simp]
    have hN' : N ≤ Q / (2 * p.m) :=
      mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith [show 0 ≤ t^4 by positivity]))
    gcongr
  have hU_eq : a^2 * R * U / (8 * Real.pi * p.G) = U / (8 * Real.pi * p.G) * t^5 := by
    unfold a R; field_simp
  linarith [hV_le, hT_ub, hU_eq, hbal]

#print axioms SSZ.M1.cap_nonempty
#print axioms SSZ.M1.cap_strict_binding

end SSZ.M1
