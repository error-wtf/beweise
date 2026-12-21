import korrektur.M1CapDichotomy

/-!
# M1CapNoSplit — Dichotomieausschluss und Materie-Tightness (T05)

Dieses Modul beweist:
1. `cap_no_mask_split`: Ausschluss von Dichotomie entlang radialer Schalen
   mittels `cap_energy_split_le`, `capInfimum_strict_subadditivity` und
   `capInfimum_continuous_at`.
2. `cap_minimizing_tight_bounds`: Für jede minimierende Folge im gedeckelten Modell
   existieren eine streng monotone Teilfolge und Translationen, sodass die
   Materiedichte modulo Translation straff ist (`∀ ε > 0, ∃ R > 0, ∀ n, ∫_{B(0,R)ᶜ} ρ_n < ε`).
-/

set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic Filter Set
open scoped Topology BigOperators

namespace SSZ.M1

noncomputable section

/-! ## 1. Ausschluss von Dichotomie entlang radialer Masken -/

private theorem measurableSet_euBall (a : Space) (R : ℝ) : MeasurableSet (EuBall a R) :=
  (isOpen_lt (by unfold Esq; fun_prop) continuous_const).measurableSet

theorem cap_no_mask_split (p : Parameters) {cap Q e : ℝ}
    (hcap : 0 < cap) (hQ : 0 < Q) (_he : e < p.m * Q)
    (seq : ℕ → CapDomain p cap) (hmin : MinimizingSequence (capFunctional p cap Q) e seq)
    (a : ℕ → Space) (R : ℕ → ℝ) (hR : ∀ n, 0 < R n) (hRt : Tendsto R atTop atTop)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hJ1t : Tendsto (fun n =>
      ∫ x, Real.exp (-4 * (radialMask (a n) (R n) (hR n)).a x * (seq n).1.2.y x) *
        ((radialMask (a n) (R n) (hR n)).a x ^ 2 * density (seq n).1.1 x)) atTop (𝓝 α))
    (hJ2t : Tendsto (fun n =>
      ∫ x, Real.exp (-4 * (1 - (radialMask (a n) (R n) (hR n)).a x) * (seq n).1.2.y x) *
        ((1 - (radialMask (a n) (R n) (hR n)).a x) ^ 2 * density (seq n).1.1 x)) atTop (𝓝 β))
    (hSt : Tendsto (fun n => ∫ x in annulus (a n) (R n), capShell (seq n) x) atTop (𝓝 0)) :
    False := by
  have he_eq : e = capInfimum p cap Q := (capInfimum_eq_of_witness p hcap hQ hmin.1).symm
  obtain ⟨C_W, hCW, hW⟩ := radialWindow_bound
  have hN_ev : ∀ᶠ n in atTop,
      0 < normSq (maskedMatter (radialMask (a n) (R n) (hR n)) (seq n).1.1) ∧
      0 < normSq (maskedMatter (complementMask (radialMask (a n) (R n) (hR n))) (seq n).1.1) := by
    filter_upwards [hJ1t.eventually (lt_mem_nhds hα), hJ2t.eventually (lt_mem_nhds hβ)] with n h1 h2
    constructor
    · let hm := radialMask (a n) (R n) (hR n)
      have hle : ∫ x, Real.exp (-4 * hm.a x * (seq n).1.2.y x) *
            (hm.a x ^ 2 * density (seq n).1.1 x) ≤
          Real.exp (4 * cap) * normSq (maskedMatter hm (seq n).1.1) := by
        unfold normSq; rw [← integral_const_mul]
        have hdom_int : Integrable (fun x => Real.exp (4 * cap) * density (maskedMatter hm (seq n).1.1) x) volume :=
          ((seq n).2.1.1.2.1.mono'
            (by
              have hd_eq : density (maskedMatter hm (seq n).1.1) =
                  fun x => hm.a x ^ 2 * density (seq n).1.1 x := by
                ext x; change (hm.a x * (seq n).1.1.re.f x)^2 + (hm.a x * (seq n).1.1.im.f x)^2 = _
                unfold density; ring
              rw [hd_eq]
              exact ((hm.smooth.continuous.pow 2).aestronglyMeasurable).mul (seq n).2.1.1.2.1.1)
            (Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (density_nonnegative _ x)]
              change (hm.a x * (seq n).1.1.re.f x)^2 + (hm.a x * (seq n).1.1.im.f x)^2 ≤ _
              have hid : (hm.a x * (seq n).1.1.re.f x)^2 + (hm.a x * (seq n).1.1.im.f x)^2 =
                  hm.a x ^ 2 * density (seq n).1.1 x := by unfold density; ring
              rw [hid]
              have hmb := hm.bounds x
              exact mul_le_of_le_one_left (density_nonnegative _ x)
                (by rw [sq]; exact (mul_le_of_le_one_left hmb.1 hmb.2).trans hmb.2))).const_mul _
        have hl_int : Integrable (fun x => Real.exp (-4 * hm.a x * (seq n).1.2.y x) *
            (hm.a x ^ 2 * density (seq n).1.1 x)) volume := by
          refine hdom_int.mono' ?_ ?_
          · exact (Real.continuous_exp.comp_aestronglyMeasurable
              ((hm.smooth.continuous.aestronglyMeasurable.const_mul (-4)).mul (seq n).1.2.yL6.aestronglyMeasurable)).mul
              (((hm.smooth.continuous.pow 2).aestronglyMeasurable).mul (seq n).2.1.1.2.1.1)
          · filter_upwards [(seq n).2.2] with x hx
            have hmb := hm.bounds x
            have hd_eq : density (maskedMatter hm (seq n).1.1) x = hm.a x ^ 2 * density (seq n).1.1 x := by
              change (hm.a x * (seq n).1.1.re.f x)^2 + (hm.a x * (seq n).1.1.im.f x)^2 = _
              unfold density; ring
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (sq_nonneg _) (density_nonnegative _ x))), hd_eq]
            refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
              (mul_nonneg (sq_nonneg _) (density_nonnegative _ x))
            nlinarith [hx.1, hx.2, hmb.1, hmb.2]
        refine integral_mono_ae hl_int hdom_int ?_
        filter_upwards [(seq n).2.2] with x hx
        have hmb := hm.bounds x
        have hd_eq : density (maskedMatter hm (seq n).1.1) x = hm.a x ^ 2 * density (seq n).1.1 x := by
          change (hm.a x * (seq n).1.1.re.f x)^2 + (hm.a x * (seq n).1.1.im.f x)^2 = _
          unfold density; ring
        rw [hd_eq]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
          (mul_nonneg (sq_nonneg _) (density_nonnegative _ x))
        nlinarith [hx.1, hx.2, hmb.1, hmb.2]
      have hpos : 0 < Real.exp (4 * cap) * normSq (maskedMatter hm (seq n).1.1) :=
        lt_of_lt_of_le h1 hle
      exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hpos
    · let hm := radialMask (a n) (R n) (hR n)
      let hk := complementMask hm
      have hle : ∫ x, Real.exp (-4 * (1 - hm.a x) * (seq n).1.2.y x) *
            ((1 - hm.a x) ^ 2 * density (seq n).1.1 x) ≤
          Real.exp (4 * cap) * normSq (maskedMatter hk (seq n).1.1) := by
        unfold normSq; rw [← integral_const_mul]
        have hdom_int : Integrable (fun x => Real.exp (4 * cap) * density (maskedMatter hk (seq n).1.1) x) volume :=
          ((seq n).2.1.1.2.1.mono'
            (by
              have hd_eq : density (maskedMatter hk (seq n).1.1) =
                  fun x => (1 - hm.a x) ^ 2 * density (seq n).1.1 x := by
                ext x; change ((1 - hm.a x) * (seq n).1.1.re.f x)^2 + ((1 - hm.a x) * (seq n).1.1.im.f x)^2 = _
                unfold density; ring
              rw [hd_eq]
              exact (((continuous_const.sub hm.smooth.continuous).pow 2).aestronglyMeasurable).mul (seq n).2.1.1.2.1.1)
            (Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (density_nonnegative _ x)]
              change ((1 - hm.a x) * (seq n).1.1.re.f x)^2 + ((1 - hm.a x) * (seq n).1.1.im.f x)^2 ≤ _
              have hid : ((1 - hm.a x) * (seq n).1.1.re.f x)^2 + ((1 - hm.a x) * (seq n).1.1.im.f x)^2 =
                  (1 - hm.a x) ^ 2 * density (seq n).1.1 x := by unfold density; ring
              rw [hid]
              have hmb := hm.bounds x
              have hk0 : 0 ≤ 1 - hm.a x := sub_nonneg.mpr hmb.2
              have hk1 : 1 - hm.a x ≤ 1 := sub_le_self 1 hmb.1
              exact mul_le_of_le_one_left (density_nonnegative _ x)
                (by rw [sq]; exact (mul_le_of_le_one_left hk0 hk1).trans hk1))).const_mul _
        have hl_int : Integrable (fun x => Real.exp (-4 * (1 - hm.a x) * (seq n).1.2.y x) *
            ((1 - hm.a x) ^ 2 * density (seq n).1.1 x)) volume := by
          refine hdom_int.mono' ?_ ?_
          · exact (Real.continuous_exp.comp_aestronglyMeasurable
              (((continuous_const.sub hm.smooth.continuous).aestronglyMeasurable.const_mul (-4)).mul (seq n).1.2.yL6.aestronglyMeasurable)).mul
              ((((continuous_const.sub hm.smooth.continuous).pow 2).aestronglyMeasurable).mul (seq n).2.1.1.2.1.1)
          · filter_upwards [(seq n).2.2] with x hx
            have hmb := hm.bounds x
            have hd_eq : density (maskedMatter hk (seq n).1.1) x = (1 - hm.a x) ^ 2 * density (seq n).1.1 x := by
              change ((1 - hm.a x) * (seq n).1.1.re.f x)^2 + ((1 - hm.a x) * (seq n).1.1.im.f x)^2 = _
              unfold density; ring
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (sq_nonneg _) (density_nonnegative _ x))), hd_eq]
            refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
              (mul_nonneg (sq_nonneg _) (density_nonnegative _ x))
            nlinarith [hx.1, hx.2, hmb.1, hmb.2]
        refine integral_mono_ae hl_int hdom_int ?_
        filter_upwards [(seq n).2.2] with x hx
        have hmb := hm.bounds x
        have hd_eq : density (maskedMatter hk (seq n).1.1) x = (1 - hm.a x) ^ 2 * density (seq n).1.1 x := by
          change ((1 - hm.a x) * (seq n).1.1.re.f x)^2 + ((1 - hm.a x) * (seq n).1.1.im.f x)^2 = _
          unfold density; ring
        rw [hd_eq]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
          (mul_nonneg (sq_nonneg _) (density_nonnegative _ x))
        nlinarith [hx.1, hx.2, hmb.1, hmb.2]
      have hpos : 0 < Real.exp (4 * cap) * normSq (maskedMatter hk (seq n).1.1) :=
        lt_of_lt_of_le h2 hle
      exact (mul_pos_iff_of_pos_left (Real.exp_pos _)).mp hpos
  let q := Q * α / (α + β)
  have hq_pos : 0 < q := by positivity
  have hQ_q_pos : 0 < Q - q := by
    have : q < Q := by dsimp only [q]; rw [div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  have hsub := capInfimum_strict_subadditivity p hcap hq_pos hQ_q_pos
  rw [add_sub_cancel] at hsub
  let δ := (capInfimum p cap q + capInfimum p cap (Q - q) - e) / 4
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨δq, hδq, hcont_q⟩ := Metric.continuousAt_iff.mp (capInfimum_continuous_at p hcap hq_pos) δ hδ
  obtain ⟨δr, hδr, hcont_r⟩ := Metric.continuousAt_iff.mp (capInfimum_continuous_at p hcap hQ_q_pos) δ hδ
  -- Choose `ε > 0` so that the constant cutoff term `1/(8πG) * 512 * ε^{3/2} * C_W³ < δ / 2`:
  have hπG_pos : 0 < 8 * Real.pi * p.G := by have := p.GPos; positivity
  let C_cut := 512 * C_W ^ 3 / (8 * Real.pi * p.G)
  have hCcut_pos : 0 < C_cut := by positivity
  let ε := ((δ / (4 * C_cut)) ^ ((2 : ℝ) / 3))
  have hε_pos : 0 < ε := by positivity
  have hε_term : 1 / (8 * Real.pi * p.G) * (512 * (Real.sqrt ε) ^ 3 * C_W ^ 3) = δ / 4 := by
    have hsq3 : (Real.sqrt ε) ^ 3 = δ / (4 * C_cut) := by
      have : Real.sqrt ε = ε ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow ε
      rw [this, ← Real.rpow_natCast (ε ^ ((1 : ℝ) / 2)) 3, ← Real.rpow_mul hε_pos.le]
      dsimp only [ε]
      rw [← Real.rpow_mul (by positivity : 0 ≤ δ / (4 * C_cut))]
      norm_num
    rw [hsq3]
    dsimp only [C_cut]
    field_simp [hπG_pos.ne', hCW.ne', p.GPos.ne']
  let J1 (n : ℕ) := ∫ x, Real.exp (-4 * (radialMask (a n) (R n) (hR n)).a x * (seq n).1.2.y x) *
    ((radialMask (a n) (R n) (hR n)).a x ^ 2 * density (seq n).1.1 x)
  let J2 (n : ℕ) := ∫ x, Real.exp (-4 * (1 - (radialMask (a n) (R n) (hR n)).a x) * (seq n).1.2.y x) *
    ((1 - (radialMask (a n) (R n) (hR n)).a x) ^ 2 * density (seq n).1.1 x)
  let qn (n : ℕ) := Q * J1 n / (J1 n + J2 n)
  have hqn_tend : Tendsto qn atTop (𝓝 q) :=
    (hJ1t.const_mul Q).div (hJ1t.add hJ2t) (by positivity)
  let C_S := Q ^ 2 / (4 * ((α + β) / 2) ^ 2) * Real.exp (4 * cap) +
    (15 + 2 * Real.exp (2 * cap) * p.m ^ 2) +
    (3 + 4 / ε ^ 3) / (8 * Real.pi * p.G)
  have hCS_pos : 0 < C_S := by positivity
  have hCS_tend : Tendsto (fun n => C_S * ∫ x in annulus (a n) (R n), capShell (seq n) x) atTop (𝓝 0) := by
    simpa using hSt.const_mul C_S
  have hev_all : ∀ᶠ n in atTop,
      (α + β) / 2 ≤ J1 n + J2 n ∧
      (α + β) / 2 ≤ weightedNorm (seq n).1.1 (seq n).1.2 ∧
      0 < qn n ∧ 0 < Q - qn n ∧
      |qn n - q| < δq ∧ |(Q - qn n) - (Q - q)| < δr ∧
      capFunctional p cap Q (seq n) < e + δ ∧
      C_S * (∫ x in annulus (a n) (R n), capShell (seq n) x) < δ / 2 ∧
      C_W ≤ R n := by
    have hJ_sum_tend : Tendsto (fun n => J1 n + J2 n) atTop (𝓝 (α + β)) := hJ1t.add hJ2t
    have hJ_ev : ∀ᶠ n in atTop, (α + β) / 2 ≤ J1 n + J2 n :=
      (hJ_sum_tend.eventually (lt_mem_nhds (by linarith : (α + β) / 2 < α + β))).mono fun _ h => h.le
    have hJ_big_ev : ∀ᶠ n in atTop, (α + β) / 2 ≤ weightedNorm (seq n).1.1 (seq n).1.2 := by
      filter_upwards [hN_ev, hJ_ev, hSt.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < (α + β) / 4 * Real.exp (-4 * cap)))]
        with n ⟨hN1, hN2⟩ hsum hS_small
      -- `J1 + J2 ≤ J` because `J - (J1 + J2) ≤ ...` wait: on the annulus `J1+J2` could exceed `J`?
      -- No! For `0 ≤ a ≤ 1` and `y ≤ 0`: `e^{-4ay} a² + e^{-4(1-a)y} (1-a)² ≤ e^{-4y} (a² + (1-a)²) ≤ e^{-4y}`!
      have hle_pt : ∀ᵐ x ∂(volume : Measure Space),
          Real.exp (-4 * (radialMask (a n) (R n) (hR n)).a x * (seq n).1.2.y x) *
            ((radialMask (a n) (R n) (hR n)).a x ^ 2 * density (seq n).1.1 x) +
          Real.exp (-4 * (1 - (radialMask (a n) (R n) (hR n)).a x) * (seq n).1.2.y x) *
            ((1 - (radialMask (a n) (R n) (hR n)).a x) ^ 2 * density (seq n).1.1 x) ≤
          Real.exp (-4 * (seq n).1.2.y x) * density (seq n).1.1 x := by
        filter_upwards [(seq n).2.2] with x hx
        have hmb := (radialMask (a n) (R n) (hR n)).bounds x
        have he1 : Real.exp (-4 * (radialMask (a n) (R n) (hR n)).a x * (seq n).1.2.y x) ≤
            Real.exp (-4 * (seq n).1.2.y x) :=
          Real.exp_le_exp.mpr (by nlinarith [hx.2, hmb.2])
        have he2 : Real.exp (-4 * (1 - (radialMask (a n) (R n) (hR n)).a x) * (seq n).1.2.y x) ≤
            Real.exp (-4 * (seq n).1.2.y x) :=
          Real.exp_le_exp.mpr (by nlinarith [hx.2, hmb.1])
        have hsq_sum : (radialMask (a n) (R n) (hR n)).a x ^ 2 +
            (1 - (radialMask (a n) (R n) (hR n)).a x) ^ 2 ≤ 1 := by
          nlinarith [hmb.1, hmb.2]
        have hd0 := density_nonnegative (seq n).1.1 x
        have h1 : Real.exp (-4 * (radialMask (a n) (R n) (hR n)).a x * (seq n).1.2.y x) *
            ((radialMask (a n) (R n) (hR n)).a x ^ 2 * density (seq n).1.1 x) ≤
            Real.exp (-4 * (seq n).1.2.y x) * ((radialMask (a n) (R n) (hR n)).a x ^ 2 * density (seq n).1.1 x) :=
          mul_le_mul_of_nonneg_right he1 (mul_nonneg (sq_nonneg _) hd0)
        have h2 : Real.exp (-4 * (1 - (radialMask (a n) (R n) (hR n)).a x) * (seq n).1.2.y x) *
            ((1 - (radialMask (a n) (R n) (hR n)).a x) ^ 2 * density (seq n).1.1 x) ≤
            Real.exp (-4 * (seq n).1.2.y x) * ((1 - (radialMask (a n) (R n) (hR n)).a x) ^ 2 * density (seq n).1.1 x) :=
          mul_le_mul_of_nonneg_right he2 (mul_nonneg (sq_nonneg _) hd0)
        have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq_sum hd0) (Real.exp_nonneg (-4 * (seq n).1.2.y x))
        linarith
      let m := radialMask (a n) (R n) (hR n)
      let k := complementMask m
      let u1 := maskedCap (seq n) m hN1
      let u2 := maskedCap (seq n) k hN2
      have hJ_sum_le : J1 n + J2 n ≤ weightedNorm (seq n).1.1 (seq n).1.2 := by
        have hi1 : Integrable (fun x => Real.exp (-4 * u1.1.2.y x) * density u1.1.1 x) volume := u1.2.1.2.2.1
        have hi2 : Integrable (fun x => Real.exp (-4 * u2.1.2.y x) * density u2.1.1 x) volume := u2.2.1.2.2.1
        have h1eq : J1 n = weightedNorm u1.1.1 u1.1.2 := by
          unfold J1 weightedNorm; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          change _ = Real.exp (-4 * (m.a x * (seq n).1.2.y x)) *
            ((m.a x * (seq n).1.1.re.f x)^2 + (m.a x * (seq n).1.1.im.f x)^2)
          dsimp only [m]; unfold density; ring_nf
        have h2eq : J2 n = weightedNorm u2.1.1 u2.1.2 := by
          unfold J2 weightedNorm; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          change _ = Real.exp (-4 * ((1 - m.a x) * (seq n).1.2.y x)) *
            (((1 - m.a x) * (seq n).1.1.re.f x)^2 + ((1 - m.a x) * (seq n).1.1.im.f x)^2)
          dsimp only [m]; unfold density; ring_nf
        rw [h1eq, h2eq]
        unfold weightedNorm
        rw [← integral_add hi1 hi2]
        refine integral_mono_ae (hi1.add hi2) (seq n).2.1.2.2.1 ?_
        filter_upwards [hle_pt] with x hx
        have he1 : Real.exp (-4 * u1.1.2.y x) * density u1.1.1 x =
            Real.exp (-4 * m.a x * (seq n).1.2.y x) * (m.a x ^ 2 * density (seq n).1.1 x) := by
          change Real.exp (-4 * (m.a x * (seq n).1.2.y x)) *
            ((m.a x * (seq n).1.1.re.f x)^2 + (m.a x * (seq n).1.1.im.f x)^2) = _
          dsimp only [m]; unfold density; ring_nf
        have he2 : Real.exp (-4 * u2.1.2.y x) * density u2.1.1 x =
            Real.exp (-4 * (1 - m.a x) * (seq n).1.2.y x) * ((1 - m.a x) ^ 2 * density (seq n).1.1 x) := by
          change Real.exp (-4 * ((1 - m.a x) * (seq n).1.2.y x)) *
            (((1 - m.a x) * (seq n).1.1.re.f x)^2 + ((1 - m.a x) * (seq n).1.1.im.f x)^2) = _
          dsimp only [m]; unfold density; ring_nf
        change Real.exp (-4 * u1.1.2.y x) * density u1.1.1 x +
          Real.exp (-4 * u2.1.2.y x) * density u2.1.1 x ≤ _
        rw [he1, he2]; exact hx
      linarith
    refine (hJ_ev.and (hJ_big_ev.and
      ((hqn_tend.eventually (lt_mem_nhds hq_pos)).and
      (((tendsto_const_nhds.sub hqn_tend).eventually (lt_mem_nhds hQ_q_pos)).and
      ((hqn_tend.eventually (Metric.ball_mem_nhds q hδq)).and
      (((tendsto_const_nhds.sub hqn_tend).eventually (Metric.ball_mem_nhds (Q - q) hδr)).and
      ((hmin.2.eventually (gt_mem_nhds (by linarith : e < e + δ))).and
      ((hCS_tend.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < δ / 2))).and
      (hRt.eventually (eventually_ge_atTop C_W))))))))))
      |>.mono fun n hn => by
        rcases hn with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
        rw [Real.dist_eq] at h5 h6
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨n, ⟨hsum_lb, hJ_lb, hqn_pos, hQqn_pos, hqn_d, hQqn_d, hEn, hSn, hRn⟩, ⟨hN1, hN2⟩⟩ :=
    (hev_all.and hN_ev).exists
  let m := radialMask (a n) (R n) (hR n)
  let k := complementMask m
  let u1 := maskedCap (seq n) m hN1
  let u2 := maskedCap (seq n) k hN2
  have h1eq : J1 n = weightedNorm u1.1.1 u1.1.2 := by
    unfold J1 weightedNorm; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change _ = Real.exp (-4 * (m.a x * (seq n).1.2.y x)) *
      ((m.a x * (seq n).1.1.re.f x)^2 + (m.a x * (seq n).1.1.im.f x)^2)
    dsimp only [m]; unfold density; ring_nf
  have h2eq : J2 n = weightedNorm u2.1.1 u2.1.2 := by
    unfold J2 weightedNorm; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change _ = Real.exp (-4 * ((1 - m.a x) * (seq n).1.2.y x)) *
      (((1 - m.a x) * (seq n).1.1.re.f x)^2 + ((1 - m.a x) * (seq n).1.1.im.f x)^2)
    dsimp only [m]; unfold density; ring_nf
  have hsplit := cap_energy_split_le p hcap hQ (seq n) (a n) (hR n) hCW hε_pos hRn hW hN1 hN2
  dsimp only at hsplit
  rw [← h1eq, ← h2eq] at hsplit
  have hq2_eq : Q * J2 n / (J1 n + J2 n) = Q - qn n := by
    dsimp only [qn]
    have hne : J1 n + J2 n ≠ 0 := by linarith
    field_simp [hne]; ring
  rw [hq2_eq] at hsplit
  have hS_nn : 0 ≤ ∫ x in annulus (a n) (R n), capShell (seq n) x :=
    setIntegral_nonneg (annulus_measurable _ _) fun x _ => capShell_nonneg _ x
  have hQ_coef : Q ^ 2 / (4 * weightedNorm (seq n).1.1 (seq n).1.2 * (J1 n + J2 n)) ≤
      Q ^ 2 / (4 * ((α + β) / 2) ^ 2) := by
    apply div_le_div_of_nonneg_left (sq_nonneg Q) (by positivity)
    have hprod : ((α + β) / 2) ^ 2 ≤ weightedNorm (seq n).1.1 (seq n).1.2 * (J1 n + J2 n) := by
      rw [sq]; exact mul_le_mul hJ_lb hsum_lb (by positivity) (by linarith)
    linarith
  have hsplit_CS : capFunctional p cap (qn n) u1 + capFunctional p cap (Q - qn n) u2 -
      capFunctional p cap Q (seq n) ≤
      C_S * (∫ x in annulus (a n) (R n), capShell (seq n) x) + δ / 4 := by
    have h1 : Q ^ 2 / (4 * weightedNorm (seq n).1.1 (seq n).1.2 * (J1 n + J2 n)) *
        (Real.exp (4 * cap) * ∫ x in annulus (a n) (R n), capShell (seq n) x) ≤
        Q ^ 2 / (4 * ((α + β) / 2) ^ 2) *
        (Real.exp (4 * cap) * ∫ x in annulus (a n) (R n), capShell (seq n) x) :=
      mul_le_mul_of_nonneg_right hQ_coef (mul_nonneg (Real.exp_nonneg _) hS_nn)
    rw [show 1 / (8 * Real.pi * p.G) * ((3 + 4 / ε ^ 3) * (∫ x in annulus (a n) (R n), capShell (seq n) x) +
        512 * (Real.sqrt ε) ^ 3 * C_W ^ 3) =
      (3 + 4 / ε ^ 3) / (8 * Real.pi * p.G) * (∫ x in annulus (a n) (R n), capShell (seq n) x) +
        1 / (8 * Real.pi * p.G) * (512 * (Real.sqrt ε) ^ 3 * C_W ^ 3) by ring, hε_term] at hsplit
    dsimp only [C_S]
    linarith
  have hlb1 : capInfimum p cap (qn n) ≤ capFunctional p cap (qn n) u1 :=
    (capInfimum_witness p hcap hqn_pos).1 u1
  have hlb2 : capInfimum p cap (Q - qn n) ≤ capFunctional p cap (Q - qn n) u2 :=
    (capInfimum_witness p hcap hQqn_pos).1 u2
  have hc1 := hcont_q (by rwa [Real.dist_eq])
  rw [Real.dist_eq] at hc1
  have hc2 := hcont_r (by rwa [Real.dist_eq])
  rw [Real.dist_eq] at hc2
  have h1 := (abs_lt.mp hc1).1
  have h2 := (abs_lt.mp hc2).1
  unfold δ at h1 h2 hsplit_CS hEn hSn
  linarith

/-! ## 2. Straffheit der Materiedichte modulo Translation -/

theorem cap_minimizing_tight_bounds (p : Parameters) {cap Q e : ℝ}
    (hcap : 0 < cap) (hQ : 0 < Q) (he : e < p.m * Q)
    (seq : ℕ → CapDomain p cap) (hmin : MinimizingSequence (capFunctional p cap Q) e seq) :
    ∃ (φ : ℕ → ℕ) (a : ℕ → Space) (u : ℕ → CapDomain p cap),
      StrictMono φ ∧
      (∀ n, u n = shiftCap (seq (φ n)) (a n)) ∧
      MinimizingSequence (capFunctional p cap Q) e u ∧
      (∃ c > 0, ∀ n, c ≤ ∫ x in EuBall 0 2, density (u n).1.1 x) ∧
      (∀ ε > 0, ∃ R > 0, ∀ n,
        ∫ x in (EuBall 0 R)ᶜ, density (u n).1.1 x < ε) := by
  classical
  obtain ⟨c, hc, hloc⟩ := cap_minimizing_local_mass p hcap hQ he seq hmin
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hloc
  have hE_ev := hmin.2.eventually (gt_mem_nhds (by linarith : e < p.m * Q))
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hE_ev
  let N := max N0 N1
  let seq' (n : ℕ) := seq (n + N)
  have hmin' : MinimizingSequence (capFunctional p cap Q) e seq' :=
    ⟨hmin.1, hmin.2.comp (tendsto_add_atTop_nat N)⟩
  have hloc' : ∀ n, ∃ x, c ≤ ∫ y in EuBall x 2, density (seq' n).1.1 y :=
    fun n => hN0 (n + N) (le_trans (le_max_left _ _) (Nat.le_add_left N n))
  choose a' ha' using hloc'
  let E := p.m * Q
  have hE_pos : 0 < E := mul_pos p.mPos hQ
  let N_max := E / mstar p ^ 2
  let G_max := max 1 (8 * Real.pi * p.G * E)
  have hG_max_pos : 0 < G_max := by positivity
  let C_sob := (sobBound 132 ^ 6).toReal / 132 ^ 3
  let K_sh := N_max + E + C_sob * G_max ^ 3 + 8 * Real.pi * p.G * E
  have hK_sh : ∀ n, ∫ x, capShell (seq' n) x ≤ K_sh := fun n => by
    have hEn := (hN1 (n + N) (le_trans (le_max_right _ _) (Nat.le_add_left N n))).le
    obtain ⟨hT, _, hG, hN, _⟩ := cap_bounds_of_le p hQ (seq' n) hEn
    have hE0 : max E 0 = E := max_eq_left hE_pos.le
    rw [hE0] at hT hG hN
    have hG_ub : ∀ i : Fin 3, ∫ x, (seq' n).1.2.grad i x ^ 2 ≤ G_max := fun i => by
      have hi_f : ∫ x, (seq' n).1.2.grad i x ^ 2 ≤ ∫ x, fieldGradientSq (seq' n).1.2 x :=
        integral_mono (by simpa [Real.norm_eq_abs, sq_abs] using ((seq' n).1.2.gradL2 i).integrable_sq)
          (seq' n).2.1.2.2.2.2 fun x =>
          Finset.single_le_sum (fun j _ => sq_nonneg ((seq' n).1.2.grad j x)) (Finset.mem_univ i)
      exact (hi_f.trans hG).trans (le_max_right _ _)
    have hy6 := field_six_scale_bound (seq' n).1.2 hG_max_pos hG_ub
    rw [capShell_integral_eq]
    dsimp only [K_sh, N_max, C_sob]; linarith
  have htight : ∀ ε > 0, ∃ R > 0, ∀ n, ∫ x in (EuBall (a' n) R)ᶜ, density (seq' n).1.1 x < ε := by
    by_contra hbad
    push Not at hbad
    obtain ⟨ε, hε, hbad'⟩ := hbad
    have bad (T : ℝ) (hT : 0 < T) :
        ∃ᶠ k in atTop, ε ≤ ∫ x in (EuBall (a' k) T)ᶜ, density (seq' k).1.1 x := by
      rw [Filter.frequently_atTop]
      intro M
      by_contra hno
      push Not at hno
      -- If all `k ≥ M` have tail `< ε`, take `R = max T (max over k < M of ...)`!
      have hfin : ∀ k : ℕ, ∃ Rk > 0, ∫ x in (EuBall (a' k) Rk)ᶜ, density (seq' k).1.1 x < ε := fun k => by
        have ht : Tendsto (fun m : ℕ => ∫ x in (EuBall (a' k) ((m : ℝ) + 1))ᶜ, density (seq' k).1.1 x)
            atTop (𝓝 0) := by
          have h_eq : ∀ m : ℕ, ∫ x in (EuBall (a' k) ((m : ℝ) + 1))ᶜ, density (seq' k).1.1 x =
              ∫ x, ((EuBall (a' k) ((m : ℝ) + 1))ᶜ).indicator (density (seq' k).1.1) x := fun m =>
            (integral_indicator (measurableSet_euBall _ _).compl).symm
          simp_rw [h_eq]
          rw [show (0 : ℝ) = ∫ _x : Space, (0 : ℝ) by simp]
          refine tendsto_integral_of_dominated_convergence (density (seq' k).1.1) ?_
            (seq' k).2.1.1.2.1 ?_ ?_
          · intro m; exact (seq' k).2.1.1.2.1.1.indicator (measurableSet_euBall _ _).compl
          · intro m; exact Eventually.of_forall fun x => by
              rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun y _ => density_nonnegative _ y) x)]
              exact Set.indicator_le_self' (fun y _ => density_nonnegative _ y) x
          · exact Eventually.of_forall fun x => by
              refine tendsto_const_nhds.congr' ?_
              obtain ⟨m0, hm0⟩ := exists_nat_gt (Real.sqrt (Esq (x - a' k)))
              filter_upwards [eventually_ge_atTop m0] with m hm
              have hmem : x ∈ EuBall (a' k) ((m : ℝ) + 1) := by
                change Esq (x - a' k) < ((m : ℝ) + 1) ^ 2
                have h1 : Real.sqrt (Esq (x - a' k)) < (m : ℝ) + 1 := by
                  have : (m0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
                  linarith
                have hsq := sq_lt_sq' (by linarith [Real.sqrt_nonneg (Esq (x - a' k))]) h1
                have hEnn : 0 ≤ Esq (x - a' k) := Finset.sum_nonneg fun _ _ => sq_nonneg _
                rwa [Real.sq_sqrt hEnn] at hsq
              exact (Set.indicator_of_notMem (by simp [hmem]) _).symm
        obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds hε)).exists
        exact ⟨(m : ℝ) + 1, by positivity, hm⟩
      choose Rk hRk_pos hRk_lt using hfin
      let Rbig := max T ((Finset.range M).sup' (by
        by_cases hM : M = 0
        · exfalso; obtain ⟨k0, h0⟩ := hbad' T hT
          subst hM; exact not_lt_of_ge h0 (hno k0 (Nat.zero_le _))
        · exact Finset.nonempty_range_iff.mpr hM) Rk)
      have hRb_pos : 0 < Rbig := lt_of_lt_of_le hT (le_max_left _ _)
      obtain ⟨k, hk⟩ := hbad' Rbig hRb_pos
      by_cases hkm : k < M
      · have hle : Rk k ≤ Rbig := (Finset.le_sup' Rk (Finset.mem_range.mpr hkm)).trans (le_max_right _ _)
        have hsub : (EuBall (a' k) Rbig)ᶜ ⊆ (EuBall (a' k) (Rk k))ᶜ :=
          compl_subset_compl.mpr fun x hx => lt_of_lt_of_le hx (sq_le_sq' (by linarith [hRk_pos k]) hle)
        have hmono : ∫ x in (EuBall (a' k) Rbig)ᶜ, density (seq' k).1.1 x ≤
            ∫ x in (EuBall (a' k) (Rk k))ᶜ, density (seq' k).1.1 x :=
          setIntegral_mono_set (seq' k).2.1.1.2.1.integrableOn
            (Eventually.of_forall fun x => density_nonnegative _ x) hsub.eventuallyLE
        linarith [hRk_lt k]
      · have hle : T ≤ Rbig := le_max_left _ _
        have hsub : (EuBall (a' k) Rbig)ᶜ ⊆ (EuBall (a' k) T)ᶜ :=
          compl_subset_compl.mpr fun x hx => lt_of_lt_of_le hx (sq_le_sq' (by linarith) hle)
        have hmono : ∫ x in (EuBall (a' k) Rbig)ᶜ, density (seq' k).1.1 x ≤
            ∫ x in (EuBall (a' k) T)ᶜ, density (seq' k).1.1 x :=
          setIntegral_mono_set (seq' k).2.1.1.2.1.integrableOn
            (Eventually.of_forall fun x => density_nonnegative _ x) hsub.eventuallyLE
        linarith [hno k (Nat.le_of_not_lt hkm)]
    let R0 (n : ℕ) := (n : ℝ) + 2
    have hp (n : ℕ) : 0 < R0 n := by unfold R0; positivity
    have ht : Tendsto R0 atTop atTop := tendsto_atTop_mono
      (fun _ => by linarith) tendsto_natCast_atTop_atTop
    obtain ⟨φ, hφ, hbad_φ⟩ := extraction_forall_of_frequently fun n =>
      bad (2 ^ (n + 1) * R0 n) (by have := hp n; positivity)
    obtain ⟨r, hr, hgap, hd⟩ := select_annuli (a' ∘ φ)
      (fun n => capShell (seq' (φ n))) (fun n => capShell_integrable _)
      (fun n x => capShell_nonneg _ x) (fun n => hK_sh (φ n)) R0 hp ht
    have hrp (n : ℕ) : 0 < r n := (hp n).trans_le (hgap n).1
    let J1 (n : ℕ) := ∫ x, Real.exp (-4 * (radialMask (a' (φ n)) (r n) (hrp n)).a x * (seq' (φ n)).1.2.y x) *
      ((radialMask (a' (φ n)) (r n) (hrp n)).a x ^ 2 * density (seq' (φ n)).1.1 x)
    let J2 (n : ℕ) := ∫ x, Real.exp (-4 * (1 - (radialMask (a' (φ n)) (r n) (hrp n)).a x) * (seq' (φ n)).1.2.y x) *
      ((1 - (radialMask (a' (φ n)) (r n) (hrp n)).a x) ^ 2 * density (seq' (φ n)).1.1 x)
    let K_J := Real.exp (4 * cap) * N_max
    have hJ1_mem : ∀ n, J1 n ∈ Set.Icc c K_J := fun n => by
      let m := radialMask (a' (φ n)) (r n) (hrp n)
      have hdom : Integrable (fun x => Real.exp (4 * cap) * density (seq' (φ n)).1.1 x) volume :=
        (seq' (φ n)).2.1.1.2.1.const_mul _
      have hi : Integrable (fun x => Real.exp (-4 * m.a x * (seq' (φ n)).1.2.y x) *
          (m.a x ^ 2 * density (seq' (φ n)).1.1 x)) volume := by
        refine hdom.mono' ?_ ?_
        · exact (Real.continuous_exp.comp_aestronglyMeasurable
            ((m.smooth.continuous.aestronglyMeasurable.const_mul (-4)).mul (seq' (φ n)).1.2.yL6.aestronglyMeasurable)).mul
            (((m.smooth.continuous.pow 2).aestronglyMeasurable).mul (seq' (φ n)).2.1.1.2.1.1)
        · filter_upwards [(seq' (φ n)).2.2] with x hx
          have hmb := m.bounds x
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (sq_nonneg _) (density_nonnegative _ x)))]
          exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2, hmb.1, hmb.2]))
            (mul_le_of_le_one_left (density_nonnegative _ x) (by rw [sq]; exact (mul_le_of_le_one_left hmb.1 hmb.2).trans hmb.2))
            (mul_nonneg (sq_nonneg _) (density_nonnegative _ x)) (Real.exp_nonneg _)
      constructor
      · have h2le : 2 ≤ r n := (show (2 : ℝ) ≤ R0 n by unfold R0; linarith [Nat.cast_nonneg (α := ℝ) n]).trans (hgap n).1
        have hsub : EuBall (a' (φ n)) 2 ⊆ EuBall (a' (φ n)) (r n) := fun x hx =>
          lt_of_lt_of_le hx (sq_le_sq' (by linarith) h2le)
        calc c ≤ ∫ x in EuBall (a' (φ n)) 2, density (seq' (φ n)).1.1 x := ha' (φ n)
          _ ≤ ∫ x in EuBall (a' (φ n)) (r n), density (seq' (φ n)).1.1 x :=
              setIntegral_mono_set (seq' (φ n)).2.1.1.2.1.integrableOn
                (Eventually.of_forall fun x => density_nonnegative _ x) hsub.eventuallyLE
          _ ≤ ∫ x in EuBall (a' (φ n)) (r n), Real.exp (-4 * m.a x * (seq' (φ n)).1.2.y x) *
                (m.a x ^ 2 * density (seq' (φ n)).1.1 x) := by
              refine setIntegral_mono_ae_restrict (seq' (φ n)).2.1.1.2.1.integrableOn hi.integrableOn ?_
              filter_upwards [ae_restrict_of_ae (seq' (φ n)).2.2,
                ae_restrict_mem (measurableSet_euBall _ _)] with x hx hmem
              have hm1 := (radialMask_inside (a := a' (φ n)) (hrp n) hmem).1
              rw [hm1, one_pow, one_mul]
              exact le_mul_of_one_le_left (density_nonnegative _ x)
                (Real.one_le_exp (by linarith [hx.2]))
          _ ≤ J1 n := setIntegral_le_integral hi (Eventually.of_forall fun x =>
              mul_nonneg (Real.exp_nonneg _) (mul_nonneg (sq_nonneg _) (density_nonnegative _ x)))
      · have hEn := (hN1 (φ n + N) (le_trans (le_max_right _ _) (Nat.le_add_left N _))).le
        have hNle : normSq (seq' (φ n)).1.1 ≤ N_max := by
          have h := (cap_bounds_of_le p hQ (seq' (φ n)) hEn).2.2.2.1
          rwa [max_eq_left hE_pos.le] at h
        calc J1 n ≤ ∫ x, Real.exp (4 * cap) * density (seq' (φ n)).1.1 x := by
              refine integral_mono_ae hi hdom ?_
              filter_upwards [(seq' (φ n)).2.2] with x hx
              have hmb := m.bounds x
              exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2, hmb.1, hmb.2]))
                (mul_le_of_le_one_left (density_nonnegative _ x) (by rw [sq]; exact (mul_le_of_le_one_left hmb.1 hmb.2).trans hmb.2))
                (mul_nonneg (sq_nonneg _) (density_nonnegative _ x)) (Real.exp_nonneg _)
          _ = Real.exp (4 * cap) * normSq (seq' (φ n)).1.1 := integral_const_mul _ _
          _ ≤ K_J := mul_le_mul_of_nonneg_left hNle (Real.exp_nonneg _)
    have hJ2_mem : ∀ n, J2 n ∈ Set.Icc ε K_J := fun n => by
      let m := radialMask (a' (φ n)) (r n) (hrp n)
      have hdom : Integrable (fun x => Real.exp (4 * cap) * density (seq' (φ n)).1.1 x) volume :=
        (seq' (φ n)).2.1.1.2.1.const_mul _
      have hi : Integrable (fun x => Real.exp (-4 * (1 - m.a x) * (seq' (φ n)).1.2.y x) *
          ((1 - m.a x) ^ 2 * density (seq' (φ n)).1.1 x)) volume := by
        refine hdom.mono' ?_ ?_
        · exact (Real.continuous_exp.comp_aestronglyMeasurable
            (((continuous_const.sub m.smooth.continuous).aestronglyMeasurable.const_mul (-4)).mul (seq' (φ n)).1.2.yL6.aestronglyMeasurable)).mul
            ((((continuous_const.sub m.smooth.continuous).pow 2).aestronglyMeasurable).mul (seq' (φ n)).2.1.1.2.1.1)
        · filter_upwards [(seq' (φ n)).2.2] with x hx
          have hmb := m.bounds x
          have hk0 : 0 ≤ 1 - m.a x := sub_nonneg.mpr hmb.2
          have hk1 : 1 - m.a x ≤ 1 := sub_le_self 1 hmb.1
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (sq_nonneg _) (density_nonnegative _ x)))]
          exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2, hmb.1, hmb.2]))
            (mul_le_of_le_one_left (density_nonnegative _ x) (by rw [sq]; exact (mul_le_of_le_one_left hk0 hk1).trans hk1))
            (mul_nonneg (sq_nonneg _) (density_nonnegative _ x)) (Real.exp_nonneg _)
      constructor
      · have hle_r : 2 * r n ≤ 2 ^ (n + 1) * R0 n := (hgap n).2
        have hsub : (EuBall (a' (φ n)) (2 ^ (n + 1) * R0 n))ᶜ ⊆ (EuBall (a' (φ n)) (2 * r n))ᶜ :=
          compl_subset_compl.mpr fun x hx => lt_of_lt_of_le hx (sq_le_sq' (by linarith [hrp n]) hle_r)
        calc ε ≤ ∫ x in (EuBall (a' (φ n)) (2 ^ (n + 1) * R0 n))ᶜ, density (seq' (φ n)).1.1 x := hbad_φ n
          _ ≤ ∫ x in (EuBall (a' (φ n)) (2 * r n))ᶜ, density (seq' (φ n)).1.1 x :=
              setIntegral_mono_set (seq' (φ n)).2.1.1.2.1.integrableOn
                (Eventually.of_forall fun x => density_nonnegative _ x) hsub.eventuallyLE
          _ ≤ ∫ x in (EuBall (a' (φ n)) (2 * r n))ᶜ, Real.exp (-4 * (1 - m.a x) * (seq' (φ n)).1.2.y x) *
                ((1 - m.a x) ^ 2 * density (seq' (φ n)).1.1 x) := by
              refine setIntegral_mono_ae_restrict (seq' (φ n)).2.1.1.2.1.integrableOn hi.integrableOn ?_
              filter_upwards [ae_restrict_of_ae (seq' (φ n)).2.2,
                ae_restrict_mem (measurableSet_euBall _ _).compl] with x hx hmem
              have hm0 := (radialMask_outside (a := a' (φ n)) (hrp n) hmem).1
              rw [hm0, sub_zero, one_pow, one_mul]
              exact le_mul_of_one_le_left (density_nonnegative _ x)
                (Real.one_le_exp (by linarith [hx.2]))
          _ ≤ J2 n := setIntegral_le_integral hi (Eventually.of_forall fun x =>
              mul_nonneg (Real.exp_nonneg _) (mul_nonneg (sq_nonneg _) (density_nonnegative _ x)))
      · have hEn := (hN1 (φ n + N) (le_trans (le_max_right _ _) (Nat.le_add_left N _))).le
        have hNle : normSq (seq' (φ n)).1.1 ≤ N_max := by
          have h := (cap_bounds_of_le p hQ (seq' (φ n)) hEn).2.2.2.1
          rwa [max_eq_left hE_pos.le] at h
        calc J2 n ≤ ∫ x, Real.exp (4 * cap) * density (seq' (φ n)).1.1 x := by
              refine integral_mono_ae hi hdom ?_
              filter_upwards [(seq' (φ n)).2.2] with x hx
              have hmb := m.bounds x
              have hk0 : 0 ≤ 1 - m.a x := sub_nonneg.mpr hmb.2
              have hk1 : 1 - m.a x ≤ 1 := sub_le_self 1 hmb.1
              exact mul_le_mul (Real.exp_le_exp.mpr (by nlinarith [hx.1, hx.2, hmb.1, hmb.2]))
                (mul_le_of_le_one_left (density_nonnegative _ x) (by rw [sq]; exact (mul_le_of_le_one_left hk0 hk1).trans hk1))
                (mul_nonneg (sq_nonneg _) (density_nonnegative _ x)) (Real.exp_nonneg _)
          _ = Real.exp (4 * cap) * normSq (seq' (φ n)).1.1 := integral_const_mul _ _
          _ ≤ K_J := mul_le_mul_of_nonneg_left hNle (Real.exp_nonneg _)
    obtain ⟨α, hα_mem, ψ1, hψ1, hJ1t⟩ := isCompact_Icc.tendsto_subseq hJ1_mem
    obtain ⟨β, hβ_mem, ψ2, hψ2, hJ2t⟩ := isCompact_Icc.tendsto_subseq (fun n => hJ2_mem (ψ1 n))
    let ψ := ψ1 ∘ ψ2
    have hψ : StrictMono ψ := hψ1.comp hψ2
    have hψt := hψ.tendsto_atTop
    exact cap_no_mask_split p hcap hQ he (seq' ∘ φ ∘ ψ) ⟨hmin'.1, hmin'.2.comp (hφ.comp hψ).tendsto_atTop⟩
      (a' ∘ φ ∘ ψ) (r ∘ ψ) (fun n => hrp (ψ n)) (hr.comp hψt)
      (lt_of_lt_of_le hc hα_mem.1) (lt_of_lt_of_le hε hβ_mem.1)
      (hJ1t.comp hψ2.tendsto_atTop) hJ2t (hd.comp hψt)
  -- Translate `seq' n` by `a' n`:
  refine ⟨fun n => n + N, a', fun n => shiftCap (seq' n) (a' n),
    fun _ _ h => Nat.add_lt_add_right h N, fun _ => rfl, ?_, ?_, ?_⟩
  · refine ⟨hmin'.1, ?_⟩
    simpa [capFunctional_shift] using hmin'.2
  · refine ⟨c, hc, fun n => ?_⟩
    have h_eq : ∫ x in EuBall 0 2, density (shiftCap (seq' n) (a' n)).1.1 x =
        ∫ x in EuBall (a' n) 2, density (seq' n).1.1 x := by
      rw [← integral_indicator (measurableSet_euBall 0 2), ← integral_indicator (measurableSet_euBall (a' n) 2)]
      have := integral_add_right_eq_self (μ := volume)
        (fun x => (EuBall (a' n) 2).indicator (density (seq' n).1.1) x) (a' n)
      rw [← this]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hiff : x ∈ EuBall (0 : Space) 2 ↔ x + a' n ∈ EuBall (a' n) 2 := by
        simp [EuBall, Esq]
      by_cases hx : x ∈ EuBall (0 : Space) 2
      · dsimp only; rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mp hx)]; rfl
      · dsimp only; rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hiff.mpr hx)]
    rw [h_eq]; exact ha' n
  · intro ε hε
    obtain ⟨R, hR, hR_lt⟩ := htight ε hε
    refine ⟨R, hR, fun n => ?_⟩
    have h_eq : ∫ x in (EuBall 0 R)ᶜ, density (shiftCap (seq' n) (a' n)).1.1 x =
        ∫ x in (EuBall (a' n) R)ᶜ, density (seq' n).1.1 x := by
      rw [← integral_indicator (measurableSet_euBall 0 R).compl,
        ← integral_indicator (measurableSet_euBall (a' n) R).compl]
      have := integral_add_right_eq_self (μ := volume)
        (fun x => ((EuBall (a' n) R)ᶜ).indicator (density (seq' n).1.1) x) (a' n)
      rw [← this]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      have hiff : x ∈ (EuBall (0 : Space) R)ᶜ ↔ x + a' n ∈ (EuBall (a' n) R)ᶜ := by
        simp [EuBall, Esq]
      by_cases hx : x ∈ (EuBall (0 : Space) R)ᶜ
      · dsimp only; rw [Set.indicator_of_mem hx, Set.indicator_of_mem (hiff.mp hx)]; rfl
      · dsimp only; rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (mt hiff.mpr hx)]
    rw [h_eq]; exact hR_lt n

end

end SSZ.M1
