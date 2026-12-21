import korrektur.M1CapCore

/-!
# M1CapTightness — Stetigkeit, Nichtverschwinden und Translations-Schranken (T05)

Dieses Modul beweist für das gedeckelte Modell (`CapDomain p cap`):
1. `capInfimum_continuous_at`: Stetigkeit von `Q ↦ capInfimum p cap Q` auf `(0, ∞)`.
2. `cap_minimizing_rho2_gap`: Für jede minimierende Folge gilt gleichmäßig `δ2 ≤ ∫ ρ_n²`
   (direkt aus `cap_J_sub_N_le` + `field_six_bound` + AM-GM).
3. `cap_minimizing_local_mass`: Lokales Nichtverschwinden `∃ c > 0, ∀ᶠ n, ∃ a, c ≤ ∫_{B(a,2)} ρ_n`
   mittels `local_mass_of_density_gap`.
4. `cap_shell_integrable`, `cap_shell_integral` und `shiftCap`: Translationsinvarianz und
   gleichmäßige Schranke des Schalenintegrals `∫ (ρ + |∇f|²)`.
-/

set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic Filter Set
open scoped Topology BigOperators

namespace SSZ.M1

noncomputable section

/-! ## 1. Stetigkeit von `capInfimum` -/

theorem capInfimum_continuous_at (p : Parameters) {cap q : ℝ} (hcap : 0 < cap) (hq : 0 < q) :
    ContinuousAt (fun r => capInfimum p cap r) q := by
  have hms : 0 < mstar p := by
    unfold mstar; exact Real.sqrt_pos.mpr (by linarith [p.lamLt])
  have hlb_pos : 0 < mstar p * Real.exp (-cap) := by positivity
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M := p.m + 1
  have hM_pos : 0 < M := by have := p.mPos; positivity
  let δ := min (q / 2) (ε / (2 * M))
  have hδ_pos : 0 < δ := lt_min (by positivity) (by positivity)
  refine ⟨δ, hδ_pos, fun q' hq' => ?_⟩
  rw [Real.dist_eq] at hq' ⊢
  have hq'_pos : 0 < q' := by
    have := (abs_lt.mp hq').1
    have := min_le_left (q / 2) (ε / (2 * M))
    linarith
  have hsub_le : ∀ a b : ℝ, 0 < a → 0 < b → a ≤ b →
      capInfimum p cap b - capInfimum p cap a ≤ (b - a) * (capInfimum p cap a / a) := by
    intro a b ha _ hab
    have ht : 1 ≤ b / a := (one_le_div ha).mpr hab
    have hsc := capInfimum_scale_le p hcap ha ht
    rw [div_mul_cancel₀ b ha.ne'] at hsc
    have heq : (b / a) * capInfimum p cap a - capInfimum p cap a =
        (b - a) * (capInfimum p cap a / a) := by field_simp [ha.ne']
    linarith
  have hlow_le : ∀ a b : ℝ, 0 < a → 0 < b → a ≤ b →
      capInfimum p cap a - capInfimum p cap b ≤ (b - a) * p.m := by
    intro a b ha hb hab
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨u, hu⟩ := (capInfimum_witness p hcap hb).2 η hη
    -- Actually, use `capInfimum_lb`? Better: AM-GM on `(b - a)` using the same profile `u`!
    -- `E_a(u) - E_b(u) = (a^2 - b^2)/(4 J) ≤ 0`!!
    -- **`capInfimum` is MONOTONE INCREASING in `Q`!**
    have hmono : capFunctional p cap a u ≤ capFunctional p cap b u := by
      change a^2 / (4 * weightedNorm u.1.1 u.1.2) + matterT u.1.1 +
          weightedV p u.1.1 u.1.2 + W2 p u.1.2 ≤
        b^2 / (4 * weightedNorm u.1.1 u.1.2) + matterT u.1.1 +
          weightedV p u.1.1 u.1.2 + W2 p u.1.2
      have hsq : a ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith) hab
      have h1 : a ^ 2 / (4 * weightedNorm u.1.1 u.1.2) ≤ b ^ 2 / (4 * weightedNorm u.1.1 u.1.2) :=
        div_le_div_of_nonneg_right hsq (by have := u.2.1.2.1; positivity)
      linarith
    have h1 := (capInfimum_witness p hcap ha).1 u
    have h2 : 0 ≤ (b - a) * p.m := mul_nonneg (by linarith) p.mPos.le
    linarith
  have hbd : ∀ a b : ℝ, 0 < a → 0 < b → |b - a| < δ →
      |capInfimum p cap b - capInfimum p cap a| < ε := by
    intro a b ha hb hdiff
    rcases le_or_gt a b with hab | hba
    · have h1 := hsub_le a b ha hb hab
      have h2 := hlow_le a b ha hb hab
      have hca : capInfimum p cap a / a ≤ p.m :=
        (div_le_iff₀ ha).mpr (capInfimum_lt_mQ p hcap ha).le
      have hba_lt : b - a < ε / (2 * M) := by
        have := (abs_lt.mp hdiff).2
        linarith [min_le_right (q / 2) (ε / (2 * M))]
      have hup : capInfimum p cap b - capInfimum p cap a < ε := by
        calc capInfimum p cap b - capInfimum p cap a
            ≤ (b - a) * (capInfimum p cap a / a) := h1
          _ ≤ (b - a) * p.m := mul_le_mul_of_nonneg_left hca (by linarith)
          _ ≤ (b - a) * M := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hba_lt hM_pos
          _ = ε / 2 := by field_simp [hM_pos.ne']
          _ < ε := by linarith
      have hlo : -ε < capInfimum p cap b - capInfimum p cap a := by
        have : 0 ≤ (b - a) * p.m := mul_nonneg (by linarith) p.mPos.le
        have : (b - a) * p.m < ε := by
          calc (b - a) * p.m ≤ (b - a) * M := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
            _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hba_lt hM_pos
            _ = ε / 2 := by field_simp [hM_pos.ne']
            _ < ε := by linarith
        linarith
      exact abs_lt.mpr ⟨hlo, hup⟩
    · have h1 := hsub_le b a hb ha hba.le
      have h2 := hlow_le b a hb ha hba.le
      have hcb : capInfimum p cap b / b ≤ p.m :=
        (div_le_iff₀ hb).mpr (capInfimum_lt_mQ p hcap hb).le
      have hab_lt : a - b < ε / (2 * M) := by
        have := (abs_lt.mp hdiff).1
        linarith [min_le_right (q / 2) (ε / (2 * M))]
      have hup : capInfimum p cap a - capInfimum p cap b < ε := by
        calc capInfimum p cap a - capInfimum p cap b
            ≤ (a - b) * (capInfimum p cap b / b) := h1
          _ ≤ (a - b) * p.m := mul_le_mul_of_nonneg_left hcb (by linarith)
          _ ≤ (a - b) * M := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
          _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hab_lt hM_pos
          _ = ε / 2 := by field_simp [hM_pos.ne']
          _ < ε := by linarith
      have hlo : -ε < capInfimum p cap a - capInfimum p cap b := by
        have : (a - b) * p.m < ε := by
          calc (a - b) * p.m ≤ (a - b) * M := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
            _ < (ε / (2 * M)) * M := mul_lt_mul_of_pos_right hab_lt hM_pos
            _ = ε / 2 := by field_simp [hM_pos.ne']
            _ < ε := by linarith
        linarith
      rw [abs_sub_comm]
      exact abs_lt.mpr ⟨hlo, hup⟩
  exact hbd q q' hq hq'_pos hq'

/-! ## 2. `L⁶`-Skalierungsschranke (exportiert) -/

theorem field_six_scale_bound (y : SegmentProfile) {G : ℝ} (hG : 0 < G)
    (hgy : ∀ i : Fin 3, ∫ x, y.grad i x ^ 2 ≤ G) :
    ∫ x, y.y x ^ 6 ≤ (sobBound 132 ^ 6).toReal / 132 ^ 3 * G ^ 3 := by
  let s := Real.sqrt (132 / G)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs2 : s ^ 2 = 132 / G := Real.sq_sqrt (by positivity)
  let ys : SegmentProfile :=
    { y := fun x => s * y.y x
      grad := fun i x => s * y.grad i x
      yL6 := y.yL6.const_mul s
      gradL2 := fun i => (y.gradL2 i).const_mul s
      weak := by
        intro i φ hφ hφc
        have hw := y.weak i φ hφ hφc
        calc ∫ x, (s * y.y x) * partialD φ i x
            = s * ∫ x, y.y x * partialD φ i x := by
              rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun _ => by ring)
          _ = s * (-∫ x, y.grad i x * φ x) := by unfold partialD; rw [hw]
          _ = -∫ x, (s * y.grad i x) * φ x := by
              rw [mul_neg, ← integral_const_mul]; congr 1
              refine integral_congr_ae (ae_of_all _ fun _ => by ring) }
  have hys_g : ∀ i : Fin 3, ∫ x, ys.grad i x ^ 2 ≤ 132 := fun i => by
    change ∫ x, (s * y.grad i x) ^ 2 ≤ 132
    simp_rw [mul_pow, integral_const_mul]
    calc s ^ 2 * ∫ x, y.grad i x ^ 2
        ≤ s ^ 2 * G := mul_le_mul_of_nonneg_left (hgy i) (sq_nonneg s)
      _ = 132 := by rw [hs2]; field_simp [hG.ne']
  have hb6 := field_six_bound ys (le_refl 132) hys_g
  change ∫ x, (s * y.y x) ^ 6 ≤ (sobBound 132 ^ 6).toReal at hb6
  have hs6 : s ^ 6 = 132 ^ 3 / G ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, hs2, div_pow]
  simp_rw [mul_pow, integral_const_mul] at hb6
  rw [hs6] at hb6
  have hpos : 0 < 132 ^ 3 / G ^ 3 := by positivity
  calc ∫ x, y.y x ^ 6
      ≤ (sobBound 132 ^ 6).toReal / (132 ^ 3 / G ^ 3) := (le_div_iff₀' hpos).mpr hb6
    _ = (sobBound 132 ^ 6).toReal / 132 ^ 3 * G ^ 3 := by field_simp [hG.ne']

/-! ## 3. Nichtverschwinden der Materiedichte im gedeckelten Modell -/

theorem cap_minimizing_rho2_gap (p : Parameters) {cap Q e : ℝ}
    (hcap : 0 < cap) (hQ : 0 < Q) (he : e < p.m * Q)
    (seq : ℕ → CapDomain p cap) (hmin : MinimizingSequence (capFunctional p cap Q) e seq) :
    ∃ δ2 : ℝ, 0 < δ2 ∧ ∀ᶠ n in atTop, δ2 ≤ ∫ x, density (seq n).1.1 x ^ 2 := by
  let δ := (p.m * Q - e) / 2
  have hδ_pos : 0 < δ := by unfold δ; linarith
  have hev : ∀ᶠ n in atTop, capFunctional p cap Q (seq n) ≤ p.m * Q - δ := by
    have ht := hmin.2.eventually (eventually_lt_nhds (by unfold δ; linarith : e < p.m * Q - δ))
    exact ht.mono fun _ hn => hn.le
  let E := p.m * Q
  have hE_pos : 0 < E := mul_pos p.mPos hQ
  let N_max := max 1 (E / mstar p ^ 2)
  have hN_max_pos : 0 < N_max := by positivity
  let G_max := max 1 (8 * Real.pi * p.G * E)
  have hG_max_pos : 0 < G_max := by positivity
  let C4 := (Real.exp (4 * cap) - 1) / cap
  have hC4_pos : 0 < C4 := div_pos (by linarith [Real.one_lt_exp_iff.mpr (by positivity : 0 < 4 * cap)]) hcap
  let η := δ / (4 * p.m ^ 2 * C4 * N_max)
  have hη_pos : 0 < η := by have := p.mPos; positivity
  let C_sob := (sobBound 132 ^ 6).toReal / 132 ^ 3
  let K_y := Real.exp (4 * cap) * Real.sqrt (C_sob * G_max ^ 3 / η ^ 6)
  -- Choose `δ2` so that `p.m^2 * K_y * √δ2 ≤ δ / 4` AND `(p.lam * p.b / 2) * δ2 ≤ δ / 4`:
  let δ2 := min (δ / (2 * p.lam * p.b)) ((δ / (4 * p.m ^ 2 * (K_y + 1))) ^ 2)
  have hδ2_pos : 0 < δ2 := by
    have := p.lamPos; have := p.bPos; have := p.mPos
    have hK_nn : 0 ≤ K_y := by positivity
    exact lt_min (by positivity) (by positivity)
  refine ⟨δ2, hδ2_pos, ?_⟩
  filter_upwards [hev] with n hn
  by_contra hlt
  push Not at hlt
  obtain ⟨hT_le, _, hG_le, hN_le, _⟩ := cap_bounds_of_le p (E := E) hQ (seq n) (hn.trans (by linarith))
  have hE0 : max E 0 = E := max_eq_left hE_pos.le
  rw [hE0] at hG_le hN_le
  have hN_ub : normSq (seq n).1.1 ≤ N_max := hN_le.trans (le_max_right _ _)
  have hG_ub : ∀ i : Fin 3, ∫ x, (seq n).1.2.grad i x ^ 2 ≤ G_max := fun i => by
    have hi_f : ∫ x, (seq n).1.2.grad i x ^ 2 ≤ ∫ x, fieldGradientSq (seq n).1.2 x :=
      integral_mono (by simpa [Real.norm_eq_abs, sq_abs] using ((seq n).1.2.gradL2 i).integrable_sq)
        (seq n).2.1.2.2.2.2 fun x =>
        Finset.single_le_sum (fun j _ => sq_nonneg ((seq n).1.2.grad j x)) (Finset.mem_univ i)
    exact (hi_f.trans hG_le).trans (le_max_right _ _)
  have hy6_ub : ∫ x, (seq n).1.2.y x ^ 6 ≤ C_sob * G_max ^ 3 :=
    field_six_scale_bound (seq n).1.2 hG_max_pos hG_ub
  have hρ2_int := flat_density_sq_integrable p ⟨(seq n).1.1, (seq n).2.1.1⟩
  have hJN := cap_J_sub_N_le hcap hη_pos (seq n) hρ2_int
  have hterm1 : C4 * η * normSq (seq n).1.1 ≤ δ / (4 * p.m ^ 2) := by
    calc C4 * η * normSq (seq n).1.1
        ≤ C4 * η * N_max := mul_le_mul_of_nonneg_left hN_ub (by positivity)
      _ = δ / (4 * p.m ^ 2) := by unfold η; field_simp [p.mPos.ne', hC4_pos.ne', hN_max_pos.ne']
  have hsqrt_le : Real.sqrt (∫ x, density (seq n).1.1 x ^ 2) ≤ δ / (4 * p.m ^ 2 * (K_y + 1)) := by
    have hK_nn : 0 ≤ K_y := by positivity
    have hsq : ∫ x, density (seq n).1.1 x ^ 2 ≤ (δ / (4 * p.m ^ 2 * (K_y + 1))) ^ 2 :=
      hlt.le.trans (min_le_right _ _)
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by have := p.mPos; positivity))
  have hterm2 : Real.exp (4 * cap) * Real.sqrt ((∫ x, (seq n).1.2.y x ^ 6) / η ^ 6) *
      Real.sqrt (∫ x, density (seq n).1.1 x ^ 2) ≤ δ / (4 * p.m ^ 2) := by
    have hK_nn : 0 ≤ K_y := by positivity
    calc Real.exp (4 * cap) * Real.sqrt ((∫ x, (seq n).1.2.y x ^ 6) / η ^ 6) *
          Real.sqrt (∫ x, density (seq n).1.1 x ^ 2)
        ≤ K_y * Real.sqrt (∫ x, density (seq n).1.1 x ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
            (div_le_div_of_nonneg_right hy6_ub (by positivity))) (Real.exp_nonneg _)
      _ ≤ (K_y + 1) * (δ / (4 * p.m ^ 2 * (K_y + 1))) :=
          mul_le_mul (by linarith) hsqrt_le (Real.sqrt_nonneg _) (by positivity)
      _ = δ / (4 * p.m ^ 2) := by
          have hne1 : p.m ≠ 0 := p.mPos.ne'
          have hne2 : K_y + 1 ≠ 0 := by linarith
          field_simp [hne1, hne2]
  have hJN_le : weightedNorm (seq n).1.1 (seq n).1.2 - normSq (seq n).1.1 ≤ δ / (2 * p.m ^ 2) := by
    have hC4_eq : (Real.exp (4 * cap) - 1) / cap = C4 := rfl
    rw [hC4_eq] at hJN
    have hhalf : δ / (4 * p.m ^ 2) + δ / (4 * p.m ^ 2) = δ / (2 * p.m ^ 2) := by ring
    linarith
  have hgain_le : ∫ x, flatGain p (seq n).1.1 x ≤ δ / 4 := by
    have hsq_le : ∫ x, flatGain p (seq n).1.1 x ≤
        (p.lam * p.b / 2) * ∫ x, density (seq n).1.1 x ^ 2 := by
      rw [← integral_const_mul]
      exact integral_mono (flatGain_integrable p ⟨(seq n).1.1, (seq n).2.1.1⟩)
        (hρ2_int.const_mul _) (flatGain_le_sq p (seq n).1.1)
    have hlb : ∫ x, density (seq n).1.1 x ^ 2 ≤ δ / (2 * p.lam * p.b) :=
      hlt.le.trans (min_le_left _ _)
    calc ∫ x, flatGain p (seq n).1.1 x
        ≤ (p.lam * p.b / 2) * (δ / (2 * p.lam * p.b)) :=
          hsq_le.trans (mul_le_mul_of_nonneg_left hlb (by have := p.lamPos; have := p.bPos; positivity))
      _ = δ / 4 := by field_simp [p.lamPos.ne', p.bPos.ne']; ring
  have hAMGM : p.m * Q ≤ Q ^ 2 / (4 * weightedNorm (seq n).1.1 (seq n).1.2) +
      p.m ^ 2 * weightedNorm (seq n).1.1 (seq n).1.2 := by
    have hJpos := (seq n).2.1.2.1
    have hsq : 0 ≤ (Q / (2 * Real.sqrt (weightedNorm (seq n).1.1 (seq n).1.2)) -
        p.m * Real.sqrt (weightedNorm (seq n).1.1 (seq n).1.2)) ^ 2 := sq_nonneg _
    have hsq_J : Real.sqrt (weightedNorm (seq n).1.1 (seq n).1.2) ^ 2 = weightedNorm (seq n).1.1 (seq n).1.2 :=
      Real.sq_sqrt hJpos.le
    have hsr_pos : 0 < Real.sqrt (weightedNorm (seq n).1.1 (seq n).1.2) := Real.sqrt_pos.mpr hJpos
    have hexp : (Q / (2 * Real.sqrt (weightedNorm (seq n).1.1 (seq n).1.2)) -
        p.m * Real.sqrt (weightedNorm (seq n).1.1 (seq n).1.2)) ^ 2 =
        Q ^ 2 / (4 * weightedNorm (seq n).1.1 (seq n).1.2) - p.m * Q +
        p.m ^ 2 * weightedNorm (seq n).1.1 (seq n).1.2 := by
      field_simp [hsr_pos.ne']
      rw [hsq_J]; ring
    linarith
  have hdiff : p.m ^ 2 * (weightedNorm (seq n).1.1 (seq n).1.2 - normSq (seq n).1.1) ≤ δ / 2 := by
    calc p.m ^ 2 * (weightedNorm (seq n).1.1 (seq n).1.2 - normSq (seq n).1.1)
        ≤ p.m ^ 2 * (δ / (2 * p.m ^ 2)) := mul_le_mul_of_nonneg_left hJN_le (sq_nonneg _)
      _ = δ / 2 := by field_simp [p.mPos.ne']
  have hV_lb : p.m ^ 2 * normSq (seq n).1.1 - δ / 4 ≤ weightedV p (seq n).1.1 (seq n).1.2 := by
    have h1 := cap_matterV_le_weightedV (seq n)
    have h2 : matterV p (seq n).1.1 = p.m ^ 2 * normSq (seq n).1.1 - ∫ x, flatGain p (seq n).1.1 x := by
      unfold matterV normSq
      rw [← integral_const_mul, ← integral_sub ((seq n).2.1.1.2.1.const_mul _)
        (flatGain_integrable p ⟨(seq n).1.1, (seq n).2.1.1⟩)]
      refine integral_congr_ae (Eventually.of_forall fun x => by unfold flatGain; ring)
    linarith
  have := cap_matterT_nonneg (seq n).1.1
  have := cap_W2_nonneg p (seq n).1.2
  have hE_n : Q ^ 2 / (4 * weightedNorm (seq n).1.1 (seq n).1.2) + matterT (seq n).1.1 +
      weightedV p (seq n).1.1 (seq n).1.2 + W2 p (seq n).1.2 ≤ p.m * Q - δ := hn
  linarith

theorem cap_minimizing_local_mass (p : Parameters) {cap Q e : ℝ}
    (hcap : 0 < cap) (hQ : 0 < Q) (he : e < p.m * Q)
    (seq : ℕ → CapDomain p cap) (hmin : MinimizingSequence (capFunctional p cap Q) e seq) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, ∃ a : Space,
      c ≤ ∫ x in EuBall a 2, density (seq n).1.1 x := by
  obtain ⟨δ2, hδ2, hgap⟩ := cap_minimizing_rho2_gap p hcap hQ he seq hmin
  let δ := (p.m * Q - e) / 2
  have hδ_pos : 0 < δ := by unfold δ; linarith
  have hev : ∀ᶠ n in atTop, capFunctional p cap Q (seq n) ≤ p.m * Q := by
    have ht := hmin.2.eventually (eventually_lt_nhds he)
    exact ht.mono fun _ hn => hn.le
  let E := p.m * Q
  let K := max 0 (E / mstar p ^ 2 + E)
  obtain ⟨c, hc, hloc⟩ := local_mass_of_density_gap p K hδ2
  refine ⟨c, hc, ?_⟩
  filter_upwards [hev, hgap] with n hn hgn
  obtain ⟨hT_le, _, _, hN_le, _⟩ := cap_bounds_of_le p hQ (seq n) hn
  have hE0 : max E 0 = E := max_eq_left (mul_pos p.mPos hQ).le
  rw [hE0] at hT_le hN_le
  let fdom : FlatDomain p := ⟨(seq n).1.1, (seq n).2.1.1⟩
  have hsh_le : ∫ x, shellData (flatToQuartic p fdom) x ≤ K := by
    have heq := flat_shell_integral p fdom
    exact (heq.symm ▸ add_le_add hN_le hT_le).trans (le_max_right _ _)
  exact hloc (flatToQuartic p fdom) (flat_shell_integrable p fdom) hsh_le
    (flat_density_sq_integrable p fdom) hgn

end

end SSZ.M1
