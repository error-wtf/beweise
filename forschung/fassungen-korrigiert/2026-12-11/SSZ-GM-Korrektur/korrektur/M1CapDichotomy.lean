import korrektur.M1CapSplit

/-!
# M1CapDichotomy — Schalenenergie, Energietrennung, Dichotomieausschluss und Tightness (T05)

Dieses Modul beweist:
1. `capShell`: Die gemeinsame nichtnegative Schalendichte `ρ + |∇f|² + y⁶ + |∇y|²`
   sowie `capShell_integrable` und `capShell_integral_le`.
2. `cap_energy_split_le`: Quantitative obere Schranke für
   `E_{Q₁}(u₁) + E_{Q₂}(u₂) - E_Q(u)` entlang einer radialen Maske `radialMask a R`.
3. `cap_no_mask_split`: Ausschluss von Dichotomie entlang dünner Schalen.
4. `cap_minimizing_tight_bounds`: Für jede minimierende Folge im gedeckelten Modell
   existieren eine streng monotone Teilfolge und Translationen `shift`, sodass die
   Materiedichte modulo Translation straff ist (`∀ ε > 0, ∃ R > 0, ∀ n, ∫_{B(0,R)ᶜ} ρ_n ≤ ε`).
-/

set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic Filter Set
open scoped Topology BigOperators

namespace SSZ.M1

noncomputable section

/-! ## 1. Gemeinsame Schalendichte `capShell` -/

def capShell {p : Parameters} {cap : ℝ} (u : CapDomain p cap) (x : Space) : ℝ :=
  density u.1.1 x + matterGradientSq u.1.1 x + u.1.2.y x ^ 6 + fieldGradientSq u.1.2 x

theorem capShell_nonneg {p : Parameters} {cap : ℝ} (u : CapDomain p cap) (x : Space) :
    0 ≤ capShell u x := by
  have h1 := density_nonnegative u.1.1 x
  have h2 : 0 ≤ matterGradientSq u.1.1 x :=
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have h3 : 0 ≤ u.1.2.y x ^ 6 := by rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul]; positivity
  have h4 : 0 ≤ fieldGradientSq u.1.2 x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold capShell; linarith

theorem capShell_integrable {p : Parameters} {cap : ℝ} (u : CapDomain p cap) :
    Integrable (capShell u) volume :=
  ((u.2.1.1.2.1.add u.2.1.1.2.2.1).add (integrable_pow_six_of_memLp_six u.1.2.yL6)).add
    u.2.1.2.2.2.2

theorem capShell_integral_eq {p : Parameters} {cap : ℝ} (u : CapDomain p cap) :
    ∫ x, capShell u x = normSq u.1.1 + matterT u.1.1 + (∫ x, u.1.2.y x ^ 6) +
      ∫ x, fieldGradientSq u.1.2 x := by
  have h1 := u.2.1.1.2.1
  have h2 := u.2.1.1.2.2.1
  have h3 := integrable_pow_six_of_memLp_six u.1.2.yL6
  have h4 := u.2.1.2.2.2.2
  unfold capShell normSq matterT
  rw [integral_add (f := fun x => density u.1.1 x + matterGradientSq u.1.1 x + u.1.2.y x ^ 6)
        (g := fieldGradientSq u.1.2) ((h1.add h2).add h3) h4,
    integral_add (f := fun x => density u.1.1 x + matterGradientSq u.1.1 x)
        (g := fun x => u.1.2.y x ^ 6) (h1.add h2) h3,
    integral_add (f := density u.1.1) (g := matterGradientSq u.1.1) h1 h2]

theorem cap_partialD_complement (m : Mask) (i : Fin 3) (x : Space) :
    partialD (complementMask m).a i x = -partialD m.a i x := by
  change partialD (fun y => 1 - m.a y) i x = -partialD m.a i x
  have hd : HasFDerivAt (fun y => 1 - m.a y) (0 - fderiv ℝ m.a x) x :=
    (hasFDerivAt_const (1 : ℝ) x).sub ((m.smooth.differentiable (by simp) x).hasFDerivAt)
  have h := congrArg (fun L => L (Pi.single i 1)) hd.fderiv
  simpa [partialD] using h

/-! ## 2. Quantitative Energiespaltung entlang einer radialen Maske -/

set_option maxHeartbeats 800000 in
theorem cap_energy_split_le (p : Parameters) {cap Q : ℝ} (_hcap : 0 < cap) (_hQ : 0 < Q)
    (u : CapDomain p cap) (a : Space) {R C_W ε : ℝ}
    (hR : 0 < R) (hCW : 0 < C_W) (hε : 0 < ε) (hR_ge : C_W ≤ R)
    (hW : ∀ i x, |partialD radialWindow i x| ≤ C_W)
    (hN1 : 0 < normSq (maskedMatter (radialMask a R hR) u.1.1))
    (hN2 : 0 < normSq (maskedMatter (complementMask (radialMask a R hR)) u.1.1)) :
    let m := radialMask a R hR
    let k := complementMask m
    let u1 := maskedCap u m hN1
    let u2 := maskedCap u k hN2
    let J := weightedNorm u.1.1 u.1.2
    let J1 := weightedNorm u1.1.1 u1.1.2
    let J2 := weightedNorm u2.1.1 u2.1.2
    let Q1 := Q * J1 / (J1 + J2)
    let Q2 := Q * J2 / (J1 + J2)
    let S := ∫ x in annulus a R, capShell u x
    capFunctional p cap Q1 u1 + capFunctional p cap Q2 u2 - capFunctional p cap Q u ≤
      Q ^ 2 / (4 * J * (J1 + J2)) * (Real.exp (4 * cap) * S) +
      (15 + 2 * Real.exp (2 * cap) * p.m ^ 2) * S +
      1 / (8 * Real.pi * p.G) *
        ((3 + 4 / ε ^ 3) * S + 512 * (Real.sqrt ε) ^ 3 * C_W ^ 3) := by
  intro m k u1 u2 J J1 J2 Q1 Q2 S
  have hJ_pos : 0 < J := u.2.1.2.1
  have hJ1_pos : 0 < J1 := u1.2.1.2.1
  have hJ2_pos : 0 < J2 := u2.2.1.2.1
  have hS_nn : 0 ≤ S := setIntegral_nonneg (annulus_measurable a R) fun x _ => capShell_nonneg u x
  have h_out : ∀ x ∉ annulus a R,
      (density u1.1.1 x = density u.1.1 x ∧ density u2.1.1 x = 0 ∧
        matterGradientSq u1.1.1 x = matterGradientSq u.1.1 x ∧ matterGradientSq u2.1.1 x = 0 ∧
        fieldGradientSq u1.1.2 x = fieldGradientSq u.1.2 x ∧ fieldGradientSq u2.1.2 x = 0 ∧
        u1.1.2.y x = u.1.2.y x ∧ u2.1.2.y x = 0) ∨
      (density u1.1.1 x = 0 ∧ density u2.1.1 x = density u.1.1 x ∧
        matterGradientSq u1.1.1 x = 0 ∧ matterGradientSq u2.1.1 x = matterGradientSq u.1.1 x ∧
        fieldGradientSq u1.1.2 x = 0 ∧ fieldGradientSq u2.1.2 x = fieldGradientSq u.1.2 x ∧
        u1.1.2.y x = 0 ∧ u2.1.2.y x = u.1.2.y x) := by
    intro x hx
    simp only [annulus, Set.mem_sdiff, not_and, not_not] at hx
    by_cases h1 : x ∈ EuBall a R
    · left
      have hm := radialMask_inside (a := a) hR h1
      have hm1 : m.a x = 1 := hm.1
      have hdm : ∀ i, partialD m.a i x = 0 := hm.2
      have hdk : ∀ i, partialD k.a i x = 0 := fun i => by
        rw [cap_partialD_complement, hdm i, neg_zero]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change (m.a x * u.1.1.re.f x)^2 + (m.a x * u.1.1.im.f x)^2 = _; rw [hm1]; simp [density]
      · change ((1 - m.a x) * u.1.1.re.f x)^2 + ((1 - m.a x) * u.1.1.im.f x)^2 = 0; rw [hm1]; ring
      · unfold matterGradientSq; refine Finset.sum_congr rfl fun i _ => ?_
        change (m.a x * u.1.1.re.grad i x + partialD m.a i x * u.1.1.re.f x)^2 +
          (m.a x * u.1.1.im.grad i x + partialD m.a i x * u.1.1.im.f x)^2 = _
        rw [hm1, hdm i]; ring
      · unfold matterGradientSq; refine Finset.sum_eq_zero fun i _ => ?_
        change (k.a x * u.1.1.re.grad i x + partialD k.a i x * u.1.1.re.f x)^2 +
          (k.a x * u.1.1.im.grad i x + partialD k.a i x * u.1.1.im.f x)^2 = 0
        rw [hdk i]; change ((1 - m.a x) * _ + 0 * _)^2 + ((1 - m.a x) * _ + 0 * _)^2 = 0; rw [hm1]; ring
      · unfold fieldGradientSq; refine Finset.sum_congr rfl fun i _ => ?_
        change (m.a x * u.1.2.grad i x + partialD m.a i x * u.1.2.y x)^2 = _
        rw [hm1, hdm i]; ring
      · unfold fieldGradientSq; refine Finset.sum_eq_zero fun i _ => ?_
        change (k.a x * u.1.2.grad i x + partialD k.a i x * u.1.2.y x)^2 = 0
        rw [hdk i]; change ((1 - m.a x) * _ + 0 * _)^2 = 0; rw [hm1]; ring
      · change m.a x * u.1.2.y x = _; rw [hm1, one_mul]
      · change (1 - m.a x) * u.1.2.y x = 0; rw [hm1]; ring
    · right
      have h2 : x ∈ (EuBall a (2 * R))ᶜ := fun h2' => h1 (hx h2')
      have hm := radialMask_outside (a := a) hR h2
      have hm0 : m.a x = 0 := hm.1
      have hdm : ∀ i, partialD m.a i x = 0 := hm.2
      have hdk : ∀ i, partialD k.a i x = 0 := fun i => by
        rw [cap_partialD_complement, hdm i, neg_zero]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · change (m.a x * u.1.1.re.f x)^2 + (m.a x * u.1.1.im.f x)^2 = 0; rw [hm0]; ring
      · change ((1 - m.a x) * u.1.1.re.f x)^2 + ((1 - m.a x) * u.1.1.im.f x)^2 = _; rw [hm0]; simp [density]
      · unfold matterGradientSq; refine Finset.sum_eq_zero fun i _ => ?_
        change (m.a x * u.1.1.re.grad i x + partialD m.a i x * u.1.1.re.f x)^2 +
          (m.a x * u.1.1.im.grad i x + partialD m.a i x * u.1.1.im.f x)^2 = 0
        rw [hm0, hdm i]; ring
      · unfold matterGradientSq; refine Finset.sum_congr rfl fun i _ => ?_
        change (k.a x * u.1.1.re.grad i x + partialD k.a i x * u.1.1.re.f x)^2 +
          (k.a x * u.1.1.im.grad i x + partialD k.a i x * u.1.1.im.f x)^2 = _
        rw [hdk i]; change ((1 - m.a x) * _ + 0 * _)^2 + ((1 - m.a x) * _ + 0 * _)^2 = _; rw [hm0]; ring
      · unfold fieldGradientSq; refine Finset.sum_eq_zero fun i _ => ?_
        change (m.a x * u.1.2.grad i x + partialD m.a i x * u.1.2.y x)^2 = 0
        rw [hm0, hdm i]; ring
      · unfold fieldGradientSq; refine Finset.sum_congr rfl fun i _ => ?_
        change (k.a x * u.1.2.grad i x + partialD k.a i x * u.1.2.y x)^2 = _
        rw [hdk i]; change ((1 - m.a x) * _ + 0 * _)^2 = _; rw [hm0]; ring
      · change m.a x * u.1.2.y x = 0; rw [hm0, zero_mul]
      · change (1 - m.a x) * u.1.2.y x = _; rw [hm0]; ring
  -- 1. Charge term bound:
  have hQ_eq : Q1 ^ 2 / (4 * J1) + Q2 ^ 2 / (4 * J2) - Q ^ 2 / (4 * J) =
      Q ^ 2 / (4 * J * (J1 + J2)) * (J - (J1 + J2)) := by
    dsimp only [Q1, Q2]
    field_simp [hJ_pos.ne', hJ1_pos.ne', hJ2_pos.ne', (add_pos hJ1_pos hJ2_pos).ne']
  have hJ_diff : J - (J1 + J2) ≤ Real.exp (4 * cap) * S := by
    have hcomb : J - (J1 + J2) = ∫ x, (Real.exp (-4 * u.1.2.y x) * density u.1.1 x -
        (Real.exp (-4 * u1.1.2.y x) * density u1.1.1 x +
          Real.exp (-4 * u2.1.2.y x) * density u2.1.1 x)) := by
      unfold J J1 J2 weightedNorm
      rw [← integral_add u1.2.1.2.2.1 u2.2.1.2.2.1,
        ← integral_sub
          (f := fun x => Real.exp (-4 * u.1.2.y x) * density u.1.1 x)
          (g := fun x => Real.exp (-4 * u1.1.2.y x) * density u1.1.1 x +
            Real.exp (-4 * u2.1.2.y x) * density u2.1.1 x)
          u.2.1.2.2.1 (u1.2.1.2.2.1.add u2.2.1.2.2.1)]
    rw [hcomb]
    have h_ann : ∫ x, (Real.exp (-4 * u.1.2.y x) * density u.1.1 x -
        (Real.exp (-4 * u1.1.2.y x) * density u1.1.1 x +
          Real.exp (-4 * u2.1.2.y x) * density u2.1.1 x)) =
      ∫ x in annulus a R, (Real.exp (-4 * u.1.2.y x) * density u.1.1 x -
        (Real.exp (-4 * u1.1.2.y x) * density u1.1.1 x +
          Real.exp (-4 * u2.1.2.y x) * density u2.1.1 x)) := by
      rw [← integral_indicator (annulus_measurable a R)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ annulus a R
      · simp [hx]
      · simp only [Set.indicator_of_notMem hx]
        rcases h_out x hx with ⟨hd1, hd2, _, _, _, _, hy1, hy2⟩ | ⟨hd1, hd2, _, _, _, _, hy1, hy2⟩
        · rw [hd1, hd2, hy1, hy2]; ring
        · rw [hd1, hd2, hy1, hy2]; ring
    rw [h_ann, ← integral_const_mul]
    refine setIntegral_mono_ae_restrict
      (u.2.1.2.2.1.sub (u1.2.1.2.2.1.add u2.2.1.2.2.1)).integrableOn
      ((capShell_integrable u).const_mul _).integrableOn ?_
    filter_upwards [ae_restrict_of_ae u.2.2] with x hx
    have h1 : 0 ≤ Real.exp (-4 * u1.1.2.y x) * density u1.1.1 x +
        Real.exp (-4 * u2.1.2.y x) * density u2.1.1 x :=
      add_nonneg (mul_nonneg (Real.exp_nonneg _) (density_nonnegative _ x))
        (mul_nonneg (Real.exp_nonneg _) (density_nonnegative _ x))
    have h2 : Real.exp (-4 * u.1.2.y x) ≤ Real.exp (4 * cap) := (cap_exp_bounds hx.1 hx.2).1.2
    have h3 : density u.1.1 x ≤ capShell u x := by
      unfold capShell
      have : 0 ≤ matterGradientSq u.1.1 x := Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
      have : 0 ≤ u.1.2.y x ^ 6 := by rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul]; positivity
      have : 0 ≤ fieldGradientSq u.1.2 x := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have h4 : Real.exp (-4 * u.1.2.y x) * density u.1.1 x ≤ Real.exp (4 * cap) * capShell u x :=
      mul_le_mul h2 h3 (density_nonnegative _ x) (Real.exp_nonneg _)
    linarith
  have hQ_le : Q1 ^ 2 / (4 * J1) + Q2 ^ 2 / (4 * J2) - Q ^ 2 / (4 * J) ≤
      Q ^ 2 / (4 * J * (J1 + J2)) * (Real.exp (4 * cap) * S) := by
    rw [hQ_eq]
    exact mul_le_mul_of_nonneg_left hJ_diff (by positivity)
  -- 2. Matter gradient term bound:
  have hCW_le : (C_W / R) ^ 2 ≤ 1 := by
    have h1 : C_W / R ≤ 1 := (div_le_one hR).mpr hR_ge
    have h0 : 0 ≤ C_W / R := div_nonneg hCW.le hR.le
    nlinarith
  have hT_le : matterT u1.1.1 + matterT u2.1.1 - matterT u.1.1 ≤ 15 * S := by
    have hcomb : matterT u1.1.1 + matterT u2.1.1 - matterT u.1.1 =
        ∫ x, (matterGradientSq u1.1.1 x + matterGradientSq u2.1.1 x - matterGradientSq u.1.1 x) := by
      unfold matterT
      rw [← integral_add u1.2.1.1.2.2.1 u2.2.1.1.2.2.1,
        ← integral_sub
          (f := fun x => matterGradientSq u1.1.1 x + matterGradientSq u2.1.1 x)
          (g := matterGradientSq u.1.1)
          (u1.2.1.1.2.2.1.add u2.2.1.1.2.2.1) u.2.1.1.2.2.1]
    rw [hcomb]
    have h_ann : ∫ x, (matterGradientSq u1.1.1 x + matterGradientSq u2.1.1 x - matterGradientSq u.1.1 x) =
        ∫ x in annulus a R, (matterGradientSq u1.1.1 x + matterGradientSq u2.1.1 x -
          matterGradientSq u.1.1 x) := by
      rw [← integral_indicator (annulus_measurable a R)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ annulus a R
      · simp [hx]
      · simp only [Set.indicator_of_notMem hx]
        rcases h_out x hx with ⟨_, _, hg1, hg2, _, _, _, _⟩ | ⟨_, _, hg1, hg2, _, _, _, _⟩
        · rw [hg1, hg2]; ring
        · rw [hg1, hg2]; ring
    rw [h_ann, ← integral_const_mul]
    refine setIntegral_mono_on
      ((u1.2.1.1.2.2.1.add u2.2.1.1.2.2.1).sub u.2.1.1.2.2.1).integrableOn
      ((capShell_integrable u).const_mul 15).integrableOn
      (annulus_measurable a R) fun x _ => ?_
    have hma : m.a x ^ 2 ≤ 1 := by have := (m.bounds x).1; have := (m.bounds x).2; nlinarith
    have hka : (1 - m.a x) ^ 2 ≤ 1 := by have := (m.bounds x).1; have := (m.bounds x).2; nlinarith
    have hdm_sq : ∀ i : Fin 3, partialD m.a i x ^ 2 ≤ 1 := fun i => by
      have hd := radialMask_deriv hW a hR i x
      have hsq : partialD m.a i x ^ 2 ≤ (C_W / R) ^ 2 := by
        rw [← sq_abs (partialD m.a i x)]
        exact sq_le_sq' (by linarith [abs_nonneg (partialD m.a i x), div_nonneg hCW.le hR.le]) hd
      exact hsq.trans hCW_le
    have h_comp : ∀ (r : RealProfile) (i : Fin 3),
        (m.a x * r.grad i x + partialD m.a i x * r.f x) ^ 2 +
        ((1 - m.a x) * r.grad i x + (-partialD m.a i x) * r.f x) ^ 2 ≤
        4 * r.grad i x ^ 2 + 4 * r.f x ^ 2 := fun r i => by
      have h1 : (m.a x * r.grad i x + partialD m.a i x * r.f x) ^ 2 ≤
          2 * (m.a x ^ 2 * r.grad i x ^ 2) + 2 * (partialD m.a i x ^ 2 * r.f x ^ 2) := by
        nlinarith [sq_nonneg (m.a x * r.grad i x - partialD m.a i x * r.f x)]
      have h2 : ((1 - m.a x) * r.grad i x + (-partialD m.a i x) * r.f x) ^ 2 ≤
          2 * ((1 - m.a x) ^ 2 * r.grad i x ^ 2) + 2 * (partialD m.a i x ^ 2 * r.f x ^ 2) := by
        nlinarith [sq_nonneg ((1 - m.a x) * r.grad i x - (-partialD m.a i x) * r.f x)]
      have h3 := hdm_sq i
      nlinarith [sq_nonneg (r.grad i x), sq_nonneg (r.f x)]
    have hsum_le : matterGradientSq u1.1.1 x + matterGradientSq u2.1.1 x ≤
        4 * matterGradientSq u.1.1 x + 12 * density u.1.1 x := by
      have hsum_eq : matterGradientSq u1.1.1 x + matterGradientSq u2.1.1 x =
          ∑ i : Fin 3,
            (((m.a x * u.1.1.re.grad i x + partialD m.a i x * u.1.1.re.f x) ^ 2 +
              ((1 - m.a x) * u.1.1.re.grad i x + (-partialD m.a i x) * u.1.1.re.f x) ^ 2) +
             ((m.a x * u.1.1.im.grad i x + partialD m.a i x * u.1.1.im.f x) ^ 2 +
              ((1 - m.a x) * u.1.1.im.grad i x + (-partialD m.a i x) * u.1.1.im.f x) ^ 2)) := by
        unfold matterGradientSq
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hdk := cap_partialD_complement m i x
        change (m.a x * u.1.1.re.grad i x + partialD m.a i x * u.1.1.re.f x) ^ 2 +
            (m.a x * u.1.1.im.grad i x + partialD m.a i x * u.1.1.im.f x) ^ 2 +
          ((k.a x * u.1.1.re.grad i x + partialD k.a i x * u.1.1.re.f x) ^ 2 +
            (k.a x * u.1.1.im.grad i x + partialD k.a i x * u.1.1.im.f x) ^ 2) = _
        rw [hdk]
        change (m.a x * u.1.1.re.grad i x + partialD m.a i x * u.1.1.re.f x) ^ 2 +
            (m.a x * u.1.1.im.grad i x + partialD m.a i x * u.1.1.im.f x) ^ 2 +
          (((1 - m.a x) * u.1.1.re.grad i x + (-partialD m.a i x) * u.1.1.re.f x) ^ 2 +
            ((1 - m.a x) * u.1.1.im.grad i x + (-partialD m.a i x) * u.1.1.im.f x) ^ 2) = _
        ring
      rw [hsum_eq]
      calc _ ≤ ∑ i : Fin 3,
            (4 * (u.1.1.re.grad i x ^ 2 + u.1.1.im.grad i x ^ 2) +
             4 * (u.1.1.re.f x ^ 2 + u.1.1.im.f x ^ 2)) :=
          Finset.sum_le_sum fun i _ => by
            linarith [h_comp u.1.1.re i, h_comp u.1.1.im i]
        _ = 4 * matterGradientSq u.1.1 x + 12 * density u.1.1 x := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin]
            simp [matterGradientSq, density]; ring
    have hsh : density u.1.1 x + matterGradientSq u.1.1 x ≤ capShell u x := by
      unfold capShell
      have : 0 ≤ u.1.2.y x ^ 6 := by rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul]; positivity
      have : 0 ≤ fieldGradientSq u.1.2 x := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hm_nn : 0 ≤ matterGradientSq u.1.1 x :=
      Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hd_nn := density_nonnegative u.1.1 x
    linarith
  -- 3. Weighted potential term bound:
  have hV_le : weightedV p u1.1.1 u1.1.2 + weightedV p u2.1.1 u2.1.2 - weightedV p u.1.1 u.1.2 ≤
      2 * Real.exp (2 * cap) * p.m ^ 2 * S := by
    have hcomb : weightedV p u1.1.1 u1.1.2 + weightedV p u2.1.1 u2.1.2 - weightedV p u.1.1 u.1.2 =
        ∫ x, (Real.exp (-2 * u1.1.2.y x) * potential p (density u1.1.1 x) +
          Real.exp (-2 * u2.1.2.y x) * potential p (density u2.1.1 x) -
          Real.exp (-2 * u.1.2.y x) * potential p (density u.1.1 x)) := by
      unfold weightedV
      rw [← integral_add u1.2.1.2.2.2.1 u2.2.1.2.2.2.1,
        ← integral_sub
          (f := fun x => Real.exp (-2 * u1.1.2.y x) * potential p (density u1.1.1 x) +
            Real.exp (-2 * u2.1.2.y x) * potential p (density u2.1.1 x))
          (g := fun x => Real.exp (-2 * u.1.2.y x) * potential p (density u.1.1 x))
          (u1.2.1.2.2.2.1.add u2.2.1.2.2.2.1) u.2.1.2.2.2.1]
    rw [hcomb]
    have h_ann : ∫ x, (Real.exp (-2 * u1.1.2.y x) * potential p (density u1.1.1 x) +
          Real.exp (-2 * u2.1.2.y x) * potential p (density u2.1.1 x) -
          Real.exp (-2 * u.1.2.y x) * potential p (density u.1.1 x)) =
        ∫ x in annulus a R, (Real.exp (-2 * u1.1.2.y x) * potential p (density u1.1.1 x) +
          Real.exp (-2 * u2.1.2.y x) * potential p (density u2.1.1 x) -
          Real.exp (-2 * u.1.2.y x) * potential p (density u.1.1 x)) := by
      rw [← integral_indicator (annulus_measurable a R)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ annulus a R
      · simp [hx]
      · simp only [Set.indicator_of_notMem hx]
        rcases h_out x hx with ⟨hd1, hd2, _, _, _, _, hy1, hy2⟩ | ⟨hd1, hd2, _, _, _, _, hy1, hy2⟩
        · rw [hd1, hd2, hy1, hy2, potential_zero]; ring
        · rw [hd1, hd2, hy1, hy2, potential_zero]; ring
    rw [h_ann, ← integral_const_mul]
    refine setIntegral_mono_ae_restrict
      ((u1.2.1.2.2.2.1.add u2.2.1.2.2.2.1).sub u.2.1.2.2.2.1).integrableOn
      ((capShell_integrable u).const_mul _).integrableOn ?_
    filter_upwards [ae_restrict_of_ae u1.2.2, ae_restrict_of_ae u2.2.2] with x hx1 hx2
    have hdens1 : density u1.1.1 x ≤ density u.1.1 x := by
      have hm := m.bounds x
      have hm2 : m.a x ^ 2 ≤ 1 := by
        rw [sq]; exact (mul_le_of_le_one_left hm.1 hm.2).trans hm.2
      change (m.a x * u.1.1.re.f x)^2 + (m.a x * u.1.1.im.f x)^2 ≤ _
      have : (m.a x * u.1.1.re.f x)^2 + (m.a x * u.1.1.im.f x)^2 =
          m.a x ^ 2 * density u.1.1 x := by unfold density; ring
      rw [this]; exact mul_le_of_le_one_left (density_nonnegative _ x) hm2
    have hdens2 : density u2.1.1 x ≤ density u.1.1 x := by
      have hm := m.bounds x
      have hk0 : 0 ≤ 1 - m.a x := sub_nonneg.mpr hm.2
      have hk1 : 1 - m.a x ≤ 1 := sub_le_self 1 hm.1
      have hk2 : (1 - m.a x) ^ 2 ≤ 1 := by
        rw [sq]; exact (mul_le_of_le_one_left hk0 hk1).trans hk1
      change ((1 - m.a x) * u.1.1.re.f x)^2 + ((1 - m.a x) * u.1.1.im.f x)^2 ≤ _
      have : ((1 - m.a x) * u.1.1.re.f x)^2 + ((1 - m.a x) * u.1.1.im.f x)^2 =
          (1 - m.a x) ^ 2 * density u.1.1 x := by unfold density; ring
      rw [this]; exact mul_le_of_le_one_left (density_nonnegative _ x) hk2
    have hp1 : Real.exp (-2 * u1.1.2.y x) * potential p (density u1.1.1 x) ≤
        Real.exp (2 * cap) * (p.m ^ 2 * density u.1.1 x) :=
      mul_le_mul (cap_exp_bounds hx1.1 hx1.2).2.1.2
        ((concrete_potential_upper p _ (density_nonnegative _ x)).trans
          (mul_le_mul_of_nonneg_left hdens1 (sq_nonneg _)))
        ((concrete_potential_lower p _ (density_nonnegative _ x)).trans'
          (mul_nonneg (sq_nonneg _) (density_nonnegative _ x)))
        (Real.exp_nonneg _)
    have hp2 : Real.exp (-2 * u2.1.2.y x) * potential p (density u2.1.1 x) ≤
        Real.exp (2 * cap) * (p.m ^ 2 * density u.1.1 x) :=
      mul_le_mul (cap_exp_bounds hx2.1 hx2.2).2.1.2
        ((concrete_potential_upper p _ (density_nonnegative _ x)).trans
          (mul_le_mul_of_nonneg_left hdens2 (sq_nonneg _)))
        ((concrete_potential_lower p _ (density_nonnegative _ x)).trans'
          (mul_nonneg (sq_nonneg _) (density_nonnegative _ x)))
        (Real.exp_nonneg _)
    have hp_nn : 0 ≤ Real.exp (-2 * u.1.2.y x) * potential p (density u.1.1 x) :=
      mul_nonneg (Real.exp_nonneg _)
        ((concrete_potential_lower p _ (density_nonnegative _ x)).trans'
          (mul_nonneg (sq_nonneg _) (density_nonnegative _ x)))
    have hsh : density u.1.1 x ≤ capShell u x := by
      unfold capShell
      have : 0 ≤ matterGradientSq u.1.1 x := Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
      have : 0 ≤ u.1.2.y x ^ 6 := by rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul]; positivity
      have : 0 ≤ fieldGradientSq u.1.2 x := Finset.sum_nonneg fun _ _ => sq_nonneg _
      linarith
    have hpos_coef : 0 ≤ 2 * Real.exp (2 * cap) * p.m ^ 2 := by positivity
    calc _ ≤ 2 * Real.exp (2 * cap) * p.m ^ 2 * density u.1.1 x := by linarith
      _ ≤ 2 * Real.exp (2 * cap) * p.m ^ 2 * capShell u x :=
          mul_le_mul_of_nonneg_left hsh hpos_coef
  -- 4. Field gradient term bound (via `field_cutoff_cost_le`!):
  have hW_le : W2 p u1.1.2 + W2 p u2.1.2 - W2 p u.1.2 ≤
      1 / (8 * Real.pi * p.G) * ((3 + 4 / ε ^ 3) * S + 512 * (Real.sqrt ε) ^ 3 * C_W ^ 3) := by
    have hπG_pos : 0 < 8 * Real.pi * p.G := by have := p.GPos; positivity
    have hdiff_eq : W2 p u1.1.2 + W2 p u2.1.2 - W2 p u.1.2 =
        1 / (8 * Real.pi * p.G) * ∫ x, (fieldGradientSq u1.1.2 x + fieldGradientSq u2.1.2 x -
          fieldGradientSq u.1.2 x) := by
      unfold W2
      have hfactor :
          (∫ x, fieldGradientSq u1.1.2 x) / (8 * Real.pi * p.G) +
            (∫ x, fieldGradientSq u2.1.2 x) / (8 * Real.pi * p.G) -
            (∫ x, fieldGradientSq u.1.2 x) / (8 * Real.pi * p.G) =
          1 / (8 * Real.pi * p.G) *
            ((∫ x, fieldGradientSq u1.1.2 x) + (∫ x, fieldGradientSq u2.1.2 x) -
              ∫ x, fieldGradientSq u.1.2 x) := by ring
      rw [hfactor]
      congr 1
      rw [← integral_add u1.2.1.2.2.2.2 u2.2.1.2.2.2.2,
        ← integral_sub
          (f := fun x => fieldGradientSq u1.1.2 x + fieldGradientSq u2.1.2 x)
          (g := fieldGradientSq u.1.2)
          (u1.2.1.2.2.2.2.add u2.2.1.2.2.2.2) u.2.1.2.2.2.2]
    rw [hdiff_eq]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have h_ann : ∫ x, (fieldGradientSq u1.1.2 x + fieldGradientSq u2.1.2 x -
          fieldGradientSq u.1.2 x) =
        ∫ x in annulus a R, (fieldGradientSq u1.1.2 x + fieldGradientSq u2.1.2 x -
          fieldGradientSq u.1.2 x) := by
      rw [← integral_indicator (annulus_measurable a R)]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases hx : x ∈ annulus a R
      · simp [hx]
      · simp only [Set.indicator_of_notMem hx]
        rcases h_out x hx with ⟨_, _, _, _, hf1, hf2, _, _⟩ | ⟨_, _, _, _, hf1, hf2, _, _⟩
        · rw [hf1, hf2]; ring
        · rw [hf1, hf2]; ring
    rw [h_ann]
    have hpt : ∀ x, fieldGradientSq u1.1.2 x + fieldGradientSq u2.1.2 x - fieldGradientSq u.1.2 x ≤
        3 * fieldGradientSq u.1.2 x + 4 * ∑ i : Fin 3, u.1.2.y x ^ 2 * partialD m.a i x ^ 2 := by
      intro x
      have hma : m.a x ^ 2 ≤ 1 := by have := (m.bounds x).1; have := (m.bounds x).2; nlinarith
      have hka : (1 - m.a x) ^ 2 ≤ 1 := by have := (m.bounds x).1; have := (m.bounds x).2; nlinarith
      have hsum_eq : fieldGradientSq u1.1.2 x + fieldGradientSq u2.1.2 x =
          ∑ i : Fin 3, ((m.a x * u.1.2.grad i x + partialD m.a i x * u.1.2.y x) ^ 2 +
            ((1 - m.a x) * u.1.2.grad i x + (-partialD m.a i x) * u.1.2.y x) ^ 2) := by
        unfold fieldGradientSq; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hdk := cap_partialD_complement m i x
        change (m.a x * u.1.2.grad i x + partialD m.a i x * u.1.2.y x) ^ 2 +
          (k.a x * u.1.2.grad i x + partialD k.a i x * u.1.2.y x) ^ 2 = _
        rw [hdk]; rfl
      rw [hsum_eq]
      have hle : ∑ i : Fin 3, ((m.a x * u.1.2.grad i x + partialD m.a i x * u.1.2.y x) ^ 2 +
            ((1 - m.a x) * u.1.2.grad i x + (-partialD m.a i x) * u.1.2.y x) ^ 2) ≤
          ∑ i : Fin 3, (4 * u.1.2.grad i x ^ 2 + 4 * (u.1.2.y x ^ 2 * partialD m.a i x ^ 2)) :=
        Finset.sum_le_sum fun i _ => by
          have h1 : (m.a x * u.1.2.grad i x + partialD m.a i x * u.1.2.y x) ^ 2 ≤
              2 * (m.a x ^ 2 * u.1.2.grad i x ^ 2) + 2 * (u.1.2.y x ^ 2 * partialD m.a i x ^ 2) := by
            nlinarith [sq_nonneg (m.a x * u.1.2.grad i x - partialD m.a i x * u.1.2.y x)]
          have h2 : ((1 - m.a x) * u.1.2.grad i x + (-partialD m.a i x) * u.1.2.y x) ^ 2 ≤
              2 * ((1 - m.a x) ^ 2 * u.1.2.grad i x ^ 2) + 2 * (u.1.2.y x ^ 2 * partialD m.a i x ^ 2) := by
            nlinarith [sq_nonneg ((1 - m.a x) * u.1.2.grad i x - (-partialD m.a i x) * u.1.2.y x)]
          nlinarith [sq_nonneg (u.1.2.grad i x)]
      have hle_rhs : ∑ i : Fin 3, (4 * u.1.2.grad i x ^ 2 + 4 * (u.1.2.y x ^ 2 * partialD m.a i x ^ 2)) =
          4 * fieldGradientSq u.1.2 x + 4 * ∑ i : Fin 3, u.1.2.y x ^ 2 * partialD m.a i x ^ 2 := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; rfl
      rw [hle_rhs] at hle
      linarith
    have hy6_int : Integrable (fun x => u.1.2.y x ^ 6) volume := integrable_pow_six_of_memLp_six u.1.2.yL6
    have h_cut_int : ∀ i : Fin 3, IntegrableOn (fun x => u.1.2.y x ^ 2 * partialD m.a i x ^ 2)
        (annulus a R) volume := fun i => by
      have hfin_ann : volume (annulus a R) < ⊤ :=
        lt_of_le_of_lt ((measure_mono (fun _ hx => hx.1)).trans (volume_euBall_le a (by positivity)))
          ENNReal.ofReal_lt_top
      have hdom := (hy6_int.const_mul (1 / (3 * ε ^ 3))).integrableOn.add
        (integrableOn_const (s := annulus a R) (C := (2 / 3) * (Real.sqrt ε) ^ 3 * (C_W / R) ^ 3) (hs := hfin_ann.ne))
      have hmeas_d : AEStronglyMeasurable (fun x => partialD m.a i x) volume :=
        ((m.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable
      have hmeas_l : AEStronglyMeasurable (fun x => u.1.2.y x ^ 2 * partialD m.a i x ^ 2) volume :=
        ((show AEStronglyMeasurable (fun x => u.1.2.y x ^ 2) volume by
          have h_eq : (fun x => u.1.2.y x ^ 2) = fun x => (u.1.2.y x ^ 6) ^ ((1 : ℝ) / 3) := by
            ext x
            have h6 : u.1.2.y x ^ 6 = (u.1.2.y x ^ 2) ^ 3 := by ring
            rw [h6, ← Real.rpow_natCast (u.1.2.y x ^ 2) 3, ← Real.rpow_mul (sq_nonneg _)]
            norm_num
          rw [h_eq]; exact hy6_int.1.aemeasurable.pow_const _ |>.aestronglyMeasurable)).mul (hmeas_d.pow 2)
      refine hdom.mono' hmeas_l.restrict (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      have hd := radialMask_deriv hW a hR i x
      have hd2 : partialD m.a i x ^ 2 ≤ (C_W / R) ^ 2 := by
        rw [← sq_abs (partialD m.a i x)]
        exact sq_le_sq' (by linarith [abs_nonneg (partialD m.a i x), div_nonneg hCW.le hR.le]) hd
      have hmul : u.1.2.y x ^ 2 * partialD m.a i x ^ 2 ≤ u.1.2.y x ^ 2 * (C_W / R) ^ 2 :=
        mul_le_mul_of_nonneg_left hd2 (sq_nonneg _)
      have hyoung := young_one_two (u := u.1.2.y x ^ 2 / ε) (v := Real.sqrt ε * (C_W / R))
        (by positivity) (by positivity)
      have hlhs : u.1.2.y x ^ 2 / ε * (Real.sqrt ε * (C_W / R)) ^ 2 = u.1.2.y x ^ 2 * (C_W / R) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hε.le]; field_simp [hε.ne']
      have hu3 : (u.1.2.y x ^ 2 / ε) ^ 3 = u.1.2.y x ^ 6 / ε ^ 3 := by rw [div_pow, ← pow_mul]
      have hv3 : (Real.sqrt ε * (C_W / R)) ^ 3 = (Real.sqrt ε) ^ 3 * (C_W / R) ^ 3 := by rw [mul_pow]
      rw [mul_assoc, hlhs, hu3, hv3] at hyoung
      have heq : 1 / (3 * ε ^ 3) * u.1.2.y x ^ 6 = (u.1.2.y x ^ 6 / ε ^ 3) / 3 := by ring
      change u.1.2.y x ^ 2 * partialD m.a i x ^ 2 ≤
        1 / (3 * ε ^ 3) * u.1.2.y x ^ 6 + 2 / 3 * (Real.sqrt ε) ^ 3 * (C_W / R) ^ 3
      linarith
    have hsum_int : IntegrableOn (fun x => ∑ i : Fin 3, u.1.2.y x ^ 2 * partialD m.a i x ^ 2)
        (annulus a R) volume :=
      integrable_finsetSum Finset.univ fun i _ => h_cut_int i
    have hmono := setIntegral_mono_on
      ((u1.2.1.2.2.2.2.add u2.2.1.2.2.2.2).sub u.2.1.2.2.2.2).integrableOn
      ((u.2.1.2.2.2.2.integrableOn.const_mul 3).add (hsum_int.const_mul 4))
      (annulus_measurable a R) fun x _ => hpt x
    dsimp only [Pi.add_apply, Pi.sub_apply] at hmono
    rw [integral_add (f := fun x => 3 * fieldGradientSq u.1.2 x)
          (g := fun x => 4 * ∑ i : Fin 3, u.1.2.y x ^ 2 * partialD m.a i x ^ 2)
          (u.2.1.2.2.2.2.integrableOn.const_mul 3) (hsum_int.const_mul 4),
      integral_const_mul, integral_const_mul,
      integral_finsetSum Finset.univ fun i _ => h_cut_int i] at hmono
    have hsum_bd : ∑ i : Fin 3, ∫ x in annulus a R, u.1.2.y x ^ 2 * partialD m.a i x ^ 2 ≤
        (1 / ε ^ 3) * (∫ x in annulus a R, u.1.2.y x ^ 6) + 128 * (Real.sqrt ε) ^ 3 * C_W ^ 3 := by
      calc _ ≤ ∑ _i : Fin 3, ((1 / (3 * ε ^ 3)) * (∫ x in annulus a R, u.1.2.y x ^ 6) +
              (128 / 3) * (Real.sqrt ε) ^ 3 * C_W ^ 3) :=
            Finset.sum_le_sum fun i _ => field_cutoff_cost_le hy6_int a hR hCW hε hW i
        _ = _ := by rw [Finset.sum_const, Finset.card_fin]; ring
    have hf_le_S : ∫ x in annulus a R, fieldGradientSq u.1.2 x ≤ S :=
      setIntegral_mono_on u.2.1.2.2.2.2.integrableOn (capShell_integrable u).integrableOn
        (annulus_measurable a R) fun x _ => by
          unfold capShell
          have := density_nonnegative u.1.1 x
          have : 0 ≤ matterGradientSq u.1.1 x := Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
          have : 0 ≤ u.1.2.y x ^ 6 := by rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul]; positivity
          linarith
    have hy6_le_S : ∫ x in annulus a R, u.1.2.y x ^ 6 ≤ S :=
      setIntegral_mono_on hy6_int.integrableOn (capShell_integrable u).integrableOn
        (annulus_measurable a R) fun x _ => by
          unfold capShell
          have := density_nonnegative u.1.1 x
          have : 0 ≤ matterGradientSq u.1.1 x := Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
          have : 0 ≤ fieldGradientSq u.1.2 x := Finset.sum_nonneg fun _ _ => sq_nonneg _
          linarith
    have h4 : 4 * (∑ i : Fin 3, ∫ x in annulus a R, u.1.2.y x ^ 2 * partialD m.a i x ^ 2) ≤
        (4 / ε ^ 3) * S + 512 * (Real.sqrt ε) ^ 3 * C_W ^ 3 := by
      have hcoef : 0 ≤ 1 / ε ^ 3 := by positivity
      have hy := mul_le_mul_of_nonneg_left hy6_le_S hcoef
      have h4eq : 4 * (1 / ε ^ 3 * S) = 4 / ε ^ 3 * S := by ring
      linarith
    linarith
  change (Q1 ^ 2 / (4 * J1) + matterT u1.1.1 + weightedV p u1.1.1 u1.1.2 + W2 p u1.1.2) +
    (Q2 ^ 2 / (4 * J2) + matterT u2.1.1 + weightedV p u2.1.1 u2.1.2 + W2 p u2.1.2) -
    (Q ^ 2 / (4 * J) + matterT u.1.1 + weightedV p u.1.1 u.1.2 + W2 p u.1.2) ≤ _
  linarith

end

end SSZ.M1
