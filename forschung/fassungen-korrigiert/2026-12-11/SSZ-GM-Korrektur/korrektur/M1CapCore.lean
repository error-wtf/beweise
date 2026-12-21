import korrektur.M1CapBinding
import korrektur.M1FlatTightness
import korrektur.M1Homogen
import korrektur.M1CubicFieldCompactness

/-!
# M1CapCore — Grundschranken, Skalierung, strikte Subadditivität und Nichtverschwinden (T05)

Dieses Modul liefert die funktionalanalytische Basis für die gedeckelte Kompaktheit (T05):
1. **Gewichts- und Konvexitätsschranken** für `-cap ≤ y ≤ 0` a.e., insbesondere
   `exp (-4 * y) - 1 ≤ ((exp (4 * cap) - 1) / cap) * |y|`.
2. **Gleichmäßige Energie-, Norm- und `L⁶`-Schranken** (`cap_bounds_of_le`).
3. **Kubische Gradientenschranke** `cap_cubic_grad_L2_bound` für `z = y³` auf `CapDomain p cap`.
4. **Infimum `capInfimum p cap Q`**, strikte Bindung `capInfimum p cap Q < p.m * Q`,
   strikte Skalierung `capInfimum (t * Q) < t * capInfimum Q` (`t > 1`) und
   strikte Subadditivität `capInfimum (q + r) < capInfimum q + capInfimum r`.
5. **Nichtverschwinden der Materiedichte** (`cap_nonvanishing_L2`) über `exp(-4y) - 1 ≤ C_4 |y|`
   + Hölder `(6, 6/5)` + Gagliardo-Nirenberg / Lions.
-/

set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic Filter Set
open scoped Topology BigOperators

namespace SSZ.M1

noncomputable section

/-! ## 1. Gewichts- und Konvexitätsschranken für `-cap ≤ y ≤ 0` -/

theorem exp_sub_one_le_linear_of_le {L t : ℝ} (hL : 0 < L) (ht0 : 0 ≤ t) (htL : t ≤ L) :
    Real.exp t - 1 ≤ (Real.exp L - 1) / L * t := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ L)
    (show 0 ≤ 1 - t / L by have : t / L ≤ 1 := (div_le_one hL).mpr htL; linarith)
    (show 0 ≤ t / L by positivity)
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have heq : t / L * L = t := div_mul_cancel₀ t hL.ne'
  rw [heq] at hconv
  have heq : (Real.exp L - 1) / L * t = t / L * Real.exp L - t / L := by ring
  linarith

theorem cap_exp_neg4_sub_one_le {cap y : ℝ} (hcap : 0 < cap) (hlo : -cap ≤ y) (hhi : y ≤ 0) :
    Real.exp (-4 * y) - 1 ≤ (Real.exp (4 * cap) - 1) / cap * |y| := by
  have hL : 0 < 4 * cap := by positivity
  have ht0 : 0 ≤ -4 * y := by linarith
  have htL : -4 * y ≤ 4 * cap := by linarith
  have h := exp_sub_one_le_linear_of_le hL ht0 htL
  have habs : |y| = -y := abs_of_nonpos hhi
  rw [habs]
  have heq : (Real.exp (4 * cap) - 1) / (4 * cap) * (-4 * y) =
      (Real.exp (4 * cap) - 1) / cap * (-y) := by field_simp
  linarith

theorem cap_exp_bounds {cap y : ℝ} (hlo : -cap ≤ y) (hhi : y ≤ 0) :
    (1 ≤ Real.exp (-4 * y) ∧ Real.exp (-4 * y) ≤ Real.exp (4 * cap)) ∧
    (1 ≤ Real.exp (-2 * y) ∧ Real.exp (-2 * y) ≤ Real.exp (2 * cap)) ∧
    (Real.exp (-2 * cap) ≤ Real.exp (2 * y) ∧ Real.exp (2 * y) ≤ 1) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact Real.one_le_exp (by linarith)
  · exact Real.exp_le_exp.mpr (by linarith)
  · exact Real.one_le_exp (by linarith)
  · exact Real.exp_le_exp.mpr (by linarith)
  · exact Real.exp_le_exp.mpr (by linarith)
  · exact Real.exp_le_one_iff.mpr (by linarith)

/-! ## 2. Gleichmäßige Energie-, Norm- und `L⁶`-Schranken -/

theorem cap_W2_nonneg (p : Parameters) (y : SegmentProfile) : 0 ≤ W2 p y := by
  unfold W2
  exact div_nonneg (integral_nonneg fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (by have := p.GPos; positivity)

theorem cap_weightedV_nonneg (p : Parameters) (f : MatterProfile) (y : SegmentProfile) :
    0 ≤ weightedV p f y := by
  unfold weightedV
  exact integral_nonneg fun x => mul_nonneg (Real.exp_nonneg _)
    ((concrete_potential_lower p _ (density_nonnegative f x)).trans'
      (mul_nonneg (sq_nonneg _) (density_nonnegative f x)))

theorem cap_matterT_nonneg (f : MatterProfile) : 0 ≤ matterT f := by
  unfold matterT
  exact integral_nonneg fun x => Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem cap_normSq_le_weightedNorm {p : Parameters} {cap : ℝ} (u : CapDomain p cap) :
    normSq u.1.1 ≤ weightedNorm u.1.1 u.1.2 := by
  unfold normSq weightedNorm
  refine integral_mono_ae u.2.1.1.2.1 u.2.1.2.2.1 ?_
  filter_upwards [u.2.2] with x hx
  have h1 : 1 ≤ Real.exp (-4 * u.1.2.y x) := (cap_exp_bounds hx.1 hx.2).1.1
  exact le_mul_of_one_le_left (density_nonnegative u.1.1 x) h1

theorem cap_weightedNorm_le_exp_normSq {p : Parameters} {cap : ℝ} (u : CapDomain p cap) :
    weightedNorm u.1.1 u.1.2 ≤ Real.exp (4 * cap) * normSq u.1.1 := by
  unfold normSq weightedNorm
  rw [← integral_const_mul]
  refine integral_mono_ae u.2.1.2.2.1 (u.2.1.1.2.1.const_mul _) ?_
  filter_upwards [u.2.2] with x hx
  have h2 : Real.exp (-4 * u.1.2.y x) ≤ Real.exp (4 * cap) := (cap_exp_bounds hx.1 hx.2).1.2
  exact mul_le_mul_of_nonneg_right h2 (density_nonnegative u.1.1 x)

theorem cap_matterV_le_weightedV {p : Parameters} {cap : ℝ} (u : CapDomain p cap) :
    matterV p u.1.1 ≤ weightedV p u.1.1 u.1.2 := by
  unfold matterV weightedV
  refine integral_mono_ae u.2.1.1.2.2.2 u.2.1.2.2.2.1 ?_
  filter_upwards [u.2.2] with x hx
  have h1 : 1 ≤ Real.exp (-2 * u.1.2.y x) := (cap_exp_bounds hx.1 hx.2).2.1.1
  have hp : 0 ≤ potential p (density u.1.1 x) :=
    (concrete_potential_lower p _ (density_nonnegative u.1.1 x)).trans'
      (mul_nonneg (sq_nonneg _) (density_nonnegative u.1.1 x))
  exact le_mul_of_one_le_left hp h1

theorem cap_mstar_normSq_le_weightedV {p : Parameters} {cap : ℝ} (u : CapDomain p cap) :
    mstar p ^ 2 * normSq u.1.1 ≤ weightedV p u.1.1 u.1.2 := by
  calc mstar p ^ 2 * normSq u.1.1
      ≤ matterV p u.1.1 := by
        unfold normSq matterV
        rw [← integral_const_mul]
        refine integral_mono (u.2.1.1.2.1.const_mul _) u.2.1.1.2.2.2 fun x =>
          concrete_potential_lower p _ (density_nonnegative u.1.1 x)
    _ ≤ weightedV p u.1.1 u.1.2 := cap_matterV_le_weightedV u

theorem cap_bounds_of_le (p : Parameters) {cap Q E : ℝ} (_hQ : 0 < Q)
    (u : CapDomain p cap) (hE : capFunctional p cap Q u ≤ E) :
    let E0 := max E 0
    matterT u.1.1 ≤ E0 ∧
    W2 p u.1.2 ≤ E0 ∧
    (∫ x, fieldGradientSq u.1.2 x) ≤ 8 * Real.pi * p.G * E0 ∧
    normSq u.1.1 ≤ E0 / mstar p ^ 2 ∧
    weightedNorm u.1.1 u.1.2 ≤ Real.exp (4 * cap) * (E0 / mstar p ^ 2) := by
  intro E0
  have hE' : Q^2 / (4 * weightedNorm u.1.1 u.1.2) + matterT u.1.1 +
      weightedV p u.1.1 u.1.2 + W2 p u.1.2 ≤ E0 := hE.trans (le_max_left E 0)
  have hJ_pos : 0 < weightedNorm u.1.1 u.1.2 := u.2.1.2.1
  have hQ_nn : 0 ≤ Q^2 / (4 * weightedNorm u.1.1 u.1.2) := by positivity
  have hT_nn := cap_matterT_nonneg u.1.1
  have hV_nn := cap_weightedV_nonneg p u.1.1 u.1.2
  have hW_nn := cap_W2_nonneg p u.1.2
  have hT_le : matterT u.1.1 ≤ E0 := by linarith
  have hW_le : W2 p u.1.2 ≤ E0 := by linarith
  have hV_le : weightedV p u.1.1 u.1.2 ≤ E0 := by linarith
  have hG_le : ∫ x, fieldGradientSq u.1.2 x ≤ 8 * Real.pi * p.G * E0 := by
    have hπG : 0 < 8 * Real.pi * p.G := by have := p.GPos; positivity
    have hW_eq : (∫ x, fieldGradientSq u.1.2 x) / (8 * Real.pi * p.G) ≤ E0 := hW_le
    exact (div_le_iff₀ hπG).mp hW_eq |>.trans_eq (by ring)
  have hmstar_pos : 0 < mstar p ^ 2 := by
    unfold mstar
    rw [Real.sq_sqrt (by linarith [p.lamLt])]
    linarith [p.lamLt]
  have hN_le : normSq u.1.1 ≤ E0 / mstar p ^ 2 := by
    rw [le_div_iff₀ hmstar_pos]
    have := cap_mstar_normSq_le_weightedV u
    linarith
  have hJ_le : weightedNorm u.1.1 u.1.2 ≤ Real.exp (4 * cap) * (E0 / mstar p ^ 2) :=
    (cap_weightedNorm_le_exp_normSq u).trans (mul_le_mul_of_nonneg_left hN_le (Real.exp_nonneg _))
  exact ⟨hT_le, hW_le, hG_le, hN_le, hJ_le⟩

/-! ## 3. Kubische Gradientenschranke für gedeckelte Segmentfelder -/

theorem cap_y_abs_le {p : Parameters} {cap : ℝ} (u : CapDomain p cap) :
    ∀ᵐ x ∂(volume : Measure Space), |u.1.2.y x| ≤ cap := by
  filter_upwards [u.2.2] with x hx
  exact abs_le.mpr ⟨hx.1, by linarith [hx.2, show 0 ≤ cap by linarith [hx.1, hx.2]]⟩

theorem cap_cubic_grad_L2_bound {p : Parameters} {cap : ℝ} (u : CapDomain p cap) (i : Fin 3) :
    ∫ x, (3 * u.1.2.y x ^ 2 * u.1.2.grad i x) ^ 2 ≤
      9 * cap ^ 4 * ∫ x, u.1.2.grad i x ^ 2 := by
  have hi_g : Integrable (fun x => u.1.2.grad i x ^ 2) volume :=
    by simpa [Real.norm_eq_abs, sq_abs] using (u.1.2.gradL2 i).integrable_sq
  have hmeas_y : AEStronglyMeasurable (fun x => (3 * u.1.2.y x ^ 2 * u.1.2.grad i x) ^ 2) volume := by
    have h1 := (u.1.2.yL6.aestronglyMeasurable.pow 2).const_mul 3
    exact (h1.mul (u.1.2.gradL2 i).aestronglyMeasurable).pow 2
  have hle_ae : ∀ᵐ x ∂(volume : Measure Space),
      (3 * u.1.2.y x ^ 2 * u.1.2.grad i x) ^ 2 ≤ 9 * cap ^ 4 * u.1.2.grad i x ^ 2 := by
    filter_upwards [cap_y_abs_le u] with x hx
    have hcap_nn : 0 ≤ cap := (abs_nonneg _).trans hx
    have hy2 : u.1.2.y x ^ 2 ≤ cap ^ 2 := by
      rw [← sq_abs (u.1.2.y x)]
      exact sq_le_sq' (by linarith [abs_nonneg (u.1.2.y x)]) hx
    have hy4 : u.1.2.y x ^ 4 ≤ cap ^ 4 := by
      have : (u.1.2.y x ^ 2) ^ 2 ≤ (cap ^ 2) ^ 2 := sq_le_sq' (by linarith [sq_nonneg (u.1.2.y x), sq_nonneg cap]) hy2
      linarith
    have hid : (3 * u.1.2.y x ^ 2 * u.1.2.grad i x) ^ 2 = 9 * u.1.2.y x ^ 4 * u.1.2.grad i x ^ 2 := by ring
    rw [hid]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hi_l : Integrable (fun x => (3 * u.1.2.y x ^ 2 * u.1.2.grad i x) ^ 2) volume := by
    refine (hi_g.const_mul (9 * cap ^ 4)).mono' hmeas_y ?_
    filter_upwards [hle_ae] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  rw [← integral_const_mul]
  exact integral_mono_ae hi_l (hi_g.const_mul _) hle_ae

/-! ## 4. Infimum, Skalierung und strikte Subadditivität für `capFunctional` -/

noncomputable def capInfimum (p : Parameters) (cap Q : ℝ) : ℝ :=
  sInf (Set.range (capFunctional p cap Q))

theorem capInfimum_witness (p : Parameters) {cap Q : ℝ} (hcap : 0 < cap) (_hQ : 0 < Q) :
    SSZPaper.InfimumWitness (capFunctional p cap Q) (capInfimum p cap Q) := by
  obtain ⟨e, _, he⟩ := capped_infimum_lower p cap Q (cap_nonempty p cap hcap)
  have hbdd : BddBelow (Set.range (capFunctional p cap Q)) := by
    refine ⟨e, ?_⟩
    rintro _ ⟨u, rfl⟩
    exact he.1 u
  have hne : (Set.range (capFunctional p cap Q)).Nonempty := by
    obtain ⟨u⟩ := cap_nonempty p cap hcap
    exact ⟨capFunctional p cap Q u, u, rfl⟩
  have heq : capInfimum p cap Q = e := by
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      obtain ⟨u, hu⟩ := he.2 ε hε
      exact (csInf_le hbdd ⟨u, rfl⟩).trans hu.le
    · exact le_csInf hne (by rintro _ ⟨u, rfl⟩; exact he.1 u)
  rw [heq]; exact he

theorem capInfimum_eq_of_witness (p : Parameters) {cap Q e : ℝ} (hcap : 0 < cap) (hQ : 0 < Q)
    (he : SSZPaper.InfimumWitness (capFunctional p cap Q) e) :
    capInfimum p cap Q = e := by
  have hi := capInfimum_witness p hcap hQ
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨u, hu⟩ := he.2 ε hε
    exact (hi.1 u).trans hu.le
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨u, hu⟩ := hi.2 ε hε
    exact (he.1 u).trans hu.le

theorem capInfimum_lt_mQ (p : Parameters) {cap Q : ℝ} (hcap : 0 < cap) (hQ : 0 < Q) :
    capInfimum p cap Q < p.m * Q := by
  obtain ⟨u, hu⟩ := cap_strict_binding p cap hcap Q hQ
  exact ((capInfimum_witness p hcap hQ).1 u).trans_lt hu

theorem capInfimum_lb (p : Parameters) {cap Q : ℝ} (hcap : 0 < cap) (hQ : 0 < Q) :
    mstar p * Real.exp (-cap) * Q ≤ capInfimum p cap Q := by
  obtain ⟨e, hlb, he⟩ := capped_infimum_lower p cap Q (cap_nonempty p cap hcap)
  rw [capInfimum_eq_of_witness p hcap hQ he]
  exact hlb

/-! ## 5. Skalierung, strikte Skalierung und strikte Subadditivität -/

def scaleCap (p : Parameters) {cap t : ℝ} (ht : 0 < t) (u : CapDomain p cap) : CapDomain p cap :=
  let ft := scaleMatter t u.1.1
  ⟨(ft, u.1.2), by
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    have hdens : ∀ x, density ft x = t * density u.1.1 x := fun x =>
      congrFun (scale_density ht.le u.1.1) x
    have hgrad : ∀ x, matterGradientSq ft x = t * matterGradientSq u.1.1 x := fun x => by
      unfold matterGradientSq
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      change (Real.sqrt t * u.1.1.re.grad i x) ^ 2 + (Real.sqrt t * u.1.1.im.grad i x) ^ 2 =
        t * (u.1.1.re.grad i x ^ 2 + u.1.1.im.grad i x ^ 2)
      rw [mul_pow, mul_pow, hsq]; ring
    have hdens_int : Integrable (density ft) volume :=
      (u.2.1.1.2.1.const_mul t).congr (ae_of_all _ fun x => (hdens x).symm)
    have hgrad_int : Integrable (matterGradientSq ft) volume :=
      (u.2.1.1.2.2.1.const_mul t).congr (ae_of_all _ fun x => (hgrad x).symm)
    have hpot_int : Integrable (fun x => potential p (density ft x)) volume := by
      refine (hdens_int.const_mul (p.m ^ 2)).mono' ?_ (Eventually.of_forall fun x => ?_)
      · have hmeas_pot : Measurable (potential p) := by
          unfold potential SSZPaper.saturatingPotential
          exact (measurable_const.mul measurable_id).add
            (measurable_const.mul (Real.measurable_log.comp
              (measurable_const.add (measurable_const.mul measurable_id))))
        exact (hmeas_pot.comp_aemeasurable hdens_int.1.aemeasurable).aestronglyMeasurable
      · have hd0 := density_nonnegative ft x
        rw [Real.norm_of_nonneg ((concrete_potential_lower p _ hd0).trans' (mul_nonneg (sq_nonneg _) hd0))]
        exact concrete_potential_upper p _ hd0
    have hJ_int : Integrable (fun x => Real.exp (-4 * u.1.2.y x) * density ft x) volume := by
      have heq : (fun x => Real.exp (-4 * u.1.2.y x) * density ft x) =
          (fun x => t * (Real.exp (-4 * u.1.2.y x) * density u.1.1 x)) := by
        ext x; rw [hdens]; ring
      rw [heq]; exact u.2.1.2.2.1.const_mul t
    have hV_int : Integrable (fun x => Real.exp (-2 * u.1.2.y x) * potential p (density ft x)) volume := by
      refine (hpot_int.const_mul (Real.exp (2 * cap))).mono' ?_ ?_
      · exact (Real.continuous_exp.comp_aestronglyMeasurable
          (u.1.2.yL6.aestronglyMeasurable.const_mul (-2))).mul hpot_int.1
      · filter_upwards [u.2.2] with x hx
        have hp0 : 0 ≤ potential p (density ft x) :=
          (concrete_potential_lower p _ (density_nonnegative ft x)).trans'
            (mul_nonneg (sq_nonneg _) (density_nonnegative ft x))
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hp0)]
        exact mul_le_mul_of_nonneg_right (cap_exp_bounds hx.1 hx.2).2.1.2 hp0
    have hN_eq : normSq ft = t * normSq u.1.1 := by
      unfold normSq; simp_rw [hdens]; rw [integral_const_mul]
    have hJ_eq : weightedNorm ft u.1.2 = t * weightedNorm u.1.1 u.1.2 := by
      unfold weightedNorm
      have heq : (fun x => Real.exp (-4 * u.1.2.y x) * density ft x) =
          (fun x => t * (Real.exp (-4 * u.1.2.y x) * density u.1.1 x)) := by
        ext x; rw [hdens]; ring
      rw [heq, integral_const_mul]
    exact ⟨⟨⟨by rw [hN_eq]; exact mul_pos ht u.2.1.1.1, hdens_int, hgrad_int, hpot_int⟩,
      by rw [hJ_eq]; exact mul_pos ht u.2.1.2.1, hJ_int, hV_int, u.2.1.2.2.2.2⟩, u.2.2⟩⟩

theorem cap_scale_eq (p : Parameters) {cap Q t : ℝ} (ht : 1 < t) (u : CapDomain p cap) :
    t * capFunctional p cap Q u - capFunctional p cap (t * Q) (scaleCap p (by linarith) u) =
      (∫ x, Real.exp (-2 * u.1.2.y x) * flatDefect p t u.1.1 x) + (t - 1) * W2 p u.1.2 := by
  have ht0 : 0 < t := by linarith
  have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht0.le
  have hdens : ∀ x, density (scaleCap p ht0 u).1.1 x = t * density u.1.1 x := fun x =>
    congrFun (scale_density ht0.le u.1.1) x
  have hgrad : ∀ x, matterGradientSq (scaleCap p ht0 u).1.1 x = t * matterGradientSq u.1.1 x := fun x => by
    unfold matterGradientSq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
    change (Real.sqrt t * u.1.1.re.grad i x) ^ 2 + (Real.sqrt t * u.1.1.im.grad i x) ^ 2 =
      t * (u.1.1.re.grad i x ^ 2 + u.1.1.im.grad i x ^ 2)
    rw [mul_pow, mul_pow, hsq]; ring
  have hJ : weightedNorm (scaleCap p ht0 u).1.1 u.1.2 = t * weightedNorm u.1.1 u.1.2 := by
    unfold weightedNorm
    have : (fun x => Real.exp (-4 * u.1.2.y x) * density (scaleCap p ht0 u).1.1 x) =
        (fun x => t * (Real.exp (-4 * u.1.2.y x) * density u.1.1 x)) := by ext x; rw [hdens]; ring
    rw [this, integral_const_mul]
  have hT : matterT (scaleCap p ht0 u).1.1 = t * matterT u.1.1 := by
    unfold matterT; simp_rw [hgrad]; rw [integral_const_mul]
  have hV_diff : t * weightedV p u.1.1 u.1.2 - weightedV p (scaleCap p ht0 u).1.1 u.1.2 =
      ∫ x, Real.exp (-2 * u.1.2.y x) * flatDefect p t u.1.1 x := by
    unfold weightedV
    rw [← integral_const_mul,
      ← integral_sub
        (f := fun x => t * (Real.exp (-2 * u.1.2.y x) * potential p (density u.1.1 x)))
        (g := fun x => Real.exp (-2 * u.1.2.y x) * potential p (density (scaleCap p ht0 u).1.1 x))
        (u.2.1.2.2.2.1.const_mul t) (scaleCap p ht0 u).2.1.2.2.2.1]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [flatDefect, hdens]; ring
  have hQ_eq : t * (Q^2 / (4 * weightedNorm u.1.1 u.1.2)) =
      (t * Q)^2 / (4 * (t * weightedNorm u.1.1 u.1.2)) := by
    have hJ0 : weightedNorm u.1.1 u.1.2 ≠ 0 := u.2.1.2.1.ne'
    field_simp [ht0.ne', hJ0]
  change t * (Q^2 / (4 * weightedNorm u.1.1 u.1.2) + matterT u.1.1 +
      weightedV p u.1.1 u.1.2 + W2 p u.1.2) -
    ((t * Q)^2 / (4 * weightedNorm (scaleCap p ht0 u).1.1 u.1.2) +
      matterT (scaleCap p ht0 u).1.1 +
      weightedV p (scaleCap p ht0 u).1.1 u.1.2 + W2 p u.1.2) = _
  rw [hJ, hT, ← hQ_eq, ← hV_diff]; ring

theorem cap_scale_le (p : Parameters) {cap Q t : ℝ} (ht : 1 < t) (u : CapDomain p cap) :
    capFunctional p cap (t * Q) (scaleCap p (by linarith) u) ≤ t * capFunctional p cap Q u := by
  have heq := cap_scale_eq p (Q := Q) ht u
  have hd_nn : 0 ≤ ∫ x, Real.exp (-2 * u.1.2.y x) * flatDefect p t u.1.1 x :=
    integral_nonneg fun x => mul_nonneg (Real.exp_nonneg _) (flatDefect_nn p ht u.1.1 x)
  have hW_nn : 0 ≤ (t - 1) * W2 p u.1.2 :=
    mul_nonneg (by linarith) (cap_W2_nonneg p u.1.2)
  linarith

theorem capInfimum_scale_le (p : Parameters) {cap Q t : ℝ} (hcap : 0 < cap) (hQ : 0 < Q) (ht : 1 ≤ t) :
    capInfimum p cap (t * Q) ≤ t * capInfimum p cap Q := by
  rcases eq_or_lt_of_le ht with rfl | hlt
  · simp
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨u, hu⟩ := (capInfimum_witness p hcap hQ).2 (ε / t) (by positivity)
    have ht0 : 0 < t := by linarith
    have h1 := (capInfimum_witness p hcap (mul_pos ht0 hQ)).1 (scaleCap p ht0 u)
    have h2 := cap_scale_le p (Q := Q) hlt u
    have h3 : t * capFunctional p cap Q u < t * (capInfimum p cap Q + ε / t) :=
      mul_lt_mul_of_pos_left hu (by linarith)
    have h4 : t * (capInfimum p cap Q + ε / t) = t * capInfimum p cap Q + ε := by field_simp
    linarith

/-! ## 6. Chebyshev-Cauchy-Schwarz-Kontrolle für `J - N` und strikte Skalierung -/

theorem cap_J_sub_N_le {p : Parameters} {cap η : ℝ} (hcap : 0 < cap) (hη : 0 < η)
    (u : CapDomain p cap)
    (hρ2 : Integrable (fun x => density u.1.1 x ^ 2) volume) :
    weightedNorm u.1.1 u.1.2 - normSq u.1.1 ≤
      (Real.exp (4 * cap) - 1) / cap * η * normSq u.1.1 +
      Real.exp (4 * cap) * Real.sqrt ((∫ x, u.1.2.y x ^ 6) / η ^ 6) *
        Real.sqrt (∫ x, density u.1.1 x ^ 2) := by
  let S : Set Space := {x | η ≤ |u.1.2.y x|}
  have hS_meas : NullMeasurableSet S volume :=
    (u.1.2.yL6.aestronglyMeasurable.norm).aemeasurable.nullMeasurable (measurableSet_Ici (a := η))
  obtain ⟨T, hST, hT_meas, hT_vol⟩ := exists_measurable_superset volume S
  have h6_int : Integrable (fun x => u.1.2.y x ^ 6) volume :=
    integrable_pow_six_of_memLp_six u.1.2.yL6
  have hnn6 : ∀ x, 0 ≤ u.1.2.y x ^ 6 := fun x => by
    rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul]; positivity
  have hle_lint : ENNReal.ofReal (η ^ 6) * volume S ≤ ∫⁻ x, ENNReal.ofReal (u.1.2.y x ^ 6) ∂volume := by
    calc ENNReal.ofReal (η ^ 6) * volume S
        = ∫⁻ _ in S, ENNReal.ofReal (η ^ 6) ∂volume := by rw [setLIntegral_const]
      _ ≤ ∫⁻ x in S, ENNReal.ofReal (u.1.2.y x ^ 6) ∂volume := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem₀ hS_meas] with x hx
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow : η ^ 6 ≤ |u.1.2.y x| ^ 6 := pow_le_pow_left₀ hη.le hx 6
          have habs : |u.1.2.y x| ^ 6 = u.1.2.y x ^ 6 := by
            rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, pow_mul, sq_abs]
          linarith
      _ ≤ ∫⁻ x, ENNReal.ofReal (u.1.2.y x ^ 6) ∂volume := setLIntegral_le_lintegral _ _
  have hfin6 : (∫⁻ x, ENNReal.ofReal (u.1.2.y x ^ 6) ∂volume) < ⊤ := by
    simpa [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn6)] using h6_int.hasFiniteIntegral
  have hS_meas_fin : volume S < ⊤ := by
    by_contra h
    rw [not_lt, top_le_iff] at h
    rw [h, ENNReal.mul_top (by positivity)] at hle_lint
    exact not_le_of_gt hfin6 hle_lint
  have hS_fin : (volume S).toReal ≤ (∫ x, u.1.2.y x ^ 6) / η ^ 6 := by
    have hreal : η ^ 6 * (volume S).toReal ≤ ∫ x, u.1.2.y x ^ 6 := by
      have hlhs : (ENNReal.ofReal (η ^ 6) * volume S).toReal = η ^ 6 * (volume S).toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
      have hrhs : (∫⁻ x, ENNReal.ofReal (u.1.2.y x ^ 6) ∂volume).toReal = ∫ x, u.1.2.y x ^ 6 :=
        (integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn6) h6_int.1).symm
      rw [← hlhs, ← hrhs]
      exact ENNReal.toReal_mono hfin6.ne hle_lint
    exact (le_div_iff₀ (by positivity : 0 < η ^ 6)).mpr (by linarith)
  have hT_fin : (volume T).toReal ≤ (∫ x, u.1.2.y x ^ 6) / η ^ 6 := by rwa [hT_vol]
  have hT_meas_fin : volume T < ⊤ := by rwa [hT_vol]
  have hind_mem : MemLp (Set.indicator T (fun _ : Space => (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 hT_meas.nullMeasurableSet (1 : ℝ) (Or.inr hT_meas_fin.ne)
  have hρ_mem : MemLp (density u.1.1) 2 volume :=
    (memLp_two_iff_integrable_sq u.2.1.1.2.1.1).mpr hρ2
  have hcs : |∫ x, Set.indicator T (fun _ : Space => (1 : ℝ)) x * density u.1.1 x| ≤
      Real.sqrt (∫ x, (Set.indicator T (fun _ : Space => (1 : ℝ)) x) ^ 2) *
        Real.sqrt (∫ x, density u.1.1 x ^ 2) := by
    have h := abs_real_inner_le_norm (hind_mem.toLp _) (hρ_mem.toLp _)
    have h_in : inner ℝ (hind_mem.toLp _) (hρ_mem.toLp _) =
        ∫ x, Set.indicator T (fun _ : Space => (1 : ℝ)) x * density u.1.1 x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hind_mem.coeFn_toLp, hρ_mem.coeFn_toLp] with x h1 h2
      simp only [RCLike.inner_apply, conj_trivial]; rw [h1, h2]; ring
    have hn1 : ‖hind_mem.toLp _‖ = Real.sqrt (∫ x, (Set.indicator T (fun _ : Space => (1 : ℝ)) x) ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [hind_mem.coeFn_toLp] with x h1
      simp only [RCLike.inner_apply, conj_trivial]; rw [h1]; ring
    have hn2 : ‖hρ_mem.toLp _‖ = Real.sqrt (∫ x, density u.1.1 x ^ 2) := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
      congr 1; refine integral_congr_ae ?_
      filter_upwards [hρ_mem.coeFn_toLp] with x h2
      simp only [RCLike.inner_apply, conj_trivial]; rw [h2]; ring
    rwa [h_in, hn1, hn2] at h
  have hind_sq : ∫ x, (Set.indicator T (fun _ : Space => (1 : ℝ)) x) ^ 2 = (volume T).toReal := by
    have heq : (fun x => (Set.indicator T (fun _ : Space => (1 : ℝ)) x) ^ 2) =
        Set.indicator T (fun _ : Space => (1 : ℝ)) := by
      ext x; by_cases hx : x ∈ T <;> simp [hx]
    rw [heq, integral_indicator_const (1 : ℝ) hT_meas, smul_eq_mul, mul_one]; rfl
  have hset_eq : ∫ x in T, density u.1.1 x =
      ∫ x, Set.indicator T (fun _ : Space => (1 : ℝ)) x * density u.1.1 x := by
    rw [← integral_indicator hT_meas]
    refine integral_congr_ae (Eventually.of_forall fun x => by by_cases hx : x ∈ T <;> simp [hx])
  have hS_int : ∫ x in T, density u.1.1 x ≤
      Real.sqrt ((∫ x, u.1.2.y x ^ 6) / η ^ 6) * Real.sqrt (∫ x, density u.1.1 x ^ 2) := by
    rw [hset_eq]
    have h1 : ∫ x, Set.indicator T (fun _ : Space => (1 : ℝ)) x * density u.1.1 x ≤
        |∫ x, Set.indicator T (fun _ : Space => (1 : ℝ)) x * density u.1.1 x| := le_abs_self _
    have h2 := h1.trans hcs
    rw [hind_sq] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hT_fin) (Real.sqrt_nonneg _))
  have hdiff_eq : weightedNorm u.1.1 u.1.2 - normSq u.1.1 =
      ∫ x, (Real.exp (-4 * u.1.2.y x) - 1) * density u.1.1 x := by
    unfold weightedNorm normSq
    rw [← integral_sub u.2.1.2.2.1 u.2.1.1.2.1]
    refine integral_congr_ae (Eventually.of_forall fun x => by ring)
  rw [hdiff_eq]
  have hdiff_int : Integrable (fun x => (Real.exp (-4 * u.1.2.y x) - 1) * density u.1.1 x) volume := by
    refine (u.2.1.2.2.1.sub u.2.1.1.2.1).congr (Eventually.of_forall fun x => by simp only [Pi.sub_apply]; ring)
  have hsplit : ∫ x, (Real.exp (-4 * u.1.2.y x) - 1) * density u.1.1 x =
      (∫ x in Tᶜ, (Real.exp (-4 * u.1.2.y x) - 1) * density u.1.1 x) +
      (∫ x in T, (Real.exp (-4 * u.1.2.y x) - 1) * density u.1.1 x) := by
    rw [add_comm]
    exact (integral_add_compl hT_meas hdiff_int).symm
  rw [hsplit]
  have hSc_le : ∫ x in Tᶜ, (Real.exp (-4 * u.1.2.y x) - 1) * density u.1.1 x ≤
      (Real.exp (4 * cap) - 1) / cap * η * normSq u.1.1 := by
    have hC_nn : 0 ≤ (Real.exp (4 * cap) - 1) / cap * η :=
      mul_nonneg (div_nonneg (by linarith [Real.one_le_exp (by positivity : 0 ≤ 4 * cap)]) hcap.le) hη.le
    calc ∫ x in Tᶜ, (Real.exp (-4 * u.1.2.y x) - 1) * density u.1.1 x
        ≤ ∫ x in Tᶜ, ((Real.exp (4 * cap) - 1) / cap * η) * density u.1.1 x := by
          refine setIntegral_mono_ae_restrict hdiff_int.integrableOn
            (u.2.1.1.2.1.const_mul _).integrableOn ?_
          filter_upwards [ae_restrict_of_ae u.2.2, ae_restrict_mem hT_meas.compl] with x hx hxt
          have hlt : |u.1.2.y x| < η := not_le.mp (fun hxs => hxt (hST hxs))
          have h1 := cap_exp_neg4_sub_one_le hcap hx.1 hx.2
          have hC0 : 0 ≤ (Real.exp (4 * cap) - 1) / cap :=
            div_nonneg (by linarith [Real.one_le_exp (by positivity : 0 ≤ 4 * cap)]) hcap.le
          have h2 : (Real.exp (4 * cap) - 1) / cap * |u.1.2.y x| ≤
              (Real.exp (4 * cap) - 1) / cap * η :=
            mul_le_mul_of_nonneg_left hlt.le hC0
          exact mul_le_mul_of_nonneg_right (h1.trans h2) (density_nonnegative u.1.1 x)
      _ = ((Real.exp (4 * cap) - 1) / cap * η) * ∫ x in Tᶜ, density u.1.1 x := by
          rw [integral_const_mul]
      _ ≤ ((Real.exp (4 * cap) - 1) / cap * η) * normSq u.1.1 := by
          exact mul_le_mul_of_nonneg_left
            (setIntegral_le_integral u.2.1.1.2.1 (Eventually.of_forall fun x => density_nonnegative u.1.1 x))
            hC_nn
  have hS_le : ∫ x in T, (Real.exp (-4 * u.1.2.y x) - 1) * density u.1.1 x ≤
      Real.exp (4 * cap) * ∫ x in T, density u.1.1 x := by
    rw [← integral_const_mul]
    refine setIntegral_mono_ae_restrict hdiff_int.integrableOn
      (u.2.1.1.2.1.const_mul _).integrableOn ?_
    filter_upwards [ae_restrict_of_ae u.2.2] with x hx
    have h1 : Real.exp (-4 * u.1.2.y x) - 1 ≤ Real.exp (4 * cap) := by
      linarith [(cap_exp_bounds hx.1 hx.2).1.2]
    exact mul_le_mul_of_nonneg_right h1 (density_nonnegative u.1.1 x)
  have hS_le' := hS_le.trans (mul_le_mul_of_nonneg_left hS_int (Real.exp_nonneg _))
  linarith

theorem capInfimum_strict_scaling (p : Parameters) {cap Q t : ℝ}
    (hcap : 0 < cap) (hQ : 0 < Q) (ht : 1 < t) :
    capInfimum p cap (t * Q) < t * capInfimum p cap Q := by
  have hlt_mQ : capInfimum p cap Q < p.m * Q := capInfimum_lt_mQ p hcap hQ
  set Δ := p.m * Q - capInfimum p cap Q with hΔ_def
  have hΔ_pos : 0 < Δ := sub_pos.mpr hlt_mQ
  have hB_def : ∃ B : ℝ, 0 < B ∧ ∀ u : CapDomain p cap, capFunctional p cap Q u ≤ p.m * Q →
      normSq u.1.1 ≤ B ∧ matterT u.1.1 ≤ B := by
    let B := max 1 (max (p.m * Q / mstar p ^ 2) (p.m * Q))
    have hm := p.mPos
    refine ⟨B, by positivity, fun u hu => ?_⟩
    obtain ⟨hT, _, _, hN, _⟩ := cap_bounds_of_le p hQ u hu
    have hE0 : max (p.m * Q) 0 = p.m * Q := max_eq_left (by positivity)
    rw [hE0] at hT hN
    exact ⟨hN.trans ((le_max_left _ _).trans (le_max_right _ _)),
      hT.trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  obtain ⟨B, hB_pos, hB⟩ := hB_def
  let M3 := max 1 (8 * (sobBound B ^ 6).toReal)
  have hM3_pos : 0 < M3 := by positivity
  let g_min := Δ / 4
  have hg_pos : 0 < g_min := by positivity
  let R := Real.sqrt (2 * p.lam * M3 / g_min)
  have hR_pos : 0 < R := by have := p.lamPos; positivity
  have hcoeff_pos : 0 < coeff p t R := by unfold coeff; have := p.bPos; positivity
  let C4 := (Real.exp (4 * cap) - 1) / cap
  have hC4_pos : 0 < C4 := div_pos (by linarith [Real.one_lt_exp_iff.mpr (by positivity : 0 < 4 * cap)]) hcap
  let η := Δ / (16 * p.m ^ 2 * C4 * B)
  have hη_pos : 0 < η := by have := p.mPos; positivity
  have h_gain_from_W2_or_defect : ∃ δ > 0, ∀ u : CapDomain p cap,
      capFunctional p cap Q u ≤ p.m * Q - 3 * Δ / 4 →
      δ ≤ (∫ x, Real.exp (-2 * u.1.2.y x) * flatDefect p t u.1.1 x) + (t - 1) * W2 p u.1.2 := by
    by_contra hall
    push Not at hall
    have hseq : ∀ n : ℕ, ∃ u : CapDomain p cap,
        capFunctional p cap Q u ≤ p.m * Q - 3 * Δ / 4 ∧
        (∫ x, Real.exp (-2 * u.1.2.y x) * flatDefect p t u.1.1 x) + (t - 1) * W2 p u.1.2 <
          1 / ((n : ℝ) + 1) := fun n => hall (1 / ((n : ℝ) + 1)) (by positivity)
    choose un hun_E hun_d using hseq
    have hW_tend : Tendsto (fun n => W2 p (un n).1.2) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) / (t - 1)) atTop (𝓝 0) := by
        simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).div_const (t - 1)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
        (fun n => cap_W2_nonneg p (un n).1.2) (fun n => ?_)
      have hd_nn : 0 ≤ ∫ x, Real.exp (-2 * (un n).1.2.y x) * flatDefect p t (un n).1.1 x :=
        integral_nonneg fun x => mul_nonneg (Real.exp_nonneg _) (flatDefect_nn p ht (un n).1.1 x)
      exact (le_div_iff₀ (by linarith : 0 < t - 1)).mpr (by linarith [hun_d n])
    have hdef_tend : Tendsto (fun n => ∫ x, flatDefect p t (un n).1.1 x) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        (fun n => integral_nonneg (flatDefect_nn p ht (un n).1.1)) (fun n => ?_)
      have hW_nn : 0 ≤ (t - 1) * W2 p (un n).1.2 := mul_nonneg (by linarith) (cap_W2_nonneg p (un n).1.2)
      have hmono : ∫ x, flatDefect p t (un n).1.1 x ≤
          ∫ x, Real.exp (-2 * (un n).1.2.y x) * flatDefect p t (un n).1.1 x := by
        refine integral_mono_ae (flatDefect_integrable p ht ⟨(un n).1.1, (un n).2.1.1⟩) ?_ ?_
        · have hf := flatDefect_integrable p ht ⟨(un n).1.1, (un n).2.1.1⟩
          refine (hf.const_mul (Real.exp (2 * cap))).mono' ?_ ?_
          · exact (Real.continuous_exp.comp_aestronglyMeasurable
              ((un n).1.2.yL6.aestronglyMeasurable.const_mul (-2))).mul hf.1
          · filter_upwards [(un n).2.2] with x hx
            have hd0 := flatDefect_nn p ht (un n).1.1 x
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) hd0)]
            exact mul_le_mul_of_nonneg_right (cap_exp_bounds hx.1 hx.2).2.1.2 hd0
        · filter_upwards [(un n).2.2] with x hx
          exact le_mul_of_one_le_left (flatDefect_nn p ht (un n).1.1 x) (cap_exp_bounds hx.1 hx.2).2.1.1
      linarith [hun_d n]
    have hgain_ev : ∀ᶠ n in atTop, ∫ x, flatGain p (un n).1.1 x ≤ Δ / 4 := by
      have h_d_ev := hdef_tend.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < Δ / (8 * coeff p t R)))
      filter_upwards [h_d_ev] with n hdn
      have ⟨hNB, hTB⟩ := hB (un n) (by linarith [hun_E n])
      obtain ⟨h3_int, h3_le⟩ := flat_density_cube_bound p ⟨(un n).1.1, (un n).2.1.1⟩ hB_pos.le hNB hTB
      have hR2 : R ^ 2 = 2 * p.lam * M3 / g_min :=
        Real.sq_sqrt (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) p.lamPos.le) hM3_pos.le) hg_pos.le)
      have hlam_cube : p.lam / R ^ 2 * ∫ x, density (un n).1.1 x ^ 3 ≤ Δ / 8 := by
        have h3' : ∫ x, density (un n).1.1 x ^ 3 ≤ M3 :=
          h3_le.trans (le_max_right _ _)
        calc p.lam / R ^ 2 * ∫ x, density (un n).1.1 x ^ 3
            ≤ p.lam / R ^ 2 * M3 := mul_le_mul_of_nonneg_left h3' (by have := p.lamPos; positivity)
          _ = g_min / 2 := by rw [hR2]; have := p.lamPos.ne'; have := hM3_pos.ne'; field_simp
          _ = Δ / 8 := by unfold g_min; ring
      have hpt : ∀ x, flatGain p (un n).1.1 x ≤
          coeff p t R * flatDefect p t (un n).1.1 x + p.lam / R ^ 2 * density (un n).1.1 x ^ 3 := by
        intro x
        let r := density (un n).1.1 x
        have hr : 0 ≤ r := density_nonnegative (un n).1.1 x
        by_cases h : r ≤ R
        · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by have := p.lamPos; positivity) (pow_nonneg hr 3))
          have hg : flatGain p (un n).1.1 x = p.lam / p.b * logGain (p.b * r) := by
            unfold flatGain potential SSZPaper.saturatingPotential logGain
            dsimp only [r]; field_simp [p.bPos.ne']; ring
          have hd_eq : flatDefect p t (un n).1.1 x = p.lam / p.b * logDefect t (p.b * r) := by
            unfold flatDefect potential SSZPaper.saturatingPotential logDefect
            dsimp only [r]; field_simp [p.bPos.ne']; ring
          rw [hg, hd_eq]
          have hc : logGain (p.b * r) ≤ coeff p t R * logDefect t (p.b * r) := by
            rw [coeff, div_mul_eq_mul_div, le_div_iff₀ (by have := p.bPos; positivity), mul_comm]
            exact logGain_le_defect ht (by have := p.bPos; positivity)
              (mul_le_mul_of_nonneg_left h p.bPos.le)
          have hb_nn : 0 ≤ p.lam / p.b := div_nonneg p.lamPos.le p.bPos.le
          calc p.lam / p.b * logGain (p.b * r)
              ≤ p.lam / p.b * (coeff p t R * logDefect t (p.b * r)) :=
                mul_le_mul_of_nonneg_left hc hb_nn
            _ = coeff p t R * (p.lam / p.b * logDefect t (p.b * r)) := by ring
        · push Not at h
          refine le_add_of_nonneg_of_le (mul_nonneg hcoeff_pos.le (flatDefect_nn p ht (un n).1.1 x)) ?_
          have hg_le := flatGain_le_linear p (un n).1.1 x
          have h1 : r ≤ r ^ 3 / R ^ 2 := by
            have : R ^ 2 ≤ r ^ 2 := sq_le_sq' (by linarith) h.le
            exact (le_div_iff₀ (by positivity : 0 < R ^ 2)).mpr (by nlinarith)
          calc flatGain p (un n).1.1 x ≤ p.lam * r := hg_le
            _ ≤ p.lam * (r ^ 3 / R ^ 2) := mul_le_mul_of_nonneg_left h1 p.lamPos.le
            _ = p.lam / R ^ 2 * r ^ 3 := by ring
      have hint_g := flatGain_integrable p ⟨(un n).1.1, (un n).2.1.1⟩
      have hint_d := flatDefect_integrable p ht ⟨(un n).1.1, (un n).2.1.1⟩
      have hi_def := hint_d.const_mul (coeff p t R)
      have hi_cub := h3_int.const_mul (p.lam / R ^ 2)
      have hle := integral_mono hint_g (hi_def.add hi_cub) hpt
      simp only [Pi.add_apply, integral_add hi_def hi_cub, integral_const_mul] at hle
      have hc_d : coeff p t R * ∫ x, flatDefect p t (un n).1.1 x < Δ / 8 := by
        have := mul_lt_mul_of_pos_left hdn hcoeff_pos
        have heq : coeff p t R * (Δ / (8 * coeff p t R)) = Δ / 8 := by field_simp [hcoeff_pos.ne']
        linarith
      linarith
    -- From `hW_tend`, `∫ y^6 → 0` by `field_six_bound` scaling:
    have hC6 : ∀ (y : SegmentProfile) (G : ℝ), 0 < G →
        (∀ i : Fin 3, ∫ x, y.grad i x ^ 2 ≤ G) →
        ∫ x, y.y x ^ 6 ≤ (sobBound 132 ^ 6).toReal / 132 ^ 3 * G ^ 3 := by
      intro y G hG hgy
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
    have hy6_tend : Tendsto (fun n => ∫ x, (un n).1.2.y x ^ 6) atTop (𝓝 0) := by
      let C_sob := (sobBound 132 ^ 6).toReal / 132 ^ 3
      have hG_tend : Tendsto (fun n => 8 * Real.pi * p.G * W2 p (un n).1.2 + 1 / ((n : ℝ) + 1))
          atTop (𝓝 0) := by
        simpa using (hW_tend.const_mul (8 * Real.pi * p.G)).add
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      have hup : Tendsto (fun n => C_sob * (8 * Real.pi * p.G * W2 p (un n).1.2 + 1 / ((n : ℝ) + 1)) ^ 3)
          atTop (𝓝 0) := by
        simpa using (hG_tend.pow 3).const_mul C_sob
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
        (fun n => integral_nonneg fun x => by rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul]; positivity)
        (fun n => hC6 (un n).1.2 _ (by have := cap_W2_nonneg p (un n).1.2; have := p.GPos; positivity) (fun i => by
          have hi_f : ∫ x, (un n).1.2.grad i x ^ 2 ≤ ∫ x, fieldGradientSq (un n).1.2 x :=
            integral_mono (by simpa [Real.norm_eq_abs, sq_abs] using ((un n).1.2.gradL2 i).integrable_sq)
              (un n).2.1.2.2.2.2 fun x =>
              Finset.single_le_sum (fun j _ => sq_nonneg ((un n).1.2.grad j x)) (Finset.mem_univ i)
          have hW_eq : ∫ x, fieldGradientSq (un n).1.2 x = 8 * Real.pi * p.G * W2 p (un n).1.2 := by
            unfold W2
            have hne : 8 * Real.pi * p.G ≠ 0 := by have := p.GPos; positivity
            rw [mul_div_cancel₀ _ hne]
          have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
          linarith))
    have hρ2_bd : ∀ n, ∫ x, density (un n).1.1 x ^ 2 ≤ B + M3 := fun n => by
      have ⟨hNB, hTB⟩ := hB (un n) (by linarith [hun_E n])
      obtain ⟨h3_int, h3_le⟩ := flat_density_cube_bound p ⟨(un n).1.1, (un n).2.1.1⟩ hB_pos.le hNB hTB
      have h1_int := (un n).2.1.1.2.1
      have h2_int := flat_density_sq_integrable p ⟨(un n).1.1, (un n).2.1.1⟩
      calc ∫ x, density (un n).1.1 x ^ 2
          ≤ ∫ x, (density (un n).1.1 x + density (un n).1.1 x ^ 3) := by
            refine integral_mono h2_int (h1_int.add h3_int) fun x => ?_
            have hr := density_nonnegative (un n).1.1 x
            nlinarith [sq_nonneg (density (un n).1.1 x - 1)]
        _ = normSq (un n).1.1 + ∫ x, density (un n).1.1 x ^ 3 := integral_add h1_int h3_int
        _ ≤ B + M3 := add_le_add hNB (h3_le.trans (le_max_right _ _))
    have hJN_err_tend : Tendsto (fun n => Real.exp (4 * cap) *
        Real.sqrt ((∫ x, (un n).1.2.y x ^ 6) / η ^ 6) * Real.sqrt (B + M3)) atTop (𝓝 0) := by
      simpa using (((Real.continuous_sqrt.tendsto 0).comp (hy6_tend.div_const (η ^ 6) |>.trans_eq
        (by rw [zero_div]))).const_mul (Real.exp (4 * cap))).mul_const (Real.sqrt (B + M3))
    have hJN_ev := hJN_err_tend.eventually
      (gt_mem_nhds (by have := p.mPos; positivity : (0 : ℝ) < Δ / (16 * p.m ^ 2)))
    obtain ⟨n, hgn, hJNn⟩ := (hgain_ev.and hJN_ev).exists
    have hJN_le : weightedNorm (un n).1.1 (un n).1.2 - normSq (un n).1.1 ≤ Δ / (8 * p.m ^ 2) := by
      have h1 := cap_J_sub_N_le hcap hη_pos (un n) (flat_density_sq_integrable p ⟨(un n).1.1, (un n).2.1.1⟩)
      have ⟨hNB, _⟩ := hB (un n) (by linarith [hun_E n])
      have h2 : C4 * η * normSq (un n).1.1 ≤ Δ / (16 * p.m ^ 2) := by
        calc C4 * η * normSq (un n).1.1
            ≤ C4 * η * B := mul_le_mul_of_nonneg_left hNB (by positivity)
          _ = Δ / (16 * p.m ^ 2) := by unfold η; field_simp [p.mPos.ne', hC4_pos.ne', hB_pos.ne']
      have h3 : Real.exp (4 * cap) * Real.sqrt ((∫ x, (un n).1.2.y x ^ 6) / η ^ 6) *
          Real.sqrt (∫ x, density (un n).1.1 x ^ 2) ≤
          Real.exp (4 * cap) * Real.sqrt ((∫ x, (un n).1.2.y x ^ 6) / η ^ 6) *
          Real.sqrt (B + M3) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hρ2_bd n)) (by positivity)
      have hC4_eq : (Real.exp (4 * cap) - 1) / cap = C4 := rfl
      rw [hC4_eq] at h1
      have hhalf : Δ / (16 * p.m ^ 2) + Δ / (16 * p.m ^ 2) = Δ / (8 * p.m ^ 2) := by ring
      linarith
    have hAMGM : p.m * Q - Δ / 4 ≤ Q ^ 2 / (4 * weightedNorm (un n).1.1 (un n).1.2) +
        p.m ^ 2 * normSq (un n).1.1 := by
      have hJpos := (un n).2.1.2.1
      have h1 : p.m * Q ≤ Q ^ 2 / (4 * weightedNorm (un n).1.1 (un n).1.2) +
          p.m ^ 2 * weightedNorm (un n).1.1 (un n).1.2 := by
        have hsq : 0 ≤ (Q / (2 * Real.sqrt (weightedNorm (un n).1.1 (un n).1.2)) -
            p.m * Real.sqrt (weightedNorm (un n).1.1 (un n).1.2)) ^ 2 := sq_nonneg _
        have hsq_J : Real.sqrt (weightedNorm (un n).1.1 (un n).1.2) ^ 2 = weightedNorm (un n).1.1 (un n).1.2 :=
          Real.sq_sqrt hJpos.le
        have hsr_pos : 0 < Real.sqrt (weightedNorm (un n).1.1 (un n).1.2) := Real.sqrt_pos.mpr hJpos
        have hexp : (Q / (2 * Real.sqrt (weightedNorm (un n).1.1 (un n).1.2)) -
            p.m * Real.sqrt (weightedNorm (un n).1.1 (un n).1.2)) ^ 2 =
            Q ^ 2 / (4 * weightedNorm (un n).1.1 (un n).1.2) - p.m * Q +
            p.m ^ 2 * weightedNorm (un n).1.1 (un n).1.2 := by
          field_simp [hsr_pos.ne']
          rw [hsq_J]; ring
        linarith
      have hdiff : p.m ^ 2 * (weightedNorm (un n).1.1 (un n).1.2 - normSq (un n).1.1) ≤ Δ / 8 := by
        calc p.m ^ 2 * (weightedNorm (un n).1.1 (un n).1.2 - normSq (un n).1.1)
            ≤ p.m ^ 2 * (Δ / (8 * p.m ^ 2)) := mul_le_mul_of_nonneg_left hJN_le (sq_nonneg _)
          _ = Δ / 8 := by field_simp [p.mPos.ne']
      linarith
    have hV_lb : p.m ^ 2 * normSq (un n).1.1 - Δ / 4 ≤ weightedV p (un n).1.1 (un n).1.2 := by
      have h1 := cap_matterV_le_weightedV (un n)
      have h2 : matterV p (un n).1.1 = p.m ^ 2 * normSq (un n).1.1 - ∫ x, flatGain p (un n).1.1 x := by
        unfold matterV normSq
        rw [← integral_const_mul, ← integral_sub ((un n).2.1.1.2.1.const_mul _)
          (flatGain_integrable p ⟨(un n).1.1, (un n).2.1.1⟩)]
        refine integral_congr_ae (Eventually.of_forall fun x => by unfold flatGain; ring)
      linarith
    have := cap_matterT_nonneg (un n).1.1
    have := cap_W2_nonneg p (un n).1.2
    have hE_n : Q ^ 2 / (4 * weightedNorm (un n).1.1 (un n).1.2) + matterT (un n).1.1 +
        weightedV p (un n).1.1 (un n).1.2 + W2 p (un n).1.2 ≤ p.m * Q - 3 * Δ / 4 := hun_E n
    linarith
  obtain ⟨δ, hδ_pos, hδ⟩ := h_gain_from_W2_or_defect
  have hle : capInfimum p cap (t * Q) ≤ t * capInfimum p cap Q - δ := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    let η' := min (Δ / 4) (ε / t)
    have hη'_pos : 0 < η' := lt_min (by positivity) (by positivity)
    obtain ⟨u, hu⟩ := (capInfimum_witness p hcap hQ).2 η' hη'_pos
    have hE_le : capFunctional p cap Q u ≤ p.m * Q - 3 * Δ / 4 := by
      have : capFunctional p cap Q u ≤ capInfimum p cap Q + Δ / 4 :=
        hu.le.trans (by linarith [min_le_left (Δ / 4) (ε / t)])
      linarith [hΔ_def]
    have ht0 : 0 < t := by linarith
    have h1 := (capInfimum_witness p hcap (mul_pos ht0 hQ)).1 (scaleCap p ht0 u)
    have h2 := cap_scale_eq p (Q := Q) ht u
    have h3 := hδ u hE_le
    have h4 : t * capFunctional p cap Q u ≤ t * (capInfimum p cap Q + ε / t) :=
      mul_le_mul_of_nonneg_left (hu.le.trans (by linarith [min_le_right (Δ / 4) (ε / t)])) (by linarith)
    have h5 : t * (capInfimum p cap Q + ε / t) = t * capInfimum p cap Q + ε := by field_simp
    linarith
  linarith

theorem capInfimum_strict_subadditivity (p : Parameters) {cap q r : ℝ}
    (hcap : 0 < cap) (hq : 0 < q) (hr : 0 < r) :
    capInfimum p cap (q + r) < capInfimum p cap q + capInfimum p cap r := by
  have h1 : capInfimum p cap (q + r) < ((q + r) / q) * capInfimum p cap q := by
    have := capInfimum_strict_scaling p hcap hq (t := (q + r) / q)
      (by rw [one_lt_div hq]; linarith)
    simpa [div_mul_cancel₀ _ hq.ne'] using this
  have h2 : capInfimum p cap (q + r) < ((q + r) / r) * capInfimum p cap r := by
    have := capInfimum_strict_scaling p hcap hr (t := (q + r) / r)
      (by rw [one_lt_div hr]; linarith)
    simpa [div_mul_cancel₀ _ hr.ne'] using this
  have hsum : (q / (q + r)) * capInfimum p cap (q + r) +
      (r / (q + r)) * capInfimum p cap (q + r) <
      (q / (q + r)) * (((q + r) / q) * capInfimum p cap q) +
      (r / (q + r)) * (((q + r) / r) * capInfimum p cap r) :=
    add_lt_add (mul_lt_mul_of_pos_left h1 (by positivity))
      (mul_lt_mul_of_pos_left h2 (by positivity))
  have hlhs : (q / (q + r)) * capInfimum p cap (q + r) +
      (r / (q + r)) * capInfimum p cap (q + r) = capInfimum p cap (q + r) := by
    field_simp [show q + r ≠ 0 by positivity]
  have hrhs : (q / (q + r)) * (((q + r) / q) * capInfimum p cap q) +
      (r / (q + r)) * (((q + r) / r) * capInfimum p cap r) =
      capInfimum p cap q + capInfimum p cap r := by
    field_simp [hq.ne', hr.ne', show q + r ≠ 0 by positivity]
  linarith

end

end SSZ.M1
