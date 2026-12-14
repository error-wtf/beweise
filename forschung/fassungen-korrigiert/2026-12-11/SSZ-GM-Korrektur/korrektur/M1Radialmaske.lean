import korrektur.M1Maskenpaar
import korrektur.M1SchwachVerschiebung
import korrektur.M1Ringfolge
/-!
# Glatte radiale Masken für euklidische Kugeln

Die Ableitung skaliert wie 1/R. In der inneren Kugel und außerhalb der
doppelten Kugel sind sowohl die Maskenwerte als auch alle ersten
Ableitungen bestimmt. Die Außenmaske braucht keinen kompakten Träger.
-/
set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic Filter Set
open scoped ContDiff ENNReal Convolution Topology
noncomputable section
namespace SSZ.M1

/-- Eine glatte Grundmaske in den kartesischen Koordinaten von `Space`. -/
def radialWindow (x : Space) : ℝ := Real.smoothTransition (2 - Esq x)

theorem radialWindow_smooth : ContDiff ℝ ∞ radialWindow := by
  have h : ContDiff ℝ ∞ (fun x : Space => 2 - Esq x) := by
    simp only [Esq, Fin.sum_univ_succ]
    fun_prop
  exact Real.smoothTransition.contDiff.comp h

theorem radialWindow_compact : HasCompactSupport radialWindow := by
  refine HasCompactSupport.intro' (isCompact_closedBall (0 : Space) 2)
    Metric.isClosed_closedBall ?_
  intro x hx
  have h : |(2 : ℝ)| < ‖x‖ := by
    simpa [Metric.mem_closedBall, dist_zero_right, abs_of_pos] using hx
  exact Real.smoothTransition.zero_of_nonpos (by linarith [esq_gt_of_norm_gt h])

/-- Einheitliche Schranke, unabhängig von Zentrum und späterer Dilatation. -/
theorem radialWindow_bound : ∃ C : ℝ, 0 < C ∧ ∀ i x, |partialD radialWindow i x| ≤ C := by
  choose c hc using fun i => (partial_hasCompactSupport radialWindow_compact i).exists_bound_of_continuous
    (partial_cont radialWindow_smooth i)
  have hc' (i : Fin 3) : 0 ≤ c i := (norm_nonneg _).trans (hc i 0)
  refine ⟨(∑ i, c i) + 1, add_pos_of_nonneg_of_pos
    (Finset.sum_nonneg fun i _ => hc' i) zero_lt_one, ?_⟩
  intro i x
  rw [← Real.norm_eq_abs]
  exact (hc i x).trans ((Finset.single_le_sum (f := c) (fun j _ => hc' j)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_right zero_le_one))

def radialMask (a : Space) (R : ℝ) (hR : 0 < R) : Mask where
  a x := radialWindow (R⁻¹ • (x - a))
  smooth := contDiff_comp_sub_right a (contDiff_comp_smul radialWindow_smooth R⁻¹)
  bounds _ := ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  support i := partial_hasCompactSupport (hasCompactSupport_comp_sub_right a
    (hasCompactSupport_comp_smul radialWindow_compact (inv_ne_zero hR.ne'))) i

theorem radialMask_value (a : Space) {R : ℝ} (hR : 0 < R) (x : Space) :
    (radialMask a R hR).a x = Real.smoothTransition (2 - Esq (x - a) / R^2) := by
  change Real.smoothTransition (2 - Esq (R⁻¹ • (x - a))) = _
  simp only [Esq, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum,
    inv_pow, div_eq_mul_inv]
  rw [mul_comm]

theorem radialMask_deriv {C : ℝ} (hC : ∀ i x, |partialD radialWindow i x| ≤ C)
    (a : Space) {R : ℝ} (hR : 0 < R) (i : Fin 3) (x : Space) :
    |partialD (radialMask a R hR).a i x| ≤ C/R := by
  have eq : partialD (radialMask a R hR).a i x =
      R⁻¹ * partialD radialWindow i (R⁻¹ • (x - a)) := by
    rw [← partialD_comp_smul radialWindow_smooth]
    unfold partialD
    exact congrArg (fun D : Space →L[ℝ] ℝ => D (Pi.single i (1 : ℝ)))
      (fderiv_trans_sub a (contDiff_comp_smul radialWindow_smooth R⁻¹) x)
  rw [eq, abs_mul, abs_of_pos (inv_pos.mpr hR), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hC _ _) (inv_nonneg.mpr hR.le)

theorem flat_of_locally_constant {m : Mask} {x : Space} {c : ℝ}
    (h : m.a =ᶠ[𝓝 x] fun _ => c) : FlatMask m x c := by
  refine ⟨h.eq_of_nhds, fun i => ?_⟩
  unfold partialD
  rw [h.fderiv_eq (𝕜 := ℝ)]
  simp

theorem radialMask_inside {a x : Space} {R : ℝ} (hR : 0 < R)
    (hx : x ∈ EuBall a R) : FlatMask (radialMask a R hR) x 1 := by
  apply flat_of_locally_constant
  have h : Continuous (fun z : Space => Esq (z - a)) := continuous_Esq.comp
    (continuous_id.sub continuous_const)
  filter_upwards [h.continuousAt.eventually (gt_mem_nhds
    (show Esq (x - a) < R^2 from hx))] with z hz
  rw [radialMask_value]
  apply Real.smoothTransition.one_of_one_le
  have : Esq (z - a) / R^2 ≤ 1 := (div_le_one (sq_pos_of_pos hR)).mpr (le_of_lt hz)
  linarith

theorem radialMask_outside {a x : Space} {R : ℝ} (hR : 0 < R)
    (hx : x ∉ EuBall a (2*R)) : FlatMask (radialMask a R hR) x 0 := by
  apply flat_of_locally_constant
  have h : Continuous (fun z : Space => Esq (z - a)) := continuous_Esq.comp
    (continuous_id.sub continuous_const)
  have hx' : (2*R)^2 ≤ Esq (x - a) := le_of_not_gt hx
  have hh : 2*R^2 < Esq (x - a) := by nlinarith [sq_pos_of_pos hR]
  filter_upwards [h.continuousAt.eventually (lt_mem_nhds hh)] with z hz
  rw [radialMask_value]
  apply Real.smoothTransition.zero_of_nonpos
  exact sub_nonpos.mpr ((le_div_iff₀ (sq_pos_of_pos hR)).mpr (le_of_lt hz))

theorem partial_complement (m : Mask) (i : Fin 3) :
    partialD (fun x => 1 - m.a x) i = -partialD m.a i := by
  funext x
  unfold partialD
  rw [((m.smooth.differentiable (by simp) x).hasFDerivAt.const_sub (1 : ℝ)).fderiv]
  rfl

def complementMask (m : Mask) : Mask where
  a x := 1 - m.a x
  smooth := contDiff_const.sub m.smooth
  bounds x := ⟨sub_nonneg.mpr (m.bounds x).2, sub_le_self _ (m.bounds x).1⟩
  support i := by rw [partial_complement]; exact (m.support i).neg

theorem flat_complement {m : Mask} {x : Space} {c : ℝ} (h : FlatMask m x c) :
    FlatMask (complementMask m) x (1-c) := by
  simp [FlatMask, complementMask, partial_complement, h.1, h.2]

theorem radialMask_pair {C : ℝ} (hC : ∀ i x, |partialD radialWindow i x| ≤ C)
    (a : Space) {R : ℝ} (hR : 0 < R) :
    MaskPair (radialMask a R hR) (complementMask (radialMask a R hR))
      (EuBall a (2*R) \ EuBall a R) (C/R) := by
  refine Eventually.of_forall fun x => ⟨fun _ => ⟨fun i => radialMask_deriv hC _ hR i x,
    fun i => ?_⟩, fun hx => ?_⟩
  · simpa only [complementMask, partial_complement, Pi.neg_apply, abs_neg]
      using radialMask_deriv hC a hR i x
  · by_cases hi : x ∈ EuBall a R
    · have h := radialMask_inside hR hi
      exact Or.inl ⟨h, by simpa using flat_complement h⟩
    · have h := radialMask_outside hR (show x ∉ EuBall a (2*R) from fun he => hx ⟨he,hi⟩)
      exact Or.inr ⟨by simpa using flat_complement h, h⟩

end SSZ.M1
#print axioms SSZ.M1.radialWindow_smooth
#print axioms SSZ.M1.radialWindow_compact
#print axioms SSZ.M1.radialWindow_bound
#print axioms SSZ.M1.radialMask_value
#print axioms SSZ.M1.radialMask_deriv
#print axioms SSZ.M1.flat_of_locally_constant
#print axioms SSZ.M1.radialMask_inside
#print axioms SSZ.M1.radialMask_outside
#print axioms SSZ.M1.partial_complement
#print axioms SSZ.M1.flat_complement
#print axioms SSZ.M1.radialMask_pair
