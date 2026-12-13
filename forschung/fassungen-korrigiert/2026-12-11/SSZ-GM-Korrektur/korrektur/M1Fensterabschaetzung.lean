import korrektur.M1Radialmaske
import korrektur.M1Viertelokal

/-!
# Lokalisierung der Materiedichte

Die Schalenfunktion `shellData` kontrolliert beide Materiekomponenten
einschließlich ihrer schwachen Gradienten. Für ein beliebiges Zentrum
folgt aus kleiner L²-Masse auf der doppelten Kugel eine L⁴-Abschätzung
auf der Einheitskugel. Alle Konstanten sind unabhängig vom Zentrum.
-/
set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic Filter Set
open scoped ContDiff ENNReal Convolution Topology
noncomputable section
namespace SSZ.M1

theorem matter_le_shell {p : Parameters} (s : QuarticDomain p) (x : Space) :
    density s.1.1 x ≤ shellData s x ∧ matterGradientSq s.1.1 x ≤ shellData s x := by
  have ht : 0 ≤ matterGradientSq s.1.1 x := by unfold matterGradientSq; positivity
  have hd := density_nonnegative s.1.1 x
  have hf := fieldGradient_nonnegative s.1.2 x
  have hy : 0 ≤ (s.1.2.y x)^6 := by positivity
  unfold shellData
  constructor <;> linarith [sq_nonneg (fieldGradientSq s.1.2 x)]

theorem component_gradient_le (f : MatterProfile) (i : Fin 3) (x : Space) :
    (f.re.grad i x)^2 ≤ matterGradientSq f x ∧
    (f.im.grad i x)^2 ≤ matterGradientSq f x := by
  have hu : (f.re.grad i x)^2 + (f.im.grad i x)^2 ≤ matterGradientSq f x :=
    Finset.single_le_sum (f := fun j => (f.re.grad j x)^2 + (f.im.grad j x)^2)
      (fun _ _ => by positivity) (Finset.mem_univ _)
  exact ⟨(le_add_of_nonneg_right (sq_nonneg _)).trans hu,
    (le_add_of_nonneg_left (sq_nonneg _)).trans hu⟩

theorem integral_le_local_of_zero {f g : Space → ℝ} (hf : Integrable f) (hg : Integrable g)
    {A : Set Space} (ha : MeasurableSet A) (hle : ∀ x, f x ≤ g x)
    (hz : ∀ x ∉ A, f x = 0) : (∫ x, f x) ≤ ∫ x in A, g x := by
  rw [← integral_indicator ha]
  refine integral_mono hf (hg.indicator ha) fun x => ?_
  by_cases hx : x ∈ A
  · rw [indicator_of_mem hx]
    exact hle x
  · rw [indicator_of_notMem hx, hz x hx]

def maskBudgetFactor (C : ℝ) : ℝ := 2+2*C^2

theorem maskBudgetFactor_ge_one (C : ℝ) : 1 ≤ maskBudgetFactor C := by
  unfold maskBudgetFactor
  linarith [sq_nonneg C]

/-- Lokale H¹-Schranken für jede der beiden reellen Komponenten. -/
theorem mask_component_bounds {p : Parameters} (s : QuarticDomain p)
    (hi : Integrable (shellData s)) (f : RealProfile)
    (hf : ∀ x, (f.f x)^2 ≤ density s.1.1 x)
    (hg : ∀ i x, (f.grad i x)^2 ≤ matterGradientSq s.1.1 x)
    (m : Mask) {C : ℝ} (hC : ∀ i x, |partialD m.a i x| ≤ C)
    {A : Set Space} (ha : MeasurableSet A) (hz : ∀ x ∉ A, FlatMask m x 0) :
    (∫ x, ((maskedReal m f).f x)^2) ≤ ∫ x in A, density s.1.1 x ∧
    (∫ x, ((maskedReal m f).f x)^2) ≤ maskBudgetFactor C * ∫ x in A, shellData s x ∧
    ∀ i, (∫ x, ((maskedReal m f).grad i x)^2) ≤ maskBudgetFactor C * ∫ x in A, shellData s x := by
  have h2 : (∫ x, ((maskedReal m f).f x)^2) ≤ ∫ x in A, density s.1.1 x := by
    refine integral_le_local_of_zero (maskedReal m f).fL2.integrable_sq s.2.1.1.2.1 ha
      (fun x => ?_) (fun x hx => ?_)
    · change (m.a x * f.f x)^2 ≤ _
      rw [mul_pow]
      exact (mul_le_of_le_one_left (sq_nonneg _)
        (pow_le_one₀ (m.bounds x).1 (m.bounds x).2)).trans (hf x)
    · simp [maskedReal, (hz x hx).1]
  refine ⟨h2, h2.trans ?_, fun i => ?_⟩
  · have hj : 0 ≤ ∫ x in A, shellData s x := integral_nonneg fun x => (shell_positive s x).1
    exact (setIntegral_mono s.2.1.1.2.1.integrableOn hi.integrableOn
      (fun x => (matter_le_shell s x).1)).trans
        (le_mul_of_one_le_left hj (maskBudgetFactor_ge_one C))
  · rw [← integral_const_mul]
    refine integral_le_local_of_zero ((maskedReal m f).gradL2 i).integrable_sq
      (hi.const_mul (maskBudgetFactor C)) ha (fun x => ?_) (fun x hx => ?_)
    · refine (product_square (m.bounds x).1 (m.bounds x).2 (hC i x)
        (f.grad i x) (f.f x)).trans ?_
      rw [maskBudgetFactor, add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left
        ((hg i x).trans (matter_le_shell s x).2) (by norm_num))
        (mul_le_mul_of_nonneg_left ((hf x).trans (matter_le_shell s x).1) (by positivity))
    · simp [maskedReal, (hz x hx).1, (hz x hx).2]

theorem local_density_fourth {p : Parameters} (s : QuarticDomain p)
    (hi : Integrable (shellData s)) (hr : Integrable (rho2 s))
    {K : ℝ} (hk : (∫ x, shellData s x) ≤ K) {ε : ℝ} (he : 0 < ε)
    (a : Space) (hm : (∫ x in EuBall a 2, density s.1.1 x) ≤ ε^2)
    {C : ℝ} (hC : ∀ i x, |partialD radialWindow i x| ≤ C) :
    (∫ x in EuBall a 1, rho2 s x) ≤
      4*ε*(1+unitSobolev*(maskBudgetFactor C*K))*maskBudgetFactor C*
        ∫ x in EuBall a 2, shellData s x := by
  let m := radialMask a 1 zero_lt_one
  have hd (i : Fin 3) (x : Space) : |partialD m.a i x| ≤ C := by
    simpa using radialMask_deriv hC a zero_lt_one i x
  have hz (x : Space) (hx : x ∉ EuBall a 2) : FlatMask m x 0 :=
    radialMask_outside zero_lt_one (by simpa using hx)
  let A := EuBall a 2
  let B := maskBudgetFactor C * ∫ x in A, shellData s x
  have hc : 0 ≤ maskBudgetFactor C := zero_le_one.trans (maskBudgetFactor_ge_one C)
  have hb : 0 ≤ B := mul_nonneg hc (integral_nonneg fun x => (shell_positive s x).1)
  have hb' : B ≤ maskBudgetFactor C*K := mul_le_mul_of_nonneg_left
    ((setIntegral_le_integral hi (Eventually.of_forall fun x => (shell_positive s x).1)).trans hk) hc
  let u := maskedReal m s.1.1.re
  let v := maskedReal m s.1.1.im
  obtain ⟨um,ub,ug⟩ := mask_component_bounds s hi s.1.1.re
    (fun x => le_add_of_nonneg_right (sq_nonneg _))
    (fun i x => (component_gradient_le _ i x).1) m hd (measurableSet_EuBall a 2) hz
  obtain ⟨vm,vb,vg⟩ := mask_component_bounds s hi s.1.1.im
    (fun x => le_add_of_nonneg_left (sq_nonneg _))
    (fun i x => (component_gradient_le _ i x).2) m hd (measurableSet_EuBall a 2) hz
  have iu := profile_fourth_integrable u hb ub ug
  have iv := profile_fourth_integrable v hb vb vg
  have hu := profile_fourth_small u hb hb' he ub ug (um.trans hm)
  have hv := profile_fourth_small v hb hb' he vb vg (vm.trans hm)
  have iuv : Integrable (fun x => 2 * ((u.f x)^4 + (v.f x)^4)) := (iu.add iv).const_mul 2
  have hh : (∫ x in EuBall a 1, rho2 s x) ≤ ∫ x, 2 * ((u.f x)^4 + (v.f x)^4) := by
    refine (setIntegral_mono_on hr.integrableOn iuv.integrableOn
      (measurableSet_EuBall a 1) (fun x hx => ?_)).trans
        (setIntegral_le_integral iuv (Eventually.of_forall fun x => by positivity))
    have hmx : m.a x = 1 := (radialMask_inside zero_lt_one hx).1
    simp only [rho2, density, u, v, maskedReal, Pi.mul_apply, hmx, one_mul]
    nlinarith only [sq_nonneg ((s.1.1.re.f x)^2 - (s.1.1.im.f x)^2)]
  rw [integral_const_mul, integral_add iu iv] at hh
  unfold B A at hu hv
  linarith only [hh,hu,hv]

end SSZ.M1
#print axioms SSZ.M1.matter_le_shell
#print axioms SSZ.M1.component_gradient_le
#print axioms SSZ.M1.integral_le_local_of_zero
#print axioms SSZ.M1.maskBudgetFactor_ge_one
#print axioms SSZ.M1.mask_component_bounds
#print axioms SSZ.M1.local_density_fourth
