import korrektur.M1Ringschluss
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology ContDiff
noncomputable section
namespace SSZ.M1

structure Mask where
  a : Space → ℝ
  smooth : ContDiff ℝ ∞ a
  bounds : ∀ x, 0 ≤ a x ∧ a x ≤ 1
  support : ∀ i, HasCompactSupport (partialD a i)

theorem mask_weak (m : Mask) {f : Space → ℝ} {g : Fin 3 → Space → ℝ}
    (hf : LocallyIntegrable f volume) (hg : ∀ i, LocallyIntegrable (g i) volume)
    (hw : WeakGradient f g) : WeakGradient (m.a*f)
      (fun i x => m.a x*g i x + partialD m.a i x*f x) := by
  intro i φ hφ hc
  have H := hw i (m.a*φ) (m.smooth.mul hφ) hc.mul_left
  have A := integrable_mul_of_locallyIntegrable hf
    (m.smooth.continuous.mul (partial_cont hφ i)) (partial_hasCompactSupport hc i).mul_left
  have B := integrable_mul_of_locallyIntegrable hf
    (hφ.continuous.mul (partial_cont m.smooth i)) hc.mul_right
  have C := integrable_mul_of_locallyIntegrable (hg i)
    (m.smooth.continuous.mul hφ.continuous) hc.mul_left
  have eq (x : Space) : f x * partialD (m.a*φ) i x =
      f x * (m.a x * partialD φ i x) + f x * (φ x * partialD m.a i x) := by
    unfold partialD
    rw [fderiv_mul (m.smooth.differentiable (by simp) x) (hφ.differentiable (by simp) x)]
    simp [mul_add]
  change (∫ x, f x * partialD (m.a*φ) i x) = -(∫ x, g i x*(m.a x*φ x)) at H
  simp_rw [eq] at H
  rw [integral_add (by exact A) (by exact B)] at H
  have left (x : Space) : (m.a*f) x * partialD φ i x = f x*(m.a x*partialD φ i x) := by
    simp only [Pi.mul_apply]; ring
  have right (x : Space) : (m.a x*g i x+partialD m.a i x*f x)*φ x =
      g i x*(m.a x*φ x) + f x*(φ x*partialD m.a i x) := by ring
  change (∫ x, (m.a*f) x * partialD φ i x) = _
  simp_rw [left,right]
  rw [integral_add (by exact C) (by exact B)]
  linarith

theorem mask_lp (m : Mask) {f : Space → ℝ} {q : ENNReal} (hf : MemLp f q volume) :
    MemLp (m.a*f) q volume := by
  refine hf.mono (m.smooth.continuous.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  apply Eventually.of_forall
  intro x
  rw [Pi.mul_apply,norm_mul,Real.norm_eq_abs,abs_of_nonneg (m.bounds x).1]
  exact mul_le_of_le_one_left (norm_nonneg _) (m.bounds x).2

def maskedReal (m : Mask) (f : RealProfile) : RealProfile where
  f := m.a*f.f
  grad := fun i x => m.a x*f.grad i x + partialD m.a i x*f.f x
  fL2 := mask_lp m f.fL2
  gradL2 i := (mask_lp m (f.gradL2 i)).add
    ((continuous_memLp_of_compact (partial_cont m.smooth i) (m.support i) ⊤).mul f.fL2)
  weak := mask_weak m (f.fL2.locallyIntegrable (by norm_num))
    (fun i => (f.gradL2 i).locallyIntegrable (by norm_num)) f.weak

def maskedField (m : Mask) (f : SegmentProfile) : SegmentProfile where
  y := m.a*f.y
  grad := fun i x => m.a x*f.grad i x + partialD m.a i x*f.y x
  yL6 := mask_lp m f.yL6
  gradL2 i := by
    have : ENNReal.HolderTriple 3 6 2 := by constructor; apply ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness) |>.mp; rw [ENNReal.toReal_add (by finiteness) (by finiteness)]; norm_num
    exact (mask_lp m (f.gradL2 i)).add
      ((continuous_memLp_of_compact (partial_cont m.smooth i) (m.support i) 3).mul f.yL6)
  weak := mask_weak m (f.yL6.locallyIntegrable (by norm_num))
    (fun i => (f.gradL2 i).locallyIntegrable (by norm_num)) f.weak

def maskedMatter (m : Mask) (f : MatterProfile) : MatterProfile :=
  ⟨maskedReal m f.re,maskedReal m f.im⟩

theorem mask_density (m : Mask) (f : MatterProfile) (x : Space) :
    density (maskedMatter m f) x = m.a x ^ 2*density f x := by
  simp only [density,maskedMatter,maskedReal,Pi.mul_apply]
  ring

end SSZ.M1
#print axioms SSZ.M1.mask_weak
#print axioms SSZ.M1.mask_lp
#print axioms SSZ.M1.mask_density
