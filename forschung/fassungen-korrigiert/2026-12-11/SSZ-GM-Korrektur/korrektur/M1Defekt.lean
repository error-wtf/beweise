import korrektur.M1Bindung

open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology
noncomputable section
namespace SSZ.M1

def logGain (x : ℝ) := x - Real.log (1+x)
def logDefect (t x : ℝ) := t * Real.log (1+x) - Real.log (1+t*x)

theorem logGain_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt logGain (x/(1+x)) x := by
  have H := (hasDerivAt_id' x).sub (((hasDerivAt_id' x).const_add 1).log (by positivity))
  convert H using 1
  · rfl
  field_simp
  ring

theorem logDefect_deriv {t x : ℝ} (ht : 1 < t) (hx : 0 ≤ x) :
    HasDerivAt (logDefect t) (t*(t-1)*x/((1+x)*(1+t*x))) x := by
  have ht0 : 0 < t := by linarith
  have H := ((((hasDerivAt_id' x).const_add 1).log (by positivity)).const_mul t).sub
    ((((hasDerivAt_id' x).const_mul t).const_add 1).log (by positivity))
  convert H using 1
  · rfl
  field_simp
  ring

theorem logDefect_pos {t x : ℝ} (ht : 1 < t) (hx : 0 < x) :
    0 < logDefect t x := by
  have ht0 : 0 < t := by linarith
  have h : StrictMonoOn (logDefect t) (Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici 0)
    · exact fun y hy => (logDefect_deriv ht hy).continuousAt.continuousWithinAt
    · rw [interior_Ici]
      intro y hy
      have hy0 : 0 < y := hy
      rw [(logDefect_deriv ht hy0.le).deriv]
      have := sub_pos.mpr ht
      positivity
  simpa [logDefect] using h (show (0:ℝ) ∈ Ici 0 from le_refl (0:ℝ)) hx.le hx

theorem logGain_le_defect {t x R : ℝ} (ht : 1 < t) (hx : 0 ≤ x) (hR : x ≤ R) :
    t*(t-1)*logGain x ≤ (1+t*R)*logDefect t x := by
  have ht0 : 0 < t := by linarith
  have ht1 := sub_pos.mpr ht
  let F := fun y => (1+t*R)*logDefect t y - t*(t-1)*logGain y
  have der (y : ℝ) (hy : 0 ≤ y) : HasDerivAt F
      ((1+t*R)*(t*(t-1)*y/((1+y)*(1+t*y))) - t*(t-1)*(y/(1+y))) y :=
    ((logDefect_deriv ht hy).const_mul _).sub ((logGain_deriv hy).const_mul _)
  have h : MonotoneOn F (Icc 0 R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
    · exact fun y hy => (der y hy.1).continuousAt.continuousWithinAt
    · exact fun y hy => (der y (interior_subset hy).1).differentiableAt.differentiableWithinAt
    · intro y hy
      obtain ⟨hl,hu⟩ := interior_subset hy
      rw [(der y hl).deriv, sub_nonneg]
      field_simp
      gcongr
  have hh := h (left_mem_Icc.mpr (hx.trans hR)) ⟨hx,hR⟩ hx
  simpa [F,logGain,logDefect,sub_nonneg] using hh

theorem logGain_ratio {t : ℝ} (ht : 1 < t) :
    Tendsto (fun x => logGain x / logDefect t x) (𝓝[>] 0) (𝓝 (1/(t*(t-1)))) := by
  have ht0 : 0 < t := by linarith
  have ht1 := sub_pos.mpr ht
  have hp : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  apply HasDerivAt.lhopital_zero_nhdsGT
    (f' := fun x => x/(1+x)) (g' := fun x => t*(t-1)*x/((1+x)*(1+t*x)))
  · exact hp.mono fun _ hx => logGain_deriv hx.le
  · exact hp.mono fun _ hx => logDefect_deriv ht hx.le
  · filter_upwards [hp] with x hx
    positivity
  · simpa [logGain] using (logGain_deriv (le_refl 0)).continuousAt.continuousWithinAt (s := Ioi 0) |>.tendsto
  · simpa [logDefect] using (logDefect_deriv ht (le_refl 0)).continuousAt.continuousWithinAt (s := Ioi 0) |>.tendsto
  · have H : Continuous (fun x : ℝ => (1+t*x)/(t*(t-1))) := by fun_prop
    have H0 : Tendsto (fun x : ℝ => (1+t*x)/(t*(t-1))) (𝓝[>] 0) (𝓝 (1/(t*(t-1)))) := by
      simpa using (H.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    apply H0.congr'
    filter_upwards [hp] with x hx
    field_simp

end SSZ.M1
#print axioms SSZ.M1.logGain_deriv
#print axioms SSZ.M1.logDefect_deriv
#print axioms SSZ.M1.logDefect_pos
#print axioms SSZ.M1.logGain_le_defect
#print axioms SSZ.M1.logGain_ratio
