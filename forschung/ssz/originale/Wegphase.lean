import Polarisation

noncomputable section
namespace SSZ.D064
open Real

/- D064, p. 4. Fixing angular frequency ν, as at a monochromatic
   source, is distinct from fixing the two angular wavenumbers. -/
def rootK (ν w : ℝ) := √(ν^2 + ν*w)
def waveNum (c ν w : ℝ) := rootK ν w/c
def rotRate (c ν w : ℝ) := (waveNum c ν w - waveNum c ν (-w))/2

theorem rootK_spec {ν w : ℝ} (hν : 0<ν) (hw : |w|<ν) :
    0 < rootK ν w ∧ rootK ν w ^ 2 = ν^2+ν*w := by
  have hh : 0 < ν^2+ν*w := by
    nlinarith [(abs_lt.mp hw).1]
  exact ⟨Real.sqrt_pos.mpr hh,Real.sq_sqrt hh.le⟩

theorem fixed_frequency {c ν w h k : ℝ} (hc : 0<c) (hν : 0<ν)
    (hw : |w|<ν) (hh : h^2=1) (hk : 0<k) :
    reduced c (axial w) (electric h k ν) ↔ k = waveNum c ν (h*w) := by
  have hwh : |h*w| < ν := by
    rcases sq_eq_one_iff.mp hh with rfl | rfl <;> simpa using hw
  obtain ⟨hp,hs⟩ := rootK_spec hν hwh
  rw [reduced_iff hh,waveNum,eq_div_iff hc.ne']
  constructor
  · intro hm
    have hx : (k*c)^2 = rootK ν (h*w)^2 := by rw [hs]; linarith
    have he := congrArg Real.sqrt hx
    rwa [Real.sqrt_sq (mul_pos hk hc).le,Real.sqrt_sq hp.le] at he
  · intro hm
    rw [mul_comm c k,hm,hs]
    ring

theorem fixed_frequency_pair {c ν w : ℝ} (hc : 0<c) (hν : 0<ν)
    (hw : |w|<ν) :
    let k := waveNum c ν w
    let l := waveNum c ν (-w)
    0<k ∧ 0<l ∧ reduced c (axial w) (electric 1 k ν + electric (-1) l ν) ∧
    ∀ x, localVec (electric 1 k ν + electric (-1) l ν) x =
      (2*cos (angle ((k+l)/2) ν x)) • axis (rotRate c ν w*x 3) := by
  have hk : 0<waveNum c ν w := div_pos (rootK_spec hν hw).1 hc
  have hl : 0<waveNum c ν (-w) := div_pos (rootK_spec hν (by rwa [abs_neg])).1 hc
  refine ⟨hk,hl,?_,?_⟩
  · apply reduced_add (regular_wave _ _ _ w).1 (regular_wave _ _ _ w).1
    · exact (fixed_frequency hc hν hw (by norm_num) hk).2 (by simp)
    · exact (fixed_frequency hc hν hw (by norm_num) hl).2 (by simp)
  · intro x
    rw [electric_sum]
    congr 3 <;> simp only [angle,rotRate] <;> ring

theorem rootK_identities {ν w : ℝ} (hν : 0<ν) (hw : |w|<ν) :
    let S := rootK ν w + rootK ν (-w)
    let D := rootK ν w - rootK ν (-w)
    S*D=2*ν*w ∧ S^2+D^2=4*ν^2 ∧ ν≤S ∧ S≤2*ν ∧ |D|≤2*|w| := by
  obtain ⟨ha,hp⟩ := rootK_spec hν hw
  obtain ⟨hb,hm⟩ := rootK_spec (w:=-w) hν (by rwa [abs_neg])
  let S := rootK ν w + rootK ν (-w)
  let D := rootK ν w - rootK ν (-w)
  have he : S*D=2*ν*w := by unfold S D; nlinarith
  have hsq : S^2+D^2=4*ν^2 := by unfold S D; nlinarith
  have hS : 0 < S := add_pos ha hb
  have hlo : ν ≤ S := by unfold S; nlinarith [mul_pos ha hb]
  have hhi : S ≤ 2*ν := by nlinarith [sq_nonneg D]
  refine ⟨he,hsq,hlo,hhi,?_⟩
  apply le_of_mul_le_mul_left _ hν
  calc
    ν*|D| ≤ S*|D| := mul_le_mul_of_nonneg_right hlo (abs_nonneg _)
    _ = |S*D| := by rw [abs_mul,abs_of_pos hS]
    _ = ν*(2*|w|) := by rw [he,abs_mul,abs_of_pos (show 0<2*ν by positivity)]; ring

/-- Exact error identity for the difference between the two wavenumbers. -/
theorem rootK_residual {ν w : ℝ} (hν : 0<ν) (hw : |w|<ν) :
    let S := rootK ν w + rootK ν (-w)
    let D := rootK ν w - rootK ν (-w)
    (D-w)*(2*ν*(2*ν+S)) = D^3 := by
  obtain ⟨he,hsq,_⟩ := rootK_identities hν hw
  dsimp only
  linear_combination
    (2*ν+(rootK ν w+rootK ν (-w))) * he - (rootK ν w-rootK ν (-w)) * hsq

theorem rootK_error {ν w : ℝ} (hν : 0<ν) (hw : |w|<ν) :
    |rootK ν w - rootK ν (-w) - w| ≤ 2*|w|^3 / ν^2 := by
  let S := rootK ν w + rootK ν (-w)
  let D := rootK ν w - rootK ν (-w)
  obtain ⟨_,_,hS,_,hD⟩ := rootK_identities hν hw
  have hSp : 0 < S := lt_of_lt_of_le hν hS
  have hr : (D-w)*(2*ν*(2*ν+S)) = D^3 := rootK_residual hν hw
  have he : |D-w| * (4*ν^2) ≤ 8*|w|^3 := by
    calc
      _ ≤ |D-w| * (2*ν*(2*ν+S)) := by
        apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
        nlinarith
      _ = |(D-w)*(2*ν*(2*ν+S))| := by
        rw [abs_mul,abs_of_pos (show 0<2*ν*(2*ν+S) by positivity)]
      _ = |D|^3 := by rw [hr,abs_pow]
      _ ≤ (2*|w|)^3 := pow_le_pow_left₀ (abs_nonneg _) hD _
      _ = _ := by ring
  apply (le_div_iff₀ (show 0<ν^2 by positivity)).2
  change |D-w| * ν^2 ≤ 2*|w|^3
  linarith

theorem rotation_rate_error {c ν w : ℝ} (hc : 0<c) (hν : 0<ν) (hw : |w|<ν) :
    |rotRate c ν w - w/(2*c)| ≤ |w|^3 / (c*ν^2) := by
  have he : rotRate c ν w - w/(2*c) = (rootK ν w-rootK ν (-w)-w)/(2*c) := by
    unfold rotRate waveNum
    field_simp
  rw [he,abs_div,abs_of_pos (show 0<2*c by positivity)]
  calc
    _ ≤ (2*|w|^3 / ν^2) / (2*c) :=
      div_le_div_of_nonneg_right (rootK_error hν hw) (by positivity)
    _ = _ := by field_simp

theorem path_angle_error {c ν W a b : ℝ} {w : ℝ → ℝ}
    (hc : 0<c) (hν : 0<ν) (hw : Continuous w)
    (hW : W < ν) (hb : ∀ t ∈ Set.uIoc a b, |w t| ≤ W) :
    |(∫ s in a..b, rotRate c ν (w s)) - (∫ s in a..b, w s)/(2*c)| ≤
      W^3/(c*ν^2) * |b-a| := by
  have hr : Continuous (fun s => rotRate c ν (w s)) := by
    unfold rotRate waveNum rootK
    fun_prop
  rw [← intervalIntegral.integral_div,← intervalIntegral.integral_sub
      (hr.intervalIntegrable a b) ((hw.div_const _).intervalIntegrable a b),← Real.norm_eq_abs]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro t ht
  rw [Real.norm_eq_abs]
  exact (rotation_rate_error hc hν ((hb t ht).trans_lt hW)).trans
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hb t ht) _) (by positivity))

end SSZ.D064
#print axioms SSZ.D064.rootK_spec
#print axioms SSZ.D064.fixed_frequency
#print axioms SSZ.D064.fixed_frequency_pair
#print axioms SSZ.D064.rootK_identities
#print axioms SSZ.D064.rootK_residual
#print axioms SSZ.D064.rootK_error
#print axioms SSZ.D064.rotation_rate_error
#print axioms SSZ.D064.path_angle_error
