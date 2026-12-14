import XiCenter

/-!
Square descent on ℂ. Evenness removes the choice of square root, a rotated
branch handles the cut, and continuity removes the isolated point at zero.
-/
noncomputable section
namespace RHPhaseParity
open Complex Set Filter
open scoped ComplexConjugate Topology

theorem sqrt_square (w : ℂ) : (sqrt w)^2 = w := by
  rw [Complex.sqrt, ← cpow_nat_mul]
  norm_num

/-- Entire function of the square of the centered coordinate. -/
def K (w : ℂ) : ℂ := X (sqrt w)

theorem K_sq (z : ℂ) : K (z^2) = X z := by
  unfold K
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (sqrt_square (z^2)) with h | h
  · rw [h]
  · rw [h, X_neg]

theorem K_branch (w : ℂ) : K w = X (I * sqrt (-w)) := by
  rw [← K_sq (I * sqrt (-w)), mul_pow, I_sq, sqrt_square, neg_one_mul, neg_neg]

theorem K_diff_away {w : ℂ} (hw : w ≠ 0) : DifferentiableAt ℂ K w := by
  by_cases hs : w ∈ slitPlane
  · exact (X_entire _).comp w (differentiableAt_sqrt hs)
  have hn : -w ∈ slitPlane := by
    rw [mem_slitPlane_iff] at hs ⊢
    push Not at hs
    left
    rw [neg_re, neg_pos]
    exact lt_of_le_of_ne hs.1 (fun h => hw (Complex.ext h hs.2))
  rw [show K = (fun z : ℂ => X (I * sqrt (-z))) from funext K_branch]
  exact (X_entire _).comp w (((differentiableAt_sqrt hn).comp w
    (differentiableAt_id.neg)).const_mul I)

theorem K_entire : Differentiable ℂ K := by
  intro w
  by_cases hw : w = 0
  · subst w
    apply AnalyticAt.differentiableAt
    apply analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
    · filter_upwards [self_mem_nhdsWithin] with z hz using K_diff_away hz
    · exact (X_entire _).continuousAt.comp
        (continuousAt_sqrt (z := 0) (Or.inl (le_refl 0)))
  exact K_diff_away hw

theorem K_zero_ne : K 0 ≠ 0 := by simpa [K] using X_zero_ne

theorem K_conj (w : ℂ) : K (conj w) = conj (K w) := by
  obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (show 0 < 2 by decide)
  rw [map_pow, K_sq, K_sq, X_conj]

theorem K_order {z : ℂ} (hz : z ≠ 0) :
    analyticOrderAt X z = analyticOrderAt K (z^2) := by
  rw [show X = K ∘ (fun u : ℂ => u^2) from (funext K_sq).symm]
  have h := (hasDerivAt_id' z).pow 2
  have hdy : deriv (fun v : ℂ => v^2) z = ↑(2:ℕ) * z^(2-1:ℕ)*1 := h.deriv
  rw [analyticOrderAt_comp_of_deriv_ne_zero (by fun_prop)
    (by rw [hdy]; simp [hz])]

/-- No zero at the origin. Precisely the strictly negative real axis is allowed. -/
theorem rh_iff_K : RiemannHypothesis ↔
    ∀ w : ℂ, K w = 0 → w.im = 0 ∧ w.re < 0 := by
  rw [rh_iff_X]
  constructor
  · intro h w
    obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq w (show 0 < 2 by decide)
    rw [K_sq]
    intro hz
    have hre := h z hz
    have him : z.im ≠ 0 := fun he => X_zero_ne ((show z = 0 from Complex.ext hre he) ▸ hz)
    rw [pow_two, mul_re, mul_im, hre, zero_mul, zero_mul, mul_zero, add_zero, zero_sub]
    exact ⟨rfl, neg_neg_of_pos (mul_self_pos.mpr him)⟩
  · intro h z hz
    have hw := h (z^2) ((K_sq z).trans hz)
    rw [pow_two, mul_re, mul_im, mul_comm z.im z.re, ← two_mul] at hw
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hw.1).resolve_left two_ne_zero) with he|he
    · exact he
    · nlinarith [hw.2]

end RHPhaseParity
#print axioms RHPhaseParity.sqrt_square
#print axioms RHPhaseParity.K_sq
#print axioms RHPhaseParity.K_branch
#print axioms RHPhaseParity.K_diff_away
#print axioms RHPhaseParity.K_entire
#print axioms RHPhaseParity.K_zero_ne
#print axioms RHPhaseParity.K_conj
#print axioms RHPhaseParity.K_order
#print axioms RHPhaseParity.rh_iff_K
