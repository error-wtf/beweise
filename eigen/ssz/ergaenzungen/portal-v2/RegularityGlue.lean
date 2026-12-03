import Mathlib
open Filter Set
open scoped Topology ContDiff

namespace RegularityGlue
noncomputable def paste (a : ℝ) (f g : ℝ → ℝ) (x : ℝ) := if x < a then f x else g x

theorem paste_deriv {a x : ℝ} {f g : ℝ → ℝ} {fp gp : ℝ}
    (hv : f a = g a) (hf : x ≤ a → HasDerivAt f fp x)
    (hg : a ≤ x → HasDerivAt g gp x) (hp : x = a → fp = gp) :
    HasDerivAt (paste a f g) (if x < a then fp else gp) x := by
  rcases lt_trichotomy x a with h | rfl | h
  · have he : paste a f g =ᶠ[𝓝 x] f := by
      filter_upwards [gt_mem_nhds h] with y hy
      simp [paste, show y < a from hy]
    simpa [h] using (hf h.le).congr_of_eventuallyEq he
  · have hl (y : ℝ) (hy : y ∈ Iic x) : paste x f g y = f y := by
      rcases (show y ≤ x from hy).lt_or_eq with hh|rfl
      · simp [paste, hh]
      · simpa [paste] using hv.symm
    have hr (y : ℝ) (hy : y ∈ Ici x) : paste x f g y = g y := by
      simp [paste, not_lt_of_ge (show x ≤ y from hy)]
    have A := (hf (le_refl x)).hasDerivWithinAt.congr hl (hl x (mem_Iic.mpr le_rfl))
    have B := (hg (le_refl x)).hasDerivWithinAt.congr hr (hr x (mem_Ici.mpr le_rfl))
    rw [hp rfl] at A
    have hu : Iic x ∪ Ici x = (univ : Set ℝ) := by
      ext y
      simp only [mem_union, mem_Iic, mem_Ici, mem_univ, iff_true]
      exact le_total y x
    have hh := A.union B
    rw [hu] at hh
    simpa using hh.hasDerivAt univ_mem
  · have he : paste a f g =ᶠ[𝓝 x] g := by
      filter_upwards [lt_mem_nhds h] with y hy
      simp [paste, not_lt_of_ge (show a < y from hy).le]
    simpa [not_lt_of_ge h.le] using (hg h.le).congr_of_eventuallyEq he

/-- Three continuous jets on an open set suffice when linked by actual derivatives. -/
theorem c2_from_derivatives {s : Set ℝ} (ho : IsOpen s) {f p q : ℝ → ℝ}
    (hf : ∀ x ∈ s, HasDerivAt f (p x) x) (hp : ∀ x ∈ s, HasDerivAt p (q x) x)
    (hq : ContinuousOn q s) : ContDiffOn ℝ 2 f s := by
  have H1 : ContDiffOn ℝ 1 p s := by
    rw [show (1 : ℕ∞ω) = 0+1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen ho]
    refine ⟨fun x hx => (hp x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact hq.congr fun x hx => (hp x hx).deriv
  rw [show (2 : ℕ∞ω) = 1+1 by norm_num, contDiffOn_succ_iff_deriv_of_isOpen ho]
  refine ⟨fun x hx => (hf x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
  exact H1.congr fun x hx => (hf x hx).deriv

end RegularityGlue
#print axioms RegularityGlue.paste_deriv
#print axioms RegularityGlue.c2_from_derivatives
