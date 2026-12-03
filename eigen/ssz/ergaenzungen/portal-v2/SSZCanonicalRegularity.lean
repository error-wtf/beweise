import RegularityGlue
import CanonicalJets

open Set Filter
open scoped ContDiff Topology

namespace SSZCanonicalRegularity
open RegularityGlue SSZCanonicalModel CanonicalJets

private theorem h01 : x0 < x1 := by norm_num [x0,x1]
noncomputable def stitch (f g h : ℝ → ℝ) := paste x0 f (paste x1 g h)

theorem stitch_eq_canonical : stitch strong bridge weak = xi := by
  funext x
  by_cases h0 : x < x0
  · simp [stitch,paste,xi,h0]
  by_cases h1 : x < x1
  · simp [stitch,paste,xi,h0,h1,not_lt_of_ge h1.le]
  by_cases h2 : x1 < x
  · simp [stitch,paste,xi,h0,h1,h2]
  have e : x = x1 := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
  subst x
  simp [stitch,paste,xi,not_lt_of_ge h01.le,seams.2.2.2.1]

private theorem stitch_d {f g h fp gp hp : ℝ → ℝ}
    (hfg : f x0 = g x0) (hgh : g x1 = h x1)
    (hfp : fp x0 = gp x0) (hgp : gp x1 = hp x1)
    (df : ∀ x > 0, HasDerivAt f (fp x) x)
    (dg : ∀ x > 0, HasDerivAt g (gp x) x)
    (dh : ∀ x > 0, HasDerivAt h (hp x) x) (x : ℝ) (hx : 0 < x) :
    HasDerivAt (stitch f g h) (stitch fp gp hp x) x := by
  have hv : f x0 = paste x1 g h x0 := by simpa [paste,h01] using hfg
  have hj : HasDerivAt (paste x1 g h) (paste x1 gp hp x) x :=
    paste_deriv hgh (fun _ => dg x hx) (fun _ => dh x hx) (fun e => e ▸ hgp)
  exact paste_deriv hv (fun _ => df x hx) (fun _ => hj)
    (fun e => by subst x; simpa [paste,h01] using hfp)

private theorem paste_c {a : ℝ} {f g : ℝ → ℝ} {s : Set ℝ}
    (he : f a = g a) (hf : ContinuousOn f s) (hg : ContinuousOn g s) :
    ContinuousOn (paste a f g) s := by
  apply ContinuousOn.if
  · intro y hy
    have he' : y ∈ frontier (Iio a) := hy.2
    rw [frontier_Iio] at he'
    simpa only [mem_singleton_iff.mp he'] using he
  · exact hf.mono inter_subset_left
  · exact hg.mono inter_subset_left

theorem canonical_derivatives (x : ℝ) (hx : 0 < x) :
    HasDerivAt xi (stitch sp bp wp x) x ∧
    HasDerivAt (stitch sp bp wp) (stitch ss bs ws x) x := by
  rcases seams with ⟨a,b,c,d,e,f⟩
  constructor
  · rw [← stitch_eq_canonical]
    exact stitch_d a d b e (fun y hy => strong_d y hy.ne') (fun y _ => bridge_d y)
      (fun y hy => weak_d y hy.ne') x hx
  · exact stitch_d b e c f (fun y hy => strong_dd y hy.ne') (fun y _ => bridge_dd y)
      (fun y hy => weak_dd y hy.ne') x hx

theorem canonical_xi_C2 : ContDiffOn ℝ 2 xi (Ioi 0) := by
  apply c2_from_derivatives isOpen_Ioi (fun x hx => (canonical_derivatives x hx).1)
    (fun x hx => (canonical_derivatives x hx).2)
  rcases seams with ⟨_,_,hj,_,_,hk⟩
  have Cs : ContinuousOn ss (Ioi 0) := by
    intro x hx
    have hn : x ≠ 0 := (show 0 < x from hx).ne'
    unfold ss
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have Cw : ContinuousOn ws (Ioi 0) := by
    intro x hx
    have hn : x ≠ 0 := (show 0 < x from hx).ne'
    unfold ws
    apply ContinuousAt.continuousWithinAt
    fun_prop (disch := positivity)
  have Cb : Continuous bs := by
    have hw : width ≠ 0 := by norm_num [width]
    unfold bs HermiteBridgeExact.curvature
    rcases HermiteBridgeExact.coeff width leftJet rightJet with ⟨a,b,c⟩
    dsimp
    fun_prop (disch := positivity)
  have he : ss x0 = paste x1 bs ws x0 := by simpa [paste,h01] using hj
  exact paste_c he Cs (paste_c hk Cb.continuousOn Cw)

end SSZCanonicalRegularity
#print axioms SSZCanonicalRegularity.stitch_eq_canonical
#print axioms SSZCanonicalRegularity.canonical_derivatives
#print axioms SSZCanonicalRegularity.canonical_xi_C2
