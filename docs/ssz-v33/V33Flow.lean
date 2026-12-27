import Mathlib
open Set
namespace SSZ.V33
noncomputable section

def flow (q b : ℝ) : ℝ := q*(1+b^2*(3*q-2))/(1+6*b^2)

theorem flux_reduction (q b v : ℝ)
    (h : q*(1+2*b^2)-v*(1+2*b^2)-4*b^2*(q*(1-q)+v) = q^2*b^2) :
    v = flow q b := by
  unfold flow
  apply (eq_div_iff (by positivity : (1:ℝ)+6*b^2 ≠ 0)).2
  linarith

theorem log_rate (q b : ℝ) (hq : 0 < q) :
    1-q+flow q b/q = (2-q+b^2*(4-3*q))/(1+6*b^2) := by
  unfold flow
  field_simp
  ring

theorem escape {x : ℝ} (hx : 2/3 ≤ x) (b : ℝ) : 0 < flow x b := by
  have h : 0 ≤ 3*x-2 := by linarith
  have h' : 0 < x := by linarith
  unfold flow
  positivity

theorem slope {q b : ℝ → ℝ} (d : ∀ t, HasDerivAt q (flow (q t) (b t)) t)
    {a : ℝ} (ha : 2/3 ≤ q a) :
    StrictMonoOn q (Ici a) := by
  have hh (t : ℝ) (ht : a ≤ t) : q a ≤ q t := by
    have e := image_le_of_deriv_right_lt_deriv_boundary
      (f := fun x => -q x) (f' := fun x => -flow (q x) (b x))
      (B := fun _ => -q a) (B' := fun _ => 0) (a := a) (b := t)
      (fun x _ => (d x).neg.continuousAt.continuousWithinAt)
      (fun x _ => (d x).neg.hasDerivWithinAt) (le_refl _)
      (fun x => hasDerivAt_const x (-q a))
      (by intro x _ he; exact neg_lt_zero.mpr (escape (by linarith) _))
      (x := t) ⟨ht,le_rfl⟩
    exact neg_le_neg_iff.mp e
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici a)
    (fun x _ => (d x).continuousAt.continuousWithinAt)
    (fun x _ => (d x).hasDerivWithinAt)
    (fun x hx => escape (ha.trans (hh x (interior_subset hx))) _)

theorem unbounded {f v : ℝ → ℝ} {a c : ℝ} (d : ∀ t, HasDerivAt f (v t) t)
    (hc : 0 < c) (h : ∀ t ≥ a, c ≤ v t) (M : ℝ) : ∃ t ≥ a, M < f t := by
  have e (x : ℝ) := (d x).sub ((hasDerivAt_id' x).const_mul c)
  have m : MonotoneOn (fun x => f x - c*x) (Ici a) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici a)
      (fun x _ => (e x).continuousAt.continuousWithinAt)
      (fun x _ => (e x).hasDerivWithinAt)
      (fun x hx => by linarith [h x (interior_subset hx)])
  obtain ⟨t,ht⟩ := exists_gt (max a ((M-f a+c*a)/c))
  obtain ⟨h1,h2⟩ := max_lt_iff.mp ht
  have hm := m ((mem_Ici.mpr le_rfl)) (mem_Ici.mpr h1.le) h1.le
  dsimp at hm
  exact ⟨t,h1.le,by linarith [(div_lt_iff₀ hc).mp h2]⟩

/-- A bounded primitive represents finite inward quadratic energy. -/
theorem barrier {q b E : ℝ → ℝ} {M : ℝ}
    (d : ∀ t, HasDerivAt q (flow (q t) (b t)) t)
    (de : ∀ t, HasDerivAt E (q t ^ 2 * Real.exp (-t)) t)
    (bound : ∀ t, E t ≤ M) (a : ℝ) : q a < 2/3 := by
  by_contra! h
  have mono := slope d h
  obtain ⟨s,hs⟩ := exists_gt a
  have hs' : 2/3 < q s := h.trans_lt (mono (mem_Ici.mpr le_rfl) hs.le hs)
  let c := min 1 ((3*q s-2)/6)
  have hc : 0 < c := lt_min (by norm_num) (by linarith)
  have lo (t : ℝ) (ht : s ≤ t) : q s*c ≤ flow (q t) (b t) := by
    have hq := mono.monotoneOn (mem_Ici.mpr hs.le) (mem_Ici.mpr (hs.le.trans ht)) ht
    refine (mul_le_mul_of_nonneg_right hq hc.le).trans ?_
    unfold flow
    rw [le_div_iff₀ (by positivity)]
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ q t)
    have h1 : c ≤ 1 := min_le_left _ _
    have h2 : c ≤ (3*q s-2)/6 := min_le_right _ _
    linarith [mul_nonneg (sq_nonneg (b t)) (show 0 ≤ 3*q t-2-6*c by linarith)]
  obtain ⟨u,hu,hu'⟩ := unbounded d (mul_pos (by linarith : 0 < q s) hc) lo (8/3)
  have hu0 := hs.le.trans hu
  have hi (t : ℝ) (ht : u ≤ t) : q t ≤ flow (q t) (b t) := by
    have hq := mono.monotoneOn (mem_Ici.mpr hu0) (mem_Ici.mpr (hu0.trans ht)) ht
    unfold flow
    rw [le_div_iff₀ (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by linarith : 0 ≤ q t)
    linarith [mul_nonneg (sq_nonneg (b t)) (show 0 ≤ 3*q t-8 by linarith)]
  have ev (t : ℝ) := ((d t).pow 2).mul (hasDerivAt_id' t).neg.exp
  have em : MonotoneOn (fun t => q t^2 * Real.exp (-t)) (Ici u) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici u)
      (fun x _ => (ev x).continuousAt.continuousWithinAt)
      (fun x _ => (ev x).hasDerivWithinAt)
    intro x hx
    have hx' : u ≤ x := interior_subset hx
    have hh := mono.monotoneOn (mem_Ici.mpr hu0) (mem_Ici.mpr (hu0.trans hx')) hx'
    have hq : 0 < q x := by linarith
    simp only [Pi.pow_apply, Pi.neg_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    linarith [mul_nonneg (mul_nonneg hq.le (sub_nonneg.mpr (hi x hx'))) (Real.exp_pos (-x)).le,
      mul_nonneg (sq_nonneg (q x)) (Real.exp_pos (-x)).le]
  have hp : 0 < q u := by linarith
  obtain ⟨t,_,ht⟩ := unbounded de (by positivity : 0 < q u^2*Real.exp (-u))
    (fun t ht => em (mem_Ici.mpr le_rfl) ht ht) M
  exact (bound t).not_gt ht

theorem no_throat {q D : ℝ} (h : q < 2/3) (hd : 0 < D) :
    1/(3*D) < (1-q)/D := by field_simp; linarith

theorem curvature :
    let q : ℝ := 2/3
    4*((2*q^2-q)^2 + 2*(q*(1-q))^2 + 2*0^2 + (1-(1-q)^2)^2) = 304/81 := by
  norm_num
end
end SSZ.V33
