import Mathlib
open Set
namespace SSZ.V36

theorem shift_response (K U W : ℝ) :
    HasDerivAt (fun a : ℝ => K * Real.exp (4*a) + U * Real.exp (-2*a) +
      W * Real.exp (2*a)) (4*K-2*U+2*W) 0 := by
  convert (((((hasDerivAt_id' (0:ℝ)).const_mul 4).exp.const_mul K).add
    (((hasDerivAt_id' (0:ℝ)).const_mul (-2)).exp.const_mul U)).add
    (((hasDerivAt_id' (0:ℝ)).const_mul 2).exp.const_mul W)) using 1
  simp
  ring

theorem cubic_unique (a p r : ℝ) (ha : 0 ≤ a)
    (h : p + a*p^3 = r + a*r^3) : p = r := by
  have hp : 0 < 1+a*(p^2+p*r+r^2) := by
    have : 0 ≤ p^2+p*r+r^2 := by nlinarith [sq_nonneg (p+r)]
    positivity
  have hz : (p-r)*(1+a*(p^2+p*r+r^2)) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hp.ne')

theorem flux (p P a : ℝ) (h : P = p + 2*a*p^3) :
    -a*p^4 = -p*(P-p)/2 := by rw [h]; ring

private theorem compare_zero {W : ℝ} (hw : 0 ≤ W) {f d : ℝ → ℝ}
    (h : ∀ x ∈ Icc 0 W, HasDerivAt f (d x) x)
    (s : ∀ x ∈ Icc 0 W, 0 ≤ d x) : f 0 ≤ f W := by
  have m : MonotoneOn f (Icc 0 W) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 W)
      (fun x hx => (h x hx).continuousAt.continuousWithinAt)
      (fun x hx => (h x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => s x (interior_subset hx))
  exact m (left_mem_Icc.mpr hw) (right_mem_Icc.mpr hw) hw

theorem bounds {W : ℝ} (hw : 0 ≤ W) (p P y : ℝ → ℝ)
    (h0 : P 0 = 1) (hy : y 0 = 0)
    (pos : ∀ x ∈ Icc 0 W, 0 < p x ∧ p x ≤ P x)
    (hp : ∀ x ∈ Icc 0 W, HasDerivAt P (-p x*(P x-p x)/2) x)
    (hd : ∀ x ∈ Icc 0 W, HasDerivAt y (-p x) x) :
    1/(1+W/8) ≤ P W ∧ P W ≤ 1 ∧ 0 < p W ∧ p W ≤ 1 ∧ -W ≤ y W ∧ y W ≤ 0 := by
  have up : ∀ t ∈ Icc 0 W, P t ≤ 1 := by
    intro t ht
    have sub : Icc 0 t ⊆ Icc 0 W := fun _ h => ⟨h.1,h.2.trans ht.2⟩
    have m := compare_zero ht.1 (fun x hx => (hp x (sub hx)).neg)
      (fun x hx => by
        obtain ⟨a,b⟩ := pos x (sub hx)
        linarith [mul_nonneg a.le (sub_nonneg.mpr b)])
    simpa [h0] using m
  have nz := fun x hx => lt_of_lt_of_le (pos x hx).1 (pos x hx).2
  have lo := compare_zero hw
    (fun x hx => ((hasDerivAt_id' x).div_const 8).sub ((hp x hx).inv (nz x hx).ne'))
    (fun x hx => by
      have z := nz x hx
      field_simp
      nlinarith [sq_nonneg (P x - 2*p x)])
  have yt := compare_zero hw (fun x hx => (hd x hx).neg)
    (fun x hx => by simpa using (pos x hx).1.le)
  have yb := compare_zero hw (fun x hx => (hd x hx).add (hasDerivAt_id' x))
    (fun x hx => by linarith [(pos x hx).2, up x hx])
  have e := right_mem_Icc.mpr hw
  refine ⟨?_,up W e,(pos W e).1,(pos W e).2.trans (up W e),?_,?_⟩
  · simp [h0] at lo
    rw [div_le_iff₀ (by positivity)]
    field_simp [nz W e] at lo
    linarith
  · simp [hy] at yb
    linarith
  · simpa [hy] using yt

theorem zero_length (w : ℝ) :
    HasDerivAt (fun x : ℝ => -x) (-1) w ∧
    HasDerivAt (fun _ : ℝ => (1:ℝ)) (-(0:ℝ)^2*Real.exp (-2*w)*w^4*1^4) w ∧
    (1:ℝ) = 1 + 2*0^2*Real.exp (-2*w)*w^4*1^3 := by
  refine ⟨(hasDerivAt_id' w).neg, ?_, by ring⟩
  simpa using hasDerivAt_const w (1:ℝ)

theorem first_variation (w : ℝ) (p a P : ℝ → ℝ) (u v r : ℝ)
    (h : ∀ t, P t = p t + 2*t*a t*p t^3)
    (hp : HasDerivAt p u 0) (ha : HasDerivAt a v 0)
    (hr : HasDerivAt P r 0) (h0 : p 0 = 1)
    (hw : a 0 = Real.exp (-2*w)*w^4) :
    -u = 2*Real.exp (-2*w)*w^4-r := by
  rw [show P = _ from funext h] at hr
  have e := hr.unique (hp.add ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul ha).mul (hp.pow 3)))
  simp [h0, hw] at e
  rw [neg_mul]
  linarith
end SSZ.V36
