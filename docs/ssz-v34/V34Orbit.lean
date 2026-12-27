import Mathlib
open Set Filter Topology
namespace SSZ.V34
noncomputable section

def numerator (q t : ℝ) : ℝ := 1+t*(3*q-2)

def rate (q t : ℝ) : ℝ := numerator q t / (1+6*t)

/-- t = b². A nonpositive numerator cannot return through zero. -/
theorem critical_flow_positive {q t : ℝ → ℝ}
    (hq : ∀ u, q u ∈ Ioo (0:ℝ) (2/3))
    (ht : ∀ u, 0 < t u)
    (dq : ∀ u, HasDerivAt q (q u * rate (q u) (t u)) u)
    (dt : ∀ u, HasDerivAt t (2*t u*(1-q u+rate (q u) (t u))) u)
    (lim : Tendsto q atTop (𝓝 (2/3))) (a : ℝ) : 0 < rate (q a) (t a) := by
  let N := fun u => numerator (q u) (t u)
  let v := fun u => 2*t u*(1-q u+rate (q u) (t u))*(3*q u-2) +
    t u*(3*(q u * rate (q u) (t u)))
  have dv (u : ℝ) : HasDerivAt N (v u) u := by
    simpa [N,v,numerator] using
      ((dt u).mul (((dq u).const_mul 3).sub_const 2)).const_add 1
  have neg (u : ℝ) (h : N u = 0) : v u < 0 := by
    have hz : rate (q u) (t u) = 0 := by unfold rate; rw [show numerator (q u) (t u) = 0 from h,zero_div]
    have hu := (hq u).2
    have hp := ht u
    dsimp [v]
    rw [hz]
    simp only [add_zero,mul_zero]
    exact mul_neg_of_pos_of_neg (mul_pos (by positivity) (by linarith)) (by linarith)
  have hp := ht a
  apply div_pos _ (by positivity)
  change 0 < N a
  by_contra! h
  have stay (x : ℝ) (hx : a ≤ x) : N x ≤ 0 :=
    image_le_of_deriv_right_lt_deriv_boundary (a := a) (b := x)
      (B := fun _ => 0) (B' := fun _ => 0)
      (fun u _ => (dv u).continuousAt.continuousWithinAt)
      (fun u _ => (dv u).hasDerivWithinAt) h
      (fun u => hasDerivAt_const u 0) (fun u _ => neg u) (x := x) ⟨hx, le_rfl⟩
  have am : AntitoneOn q (Ici a) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici a)
      (fun u _ => (dq u).continuousAt.continuousWithinAt)
      (fun u _ => (dq u).hasDerivWithinAt)
    intro u hu
    have ht' := ht u
    exact mul_nonpos_of_nonneg_of_nonpos (hq u).1.le
      (div_nonpos_of_nonpos_of_nonneg (stay u (interior_subset hu)) (by positivity))
  obtain ⟨x,hx,he⟩ := ((eventually_ge_atTop a).and
    ((tendsto_order.mp lim).1 _ (hq a).2)).exists
  exact he.not_ge (am (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx)

theorem critical_flow_strict_mono {q r : ℝ → ℝ} (dq : ∀ u, HasDerivAt q (q u*r u) u)
    (hq : ∀ u, 0 < q u) (hr : ∀ u, 0 < r u) : StrictMono q :=
  strictMono_of_deriv_pos fun u => by rw [(dq u).deriv]; exact mul_pos (hq u) (hr u)

theorem photon_unique {q : ℝ → ℝ} (hc : Continuous q) (hm : StrictMono q)
    (outer : Tendsto q atBot (𝓝 0)) (inner : Tendsto q atTop (𝓝 (2/3))) :
    ∃! u, q u = 1/2 := by
  obtain ⟨a,ha⟩ := ((tendsto_order.mp outer).2 (1/2) (by norm_num)).exists
  obtain ⟨b,hb⟩ := ((tendsto_order.mp inner).1 (1/2) (by norm_num)).exists
  have hab := (hm.lt_iff_lt).mp (ha.trans hb)
  obtain ⟨u,_,hu⟩ := intermediate_value_Icc hab.le hc.continuousOn ⟨ha.le,hb.le⟩
  exact ⟨u,hu,fun x hx => hm.injective (hx.trans hu.symm)⟩

theorem photon_instability {C ρ v : ℝ} (hc : 0 < C) (hr : 0 < ρ) (hv : 0 < v) :
    -4*C*v/ρ^2 < 0 := div_neg_of_neg_of_pos
      (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) hc) hv) (by positivity)

theorem circular_momentum {q R J : ℝ} (hq : q < 1/2)
    (h : (1-2*q)*J = R^2*q) : J = R^2*q/(1-2*q) := by
  apply (eq_div_iff (by linarith : 1-2*q ≠ 0)).2
  linarith
end
end SSZ.V34
