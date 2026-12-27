import V35Polynomial
open Set
namespace SSZ.V35
noncomputable section

def H (q : ℝ) : ℝ := 2*(1-q)*(1-2*q)

def correction (q z : ℝ) : ℝ :=
  (576*q^4-1872*q^3-144*q^2*z+2080*q^2+237*q*z-937*q+12*z^2-76*z+148)/(8-3*q)

def drift (q : ℝ) : ℝ := 4*(1-q)/(8-3*q)*iscoP q

theorem isco_stability_function {q F : ℝ} (h : q < 1/2) :
    2*(1-q)-F/(1-2*q) = (H q-F)/(1-2*q) := by
  have hd : 0 < 1-2*q := by linarith
  unfold H
  field_simp

theorem affine_identity {q t F : ℝ} (hq : q < 2/3) (ht : 0 ≤ t)
    (hf : F = (1+t*(3*q-2))/(1+6*t)) :
    ((8*q-6)-3*t/(1+6*t))*q*F + 2*t*(8-3*q)*(1-q+F)/(1+6*t)^2 =
    drift q + correction q (H q-F)*(H q-F) := by
  have he : 0 < 8-3*q := by linarith
  have hd : 0 < 1+6*t := by positivity
  have e : F*(1+6*t) = 1+t*(3*q-2) := (eq_div_iff hd.ne').mp hf
  have e1 : t/(1+6*t) = (1-F)/(8-3*q) := by field_simp; linarith
  have e2 : (8-3*q)/(1+6*t) = 6*F-3*q+2 := by field_simp; linarith
  calc
    _ = ((8*q-6)-3*(t/(1+6*t)))*q*F +
        2*(t/(1+6*t))*((8-3*q)/(1+6*t))*(1-q+F) := by field_simp
    _ = _ := by
      rw [e1,e2]
      unfold H drift correction iscoP
      simp only [div_eq_mul_inv]
      linear_combination -(8*q-6)*q*F * (inv_mul_cancel₀ he.ne')

theorem drift_sign :
    ∃ c ∈ Ioo (0:ℝ) (1/2), (∀ x ∈ Ioo (0:ℝ) c, drift x < 0) ∧
      (∀ x ∈ Ioo c (1/2), 0 < drift x) := by
  obtain ⟨c,⟨hc,hl,he⟩,hu⟩ := isco_polynomial_unique_root
  have cont : Continuous iscoP := by unfold iscoP; fun_prop
  refine ⟨c,⟨hc,hl⟩,?_,?_⟩
  · rintro x ⟨hx,hxc⟩
    apply mul_neg_of_pos_of_neg (div_pos (mul_pos (by norm_num) (by linarith)) (by linarith))
    by_contra! h
    obtain ⟨y,hy,ey⟩ := intermediate_value_Icc hx.le cont.continuousOn
      (show (0:ℝ) ∈ Icc (iscoP 0) (iscoP x) from ⟨by norm_num [iscoP],h⟩)
    have h0 : y ≠ 0 := by intro h'; rw [h'] at ey; norm_num [iscoP] at ey
    have eq := hu y ⟨lt_of_le_of_ne hy.1 (Ne.symm h0),hy.2.trans_lt (hxc.trans hl),ey⟩
    linarith [hy.2]
  · rintro x ⟨hcx,hx⟩
    apply mul_pos (div_pos (mul_pos (by norm_num) (by linarith)) (by linarith))
    by_contra! h
    obtain ⟨y,hy,ey⟩ := intermediate_value_Icc hx.le cont.continuousOn
      (show (0:ℝ) ∈ Icc (iscoP x) (iscoP (1/2)) from ⟨h,by norm_num [iscoP]⟩)
    have h0 : y ≠ 1/2 := by intro h'; rw [h'] at ey; norm_num [iscoP] at ey
    have eq := hu y ⟨(hc.trans hcx).trans_le hy.1,lt_of_le_of_ne hy.2 h0,ey⟩
    linarith [hy.1]

/-- Integrating factor excludes a tangency as well as a second crossing. -/
theorem isco_exists_unique {q S B : ℝ → ℝ} {a p : ℝ}
    (cq : Continuous q) (cb : Continuous B) (mq : StrictMono q)
    (pos : ∀ u, 0 < q u) (ph : q p = 1/2)
    (ds : ∀ u, HasDerivAt S (drift (q u)+B u*S u) u)
    (left : 0 < S a) (right : S p < 0) (ap : a < p)
    (outer : ∀ x > (0:ℝ), ∃ u, q u < x) :
    ∃! u, u < p ∧ S u = 0 := by
  obtain ⟨c,⟨hc,hl⟩,lo,hi⟩ := drift_sign
  obtain ⟨l,hl'⟩ := outer c hc
  have lp := mq.lt_iff_lt.mp (hl'.trans (hl.trans_eq ph.symm))
  obtain ⟨v,_,hv⟩ := intermediate_value_Icc lp.le cq.continuousOn
    (show c ∈ Icc (q l) (q p) from ⟨hl'.le,ph ▸ hl.le⟩)
  let W := fun x => Real.exp (-(∫ z in (0:ℝ)..x, B z))
  have wp (x : ℝ) : 0 < W x := Real.exp_pos _
  let Y := fun x => S x * W x
  have dy (x : ℝ) : HasDerivAt Y (drift (q x)*W x) x := by
    have db := intervalIntegral.integral_hasDerivAt_right (cb.intervalIntegrable 0 x)
      (cb.stronglyMeasurableAtFilter _ _) cb.continuousAt
    convert (ds x).fun_mul db.neg.exp using 1
    dsimp [W]
    ring
  have ym : StrictAntiOn Y (Iic v) := by
    apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Iic v)
      (fun x _ => (dy x).continuousAt.continuousWithinAt)
      (fun x _ => (dy x).hasDerivWithinAt)
    intro x hx
    rw [interior_Iic] at hx
    exact mul_neg_of_neg_of_pos (lo _ ⟨pos x,(mq hx).trans_eq hv⟩) (wp x)
  have yp : StrictMonoOn Y (Icc v p) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc v p)
      (fun x _ => (dy x).continuousAt.continuousWithinAt)
      (fun x _ => (dy x).hasDerivWithinAt)
    intro x hx
    rw [interior_Icc] at hx
    exact mul_pos (hi _ ⟨hv.symm.trans_lt (mq hx.1),(mq hx.2).trans_eq ph⟩) (wp x)
  have early (x : ℝ) (hx : x < p) (hz : S x = 0) : x < v := by
    by_contra! h
    have e := yp ⟨h,hx.le⟩ ⟨h.trans hx.le,le_rfl⟩ hx
    change S x * W x < S p * W p at e
    rw [hz,zero_mul] at e
    exact (mul_neg_of_neg_of_pos right (wp p)).not_gt e
  have cs : Continuous S := continuous_iff_continuousAt.mpr fun x => (ds x).continuousAt
  obtain ⟨z,hz,ez⟩ := intermediate_value_Icc' ap.le cs.continuousOn
    (show (0:ℝ) ∈ Icc (S p) (S a) from ⟨right.le,left.le⟩)
  have zp : z < p := lt_of_le_of_ne hz.2 (by intro h; rw [h] at ez; linarith)
  refine ⟨z,⟨zp,ez⟩,?_⟩
  rintro x ⟨hx,ex⟩
  apply ym.injOn (mem_Iic.mpr (early x hx ex).le) (mem_Iic.mpr (early z zp ez).le)
  simp [Y,ex,ez]

def F (q t : ℝ) : ℝ := (1+t*(3*q-2))/(1+6*t)

def stability (q t : ℝ → ℝ) (u : ℝ) := H (q u) - F (q u) (t u)

theorem stability_derivative {q t : ℝ → ℝ} {u : ℝ}
    (hq : q u < 2/3) (ht : 0 ≤ t u)
    (dq : HasDerivAt q (q u * F (q u) (t u)) u)
    (dt : HasDerivAt t (2*t u*(1-q u+F (q u) (t u))) u) :
    HasDerivAt (stability q t)
      (drift (q u)+correction (q u) (stability q t u)*stability q t u) u := by
  unfold stability
  rw [← affine_identity (F := F (q u) (t u)) hq ht rfl]
  have h1 := (((dq.const_sub 1).const_mul 2).fun_mul ((dq.const_mul 2).const_sub 1))
  have h2 := ((dt.fun_mul ((dq.const_mul 3).sub_const 2)).const_add 1).fun_div
    ((dt.const_mul 6).const_add 1) (by dsimp; positivity)
  convert h1.fun_sub h2 using 1
  all_goals try rfl
  have hd : 0 < 1+6*t u := by positivity
  field_simp [hd.ne']
  ring

theorem unique_on_branch {q t : ℝ → ℝ} {a p : ℝ}
    (hq : ∀ u, q u ∈ Ioo (0:ℝ) (2/3)) (ht : ∀ u, 0 ≤ t u)
    (dq : ∀ u, HasDerivAt q (q u * F (q u) (t u)) u)
    (dt : ∀ u, HasDerivAt t (2*t u*(1-q u+F (q u) (t u))) u)
    (hf : ∀ u, 0 < F (q u) (t u)) (ph : q p = 1/2)
    (left : 0 < stability q t a) (ap : a < p)
    (outer : ∀ x > (0:ℝ), ∃ u, q u < x) :
    ∃! u, u < p ∧ stability q t u = 0 := by
  have cq : Continuous q := continuous_iff_continuousAt.mpr fun x => (dq x).continuousAt
  have ds := fun x => stability_derivative (hq x).2 (ht x) (dq x) (dt x)
  have cs : Continuous (stability q t) := continuous_iff_continuousAt.mpr fun x => (ds x).continuousAt
  have cb : Continuous (fun x => correction (q x) (stability q t x)) := by
    unfold correction
    apply Continuous.div
    · fun_prop
    · fun_prop
    · intro x; linarith [(hq x).2]
  have mq : StrictMono q := strictMono_of_deriv_pos fun x => by
    rw [(dq x).deriv]; exact mul_pos (hq x).1 (hf x)
  have right : stability q t p < 0 := by
    have hz : H (q p) = 0 := by rw [ph]; norm_num [H]
    unfold stability
    rw [hz]; exact sub_neg.mpr (hf p)
  exact isco_exists_unique cq cb mq (fun u => (hq u).1) ph ds left right ap outer

theorem photon_orbital_frequency {D R : ℝ} (hd : 0 < D) (hr : 0 < R) :
    D/R = 1/(R/D) := by field_simp

theorem photon_lyapunov_ratio {D ρ F : ℝ} (hd : 0 < D) (hr : 0 < ρ) :
    (-D^4/2 * (-4*((1/2)*F)/ρ^2))/(D^2/ρ)^2 = F := by field_simp; ring

end
end SSZ.V35
