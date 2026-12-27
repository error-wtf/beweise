import V31Morrey
open Set MeasureTheory Filter Topology
namespace SSZ.V31
noncomputable section

theorem log_lip {s : ℝ} (hs : 0 < s) :
    LipschitzOnWith ⟨1/s,by positivity⟩ Real.log (Ici s) := by
  have hh (x y : ℝ) (hx : s ≤ x) (hy : s ≤ y) : Real.log x - Real.log y ≤ 1/s*|x-y| := by
    have xp := hs.trans_le hx
    have yp := hs.trans_le hy
    rw [← Real.log_div xp.ne' yp.ne']
    apply (Real.log_le_sub_one_of_pos (div_pos xp yp)).trans
    rw [div_sub_one yp.ne', one_div, inv_mul_eq_div]
    exact (div_le_div_of_nonneg_right (le_abs_self _) yp.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hs hy)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq,Real.dist_eq,abs_le]
  change -((1/s)*|x-y|) ≤ _ ∧ _
  have he := hh y x hy hx
  rw [abs_sub_comm y x] at he
  exact ⟨by linarith,hh x y hx hy⟩

theorem outer_log_bound {Z : ℝ → ℝ} (h : Radial Z) {R : ℝ} (hr : 0 < R)
    (b : ℝ) :
    2*b*(-Real.log (Z R)) ≤
      (∫ x in Ioi (0:ℝ), x^2*deriv Z x^2/Z x^2) + b^2/R := by
  have lim := ((h.norm.log one_ne_zero).sub_const (Real.log (Z R))).const_mul (2*b)
  rw [Real.log_one,zero_sub] at lim
  apply le_of_tendsto lim
  filter_upwards [eventually_gt_atTop R] with t ht
  have hs : Icc R t ⊆ Ioi 0 := fun _ hx => hr.trans_le hx.1
  have hm : MapsTo Z (uIcc R t) (Ici (Z R)) := by
    rw [uIcc_of_le ht.le]
    exact fun x hx => h.mono hr.le (show 0 < x from hs hx).le hx.1
  have ha := h.ac R t hr.le ht
  have hl := (log_lip (h.pos R hr)).comp_absolutelyContinuousOnInterval hm ha
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le).mpr
    (h.quad.mono_set (Ioc_subset_Icc_self.trans hs))
  have hj : IntervalIntegrable (fun x : ℝ => b^2/x^2) volume R t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht.le]
    exact continuousOn_const.div (continuousOn_id.pow 2)
      (fun x hx => pow_ne_zero _ (ne_of_gt (hs hx)))
  have he := intervalIntegral.integral_mono_ae_restrict ht.le
    (hl.intervalIntegrable_deriv.const_mul (2*b)) (hi.add hj) (by
      filter_upwards [ae_restrict_of_ae ha.ae_differentiableAt,ae_restrict_mem measurableSet_Icc] with x hd hx
      have hp : 0 < x := hs hx
      have hz := h.pos x hp
      have hder := (hd (by rwa [uIcc_of_le ht.le])).hasDerivAt.log hz.ne'
      change 2*b*deriv (fun y => Real.log (Z y)) x ≤ x^2*deriv Z x^2/Z x^2+b^2/x^2
      rw [hder.deriv]
      field_simp
      nlinarith [sq_nonneg (x^2*deriv Z x-b*Z x)])
  have heq : (∫ x in R..t, b^2/x^2) = -b^2/t - -b^2/R := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=fun x => -b^2/x) _ hj
    intro x hx
    rw [uIcc_of_le ht.le] at hx
    convert (hasDerivAt_const x (-b^2)).div (hasDerivAt_id' x) (ne_of_gt (hs hx)) using 1
    ring
  rw [intervalIntegral.integral_const_mul,hl.integral_deriv_eq_sub,intervalIntegral.integral_add hi hj,
    heq, intervalIntegral.integral_of_le ht.le] at he
  simp only [Function.comp_apply] at he
  have hu := setIntegral_mono_set h.quad (Eventually.of_forall (fun x => by
    change 0 ≤ x^2*deriv Z x^2/Z x^2
    positivity)) (show Ioc R t ≤ᵐ[volume] Ioi (0:ℝ) from
    Eventually.of_forall fun _ hx => hs (Ioc_subset_Icc_self hx))
  have hp := hr.trans ht
  rw [neg_div,neg_div] at he
  linarith [show 0 ≤ b^2/t by positivity]

theorem radial_lower {Z : ℝ → ℝ} (h : Radial Z) {G l : ℝ} (hg : 0 < G) (hl : 0 < l) :
    l/G*(4/(3*Real.sqrt 3*Real.exp 1)) ≤ radialEnergy G l Z := by
  let s := Real.exp (-1/2)
  have hp : 0 < s := Real.exp_pos _
  have hs : s < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  obtain ⟨t,ht,ht'⟩ := ((eventually_gt_atTop (0:ℝ)).and (h.norm.eventually (lt_mem_nhds hs))).exists
  have hc := (h.ac 0 t le_rfl ht).continuousOn
  rw [uIcc_of_le ht.le] at hc
  obtain ⟨R,hR,he⟩ := intermediate_value_Icc ht.le hc (show s ∈ Icc (Z 0) (Z t) from
    ⟨h.center.symm ▸ hp.le,le_of_lt ht'⟩)
  have hr : 0 < R := lt_of_le_of_ne hR.1 (by intro eq; rw [← eq,h.center] at he; exact hp.ne' he.symm)
  have hq := outer_log_bound h hr (R/2)
  rw [he,show Real.log s = -1/2 from Real.log_exp _, show (R/2)^2/R = R/4 by field_simp; norm_num] at hq
  have hw := radial_morrey h hr
  have hpow : s^4 = 1/(Real.exp 1)^2 := by
    unfold s
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,one_div,← Real.exp_neg]
    congr 1
    norm_num
  rw [he,hpow,intervalIntegral.integral_of_le hr.le] at hw
  have hi := setIntegral_mono_set h.fourth (Eventually.of_forall (fun x => by
    change 0 ≤ x^2*deriv Z x^4
    positivity)) (show Ioc (0:ℝ) R ≤ᵐ[volume] Ioi (0:ℝ) from
    Eventually.of_forall fun _ hx => hx.1)
  have h4 : 1/(27*R*(Real.exp 1)^2) ≤ ∫ x in Ioi (0:ℝ), x^2*deriv Z x^4 := by
    apply le_trans _ hi
    rw [mul_comm (27*R),← div_div]
    exact (div_le_iff₀ (by positivity)).mpr (by rwa [mul_comm _ (27*R)])
  have h2 : R/4 ≤ ∫ x in Ioi (0:ℝ), x^2*deriv Z x^2/Z x^2 := by linarith
  have hlow := crossing_lower (div_pos hr hl) le_rfl
  apply (mul_le_mul_of_nonneg_left hlow (div_pos hl hg).le).trans
  unfold radialEnergy
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2/G))
    (mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 8*l^2/G)))
  exact le_of_eq (by field_simp; ring)
end
end SSZ.V31
