import V31Bounds
open MeasureTheory Filter Topology Set
namespace SSZ.V31
noncomputable section

theorem cubic_root {x : ℝ} (hx : 0 < x) : (x^((1:ℝ)/3))^3 = x := by
  rw [← Real.rpow_mul_natCast hx.le]
  norm_num

theorem radial_young {x : ℝ} (hx : 0 < x) (v b : ℝ) :
    4*b^3*v ≤ x^2*v^4 + 3*b^4*x^((-2:ℝ)/3) := by
  let t := x^((1:ℝ)/3)
  have ht : 0 < t := by unfold t; positivity
  have he : x^((-2:ℝ)/3) = 1/t^2 := by
    unfold t
    rw [← Real.rpow_mul_natCast hx.le,one_div,← Real.rpow_neg hx.le]
    congr 1
    norm_num
  rw [he]
  have hid : x = t^3 := (cubic_root hx).symm
  rw [hid]
  field_simp
  have hp := mul_nonneg (sq_nonneg (t^2*v-b))
    (add_nonneg (sq_nonneg (t^2*v+b)) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (sq_nonneg b)))
  linarith only [hp]

theorem radial_morrey {Z : ℝ → ℝ} (h : Radial Z) {r : ℝ} (hr : 0 < r) :
    (Z r)^4 ≤ 27*r*∫ x in (0:ℝ)..r, x^2*(deriv Z x)^4 := by
  let t := r^((1:ℝ)/3)
  let b := Z r/(3*t)
  have ht : 0 < t := by unfold t; positivity
  have ha := h.ac 0 r le_rfl hr
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).mpr
    (h.fourth.mono_set (show Ioc (0:ℝ) r ⊆ Ioi 0 from fun _ hx => hx.1))
  have hj : IntervalIntegrable (fun x : ℝ => x^((-2:ℝ)/3)) volume 0 r :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have he := intervalIntegral.integral_mono_on_of_le_Ioo hr.le
    (ha.intervalIntegrable_deriv.const_mul (4*b^3)) (hi.add (hj.const_mul (3*b^4)))
    (fun x hx => radial_young hx.1 _ _)
  rw [intervalIntegral.integral_const_mul,ha.integral_deriv_eq_sub,h.center,sub_zero,
    intervalIntegral.integral_add hi (hj.const_mul _),intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by norm_num)),Real.zero_rpow (by norm_num),sub_zero,
    show (-2:ℝ)/3+1=1/3 by norm_num] at he
  have hh : r^((1:ℝ)/3) = t := rfl
  rw [hh] at he
  unfold b at he
  field_simp at he
  have hid : t^3 = r := cubic_root hr
  rw [hid] at he
  linarith

theorem radial_morrey_little_o {Z : ℝ → ℝ} (h : Radial Z) :
    Tendsto (fun r => Z r ^ 4 / r) (𝓝[>] 0) (𝓝 0) := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (h.fourth.mono_set (show Ioc (0:ℝ) 1 ⊆ Ioi 0 from fun _ hx => hx.1))
  have hc := intervalIntegral.continuousWithinAt_primitive
    (a:=(0:ℝ)) (b₁:=0) (b₂:=1) (b₀:=0) (μ:=volume) (f:=fun x => x^2*(deriv Z x)^4)
    (by simp) (by simpa using hi)
  have ht : Tendsto (fun r => 27*(∫ x in (0:ℝ)..r, x^2*(deriv Z x)^4)) (𝓝[>] 0) (𝓝 0) := by
    rw [← nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one : (0:ℝ)<1)]
    simpa using (hc.mono Ioc_subset_Icc_self).tendsto.const_mul (27:ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact div_nonneg (by positivity) (le_of_lt hx)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    rw [div_le_iff₀ (show 0 < x from hx)]
    linarith [radial_morrey h hx]
end
end SSZ.V31
