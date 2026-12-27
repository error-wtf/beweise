import V31Origin
open MeasureTheory Filter Topology Set
namespace SSZ.V31
noncomputable section

def quarticIntegral (l : ℝ) (Z : ℝ → ℝ) :=
  ∫ r in Ioi (0:ℝ), 8*l^2*r^2*(deriv Z r)^4

theorem classical_field {l : ℝ} {Z F : ℝ → ℝ} (h : Radial Z)
    (hv : ∀ r > 0, 0 ≤ deriv Z r)
    (hd : ∀ r > 0, HasDerivAt Z (deriv Z r) r)
    (hc : ContinuousOn (deriv Z) (Ioi 0))
    (hf : ∀ r > 0, F r = flux l r (Z r) (deriv Z r))
    (hel : ∀ r > 0, HasDerivAt F (-(r^2)*(deriv Z r)^2/(Z r)^3) r) :
    Exterior l (quarticIntegral l Z) Z F (deriv Z) := by
  obtain ⟨P,hP⟩ := limit_of_el h.pos hv hf hel
  have hp (x : ℝ) (hx : 1 ≤ x) : 0 < x := by linarith
  have he : Exterior l P Z F (deriv Z) := by
    refine ⟨fun x hx => h.pos x (hp x hx),?_,fun x hx => hv x (hp x hx),
      fun x hx => hd x (hp x hx),fun x hx => hf x (hp x hx),
      fun x hx => hel x (hp x hx),h.norm,hP⟩
    intro x hx
    apply ge_of_tendsto h.norm
    filter_upwards [eventually_ge_atTop x] with y hy
    exact h.mono (hp x hx).le ((hp x hx).le.trans hy) hy
  have hpF (x : ℝ) (hx : 0 < x) : 0 ≤ F x := by
    rw [hf x hx]
    have ht := hv x hx
    unfold flux
    positivity
  have hi : IntegrableOn (fun x => 8*l^2*x^2*(deriv Z x)^4) (Ioi 0) := by
    unfold IntegrableOn
    convert (show Integrable _ (volume.restrict (Ioi (0:ℝ))) from h.fourth).const_mul (8*l^2) using 2
    ring
  have hj : IntegrableOn (fun x => F x*deriv Z x) (Ioi 0) := by
    apply (h.quad.add hi).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [hf x hx]
    simp only [Pi.add_apply,flux]
    ring
  have hm : MonotoneOn (fun x => Z x*F x) (Ioi 0) := by
    have hh (x : ℝ) (hx : 0 < x) := flux_identity (h.pos x hx) (hd x hx) (hf x hx) (hel x hx)
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun x hx => (hh x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hh x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hh x (interior_subset hx)).deriv]
      positivity
  have hz : Tendsto Z (𝓝[>] 0) (𝓝 0) := by
    have ha := (h.ac 0 1 le_rfl one_pos).continuousOn
    rw [uIcc_of_le zero_le_one] at ha
    rw [← nhdsWithin_Ioc_eq_nhdsGT (zero_lt_one : (0:ℝ)<1)]
    simpa only [h.center] using (show Tendsto Z (𝓝[Ioc 0 1] 0) (𝓝 (Z 0)) from
      (ha 0 (left_mem_Icc.mpr zero_le_one)).mono Ioc_subset_Icc_self)
  have ht := origin_trace hz h.pos hv hd hc hpF hm hj
  have hid : quarticIntegral l Z = P := flux_integral h.pos hd hf hel ht hi he.product_limit
  rwa [hid]

theorem far_field_energy {l G E : ℝ} {Z F : ℝ → ℝ}
    (h : Exterior l (quarticIntegral l Z) Z F (deriv Z))
    (hvir : quarticIntegral l Z = G*E/2) :
    (fun r => 2*Real.log (Z r) + G*E/r) =O[atTop] (fun r : ℝ => 1/r^5) := by
  let P := quarticIntegral l Z
  let C := 8*l^2*P^4 + 8*l^2*P^3
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨2*C,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  obtain ⟨hn,hu⟩ := h.far_field hx
  have hid : G*E=2*P := by unfold P; linarith
  change 0 ≤ Real.log (Z x)+P/x at hn
  change Real.log (Z x)+P/x ≤ C/x^5 at hu
  have xp : 0 < x := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, hid,show 2*Real.log (Z x)+2*P/x = 2*(Real.log (Z x)+P/x) by ring,
    abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hn), abs_of_nonneg (by positivity : 0 ≤ 1/x^5),
    show 2*C*(1/x^5)=2*(C/x^5) by ring]
  exact mul_le_mul_of_nonneg_left hu (by norm_num)
end
end SSZ.V31
