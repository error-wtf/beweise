import V31Flux
open MeasureTheory Filter Topology Set
namespace SSZ.V31
noncomputable section

theorem origin_trace {Z F v : ℝ → ℝ}
    (h0 : Tendsto Z (𝓝[>] 0) (𝓝 0)) (hp : ∀ r > 0, 0 < Z r)
    (hv : ∀ r > 0, 0 ≤ v r) (hd : ∀ r > 0, HasDerivAt Z (v r) r)
    (hc : ContinuousOn v (Ioi 0))
    (hf : ∀ r > 0, 0 ≤ F r)
    (hm : MonotoneOn (fun r => Z r*F r) (Ioi 0))
    (hi : IntegrableOn (fun r => F r*v r) (Ioi 0)) :
    Tendsto (fun r => Z r*F r) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro b hb
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact hb.trans_le (mul_nonneg (hp x hx).le (hf x hx))
  intro b hb
  suffices hh : ∃ t > 0, Z t * F t < b by
    obtain ⟨t,ht,ht'⟩ := hh
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds ht)] with x hx hxt
    exact lt_of_le_of_lt (hm hx ht (le_of_lt hxt)) ht'
  by_contra! h
  let I := ∫ x in Ioi (0:ℝ), F x*v x
  have ht := h0.eventually (gt_mem_nhds (Real.exp_pos (Real.log (Z 1)-I/b)))
  have hevent : ∀ᶠ x in 𝓝[>] (0:ℝ), 0 < x ∧ x < 1 ∧ Z x < Real.exp (Real.log (Z 1)-I/b) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0:ℝ)<1)),ht] with x hx h1 h2
    exact ⟨hx,h1,h2⟩
  obtain ⟨a,ha,ha1,haZ⟩ := hevent.exists
  have hs : Icc a 1 ⊆ Ioi 0 := fun _ hx => ha.trans_le hx.1
  have ht' : Ioc a 1 ⊆ Ioi 0 := Ioc_subset_Icc_self.trans hs
  have hz : ContinuousOn Z (Ioi 0) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have hq : IntervalIntegrable (fun x => v x/Z x) volume a 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ha1.le]
    exact (hc.mono hs).div (hz.mono hs) (fun x hx => (hp x (hs hx)).ne')
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun x => Real.log (Z x)) (fun x hx => (hd x (hs (by rwa [uIcc_of_le ha1.le] at hx))).log
      (hp x (hs (by rwa [uIcc_of_le ha1.le] at hx))).ne') hq
  have hu := intervalIntegral.integral_mono_on ha1.le (hq.const_mul b)
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha1.le).mpr (hi.mono_set ht'))
    (fun x hx => show b*(v x/Z x) ≤ F x*v x by
      have hh := hp x (hs hx)
      rw [← mul_div_assoc,div_le_iff₀ hh]
      linarith [mul_le_mul_of_nonneg_right (h x (hs hx)) (hv x (hs hx))])
  rw [intervalIntegral.integral_const_mul,he,intervalIntegral.integral_of_le ha1.le] at hu
  have hu' : b*(Real.log (Z 1)-Real.log (Z a)) ≤ I := hu.trans
    (setIntegral_mono_set hi ((ae_restrict_mem measurableSet_Ioi).mono
      fun x hx => mul_nonneg (hf x hx) (hv x hx)) (Eventually.of_forall fun _ hx => ht' hx))
  have hl := (Real.log_lt_iff_lt_exp (hp a ha)).mpr haZ
  have hlt : I/b < Real.log (Z 1)-Real.log (Z a) := by linarith
  rw [div_lt_iff₀ hb] at hlt
  linarith

theorem flux_integral {Z F v : ℝ → ℝ} {l P : ℝ}
    (hz : ∀ r > 0, 0 < Z r) (hd : ∀ r > 0, HasDerivAt Z (v r) r)
    (hf : ∀ r > 0, F r = flux l r (Z r) (v r))
    (hel : ∀ r > 0, HasDerivAt F (-(r^2)*(v r)^2/(Z r)^3) r)
    (h0 : Tendsto (fun r => Z r*F r) (𝓝[>] 0) (𝓝 0))
    (hi : IntegrableOn (fun x => 8*l^2*x^2*v x^4) (Ioi 0))
    (hl : Tendsto (fun r => Z r*F r) atTop (𝓝 P)) :
    (∫ x in Ioi (0:ℝ), 8*l^2*x^2*v x^4) = P := by
  let g := fun r => if r = 0 then 0 else Z r*F r
  have hs : ContinuousWithinAt g (Ici 0) 0 := by
    rw [← Ioi_insert, continuousWithinAt_insert_self]
    change Tendsto g _ (𝓝 (g 0))
    simp only [g,ite_true]
    apply h0.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    simp [ne_of_gt (show 0 < x from hx)]
  have he := integral_Ioi_of_hasDerivAt_of_tendsto hs (fun x hx =>
    (flux_identity (hz x hx) (hd x hx) (hf x hx) (hel x hx)).congr_of_eventuallyEq
      ((eventually_gt_nhds (show 0 < x from hx)).mono fun y hy => ite_eq_right hy.ne')) hi
    (hl.congr' ((eventually_gt_atTop 0).mono fun x hx => (ite_eq_right hx.ne').symm))
  simpa [g] using he

structure Radial (Z : ℝ → ℝ) : Prop where
  center : Z 0 = 0
  mono : MonotoneOn Z (Ici 0)
  pos : ∀ x > 0, 0 < Z x
  norm : Tendsto Z atTop (𝓝 1)
  ac : ∀ a b : ℝ, 0 ≤ a → a < b → AbsolutelyContinuousOnInterval Z a b
  sixth : IntegrableOn (fun r => r^2*(2*Real.log (Z r))^6) (Ioi 0)
  quad : IntegrableOn (fun r => r^2*(deriv Z r)^2/(Z r)^2) (Ioi 0)
  fourth : IntegrableOn (fun r => r^2*(deriv Z r)^4) (Ioi 0)

def radialEnergy (G l : ℝ) (Z : ℝ → ℝ) :=
  2/G*(∫ r in Ioi (0:ℝ), r^2*(deriv Z r)^2/(Z r)^2) +
  8*l^2/G*(∫ r in Ioi (0:ℝ), r^2*(deriv Z r)^4)

def capacity (G l : ℝ) := sInf (radialEnergy G l '' {Z | Radial Z})

theorem radial_field_energy_transform {r z v G l : ℝ} (hz : 0 < z) :
    r^2/(2*G)*((2*v/z)^2+l^2*Real.exp (2*(2*Real.log z))*(2*v/z)^4) =
      2/G*(r^2*v^2/z^2)+8*l^2/G*(r^2*v^4) := by
  rw [show 2*(2*Real.log z) = (4:ℕ)*Real.log z by norm_num; ring,
    Real.exp_nat_mul,Real.exp_log hz]
  field_simp
  ring

theorem limit_of_el {Z F v : ℝ → ℝ} {l : ℝ}
    (hz : ∀ r > 0, 0 < Z r) (hv : ∀ r > 0, 0 ≤ v r)
    (hf : ∀ r > 0, F r = flux l r (Z r) (v r))
    (hel : ∀ r > 0, HasDerivAt F (-(r^2)*(v r)^2/(Z r)^3) r) :
    ∃ P : ℝ, Tendsto F atTop (𝓝 P) := by
  have hm : AntitoneOn F (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact fun x hx => (hel x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hel x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hp : 0 < x := interior_subset hx
      rw [(hel x hp).deriv,neg_mul,neg_div]
      have h := hz x hp
      exact neg_nonpos.mpr (by positivity)
  have ht (x : ℝ) : 0 < max 1 x := lt_of_lt_of_le one_pos (le_max_left _ _)
  have ha : Antitone (fun x => F (max 1 x)) :=
    fun a b hab => hm (ht a) (ht b) (max_le_max_left _ hab)
  have hb : BddBelow (range (fun x => F (max 1 x))) := by
    refine ⟨0,?_⟩
    rintro _ ⟨x,rfl⟩
    dsimp only
    rw [hf _ (ht x)]
    have h := hv _ (ht x)
    unfold flux
    positivity
  exact ⟨_,(tendsto_atTop_ciInf ha hb).congr' ((eventually_ge_atTop (1:ℝ)).mono
    fun x hx => congrArg F (max_eq_right hx))⟩
end
end SSZ.V31
