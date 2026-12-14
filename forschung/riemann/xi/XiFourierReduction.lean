import XiBilinear

/-!
1D Fourier reduction of the signed transverse Xi-integral `P(x, t)` via the
coordinate change `u = v + w`, `d = v - w` (Jacobian `1/2`, cancelling the factor `2` in `W x`):

  P(x, t) = ∫ d : ℝ, F x d * Real.cos (t * d)
  F x d   = ∫ u : ℝ, u * Real.sinh (x * u) * k ((u + d) / 2) * k ((u - d) / 2)

Also proves:
- exact integrability on `ℝ × ℝ` and for each slice `Fkernel x d`,
- `0 ≤ F x d` for `0 ≤ x`,
- evenness `F x (-d) = F x d` and oddness in `x`: `F (-x) d = -F x d`,
- `P x 0 = ∫ d, F x d` and `|P x t| ≤ ∫ d, F x d` for `0 ≤ x`.
-/

noncomputable section
namespace RHPhaseParity
open Complex Set Filter MeasureTheory
open scoped ComplexConjugate Topology ENNReal

/-- Integrand of the 1D Fourier kernel `F_x(d)`. -/
def Fkernel (x d u : ℝ) : ℝ :=
  u * Real.sinh (x * u) * k ((u + d) / 2) * k ((u - d) / 2)

/-- 1D Fourier profile `F_x(d)` in the difference variable `d = v - w`. -/
def F (x d : ℝ) : ℝ :=
  ∫ u : ℝ, Fkernel x d u

/-- Exact relation between `signedWeight x t` at `((u+d)/2, (u-d)/2)` and `Fkernel x d u`. -/
theorem signedWeight_uv_eq (x t d u : ℝ) :
    signedWeight x t ((u + d) / 2, (u - d) / 2) =
      2 * (Fkernel x d u * Real.cos (t * d)) := by
  unfold signedWeight W Fkernel
  have h1 : (u + d) / 2 + (u - d) / 2 = u := by ring
  have h2 : (u + d) / 2 - (u - d) / 2 = d := by ring
  rw [h1, h2]
  ring

/-- Nonnegativity of `Fkernel x d u` for `0 ≤ x`. -/
theorem Fkernel_nonneg {x : ℝ} (hx : 0 ≤ x) (d u : ℝ) : 0 ≤ Fkernel x d u := by
  unfold Fkernel
  apply mul_nonneg _ (k_pos _).le
  apply mul_nonneg _ (k_pos _).le
  rcases le_total 0 u with hu | hu
  · exact mul_nonneg hu (Real.sinh_nonneg_iff.mpr (mul_nonneg hx hu))
  · exact mul_nonneg_of_nonpos_of_nonpos hu
      (Real.sinh_nonpos_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hx hu))

/-- Nonnegativity of `F x d` for `0 ≤ x`. -/
theorem F_nonneg {x : ℝ} (hx : 0 ≤ x) (d : ℝ) : 0 ≤ F x d := by
  unfold F
  exact integral_nonneg (Fkernel_nonneg hx d)

/-- Evenness of `F x` in `d`: `F x (-d) = F x d`. -/
theorem F_even (x d : ℝ) : F x (-d) = F x d := by
  unfold F Fkernel
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  dsimp only
  have h1 : (u + -d) / 2 = (u - d) / 2 := by ring
  have h2 : (u - -d) / 2 = (u + d) / 2 := by ring
  rw [h1, h2]
  ring

/-- Oddness of `F` in `x`: `F (-x) d = -F x d`. -/
theorem F_neg_x (x d : ℝ) : F (-x) d = -F x d := by
  unfold F
  rw [← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  unfold Fkernel
  rw [neg_mul, Real.sinh_neg]
  ring

private def uvOfUD : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) where
  toFun := fun q => ((q.1 + q.2) / 2, (q.1 - q.2) / 2)
  invFun := fun p => (p.1 + p.2, p.1 - p.2)
  left_inv := fun q => by ext <;> simp <;> ring
  right_inv := fun p => by ext <;> simp
  measurable_toFun := by dsimp; fun_prop
  measurable_invFun := by dsimp; fun_prop

private theorem uvOfUD_measurePreserving :
    MeasurePreserving uvOfUD (volume : Measure (ℝ × ℝ)) ((2 : ℝ≥0∞) • (volume : Measure (ℝ × ℝ))) := by
  refine ⟨uvOfUD.measurable, ?_⟩
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply uvOfUD.measurable hs, Measure.smul_apply, smul_eq_mul]
  have hind_comp : Measurable (fun q : ℝ × ℝ => s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (uvOfUD q)) :=
    (measurable_const.indicator hs).comp uvOfUD.measurable
  have hL : (volume : Measure (ℝ × ℝ)) (uvOfUD ⁻¹' s) =
      ∫⁻ q : ℝ × ℝ, s.indicator 1 (uvOfUD q) := by
    rw [← lintegral_indicator_one (uvOfUD.measurable hs)]
    refine lintegral_congr fun q => ?_
    by_cases hq : uvOfUD q ∈ s <;> simp [hq]
  have hR : (2 : ℝ≥0∞) * (volume : Measure (ℝ × ℝ)) s =
      2 * ∫⁻ p : ℝ × ℝ, s.indicator 1 p := by
    rw [← lintegral_indicator_one hs]
  rw [hL, hR]
  have hprod : ∫⁻ q : ℝ × ℝ, s.indicator 1 (uvOfUD q) =
      ∫⁻ d : ℝ, ∫⁻ u : ℝ, s.indicator 1 ((u + d) / 2, (u - d) / 2) := by
    change (∫⁻ q : ℝ × ℝ, s.indicator 1 (uvOfUD q) ∂((volume : Measure ℝ).prod volume)) = _
    rw [lintegral_prod_symm _ hind_comp.aemeasurable]
    rfl
  rw [hprod]
  have hinner : ∀ d : ℝ,
      (∫⁻ u : ℝ, s.indicator 1 ((u + d) / 2, (u - d) / 2)) =
      2 * ∫⁻ v : ℝ, s.indicator 1 (v, v - d) := by
    intro d
    have hshift : (∫⁻ u : ℝ, s.indicator 1 ((u + d) / 2, (u - d) / 2)) =
        ∫⁻ u : ℝ, s.indicator 1 (u / 2, u / 2 - d) := by
      have := lintegral_add_right_eq_self (μ := volume) (fun u : ℝ => s.indicator 1 (u / 2, u / 2 - d)) d
      rw [← this]
      refine lintegral_congr fun u => ?_
      congr 2
      ring
    rw [hshift]
    let e : ℝ ≃ᵐ ℝ := (Homeomorph.smul (Units.mk0 (1 / 2 : ℝ) (by norm_num))).toMeasurableEquiv
    have heq : (fun u : ℝ => s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (u / 2, u / 2 - d)) =
        fun u : ℝ => s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (e u, e u - d) := by
      ext u
      simp [e, smul_eq_mul, div_eq_inv_mul]
    rw [heq]
    have hmap := Measure.map_addHaar_smul (volume : Measure ℝ) (by norm_num : (1 / 2 : ℝ) ≠ 0)
    have hme : Measure.map e (volume : Measure ℝ) = (2 : ℝ≥0∞) • (volume : Measure ℝ) := by
      have he_fun : (e : ℝ → ℝ) = fun x : ℝ => (1 / 2 : ℝ) • x := by
        ext x
        simp [e, smul_eq_mul]
      rw [he_fun, hmap]
      congr 1
      simp only [Module.finrank_self, pow_one, one_div, inv_inv, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hl := lintegral_map_equiv (μ := (volume : Measure ℝ))
      (fun v : ℝ => s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (v, v - d)) e
    rw [← hl, hme, lintegral_smul_measure]
    simp
  have hm_sub : Measurable (fun p : ℝ × ℝ => s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (p.1, p.1 - p.2)) :=
    (measurable_const.indicator hs).comp (by fun_prop)
  simp_rw [hinner, lintegral_const_mul' (2 : ℝ≥0∞) _ (by simp)]
  congr 1
  change (∫⁻ d : ℝ, ∫⁻ v : ℝ, s.indicator 1 (v, v - d)) =
      ∫⁻ p : ℝ × ℝ, s.indicator 1 p ∂((volume : Measure ℝ).prod volume)
  rw [← lintegral_prod_symm _ hm_sub.aemeasurable]
  have hsub : (∫⁻ p : ℝ × ℝ, s.indicator 1 (p.1, p.1 - p.2) ∂((volume : Measure ℝ).prod volume)) =
      ∫⁻ v : ℝ, ∫⁻ w : ℝ, s.indicator 1 (v, w) := by
    rw [lintegral_prod _ hm_sub.aemeasurable]
    refine lintegral_congr fun v => ?_
    exact lintegral_sub_left_eq_self (fun w => s.indicator 1 (v, w)) v
  rw [hsub]
  exact (lintegral_prod _ (measurable_const.indicator hs).aemeasurable).symm

/-- Integrability of the transformed 2D integrand `(u, d) ↦ Fkernel x d u * cos(t * d)`. -/
theorem Fkernel_cos_prod_integrable (x t : ℝ) :
    Integrable (fun p : ℝ × ℝ => Fkernel x p.2 p.1 * Real.cos (t * p.2)) := by
  have hint : Integrable (fun q : ℝ × ℝ => signedWeight x t (uvOfUD q)) :=
    (uvOfUD_measurePreserving.integrable_comp_emb uvOfUD.measurableEmbedding).mpr
      ((signed_int x t).smul_measure (by norm_num : (2 : ℝ≥0∞) ≠ ⊤))
  have heq : (fun q : ℝ × ℝ => Fkernel x q.2 q.1 * Real.cos (t * q.2)) =
      fun q : ℝ × ℝ => (1 / 2 : ℝ) * signedWeight x t (uvOfUD q) := by
    ext q
    change Fkernel x q.2 q.1 * Real.cos (t * q.2) =
      (1 / 2 : ℝ) * signedWeight x t ((q.1 + q.2) / 2, (q.1 - q.2) / 2)
    rw [signedWeight_uv_eq]
    ring
  rw [heq]
  exact hint.const_mul (1 / 2)

/-- Exact 1D Fourier integral representation `P(x, t) = ∫ d, F x d * cos (t * d)`. -/
theorem P_eq_integral_F_cos (x t : ℝ) :
    P x t = ∫ d : ℝ, F x d * Real.cos (t * d) := by
  have hint := Fkernel_cos_prod_integrable x t
  have h2d : P x t = ∫ q : ℝ × ℝ, Fkernel x q.2 q.1 * Real.cos (t * q.2) := by
    have hcomp := uvOfUD_measurePreserving.integral_comp' (g := signedWeight x t)
    simp only [integral_smul_measure, ENNReal.toReal_ofNat, smul_eq_mul] at hcomp
    rw [P_signed]
    have hdiv : ∫ p : ℝ × ℝ, signedWeight x t p =
        ∫ q : ℝ × ℝ, (1 / 2 : ℝ) * signedWeight x t (uvOfUD q) := by
      rw [integral_const_mul, hcomp]
      ring
    rw [hdiv]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    change (1 / 2 : ℝ) * signedWeight x t ((q.1 + q.2) / 2, (q.1 - q.2) / 2) =
      Fkernel x q.2 q.1 * Real.cos (t * q.2)
    rw [signedWeight_uv_eq]
    ring
  rw [h2d]
  change (∫ q : ℝ × ℝ, Fkernel x q.2 q.1 * Real.cos (t * q.2) ∂((volume : Measure ℝ).prod volume)) = _
  rw [integral_prod_symm _ hint]
  refine integral_congr_ae (Filter.Eventually.of_forall fun d => ?_)
  unfold F
  simp_rw [mul_comm (Fkernel x d _) (Real.cos (t * d))]
  rw [integral_const_mul, mul_comm]

/-- At `t = 0`, `P x 0 = ∫ d, F x d`. -/
theorem P_zero_eq_integral_F (x : ℝ) :
    P x 0 = ∫ d : ℝ, F x d := by
  simpa using P_eq_integral_F_cos x 0

/-- For `0 ≤ x`, `|P x t| ≤ ∫ d, F x d`. -/
theorem P_abs_le_integral_F {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    |P x t| ≤ ∫ d : ℝ, F x d := by
  rw [← P_zero_eq_integral_F x]
  exact P_abs_bound hx t

end RHPhaseParity

#print axioms RHPhaseParity.signedWeight_uv_eq
#print axioms RHPhaseParity.Fkernel_nonneg
#print axioms RHPhaseParity.F_nonneg
#print axioms RHPhaseParity.F_even
#print axioms RHPhaseParity.F_neg_x
#print axioms RHPhaseParity.Fkernel_cos_prod_integrable
#print axioms RHPhaseParity.P_eq_integral_F_cos
#print axioms RHPhaseParity.P_zero_eq_integral_F
#print axioms RHPhaseParity.P_abs_le_integral_F
