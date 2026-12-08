import Mathlib
import ReferenceQuantumWalk

open Real Complex Matrix Filter Topology
open scoped Matrix

namespace InnerSegmentation

/-! # Finite Traversal Clock, Exact Fixed-Velocity Formula, and Quantum-Walk Bloch Trinity

Using the archived homogeneous reference quantum walk `ReferenceQuantumWalk.coin`,
we define the physical Fourier step operator
  `U_phys θ q = diag(e^{-iq}, e^{+iq}) * coin(θ)`
(matching `ReferenceQuantumWalk.transport` where component 0 shifts right and component 1
shifts left) and the positive quasienergy branch
  `eps θ q = arccos (cos θ * cos q)`.

For `0 < θ < π / 2` and **all** `q : ℝ`, we prove (using real `HasDerivAt`, zero `sorry`,
and only standard axioms):
1. **Exact group velocity:** `∂ω/∂k = c * β_g` with `β_g = cos θ * sin q / sin ε`,
   and `|β_g| ≤ cos θ < 1`.
2. **Exact SR comparison rate:** `D_SR = √(1 - β_g²) = sin θ / sin ε > 0`.
3. **Internal mass-gap clock rate:** `D_gap = ∂ω/∂α|_k = sin θ * cos q / sin ε`.
4. **Central clock ratio theorem:** `D_gap = D_SR * cos q`, continuum limit `→ 1` as `q → 0`,
   non-asymptotic Taylor bounds `1 - q²/2 ≤ D_gap / D_SR ≤ 1 - q²/2 + q⁴/24`, and the
   6th-order secant-density inversion identity (`1 + q²/2 + 5q⁴/24 + 61q⁶/720`).
5. **Exact closed-form fixed-velocity law:**
   `sin q = (β_g / √(1 - β_g²)) * tan θ`, hence for `cos q ≥ 0`:
   `D_gap / D_SR = √(1 - (β_g² / (1 - β_g²)) * tan² θ)`.
6. **Legendre-envelope theorem (co-moving wavepacket clock):** Holding `v_g` fixed along a
   differentiable curve `k(α)`, the derivative of the co-moving phase rate
   `ω(α, k(α)) - k(α) * v_g` with respect to `α` still equals `D_gap` identically.
7. **Exact finite-step eigenstate & Bloch-vector trinity:** Constructing the explicit
   eigenstate `v_+(θ, q)` of `U_phys θ q` with eigenvalue `e^{-iε}`, we prove at **finite**
   lattice step `τ > 0`:
   - `⟨σ_z⟩ = J / S = β_g` (exact current = group velocity),
   - `D_Strom = √(S² - J²) / S = D_SR` (zero lattice deviation!),
   - `⟨σ_x⟩ = D_gap = D_SR * cos q`,
   - `⟨σ_y⟩ = D_SR * sin q`,
   - `⟨σ_x⟩² + ⟨σ_y⟩² = D_SR² = D_Strom²`.
-/

/-- Positive quasienergy branch `ε(θ, q) = arccos(cos θ * cos q)`. -/
noncomputable def eps (θ q : ℝ) : ℝ := Real.arccos (Real.cos θ * Real.cos q)

/-- Physical frequency `ω(τ, c, α, k) = ε(α τ, c τ k) / τ`. -/
noncomputable def omega (τ c α k : ℝ) : ℝ := eps (α * τ) (c * τ * k) / τ

/-- Dimensionless group velocity `β_g = cos θ * sin q / sin ε`. -/
noncomputable def betaG (θ q : ℝ) : ℝ := Real.cos θ * Real.sin q / Real.sin (eps θ q)

/-- SR comparison clock rate at the walk's group velocity: `D_SR = √(1 - β_g²)`. -/
noncomputable def dSR (θ q : ℝ) : ℝ := √(1 - (betaG θ q) ^ 2)

/-- Internal mass-gap frequency response: `D_gap = sin θ * cos q / sin ε`. -/
noncomputable def dGap (θ q : ℝ) : ℝ := Real.sin θ * Real.cos q / Real.sin (eps θ q)

/-- For `0 < θ < π / 2`, `|cos θ * cos q| < 1` unconditionally for all `q : ℝ`. -/
lemma abs_cos_mul_cos_lt_one {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (q : ℝ) :
    |Real.cos θ * Real.cos q| < 1 := by
  have hc_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hs_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hc_lt : Real.cos θ < 1 := by
    have hsq := Real.sin_sq_add_cos_sq θ
    nlinarith
  calc
    |Real.cos θ * Real.cos q| = Real.cos θ * |Real.cos q| := by
      rw [abs_mul, abs_of_pos hc_pos]
    _ ≤ Real.cos θ * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one q) hc_pos.le
    _ < 1 := by linarith

lemma cos_eps {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (q : ℝ) :
    Real.cos (eps θ q) = Real.cos θ * Real.cos q := by
  have hb := abs_lt.mp (abs_cos_mul_cos_lt_one h0 h1 q)
  exact Real.cos_arccos hb.1.le hb.2.le

lemma sin_eps_eq_sqrt (θ q : ℝ) :
    Real.sin (eps θ q) = √(1 - (Real.cos θ * Real.cos q) ^ 2) :=
  Real.sin_arccos (Real.cos θ * Real.cos q)

lemma one_sub_cos_mul_cos_sq_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (q : ℝ) :
    0 < 1 - (Real.cos θ * Real.cos q) ^ 2 := by
  have hb := abs_lt.mp (abs_cos_mul_cos_lt_one h0 h1 q)
  nlinarith

lemma sin_eps_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (q : ℝ) :
    0 < Real.sin (eps θ q) := by
  rw [sin_eps_eq_sqrt]
  exact Real.sqrt_pos.mpr (one_sub_cos_mul_cos_sq_pos h0 h1 q)

lemma sin_eps_sq {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (q : ℝ) :
    Real.sin (eps θ q) ^ 2 = 1 - (Real.cos θ * Real.cos q) ^ 2 := by
  rw [sin_eps_eq_sqrt, Real.sq_sqrt (one_sub_cos_mul_cos_sq_pos h0 h1 q).le]

lemma sin_eps_sq_sub_beta_num {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (q : ℝ) :
    Real.sin (eps θ q) ^ 2 - (Real.cos θ * Real.sin q) ^ 2 = Real.sin θ ^ 2 := by
  rw [sin_eps_sq h0 h1 q]
  have hq := Real.sin_sq_add_cos_sq q
  have ht := Real.sin_sq_add_cos_sq θ
  nlinarith

/-- Exact derivative `∂ε/∂q = β_g`. -/
theorem hasDerivAt_eps_q {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (q : ℝ) :
    HasDerivAt (fun x => eps θ x) (betaG θ q) q := by
  have hb := abs_lt.mp (abs_cos_mul_cos_lt_one h0 h1 q)
  have hinner : HasDerivAt (fun x => Real.cos θ * Real.cos x) (Real.cos θ * (-Real.sin q)) q :=
    (Real.hasDerivAt_cos q).const_mul (Real.cos θ)
  have hcomp : HasDerivAt (fun x => eps θ x)
      (-(1 / √(1 - (Real.cos θ * Real.cos q) ^ 2)) * (Real.cos θ * (-Real.sin q))) q :=
    (Real.hasDerivAt_arccos hb.1.ne' hb.2.ne).comp q hinner
  convert hcomp using 1
  unfold betaG
  rw [sin_eps_eq_sqrt]
  ring

/-- Exact physical group velocity `∂ω/∂k = c * β_g`. -/
theorem hasDerivAt_omega_k {τ c α k : ℝ} (hτ : 0 < τ)
    (h0 : 0 < α * τ) (h1 : α * τ < Real.pi / 2) :
    HasDerivAt (fun k' => omega τ c α k') (c * betaG (α * τ) (c * τ * k)) k := by
  have hlin : HasDerivAt (fun k' : ℝ => c * τ * k') (c * τ) k := by
    simpa only [mul_one] using (hasDerivAt_id' k).const_mul (c * τ)
  have hcomp : HasDerivAt (fun k' : ℝ => eps (α * τ) (c * τ * k'))
      (betaG (α * τ) (c * τ * k) * (c * τ)) k :=
    (hasDerivAt_eps_q h0 h1 (c * τ * k)).comp k hlin
  have hdiv : HasDerivAt (fun k' : ℝ => omega τ c α k')
      (betaG (α * τ) (c * τ * k) * (c * τ) / τ) k := hcomp.div_const τ
  convert hdiv using 1
  field_simp [hτ.ne']

/-- Exact SR comparison clock rate `D_SR = √(1 - β_g²) = sin θ / sin ε`. -/
theorem dSR_eq_sin_div_sin {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (q : ℝ) :
    dSR θ q = Real.sin θ / Real.sin (eps θ q) := by
  unfold dSR betaG
  have hse : 0 < Real.sin (eps θ q) := sin_eps_pos h0 h1 q
  have hst : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hinside : 1 - (Real.cos θ * Real.sin q / Real.sin (eps θ q)) ^ 2 =
      (Real.sin θ / Real.sin (eps θ q)) ^ 2 := by
    have hsub := sin_eps_sq_sub_beta_num h0 h1 q
    field_simp [hse.ne']
    linarith
  rw [hinside, Real.sqrt_sq (div_nonneg hst.le hse.le)]

lemma dSR_pos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (q : ℝ) : 0 < dSR θ q := by
  rw [dSR_eq_sin_div_sin h0 h1 q]
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)) (sin_eps_pos h0 h1 q)

/-- Exact derivative `∂ε/∂θ = D_gap`. -/
theorem hasDerivAt_eps_theta {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (q : ℝ) :
    HasDerivAt (fun t => eps t q) (dGap θ q) θ := by
  have hb := abs_lt.mp (abs_cos_mul_cos_lt_one h0 h1 q)
  have hinner : HasDerivAt (fun t => Real.cos t * Real.cos q) (-Real.sin θ * Real.cos q) θ :=
    (Real.hasDerivAt_cos θ).mul_const (Real.cos q)
  have hcomp : HasDerivAt (fun t => eps t q)
      (-(1 / √(1 - (Real.cos θ * Real.cos q) ^ 2)) * (-Real.sin θ * Real.cos q)) θ :=
    (Real.hasDerivAt_arccos hb.1.ne' hb.2.ne).comp θ hinner
  convert hcomp using 1
  unfold dGap
  rw [sin_eps_eq_sqrt]
  ring

/-- Exact internal frequency response `∂ω/∂α|_k = D_gap`. -/
theorem hasDerivAt_omega_alpha {τ c α k : ℝ} (hτ : 0 < τ)
    (h0 : 0 < α * τ) (h1 : α * τ < Real.pi / 2) :
    HasDerivAt (fun α' => omega τ c α' k) (dGap (α * τ) (c * τ * k)) α := by
  have hlin : HasDerivAt (fun α' : ℝ => α' * τ) τ α := by
    simpa only [one_mul] using (hasDerivAt_id' α).mul_const τ
  have hcomp : HasDerivAt (fun α' : ℝ => eps (α' * τ) (c * τ * k))
      (dGap (α * τ) (c * τ * k) * τ) α := by
    simpa only [Function.comp_def] using
      (hasDerivAt_eps_theta h0 h1 (c * τ * k)).comp α hlin
  have hdiv : HasDerivAt (fun α' : ℝ => omega τ c α' k)
      (dGap (α * τ) (c * τ * k) * τ / τ) α := hcomp.div_const τ
  convert hdiv using 1
  field_simp [hτ.ne']

/-- **Central Finite Traversal Clock Theorem:** `D_gap = D_SR * cos q` and `D_gap / D_SR = cos q`. -/
theorem dGap_eq_dSR_mul_cos {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (q : ℝ) :
    dGap θ q = dSR θ q * Real.cos q := by
  rw [dSR_eq_sin_div_sin h0 h1 q]
  unfold dGap
  ring

theorem dGap_div_dSR {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (q : ℝ) :
    dGap θ q / dSR θ q = Real.cos q := by
  rw [dGap_eq_dSR_mul_cos h0 h1 q]
  have hd : dSR θ q ≠ 0 := (dSR_pos h0 h1 q).ne'
  field_simp [hd]

/-- Continuum limit `q → 0`: `D_gap / D_SR → 1`. -/
theorem dGap_continuum_limit {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    Tendsto (fun q => dGap θ q / dSR θ q) (𝓝 0) (𝓝 1) := by
  have heq : (fun q => dGap θ q / dSR θ q) = Real.cos := funext (dGap_div_dSR h0 h1)
  rw [heq]
  have hcont : ContinuousAt Real.cos 0 := Real.continuous_cos.continuousAt
  simpa only [Real.cos_zero] using hcont.tendsto

/-- Effective segmentation density ratio `N_walk / N_SR = 1 / cos q` under `N = N_0 / D`. -/
theorem walk_density_ratio {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) {q : ℝ}
    (hcq : Real.cos q ≠ 0) :
    (1 / dGap θ q) / (1 / dSR θ q) = 1 / Real.cos q := by
  rw [dGap_eq_dSR_mul_cos h0 h1 q]
  have hd : dSR θ q ≠ 0 := (dSR_pos h0 h1 q).ne'
  field_simp [hd, hcq]

/-- Exact 6th-order Euler-number polynomial inversion for `cos q` and `sec q = 1 / cos q`:
`(1 - q²/2 + q⁴/24 - q⁶/720) * (1 + q²/2 + 5q⁴/24 + 61q⁶/720) = 1 + O(q⁸)`. -/
theorem secant_taylor_sixth_order (q : ℝ) :
    (1 - q ^ 2 / 2 + q ^ 4 / 24 - q ^ 6 / 720) *
      (1 + q ^ 2 / 2 + 5 * q ^ 4 / 24 + 61 * q ^ 6 / 720) =
    1 - 11 * q ^ 8 / 320 + 7 * q ^ 10 / 2160 - 61 * q ^ 12 / 518400 := by
  ring

/-- Non-asymptotic Taylor bounds `1 - q²/2 ≤ D_gap / D_SR ≤ 1 - q²/2 + q⁴/24` for all `q : ℝ`. -/
theorem dGap_ratio_taylor_bounds {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (q : ℝ) :
    1 - q ^ 2 / 2 ≤ dGap θ q / dSR θ q ∧
    dGap θ q / dSR θ q ≤ 1 - q ^ 2 / 2 + q ^ 4 / 24 := by
  rw [dGap_div_dSR h0 h1 q]
  have h_nonneg : ∀ x : ℝ, 0 ≤ x →
      1 - x ^ 2 / 2 ≤ Real.cos x ∧ Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
    intro x hx
    have h0mem : (0 : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr le_rfl
    have h1_mono : MonotoneOn (fun t : ℝ => t - Real.sin t) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · fun_prop
      · intro t _
        have hd : HasDerivAt (fun u : ℝ => u - Real.sin u) (1 - Real.cos t) t :=
          (hasDerivAt_id' t).sub (Real.hasDerivAt_sin t)
        rw [hd.deriv]
        linarith [Real.cos_le_one t]
    have hs1 : ∀ t ≥ 0, Real.sin t ≤ t := by
      intro t ht
      have h := h1_mono h0mem (Set.mem_Ici.mpr ht) ht
      simp only [Real.sin_zero, sub_zero] at h
      linarith
    have h2_mono : MonotoneOn (fun t : ℝ => Real.cos t - (1 - t ^ 2 / 2)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · fun_prop
      · intro t ht
        have ht0 : 0 ≤ t := by rw [interior_Ici] at ht; exact le_of_lt ht
        have d2 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2) (0 - (2 * t ^ 1) / 2) t :=
          (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)
        have hd : HasDerivAt (fun u : ℝ => Real.cos u - (1 - u ^ 2 / 2))
            (-Real.sin t - (0 - (2 * t ^ 1) / 2)) t :=
          (Real.hasDerivAt_cos t).sub d2
        rw [hd.deriv]
        linarith [hs1 t ht0]
    have hc2 : ∀ t ≥ 0, 1 - t ^ 2 / 2 ≤ Real.cos t := by
      intro t ht
      have h := h2_mono h0mem (Set.mem_Ici.mpr ht) ht
      simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, sub_zero, sub_self] at h
      linarith
    have h3_mono : MonotoneOn (fun t : ℝ => Real.sin t - (t - t ^ 3 / 6)) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · fun_prop
      · intro t ht
        have ht0 : 0 ≤ t := by rw [interior_Ici] at ht; exact le_of_lt ht
        have d2 : HasDerivAt (fun u : ℝ => u - u ^ 3 / 6) (1 - (3 * t ^ 2) / 6) t :=
          (hasDerivAt_id' t).sub ((hasDerivAt_pow 3 t).div_const 6)
        have hd : HasDerivAt (fun u : ℝ => Real.sin u - (u - u ^ 3 / 6))
            (Real.cos t - (1 - (3 * t ^ 2) / 6)) t :=
          (Real.hasDerivAt_sin t).sub d2
        rw [hd.deriv]
        linarith [hc2 t ht0]
    have hs3 : ∀ t ≥ 0, t - t ^ 3 / 6 ≤ Real.sin t := by
      intro t ht
      have h := h3_mono h0mem (Set.mem_Ici.mpr ht) ht
      simp only [Real.sin_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, sub_zero] at h
      linarith
    have h4_mono : MonotoneOn (fun t : ℝ => (1 - t ^ 2 / 2 + t ^ 4 / 24) - Real.cos t) (Set.Ici 0) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
      · fun_prop
      · fun_prop
      · intro t ht
        have ht0 : 0 ≤ t := by rw [interior_Ici] at ht; exact le_of_lt ht
        have d1 : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24)
            ((0 - (2 * t ^ 1) / 2) + (4 * t ^ 3) / 24) t :=
          ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_pow 2 t).div_const 2)).add
            ((hasDerivAt_pow 4 t).div_const 24)
        have hd : HasDerivAt (fun u : ℝ => (1 - u ^ 2 / 2 + u ^ 4 / 24) - Real.cos u)
            (((0 - (2 * t ^ 1) / 2) + (4 * t ^ 3) / 24) - (-Real.sin t)) t :=
          d1.sub (Real.hasDerivAt_cos t)
        rw [hd.deriv]
        linarith [hs3 t ht0]
    have hc4 : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
      have h := h4_mono h0mem (Set.mem_Ici.mpr hx) hx
      simp only [Real.cos_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        zero_div, sub_zero, add_zero, sub_self] at h
      linarith
    exact ⟨hc2 x hx, hc4⟩
  rcases le_total 0 q with hq | hq
  · exact h_nonneg q hq
  · have h := h_nonneg (-q) (neg_nonneg.mpr hq)
    rw [Real.cos_neg] at h
    have h2 : (-q) ^ 2 = q ^ 2 := by ring
    have h4 : (-q) ^ 4 = q ^ 4 := by ring
    rw [h2, h4] at h
    exact h

/-- **Exact fixed-velocity relation:** `sin q = (β_g / √(1 - β_g²)) * tan θ`, `|β_g| ≤ cos θ`,
and for `cos q ≥ 0`, `D_gap / D_SR = √(1 - (β_g² / (1 - β_g²)) * tan² θ)`. -/
theorem dGap_fixed_velocity {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (q : ℝ) :
    Real.sin q = (betaG θ q / dSR θ q) * Real.tan θ ∧
    |betaG θ q| ≤ Real.cos θ ∧
    (0 ≤ Real.cos q →
      dGap θ q / dSR θ q = √(1 - (betaG θ q / dSR θ q) ^ 2 * Real.tan θ ^ 2)) := by
  have hse : 0 < Real.sin (eps θ q) := sin_eps_pos h0 h1 q
  have hst : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hct : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsinq : Real.sin q = (betaG θ q / dSR θ q) * Real.tan θ := by
    rw [dSR_eq_sin_div_sin h0 h1 q, Real.tan_eq_sin_div_cos]
    unfold betaG
    field_simp [hse.ne', hst.ne', hct.ne']
  have hbound : |betaG θ q| ≤ Real.cos θ := by
    unfold betaG
    rw [abs_div, abs_mul, abs_of_pos hct, abs_of_pos hse, div_le_iff₀ hse]
    have hsq_le : (Real.cos θ * |Real.sin q|) ^ 2 ≤ (Real.cos θ * Real.sin (eps θ q)) ^ 2 := by
      have h1' : (Real.sin (eps θ q)) ^ 2 - (Real.sin q) ^ 2 =
          (Real.sin θ) ^ 2 * (Real.cos q) ^ 2 := by
        rw [sin_eps_sq h0 h1 q]
        have hq := Real.sin_sq_add_cos_sq q
        have ht := Real.sin_sq_add_cos_sq θ
        nlinarith
      have hdiff : 0 ≤ Real.sin (eps θ q) ^ 2 - Real.sin q ^ 2 := by rw [h1']; positivity
      rw [mul_pow, mul_pow, sq_abs]
      nlinarith [sq_nonneg (Real.cos θ)]
    have hlhs : 0 ≤ Real.cos θ * |Real.sin q| := mul_nonneg hct.le (abs_nonneg _)
    have hrhs : 0 ≤ Real.cos θ * Real.sin (eps θ q) := mul_nonneg hct.le hse.le
    nlinarith
  refine ⟨hsinq, hbound, ?_⟩
  intro hcq
  rw [dGap_div_dSR h0 h1 q]
  have hcos_sq : 1 - (betaG θ q / dSR θ q) ^ 2 * Real.tan θ ^ 2 = Real.cos q ^ 2 := by
    have hsq := Real.sin_sq_add_cos_sq q
    have hsinq_sq : (betaG θ q / dSR θ q) ^ 2 * Real.tan θ ^ 2 = Real.sin q ^ 2 := by
      rw [← mul_pow, ← hsinq]
    linarith
  rw [hcos_sq, Real.sqrt_sq hcq]

/-- **Legendre-Envelope Theorem (co-moving wavepacket clock):** If momentum `k(α)` varies
differentiably with mass parameter `α` so that the group velocity stays fixed at `v_g`,
then the co-moving phase rate `Ω(α) = ω(α, k(α)) - k(α) * v_g` still differentiates to `D_gap`. -/
theorem legendre_envelope_fixed_vg {τ c α v_g : ℝ} {k : ℝ → ℝ} {dk : ℝ}
    (hτ : 0 < τ) (h0 : 0 < α * τ) (h1 : α * τ < Real.pi / 2)
    (hk : HasDerivAt k dk α)
    (hvg : c * betaG (α * τ) (c * τ * k α) = v_g) :
    HasDerivAt (fun α' => omega τ c α' (k α') - k α' * v_g)
      (dGap (α * τ) (c * τ * k α)) α := by
  have hb := abs_lt.mp (abs_cos_mul_cos_lt_one h0 h1 (c * τ * k α))
  have hcos_a : HasDerivAt (fun α' : ℝ => Real.cos (α' * τ)) (-Real.sin (α * τ) * τ) α := by
    have hlin : HasDerivAt (fun α' : ℝ => α' * τ) τ α := by
      simpa only [one_mul] using (hasDerivAt_id' α).mul_const τ
    exact (Real.hasDerivAt_cos (α * τ)).comp α hlin
  have hcos_k : HasDerivAt (fun α' : ℝ => Real.cos (c * τ * k α'))
      (-Real.sin (c * τ * k α) * (c * τ * dk)) α := by
    have hlin : HasDerivAt (fun α' : ℝ => c * τ * k α') (c * τ * dk) α := hk.const_mul (c * τ)
    exact (Real.hasDerivAt_cos (c * τ * k α)).comp α hlin
  have hprod : HasDerivAt (fun α' : ℝ => Real.cos (α' * τ) * Real.cos (c * τ * k α'))
      ((-Real.sin (α * τ) * τ) * Real.cos (c * τ * k α) +
        Real.cos (α * τ) * (-Real.sin (c * τ * k α) * (c * τ * dk))) α :=
    hcos_a.mul hcos_k
  have heps : HasDerivAt (fun α' : ℝ => eps (α' * τ) (c * τ * k α'))
      (-(1 / √(1 - (Real.cos (α * τ) * Real.cos (c * τ * k α)) ^ 2)) *
        ((-Real.sin (α * τ) * τ) * Real.cos (c * τ * k α) +
         Real.cos (α * τ) * (-Real.sin (c * τ * k α) * (c * τ * dk)))) α :=
    (Real.hasDerivAt_arccos hb.1.ne' hb.2.ne).comp α hprod
  have hom : HasDerivAt (fun α' : ℝ => omega τ c α' (k α'))
      ((-(1 / √(1 - (Real.cos (α * τ) * Real.cos (c * τ * k α)) ^ 2)) *
        ((-Real.sin (α * τ) * τ) * Real.cos (c * τ * k α) +
         Real.cos (α * τ) * (-Real.sin (c * τ * k α) * (c * τ * dk)))) / τ) α :=
    heps.div_const τ
  have hsub := hom.sub (hk.mul_const v_g)
  convert hsub using 1
  rw [← hvg]
  unfold dGap betaG
  rw [sin_eps_eq_sqrt]
  have hsne : √(1 - (Real.cos (α * τ) * Real.cos (c * τ * k α)) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (one_sub_cos_mul_cos_sq_pos h0 h1 (c * τ * k α))).ne'
  field_simp [hτ.ne', hsne]
  ring

/-! ### Exact Finite-Step Quantum-Walk Eigenstate and Bloch-Vector Trinity -/

/-- Physical Fourier step operator `U_phys θ q = diag(e^{-iq}, e^{+iq}) * ReferenceQuantumWalk.coin θ`,
matching `ReferenceQuantumWalk.transport` (right-moving component 0, left-moving component 1). -/
noncomputable def U_phys (θ q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.exp (-Complex.I * q), Complex.exp (Complex.I * q)] *
    ReferenceQuantumWalk.coin θ

/-- Explicit unnormalized positive-quasienergy eigenstate of `U_phys θ q` for eigenvalue `e^{-iε}`. -/
noncomputable def vPlus (θ q : ℝ) : Fin 2 → ℂ :=
  ![Complex.I * Complex.exp (-Complex.I * q) * (Real.sin θ : ℂ),
    Complex.exp (-Complex.I * q) * (Real.cos θ : ℂ) - Complex.exp (-Complex.I * eps θ q)]

private lemma exp_neg_I_mul_cos_add (x : ℝ) :
    Complex.exp (-Complex.I * x) = (Real.cos x : ℂ) - Complex.I * (Real.sin x : ℂ) := by
  rw [show (-Complex.I * (x : ℂ)) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  rw [Complex.exp_mul_I]
  simp [sub_eq_add_neg, mul_comm]

private lemma exp_pos_I_mul_cos_add (x : ℝ) :
    Complex.exp (Complex.I * x) = (Real.cos x : ℂ) + Complex.I * (Real.sin x : ℂ) := by
  rw [show (Complex.I * (x : ℂ)) = (x : ℂ) * Complex.I by ring]
  rw [Complex.exp_mul_I]
  simp [mul_comm]

/-- `vPlus θ q` is an **exact** eigenstate of `U_phys θ q` with eigenvalue `e^{-i ε(θ, q)}`. -/
theorem walk_eigenstate_eq {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (q : ℝ) :
    (U_phys θ q).mulVec (vPlus θ q) =
      Complex.exp (-Complex.I * eps θ q) • vPlus θ q := by
  have hc : Real.cos (eps θ q) = Real.cos θ * Real.cos q := cos_eps h0 h1 q
  have htrig_q : (Real.cos q : ℂ) ^ 2 + (Real.sin q : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq q
  have htrig_t : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have htrig_e : (Real.cos (eps θ q) : ℂ) ^ 2 + (Real.sin (eps θ q) : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq (eps θ q)
  have hcC : (Real.cos (eps θ q) : ℂ) = (Real.cos θ : ℂ) * (Real.cos q : ℂ) := by
    exact_mod_cast hc
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  ext i
  fin_cases i
  · simp [U_phys, vPlus, ReferenceQuantumWalk.coin, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal]
    ring
  · simp [U_phys, vPlus, ReferenceQuantumWalk.coin, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.diagonal]
    simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
    set ep : ℂ := Complex.exp (Complex.I * q)
    set em : ℂ := Complex.exp (-(Complex.I * q))
    set lam : ℂ := Complex.exp (-(Complex.I * eps θ q))
    have hprod : ep * em = 1 := by
      dsimp [ep, em]
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hsum_q : ep + em = 2 * (Real.cos q : ℂ) := by
      dsimp [ep, em]
      rw [show -(Complex.I * (q : ℂ)) = -Complex.I * (q : ℂ) by ring,
          exp_pos_I_mul_cos_add, exp_neg_I_mul_cos_add]
      ring
    have hquad : lam ^ 2 + 1 = 2 * (Real.cos θ : ℂ) * (Real.cos q : ℂ) * lam := by
      dsimp [lam]
      rw [show -(Complex.I * (eps θ q : ℂ)) = -Complex.I * (eps θ q : ℂ) by ring,
          exp_neg_I_mul_cos_add]
      linear_combination (Real.sin (eps θ q) : ℂ) ^ 2 * hI - htrig_e +
        2 * ((Real.cos (eps θ q) : ℂ) - Complex.I * (Real.sin (eps θ q) : ℂ)) * hcC
    have hstep :
        ep * (-(Complex.I * (Real.sin θ : ℂ))) * (Complex.I * em * (Real.sin θ : ℂ)) +
          ep * (Real.cos θ : ℂ) * (em * (Real.cos θ : ℂ) - lam) -
        lam * (em * (Real.cos θ : ℂ) - lam) =
        (-(Complex.I ^ 2) * (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2) * (ep * em) -
          (Real.cos θ : ℂ) * (ep + em) * lam + lam ^ 2 := by
      ring
    have hzero :
        (-(Complex.I ^ 2) * (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2) * (ep * em) -
          (Real.cos θ : ℂ) * (ep + em) * lam + lam ^ 2 = 0 := by
      rw [hI, hprod, hsum_q]
      linear_combination htrig_t + hquad
    linear_combination hstep + hzero

/-- **Bloch-Vector Trinity Theorem for the finite-step quantum walk:**
On the exact eigenstate `vPlus θ q` of `U_phys θ q`, at arbitrary finite lattice step:
- `S = ρ₊ + ρ₋ > 0` unconditionally for `0 < θ < π / 2`,
- `⟨σ_z⟩ = J / S = β_g` (chiral current ratio equals exact lattice group velocity),
- `D_Strom = √(S² - J²) / S = D_SR` (zero lattice deviation!),
- `⟨σ_x⟩ = 2 Re(v₀* v₁) / S = D_gap = D_SR * cos q`,
- `⟨σ_y⟩ = 2 Im(v₀* v₁) / S = D_SR * sin q`,
- `⟨σ_x⟩² + ⟨σ_y⟩² = D_SR² = D_Strom²`. -/
theorem walk_eigenstate_bloch_trinity {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (q : ℝ) :
    let v := vPlus θ q
    let ρp := Complex.normSq (v 0)
    let ρm := Complex.normSq (v 1)
    let S := ρp + ρm
    let J := ρp - ρm
    let sx := 2 * (starRingEnd ℂ (v 0) * v 1).re / S
    let sy := 2 * (starRingEnd ℂ (v 0) * v 1).im / S
    0 < S ∧
    J / S = betaG θ q ∧
    √(S ^ 2 - J ^ 2) / S = dSR θ q ∧
    sx = dGap θ q ∧
    sy = dSR θ q * Real.sin q ∧
    sx ^ 2 + sy ^ 2 = (dSR θ q) ^ 2 := by
  dsimp only
  have hc : Real.cos (eps θ q) = Real.cos θ * Real.cos q := cos_eps h0 h1 q
  have hse : 0 < Real.sin (eps θ q) := sin_eps_pos h0 h1 q
  have hst : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hsq_t := Real.sin_sq_add_cos_sq θ
  have hsq_q := Real.sin_sq_add_cos_sq q
  have hsq_e := Real.sin_sq_add_cos_sq (eps θ q)
  have hsub := sin_eps_sq_sub_beta_num h0 h1 q
  have hF_pos : 0 < Real.sin (eps θ q) - Real.cos θ * Real.sin q := by
    have hlt : |Real.cos θ * Real.sin q| < Real.sin (eps θ q) := by
      have hsq_lt : (Real.cos θ * Real.sin q) ^ 2 < Real.sin (eps θ q) ^ 2 := by
        nlinarith [sq_pos_of_pos hst]
      nlinarith [sq_abs (Real.cos θ * Real.sin q), abs_nonneg (Real.cos θ * Real.sin q)]
    linarith [(abs_lt.mp hlt).2]
  have hv0 : vPlus θ q 0 =
      Complex.I * ((Real.cos q : ℂ) - Complex.I * (Real.sin q : ℂ)) * (Real.sin θ : ℂ) := by
    dsimp only [vPlus, Matrix.cons_val_zero]
    rw [exp_neg_I_mul_cos_add]
  have hv1 : vPlus θ q 1 =
      ((Real.cos q : ℂ) - Complex.I * (Real.sin q : ℂ)) * (Real.cos θ : ℂ) -
        ((Real.cos (eps θ q) : ℂ) - Complex.I * (Real.sin (eps θ q) : ℂ)) := by
    dsimp only [vPlus, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [exp_neg_I_mul_cos_add, exp_neg_I_mul_cos_add]
  have hρp : Complex.normSq (vPlus θ q 0) = Real.sin θ ^ 2 := by
    rw [hv0]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination Real.sin θ ^ 2 * hsq_q
  have hρm : Complex.normSq (vPlus θ q 1) =
      Real.cos θ ^ 2 + 1 - 2 * Real.cos θ ^ 2 * Real.cos q ^ 2 -
        2 * Real.cos θ * Real.sin q * Real.sin (eps θ q) := by
    rw [hv1]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination Real.cos θ ^ 2 * hsq_q + hsq_e - 2 * Real.cos θ * Real.cos q * hc
  have hS_eq : Complex.normSq (vPlus θ q 0) + Complex.normSq (vPlus θ q 1) =
      2 * Real.sin (eps θ q) * (Real.sin (eps θ q) - Real.cos θ * Real.sin q) := by
    rw [hρp, hρm]
    linear_combination hsq_t - 2 * hsq_e + 2 * (Real.cos (eps θ q) + Real.cos θ * Real.cos q) * hc
  have hJ_eq : Complex.normSq (vPlus θ q 0) - Complex.normSq (vPlus θ q 1) =
      2 * Real.cos θ * Real.sin q * (Real.sin (eps θ q) - Real.cos θ * Real.sin q) := by
    rw [hρp, hρm]
    linear_combination hsq_t + 2 * Real.cos θ ^ 2 * hsq_q
  have hS_pos : 0 < Complex.normSq (vPlus θ q 0) + Complex.normSq (vPlus θ q 1) := by
    rw [hS_eq]
    exact mul_pos (mul_pos two_pos hse) hF_pos
  have hre : (starRingEnd ℂ (vPlus θ q 0) * vPlus θ q 1).re =
      Real.sin θ * Real.cos q * (Real.sin (eps θ q) - Real.cos θ * Real.sin q) := by
    rw [hv0, hv1]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    linear_combination -Real.sin q * Real.sin θ * hc
  have him : (starRingEnd ℂ (vPlus θ q 0) * vPlus θ q 1).im =
      Real.sin θ * Real.sin q * (Real.sin (eps θ q) - Real.cos θ * Real.sin q) := by
    rw [hv0, hv1]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.conj_re, Complex.conj_im]
    linear_combination Real.cos q * Real.sin θ * hc
  have hsz : (Complex.normSq (vPlus θ q 0) - Complex.normSq (vPlus θ q 1)) /
      (Complex.normSq (vPlus θ q 0) + Complex.normSq (vPlus θ q 1)) = betaG θ q := by
    rw [hJ_eq, hS_eq]
    unfold betaG
    field_simp [hse.ne', hF_pos.ne']
  have hdStrom : √((Complex.normSq (vPlus θ q 0) + Complex.normSq (vPlus θ q 1)) ^ 2 -
        (Complex.normSq (vPlus θ q 0) - Complex.normSq (vPlus θ q 1)) ^ 2) /
      (Complex.normSq (vPlus θ q 0) + Complex.normSq (vPlus θ q 1)) = dSR θ q := by
    have hSJ : (Complex.normSq (vPlus θ q 0) + Complex.normSq (vPlus θ q 1)) ^ 2 -
        (Complex.normSq (vPlus θ q 0) - Complex.normSq (vPlus θ q 1)) ^ 2 =
        (2 * Real.sin θ * (Real.sin (eps θ q) - Real.cos θ * Real.sin q)) ^ 2 := by
      rw [hS_eq, hJ_eq]
      linear_combination 4 * (Real.sin (eps θ q) - Real.cos θ * Real.sin q) ^ 2 * hsub
    rw [hSJ, Real.sqrt_sq (by positivity), hS_eq, dSR_eq_sin_div_sin h0 h1 q]
    field_simp [hse.ne', hF_pos.ne']
  have hsx : 2 * (starRingEnd ℂ (vPlus θ q 0) * vPlus θ q 1).re /
      (Complex.normSq (vPlus θ q 0) + Complex.normSq (vPlus θ q 1)) = dGap θ q := by
    rw [hre, hS_eq]
    unfold dGap
    field_simp [hse.ne', hF_pos.ne']
  have hsy : 2 * (starRingEnd ℂ (vPlus θ q 0) * vPlus θ q 1).im /
      (Complex.normSq (vPlus θ q 0) + Complex.normSq (vPlus θ q 1)) =
      dSR θ q * Real.sin q := by
    rw [him, hS_eq, dSR_eq_sin_div_sin h0 h1 q]
    set F : ℝ := Real.sin (eps θ q) - Real.cos θ * Real.sin q
    have hFne : F ≠ 0 := hF_pos.ne'
    field_simp [hse.ne', hFne]
  refine ⟨hS_pos, hsz, hdStrom, hsx, hsy, ?_⟩
  rw [hsx, hsy, dGap_eq_dSR_mul_cos h0 h1 q]
  linear_combination (dSR θ q) ^ 2 * hsq_q

end InnerSegmentation

#print axioms InnerSegmentation.hasDerivAt_eps_q
#print axioms InnerSegmentation.hasDerivAt_omega_k
#print axioms InnerSegmentation.dSR_eq_sin_div_sin
#print axioms InnerSegmentation.hasDerivAt_eps_theta
#print axioms InnerSegmentation.hasDerivAt_omega_alpha
#print axioms InnerSegmentation.dGap_eq_dSR_mul_cos
#print axioms InnerSegmentation.dGap_div_dSR
#print axioms InnerSegmentation.dGap_continuum_limit
#print axioms InnerSegmentation.walk_density_ratio
#print axioms InnerSegmentation.secant_taylor_sixth_order
#print axioms InnerSegmentation.dGap_ratio_taylor_bounds
#print axioms InnerSegmentation.dGap_fixed_velocity
#print axioms InnerSegmentation.legendre_envelope_fixed_vg
#print axioms InnerSegmentation.walk_eigenstate_eq
#print axioms InnerSegmentation.walk_eigenstate_bloch_trinity
