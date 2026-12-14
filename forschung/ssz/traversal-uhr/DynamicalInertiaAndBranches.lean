import Mathlib
import FiniteTraversalClock
import ComovingPhaseAndSymmetry

open Real MeasureTheory Filter Topology Set

namespace InnerSegmentation

/-! # Dynamical Inertia, Clock-Inertia Identity, Branch Structure, and Exact Three-Clock Ordering

Using the archived homogeneous reference quantum walk (`FiniteTraversalClock` and
`ComovingPhaseAndSymmetry`), for `0 < θ < π / 2`, `hbar > 0`, `c > 0`, `τ > 0` (`a = c τ`),
this module formalizes with real `HasDerivAt`, `Filter.Tendsto`, and exact integrals
(zero `sorry`, `-DwarningAsError=true`, standard axioms only):

1. **Exact group-velocity derivative (`hasDerivAt_betaG_q`):**
   `dβ_g/dq = cos θ sin² θ cos q / sin³ ε` for all `q : ℝ`.
2. **Exact canonical & effective longitudinal inertia (`canonical_and_effective_inertia_identities`,
   `hasDerivAt_canonical_and_effective_momentum_vs_v`):**
   With `M_eff = ℏ sin θ / (c² τ)`, `S = sin ε / sin θ`, `m_{i,0} = M_eff / cos θ = ℏ tan θ / (c² τ)`:
   - `m_{∥,kan} = dp/dv_g = M_eff S³ / (cos θ cos q) = m_{i,0} S³ / cos q`,
   - `m_{∥,eff} = dP_eff/dv_g = M_eff S³`,
   both as exact parametric ratios `(dp/dq)/(dv_g/dq)` and as genuine `HasDerivAt` derivatives
   with respect to velocity `v` on the open monotone low-energy branch `|v| < c cos θ`.
3. **Exact Clock-Inertia Identity (`clock_inertia_identity`):**
   `(m_{∥,kan} / m_{i,0}) * D_gap = S²`, equivalently `m_{∥,kan} = m_{i,0} * S² / D_gap`.
4. **Branch symmetry `q ↔ π - q` and velocity-only No-Go (`branch_symmetry_and_velocity_nogo`,
   `low_energy_branch_bijection_and_S_of_v`):**
   - `ε(π - q) = π - ε(q)`, `β_g(π - q) = β_g(q)`, `S(π - q) = S(q)`,
     `D_gap(π - q) = -D_gap(q)`, `m_{∥,kan}(π - q) = -m_{∥,kan}(q)`.
   - Neither `D_gap` nor `m_{∥,kan}` is a function of velocity alone on `[0, π]`.
   - Conversely, `S = (1 - β_g²)⁻¹/²` IS globally a function of `β_g` (`|β_g| ≤ cos θ`),
     and restricted to the monotone low-energy branch `(-π/2, π/2)`, `β_g` is strictly
     increasing with exact inverse `q*(θ, β)`, so `D_gap` and `m_{∥,kan}` are uniquely
     determined by velocity on `(-π/2, π/2)`.
5. **Limit point `q = π/2` and one-sided divergence (`limit_point_half_pi_and_divergence`):**
   At `q = π/2`: `v_max = c cos θ`, `S_max = 1 / sin θ`, `D_SR = sin θ`, `D_gap = 0`,
   `dβ_g/dq = 0`, `m_{∥,eff} = M_eff / sin³ θ` (finite), while `m_{∥,kan}` diverges to `+∞`
   as `q → (π/2)⁻` and to `-∞` as `q → (π/2)⁺`.
6. **Exact three-clock ordering & strict `< 1/3` ratio bound (`exact_three_clock_ordering`):**
   For `0 < θ < π/2` and `|β| < cos θ`:
   `0 < D_gap ≤ L(θ, β)/θ ≤ D_SR`, with equality iff `β = 0`, strict ordering for `β ≠ 0`,
   and the exact global non-asymptotic inequality
   `1 - (L(θ, β)/θ)/D_SR < (1/3) * (1 - D_gap/D_SR)` for all `β ≠ 0`.
-/

/-- Walk segmentation factor `S(θ, q) = sin ε / sin θ`. -/
noncomputable def segFactor (θ q : ℝ) : ℝ := Real.sin (eps θ q) / Real.sin θ

/-- Effective rest mass `M_eff = ℏ sin θ / (c² τ)`. -/
noncomputable def mEffRest (hbar c τ θ : ℝ) : ℝ := hbar * Real.sin θ / (c ^ 2 * τ)

/-- Canonical rest inertia `m_{i,0} = ℏ tan θ / (c² τ) = M_eff / cos θ`. -/
noncomputable def mRestCan (hbar c τ θ : ℝ) : ℝ := hbar * Real.tan θ / (c ^ 2 * τ)

/-- Canonical longitudinal dynamical inertia `m_{∥,kan} = M_eff S³ / (cos θ cos q)`. -/
noncomputable def mCan (hbar c τ θ q : ℝ) : ℝ :=
  mEffRest hbar c τ θ * segFactor θ q ^ 3 / (Real.cos θ * Real.cos q)

/-- Effective longitudinal dynamical inertia `m_{∥,eff} = M_eff S³`. -/
noncomputable def mEffDyn (hbar c τ θ q : ℝ) : ℝ :=
  mEffRest hbar c τ θ * segFactor θ q ^ 3

/-- Canonical lattice momentum `p(v) = (ℏ / (c τ)) q*(θ, v/c)` on the low-energy branch. -/
noncomputable def pCanOfV (hbar c τ θ v : ℝ) : ℝ :=
  hbar / (c * τ) * qStar θ (v / c)

/-- Effective relativistic momentum `P_eff(v) = (ℏ / (c τ)) cos θ sin(q*(θ, v/c))`
on the low-energy branch. -/
noncomputable def pEffOfV (hbar c τ θ v : ℝ) : ℝ :=
  hbar / (c * τ) * (Real.cos θ * Real.sin (qStar θ (v / c)))

/-! ### 1. Exact Derivative of Group Velocity `dβ_g/dq` -/

/-- Exact differentiation of the dimensionless group velocity with respect to lattice phase `q`:
`dβ_g/dq = cos θ * sin² θ * cos q / sin³ ε` for `0 < θ < π/2` and all `q : ℝ`. -/
theorem hasDerivAt_betaG_q {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (q : ℝ) :
    HasDerivAt (fun x => betaG θ x)
      (Real.cos θ * Real.sin θ ^ 2 * Real.cos q / Real.sin (eps θ q) ^ 3) q := by
  have hse_pos : 0 < Real.sin (eps θ q) := sin_eps_pos h0 h1 q
  have hse_ne : Real.sin (eps θ q) ≠ 0 := hse_pos.ne'
  have hnum : HasDerivAt (fun x => Real.cos θ * Real.sin x) (Real.cos θ * Real.cos q) q :=
    (Real.hasDerivAt_sin q).const_mul (Real.cos θ)
  have heps : HasDerivAt (fun x => eps θ x) (betaG θ q) q := hasDerivAt_eps_q h0 h1 q
  have hden : HasDerivAt (fun x => Real.sin (eps θ x)) (Real.cos (eps θ q) * betaG θ q) q :=
    (Real.hasDerivAt_sin (eps θ q)).comp q heps
  have hquot : HasDerivAt (fun x => betaG θ x)
      ((Real.cos θ * Real.cos q * Real.sin (eps θ q) -
        Real.cos θ * Real.sin q * (Real.cos (eps θ q) * betaG θ q)) /
        Real.sin (eps θ q) ^ 2) q :=
    hnum.div hden hse_ne
  refine hquot.congr_deriv ?_
  have hce : Real.cos (eps θ q) = Real.cos θ * Real.cos q := cos_eps h0 h1 q
  have hsub : Real.sin (eps θ q) ^ 2 - (Real.cos θ * Real.sin q) ^ 2 = Real.sin θ ^ 2 :=
    sin_eps_sq_sub_beta_num h0 h1 q
  unfold betaG
  rw [hce]
  field_simp [hse_ne]
  linear_combination Real.cos θ * Real.cos q * hsub

/-! ### 2. Canonical and Effective Longitudinal Inertia -/

/-- Exact canonical and effective longitudinal inertia identities from `(dp/dq)/(dv_g/dq)` and
`(dP_eff/dq)/(dv_g/dq)` with `a = c τ`, `0 < θ < π/2`, and `cos q ≠ 0`. -/
theorem canonical_and_effective_inertia_identities {hbar c τ θ q : ℝ}
    (hh : 0 < hbar) (hc : 0 < c) (hτ : 0 < τ)
    (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (hcq : Real.cos q ≠ 0) :
    (hbar / (c * τ)) /
      (c * (Real.cos θ * Real.sin θ ^ 2 * Real.cos q / Real.sin (eps θ q) ^ 3)) =
      mCan hbar c τ θ q ∧
    mRestCan hbar c τ θ = mEffRest hbar c τ θ / Real.cos θ ∧
    mCan hbar c τ θ 0 = mRestCan hbar c τ θ ∧
    mCan hbar c τ θ q / mRestCan hbar c τ θ = segFactor θ q ^ 3 / Real.cos q ∧
    (hbar / (c * τ) * Real.cos θ * Real.cos q) /
      (c * (Real.cos θ * Real.sin θ ^ 2 * Real.cos q / Real.sin (eps θ q) ^ 3)) =
      mEffDyn hbar c τ θ q := by
  have hst : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hct : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hse : 0 < Real.sin (eps θ q) := sin_eps_pos h0 h1 q
  have h0_eps : eps θ 0 = θ := by
    unfold eps
    rw [Real.cos_zero, mul_one, Real.arccos_cos h0.le (by linarith)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold mCan mEffRest segFactor
    field_simp [hc.ne', hτ.ne', hst.ne', hct.ne', hcq, hse.ne']
  · unfold mRestCan mEffRest
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hc.ne', hτ.ne', hct.ne']
  · unfold mCan mEffRest mRestCan segFactor
    rw [h0_eps, Real.cos_zero, div_self hst.ne', Real.tan_eq_sin_div_cos]
    field_simp [hc.ne', hτ.ne', hct.ne']
  · unfold mCan mRestCan mEffRest
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hh.ne', hc.ne', hτ.ne', hst.ne', hct.ne', hcq]
  · unfold mEffDyn mEffRest segFactor
    field_simp [hc.ne', hτ.ne', hst.ne', hct.ne', hcq, hse.ne']

/-- Genuine `HasDerivAt` velocity derivatives `dp/dv = m_{∥,kan}` and `dP_eff/dv = m_{∥,eff}`
on the open monotone low-energy domain `|v| < c cos θ`. -/
theorem hasDerivAt_canonical_and_effective_momentum_vs_v {hbar c τ θ v : ℝ}
    (hc : 0 < c) (hτ : 0 < τ) (h0 : 0 < θ) (h1 : θ < Real.pi / 2)
    (hv : |v| < c * Real.cos θ) :
    HasDerivAt (fun w => pCanOfV hbar c τ θ w)
      (mCan hbar c τ θ (qStar θ (v / c))) v ∧
    HasDerivAt (fun w => pEffOfV hbar c τ θ w)
      (mEffDyn hbar c τ θ (qStar θ (v / c))) v := by
  have hct : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hst : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hct_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  set β : ℝ := v / c
  have hβ_cos : |β| < Real.cos θ := by
    rw [abs_div, abs_of_pos hc]
    exact (div_lt_iff₀ hc).mpr (by simpa [mul_comm] using hv)
  have hβ : |β| < 1 := lt_of_lt_of_le hβ_cos hct_le
  have h1mb : 0 < 1 - β ^ 2 := by
    have := abs_lt.mp hβ
    nlinarith
  have hs_pos : 0 < √(1 - β ^ 2) := Real.sqrt_pos.mpr h1mb
  have hs_ne : √(1 - β ^ 2) ≠ 0 := hs_pos.ne'
  have hs_sq : √(1 - β ^ 2) ^ 2 = 1 - β ^ 2 := Real.sq_sqrt h1mb.le
  have hiff := abs_beta_lt_cos_iff hβ h0.le h1
  have hu_lt : |uParam β * Real.tan θ| < 1 := hiff.1.mp hβ_cos
  have h1mu : 0 < 1 - (uParam β * Real.tan θ) ^ 2 := by
    have := abs_lt.mp hu_lt
    nlinarith
  have hsu_pos : 0 < √(1 - (uParam β * Real.tan θ) ^ 2) := Real.sqrt_pos.mpr h1mu
  have hq_id := qStar_and_eps_identity hβ h0.le h1 hβ_cos
  have hcos_q : Real.cos (qStar θ β) = √(1 - (uParam β * Real.tan θ) ^ 2) := hq_id.1
  have hbeta_q : betaG θ (qStar θ β) = β := hq_id.2.2 h0
  have hseg_eq : segFactor θ (qStar θ β) = 1 / √(1 - β ^ 2) := by
    have hdsr1 : dSR θ (qStar θ β) = Real.sin θ / Real.sin (eps θ (qStar θ β)) :=
      dSR_eq_sin_div_sin h0 h1 (qStar θ β)
    have hdsr2 : dSR θ (qStar θ β) = √(1 - β ^ 2) := by
      unfold dSR
      rw [hbeta_q]
    have hse_ne : Real.sin (eps θ (qStar θ β)) ≠ 0 := (sin_eps_pos h0 h1 (qStar θ β)).ne'
    unfold segFactor
    have : Real.sin θ / Real.sin (eps θ (qStar θ β)) = √(1 - β ^ 2) := hdsr1.symm.trans hdsr2
    field_simp [hst.ne', hse_ne, hs_ne] at this ⊢
    linarith
  have hdiv : HasDerivAt (fun w => w / c) (1 / c) v := by
    simpa [div_eq_mul_inv] using (hasDerivAt_id v).mul_const c⁻¹
  have hinner : HasDerivAt (fun b => 1 - b ^ 2) (-2 * β) β := by
    have h2' : HasDerivAt (fun b : ℝ => b ^ 2) (2 * β) β := by
      simpa using (hasDerivAt_pow 2 β)
    have hsub := h2'.const_sub (1 : ℝ)
    simpa using hsub
  have hsqrt : HasDerivAt (fun b => √(1 - b ^ 2)) (-2 * β / (2 * √(1 - β ^ 2))) β :=
    hinner.sqrt h1mb.ne'
  have hu_deriv : HasDerivAt (fun b => uParam b) (1 / √(1 - β ^ 2) ^ 3) β := by
    have hq' : HasDerivAt (fun b => b / √(1 - b ^ 2))
        ((1 * √(1 - β ^ 2) - β * (-2 * β / (2 * √(1 - β ^ 2)))) / √(1 - β ^ 2) ^ 2) β :=
      (hasDerivAt_id β).div hsqrt hs_ne
    have hfun : (fun b => uParam b) = (fun b => b / √(1 - b ^ 2)) := by
      funext b
      unfold uParam gammaV
      ring
    rw [hfun]
    refine hq'.congr_deriv ?_
    set s := √(1 - β ^ 2)
    have hss : s ^ 2 = 1 - β ^ 2 := hs_sq
    field_simp [hs_ne]
    nlinarith [hss]
  have harg_deriv : HasDerivAt (fun b => uParam b * Real.tan θ)
      ((1 / √(1 - β ^ 2) ^ 3) * Real.tan θ) β :=
    hu_deriv.mul_const (Real.tan θ)
  have harg_v : HasDerivAt (fun w => uParam (w / c) * Real.tan θ)
      (((1 / √(1 - β ^ 2) ^ 3) * Real.tan θ) * (1 / c)) v := by
    have h1' : HasDerivAt (fun b => uParam b * Real.tan θ)
        ((1 / √(1 - β ^ 2) ^ 3) * Real.tan θ) (v / c) := harg_deriv
    exact h1'.comp v hdiv
  have hq_v : HasDerivAt (fun w => qStar θ (w / c))
      (((1 / √(1 - (uParam β * Real.tan θ) ^ 2)) *
        ((1 / √(1 - β ^ 2) ^ 3) * Real.tan θ)) * (1 / c)) v := by
    have ha := (Real.hasDerivAt_arcsin (abs_lt.mp hu_lt).1.ne' (abs_lt.mp hu_lt).2.ne).comp v harg_v
    refine ha.congr_deriv ?_
    ring
  constructor
  · have hp : HasDerivAt (fun w => pCanOfV hbar c τ θ w)
        ((hbar / (c * τ)) *
          (((1 / √(1 - (uParam β * Real.tan θ) ^ 2)) *
            ((1 / √(1 - β ^ 2) ^ 3) * Real.tan θ)) * (1 / c))) v := by
      unfold pCanOfV
      exact hq_v.const_mul (hbar / (c * τ))
    refine hp.congr_deriv ?_
    unfold mCan mEffRest
    set su := √(1 - (uParam β * Real.tan θ) ^ 2)
    rw [hseg_eq, hcos_q, Real.tan_eq_sin_div_cos]
    field_simp [hc.ne', hτ.ne', hct.ne', hs_ne, hsu_pos.ne']
  · have hsin_q : HasDerivAt (fun w => Real.sin (qStar θ (w / c)))
        (Real.cos (qStar θ β) *
          (((1 / √(1 - (uParam β * Real.tan θ) ^ 2)) *
            ((1 / √(1 - β ^ 2) ^ 3) * Real.tan θ)) * (1 / c))) v := by
      have hsin_at : HasDerivAt Real.sin (Real.cos (qStar θ (v / c))) (qStar θ (v / c)) :=
        Real.hasDerivAt_sin (qStar θ (v / c))
      exact hsin_at.comp v hq_v
    have hpe : HasDerivAt (fun w => pEffOfV hbar c τ θ w)
        ((hbar / (c * τ)) * (Real.cos θ * (Real.cos (qStar θ β) *
          (((1 / √(1 - (uParam β * Real.tan θ) ^ 2)) *
            ((1 / √(1 - β ^ 2) ^ 3) * Real.tan θ)) * (1 / c))))) v := by
      unfold pEffOfV
      exact (hsin_q.const_mul (Real.cos θ)).const_mul (hbar / (c * τ))
    refine hpe.congr_deriv ?_
    unfold mEffDyn mEffRest
    set su := √(1 - (uParam β * Real.tan θ) ^ 2)
    rw [hseg_eq, hcos_q, Real.tan_eq_sin_div_cos]
    field_simp [hc.ne', hτ.ne', hct.ne', hs_ne, hsu_pos.ne']

/-! ### 3. Exact Clock-Inertia Identity -/

/-- Exact relation linking canonical longitudinal inertia, internal mass-gap clock rate `D_gap`,
and the walk segmentation factor `S`:
`(m_{∥,kan} / m_{i,0}) * D_gap = S²`, `m_{∥,kan} = m_{i,0} * (S² / D_gap)`,
`S = 1 / D_SR`, and `D_gap = cos q / S`. -/
theorem clock_inertia_identity {hbar c τ θ q : ℝ}
    (hh : 0 < hbar) (hc : 0 < c) (hτ : 0 < τ)
    (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (hcq : Real.cos q ≠ 0) :
    (mCan hbar c τ θ q / mRestCan hbar c τ θ) * dGap θ q = segFactor θ q ^ 2 ∧
    mCan hbar c τ θ q = mRestCan hbar c τ θ * (segFactor θ q ^ 2 / dGap θ q) ∧
    segFactor θ q = 1 / dSR θ q ∧
    dGap θ q = Real.cos q / segFactor θ q := by
  have hst : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hct : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hse : 0 < Real.sin (eps θ q) := sin_eps_pos h0 h1 q
  have hdsr : dSR θ q = Real.sin θ / Real.sin (eps θ q) := dSR_eq_sin_div_sin h0 h1 q
  have hdg_ne : dGap θ q ≠ 0 := by
    unfold dGap
    exact div_ne_zero (mul_ne_zero hst.ne' hcq) hse.ne'
  have hratio : mCan hbar c τ θ q / mRestCan hbar c τ θ = segFactor θ q ^ 3 / Real.cos q :=
    (canonical_and_effective_inertia_identities hh hc hτ h0 h1 hcq).2.2.2.1
  have hdgap_eq : dGap θ q = Real.cos q / segFactor θ q := by
    unfold dGap segFactor
    field_simp [hst.ne', hse.ne']
  have hseg_dsr : segFactor θ q = 1 / dSR θ q := by
    rw [hdsr]
    unfold segFactor
    field_simp [hst.ne', hse.ne']
  have hprod : (mCan hbar c τ θ q / mRestCan hbar c τ θ) * dGap θ q = segFactor θ q ^ 2 := by
    rw [hratio, hdgap_eq]
    have hsf_ne : segFactor θ q ≠ 0 := div_ne_zero hse.ne' hst.ne'
    field_simp [hcq, hsf_ne]
  have hrest_ne : mRestCan hbar c τ θ ≠ 0 := by
    unfold mRestCan
    rw [Real.tan_eq_sin_div_cos]
    exact div_ne_zero (mul_ne_zero hh.ne' (div_ne_zero hst.ne' hct.ne'))
      (mul_ne_zero (pow_ne_zero 2 hc.ne') hτ.ne')
  refine ⟨hprod, ?_, hseg_dsr, hdgap_eq⟩
  have hmul := congrArg (fun x => x * mRestCan hbar c τ θ / dGap θ q) hprod
  field_simp [hrest_ne, hdg_ne] at hmul ⊢
  linarith

/-! ### 4. Branch Symmetry `q ↔ π - q`, Velocity No-Go, and Monotone Branch Characterization -/

/-- Branch reflection `q ↦ π - q` preserves `β_g` and `S` while negating `D_gap` and `m_{∥,kan}`,
ruling out any velocity-only function for `D_gap` or `m_{∥,kan}` on the full Brillouin zone `[0, π]`. -/
theorem branch_symmetry_and_velocity_nogo {hbar c τ θ : ℝ}
    (hh : 0 < hbar) (hc : 0 < c) (hτ : 0 < τ)
    (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    (∀ q : ℝ,
      eps θ (Real.pi - q) = Real.pi - eps θ q ∧
      betaG θ (Real.pi - q) = betaG θ q ∧
      segFactor θ (Real.pi - q) = segFactor θ q ∧
      dGap θ (Real.pi - q) = -dGap θ q ∧
      mCan hbar c τ θ (Real.pi - q) = -mCan hbar c τ θ q) ∧
    (¬ ∃ f : ℝ → ℝ, ∀ q ∈ Set.Icc (0 : ℝ) Real.pi, dGap θ q = f (betaG θ q)) ∧
    (¬ ∃ g : ℝ → ℝ, ∀ q ∈ Set.Icc (0 : ℝ) Real.pi,
      Real.cos q ≠ 0 → mCan hbar c τ θ q = g (betaG θ q)) := by
  have hst : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hct : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsym : ∀ q : ℝ,
      eps θ (Real.pi - q) = Real.pi - eps θ q ∧
      betaG θ (Real.pi - q) = betaG θ q ∧
      segFactor θ (Real.pi - q) = segFactor θ q ∧
      dGap θ (Real.pi - q) = -dGap θ q ∧
      mCan hbar c τ θ (Real.pi - q) = -mCan hbar c τ θ q := by
    intro q
    have he : eps θ (Real.pi - q) = Real.pi - eps θ q := by
      unfold eps
      rw [Real.cos_pi_sub, mul_neg, Real.arccos_neg]
    have hse : Real.sin (eps θ (Real.pi - q)) = Real.sin (eps θ q) := by
      rw [he, Real.sin_pi_sub]
    refine ⟨he, ?_, ?_, ?_, ?_⟩
    · unfold betaG
      rw [Real.sin_pi_sub, hse]
    · unfold segFactor
      rw [hse]
    · unfold dGap
      rw [Real.cos_pi_sub, hse]
      ring
    · unfold mCan segFactor
      rw [Real.cos_pi_sub, hse]
      ring
  refine ⟨hsym, ?_, ?_⟩
  · rintro ⟨f, hf⟩
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
    have hpimem : Real.pi ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
    have h1' := hf 0 h0mem
    have h2' := hf Real.pi hpimem
    have hb_eq : betaG θ Real.pi = betaG θ 0 := by
      simpa using (hsym 0).2.1
    have hd_neg : dGap θ Real.pi = -dGap θ 0 := by
      simpa using (hsym 0).2.2.2.1
    have hd0_pos : 0 < dGap θ 0 := by
      unfold dGap
      rw [Real.cos_zero, mul_one]
      exact div_pos hst (sin_eps_pos h0 h1 0)
    rw [hb_eq] at h2'
    linarith
  · rintro ⟨g, hg⟩
    have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
    have hpimem : Real.pi ∈ Set.Icc (0 : ℝ) Real.pi := ⟨Real.pi_pos.le, le_rfl⟩
    have h1' := hg 0 h0mem (by simp)
    have h2' := hg Real.pi hpimem (by simp)
    have hb_eq : betaG θ Real.pi = betaG θ 0 := by
      simpa using (hsym 0).2.1
    have hm_neg : mCan hbar c τ θ Real.pi = -mCan hbar c τ θ 0 := by
      simpa using (hsym 0).2.2.2.2
    have hm0_pos : 0 < mCan hbar c τ θ 0 := by
      have hrest := (canonical_and_effective_inertia_identities hh hc hτ h0 h1 (q := 0) (by simp)).2.2.1
      rw [hrest]
      unfold mRestCan
      rw [Real.tan_eq_sin_div_cos]
      positivity
    rw [hb_eq] at h2'
    linarith

/-- Positive characterization of velocity dependence:
1. Globally for all `q : ℝ`, `|β_g(θ, q)| ≤ cos θ` and `S(θ, q) = 1 / √(1 - β_g²)`, so `S` IS
   purely a function of velocity across all branches.
2. On the low-energy branch `Ioo (-π/2) (π/2)`, `β_g(θ, ·)` is strictly increasing with exact
   inverse `q*(θ, ·)` mapping `(-cos θ, cos θ)` onto `(-π/2, π/2)`, so `D_gap` and `m_{∥,kan}`
   are uniquely determined by velocity once restricted to the low-energy branch. -/
theorem low_energy_branch_bijection_and_S_of_v {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    (∀ q : ℝ, |betaG θ q| ≤ Real.cos θ ∧ segFactor θ q = 1 / √(1 - betaG θ q ^ 2)) ∧
    StrictMonoOn (betaG θ) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) ∧
    (∀ q ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      |betaG θ q| < Real.cos θ ∧ qStar θ (betaG θ q) = q) := by
  have hst : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hct : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hglob : ∀ q : ℝ, |betaG θ q| ≤ Real.cos θ ∧ segFactor θ q = 1 / √(1 - betaG θ q ^ 2) := by
    intro q
    have hse : 0 < Real.sin (eps θ q) := sin_eps_pos h0 h1 q
    have hse_sq := sin_eps_sq h0 h1 q
    have hsq_q := Real.sin_sq_add_cos_sq q
    have hsq_t := Real.sin_sq_add_cos_sq θ
    have hle_sq : betaG θ q ^ 2 ≤ Real.cos θ ^ 2 := by
      unfold betaG
      rw [div_pow, mul_pow, div_le_iff₀ (pow_pos hse 2), hse_sq]
      nlinarith [sq_nonneg (Real.cos θ * Real.cos q), sq_nonneg (Real.sin θ * Real.cos q)]
    have habs : |betaG θ q| ≤ Real.cos θ := by
      nlinarith [sq_abs (betaG θ q), abs_nonneg (betaG θ q)]
    have hdsr := dSR_eq_sin_div_sin h0 h1 q
    have hseg : segFactor θ q = 1 / √(1 - betaG θ q ^ 2) := by
      change segFactor θ q = 1 / dSR θ q
      rw [hdsr]
      unfold segFactor
      field_simp [hst.ne', hse.ne']
    exact ⟨habs, hseg⟩
  have hmono : StrictMonoOn (betaG θ) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    · intro x _
      exact (hasDerivAt_betaG_q h0 h1 x).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hasDerivAt_betaG_q h0 h1 x).deriv]
      have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo hx
      have hse : 0 < Real.sin (eps θ x) := sin_eps_pos h0 h1 x
      positivity
  refine ⟨hglob, hmono, ?_⟩
  intro q hq
  have hcq : 0 < Real.cos q := Real.cos_pos_of_mem_Ioo hq
  have hse : 0 < Real.sin (eps θ q) := sin_eps_pos h0 h1 q
  have hse_sq := sin_eps_sq h0 h1 q
  have hsq_q := Real.sin_sq_add_cos_sq q
  have hsq_t := Real.sin_sq_add_cos_sq θ
  have hlt_sq : betaG θ q ^ 2 < Real.cos θ ^ 2 := by
    unfold betaG
    rw [div_pow, mul_pow, div_lt_iff₀ (pow_pos hse 2), hse_sq]
    have hpos_term : 0 < Real.cos θ ^ 2 * Real.sin θ ^ 2 * Real.cos q ^ 2 := by positivity
    nlinarith
  have habs_lt : |betaG θ q| < Real.cos θ := by
    nlinarith [sq_abs (betaG θ q), abs_nonneg (betaG θ q)]
  have hdsr : √(1 - betaG θ q ^ 2) = Real.sin θ / Real.sin (eps θ q) :=
    dSR_eq_sin_div_sin h0 h1 q
  have harg : uParam (betaG θ q) * Real.tan θ = Real.sin q := by
    unfold uParam gammaV
    rw [hdsr, Real.tan_eq_sin_div_cos]
    unfold betaG
    field_simp [hst.ne', hct.ne', hse.ne']
  have hinv : qStar θ (betaG θ q) = q := by
    unfold qStar
    rw [harg, Real.arcsin_sin hq.1.le hq.2.le]
  exact ⟨habs_lt, hinv⟩

/-! ### 5. Limit Point `q = π/2` and One-Sided Divergence of Canonical Inertia -/

/-- Exact values at the Brillouin inflection point `q = π/2` (`v_max = c cos θ`,
`S_max = 1 / sin θ`, `D_SR = sin θ`, `D_gap = 0`, `dβ_g/dq = 0`, finite `m_{∥,eff}`),
together with genuine one-sided divergence `m_{∥,kan} → +∞` as `q → (π/2)⁻` and
`m_{∥,kan} → -∞` as `q → (π/2)⁺`. -/
theorem limit_point_half_pi_and_divergence {hbar c τ θ : ℝ}
    (hh : 0 < hbar) (hc : 0 < c) (hτ : 0 < τ)
    (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    (eps θ (Real.pi / 2) = Real.pi / 2 ∧
     betaG θ (Real.pi / 2) = Real.cos θ ∧
     segFactor θ (Real.pi / 2) = 1 / Real.sin θ ∧
     dSR θ (Real.pi / 2) = Real.sin θ ∧
     dGap θ (Real.pi / 2) = 0 ∧
     Real.cos θ * Real.sin θ ^ 2 * Real.cos (Real.pi / 2) /
       Real.sin (eps θ (Real.pi / 2)) ^ 3 = 0 ∧
     mEffDyn hbar c τ θ (Real.pi / 2) = mEffRest hbar c τ θ / Real.sin θ ^ 3) ∧
    Tendsto (fun q => mCan hbar c τ θ q) (𝓝[<] (Real.pi / 2)) atTop ∧
    Tendsto (fun q => mCan hbar c τ θ q) (𝓝[>] (Real.pi / 2)) atBot := by
  have hst : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hct : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have heps_hp : eps θ (Real.pi / 2) = Real.pi / 2 := by
    unfold eps
    rw [Real.cos_pi_div_two, mul_zero, Real.arccos_zero]
  have hsin_hp : Real.sin (eps θ (Real.pi / 2)) = 1 := by
    rw [heps_hp, Real.sin_pi_div_two]
  have hvals : eps θ (Real.pi / 2) = Real.pi / 2 ∧
      betaG θ (Real.pi / 2) = Real.cos θ ∧
      segFactor θ (Real.pi / 2) = 1 / Real.sin θ ∧
      dSR θ (Real.pi / 2) = Real.sin θ ∧
      dGap θ (Real.pi / 2) = 0 ∧
      Real.cos θ * Real.sin θ ^ 2 * Real.cos (Real.pi / 2) /
        Real.sin (eps θ (Real.pi / 2)) ^ 3 = 0 ∧
      mEffDyn hbar c τ θ (Real.pi / 2) = mEffRest hbar c τ θ / Real.sin θ ^ 3 := by
    refine ⟨heps_hp, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold betaG
      rw [Real.sin_pi_div_two, hsin_hp, mul_one, div_one]
    · unfold segFactor
      rw [hsin_hp]
    · rw [dSR_eq_sin_div_sin h0 h1 (Real.pi / 2), hsin_hp, div_one]
    · unfold dGap
      rw [Real.cos_pi_div_two, mul_zero, zero_div]
    · rw [Real.cos_pi_div_two, mul_zero, zero_div]
    · unfold mEffDyn segFactor
      rw [hsin_hp, one_div, inv_pow, div_eq_mul_inv]
  -- Continuity of numerator `mEffDyn hbar c τ θ q / cos θ` at `π/2` with positive limit `L`
  set L : ℝ := mEffRest hbar c τ θ / (Real.sin θ ^ 3 * Real.cos θ)
  have hL_pos : 0 < L := by
    unfold L mEffRest
    positivity
  have hnum_cont : Continuous (fun q => mEffRest hbar c τ θ * segFactor θ q ^ 3 / Real.cos θ) := by
    unfold segFactor eps
    fun_prop
  have hnum_lim : Tendsto (fun q => mEffRest hbar c τ θ * segFactor θ q ^ 3 / Real.cos θ)
      (𝓝 (Real.pi / 2)) (𝓝 L) := by
    have hval : mEffRest hbar c τ θ * segFactor θ (Real.pi / 2) ^ 3 / Real.cos θ = L := by
      rw [hvals.2.2.1]
      unfold L
      field_simp [hst.ne', hct.ne']
    rw [← hval]
    exact hnum_cont.tendsto (Real.pi / 2)
  have hmCan_eq : (fun q => mCan hbar c τ θ q) =
      (fun q => (mEffRest hbar c τ θ * segFactor θ q ^ 3 / Real.cos θ) * (Real.cos q)⁻¹) := by
    funext q
    unfold mCan
    ring
  have hcos_left : Tendsto (fun q => Real.cos q) (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc0 : Tendsto Real.cos (𝓝 (Real.pi / 2)) (𝓝 0) := by
        rw [← Real.cos_pi_div_two]
        exact Real.continuous_cos.tendsto (Real.pi / 2)
      exact hc0.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT (show -(Real.pi / 2) < Real.pi / 2 by linarith [Real.pi_pos])]
        with q hq
      exact Real.cos_pos_of_mem_Ioo hq
  have hcos_right : Tendsto (fun q => Real.cos q) (𝓝[>] (Real.pi / 2)) (𝓝[<] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc0 : Tendsto Real.cos (𝓝 (Real.pi / 2)) (𝓝 0) := by
        rw [← Real.cos_pi_div_two]
        exact Real.continuous_cos.tendsto (Real.pi / 2)
      exact hc0.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (show Real.pi / 2 < 3 * Real.pi / 2 by linarith [Real.pi_pos])]
        with q hq
      have hneg : 0 < Real.cos (q - Real.pi) := by
        apply Real.cos_pos_of_mem_Ioo
        constructor <;> linarith [hq.1, hq.2]
      have hcos_sub : Real.cos (q - Real.pi) = -Real.cos q := by
        rw [Real.cos_sub_pi]
      show Real.cos q < 0
      linarith
  have hinv_left : Tendsto (fun q => (Real.cos q)⁻¹) (𝓝[<] (Real.pi / 2)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hcos_left
  have hinv_right : Tendsto (fun q => (Real.cos q)⁻¹) (𝓝[>] (Real.pi / 2)) atBot :=
    tendsto_inv_nhdsLT_zero.comp hcos_right
  refine ⟨hvals, ?_, ?_⟩
  · rw [hmCan_eq]
    exact Filter.Tendsto.pos_mul_atTop hL_pos (hnum_lim.mono_left nhdsWithin_le_nhds) hinv_left
  · rw [hmCan_eq]
    exact Filter.Tendsto.pos_mul_atBot hL_pos (hnum_lim.mono_left nhdsWithin_le_nhds) hinv_right

/-! ### 6. Exact Three-Clock Ordering and Strict `< 1/3` Finite-Step Bound -/

/-- Elementary strict bound `tan θ - θ < (1 / 3) * θ * tan² θ` for all `0 < θ < π/2`. -/
private lemma tan_sub_self_lt_third_mul_tan_sq {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    Real.tan θ - θ < (1 / 3) * θ * Real.tan θ ^ 2 := by
  have hsec_sub : ∀ t ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), 0 < t / Real.cos t ^ 2 - Real.tan t := by
    intro t ht
    have hmono : StrictMonoOn (fun s => s / Real.cos s ^ 2 - Real.tan s) (Set.Icc 0 t) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 t)
      · intro s hs
        have hcs : Real.cos s ≠ 0 :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 ht.2⟩).ne'
        have h1' : ContinuousAt (fun x => x / Real.cos x ^ 2) s :=
          continuousAt_id.div (Real.continuous_cos.continuousAt.pow 2) (pow_ne_zero 2 hcs)
        have h2' : ContinuousAt Real.tan s := Real.continuousAt_tan.mpr hcs
        exact (h1'.sub h2').continuousWithinAt
      · intro s hs
        rw [interior_Icc] at hs
        have hcs_pos : 0 < Real.cos s :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], lt_trans hs.2 ht.2⟩
        have hss_pos : 0 < Real.sin s :=
          Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, ht.2, Real.pi_pos])
        have hcs : Real.cos s ≠ 0 := hcs_pos.ne'
        have hpow : HasDerivAt (fun x => Real.cos x ^ 2) (2 * Real.cos s * (-Real.sin s)) s := by
          have := (Real.hasDerivAt_cos s).pow 2
          simpa [pow_one] using (show HasDerivAt (fun x => Real.cos x ^ 2) _ s from this)
        have hdiv : HasDerivAt (fun x => x / Real.cos x ^ 2)
            ((1 * Real.cos s ^ 2 - s * (2 * Real.cos s * (-Real.sin s))) / (Real.cos s ^ 2) ^ 2) s :=
          (hasDerivAt_id s).div hpow (pow_ne_zero 2 hcs)
        have htan : HasDerivAt Real.tan (1 / Real.cos s ^ 2) s := Real.hasDerivAt_tan hcs
        have hsub : HasDerivAt (fun x => x / Real.cos x ^ 2 - Real.tan x)
            ((1 * Real.cos s ^ 2 - s * (2 * Real.cos s * (-Real.sin s))) / (Real.cos s ^ 2) ^ 2 -
              1 / Real.cos s ^ 2) s :=
          hdiv.sub htan
        rw [hsub.deriv]
        have hsimp : (1 * Real.cos s ^ 2 - s * (2 * Real.cos s * (-Real.sin s))) /
            (Real.cos s ^ 2) ^ 2 - 1 / Real.cos s ^ 2 =
            2 * s * Real.sin s / Real.cos s ^ 3 := by
          field_simp [hcs]
          ring
        rw [hsimp]
        exact div_pos (mul_pos (mul_pos two_pos hs.1) hss_pos) (pow_pos hcs_pos 3)
    have hlt := hmono ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1
    simpa [Real.tan_zero] using hlt
  have hmono_g : StrictMonoOn (fun s => (1 / 3) * s * Real.tan s ^ 2 - (Real.tan s - s))
      (Set.Icc 0 θ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 θ)
    · intro s hs
      have hcs : Real.cos s ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 h1⟩).ne'
      have htan : ContinuousAt Real.tan s := Real.continuousAt_tan.mpr hcs
      have h1' : ContinuousAt (fun x => (1 / 3) * x * Real.tan x ^ 2) s :=
        ((continuousAt_const.mul continuousAt_id).mul (htan.pow 2))
      exact (h1'.sub (htan.sub continuousAt_id)).continuousWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hcs_pos : 0 < Real.cos s :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], lt_trans hs.2 h1⟩
      have hcs : Real.cos s ≠ 0 := hcs_pos.ne'
      have htan_pos : 0 < Real.tan s := by
        rw [Real.tan_eq_sin_div_cos]
        exact div_pos (Real.sin_pos_of_pos_of_lt_pi hs.1 (by linarith [hs.2, h1, Real.pi_pos]))
          hcs_pos
      have htan_d : HasDerivAt Real.tan (1 / Real.cos s ^ 2) s := Real.hasDerivAt_tan hcs
      have htan2_d : HasDerivAt (fun x => Real.tan x ^ 2)
          (2 * Real.tan s * (1 / Real.cos s ^ 2)) s := by
        have := htan_d.pow 2
        simpa [pow_one] using (show HasDerivAt (fun x => Real.tan x ^ 2) _ s from this)
      have h1_d : HasDerivAt (fun x => (1 / 3) * x * Real.tan x ^ 2)
          ((1 / 3) * 1 * Real.tan s ^ 2 +
            (1 / 3) * s * (2 * Real.tan s * (1 / Real.cos s ^ 2))) s :=
        ((hasDerivAt_id s).const_mul (1 / 3)).mul htan2_d
      have h2_d : HasDerivAt (fun x => Real.tan x - x) (1 / Real.cos s ^ 2 - 1) s :=
        htan_d.sub (hasDerivAt_id s)
      have hsub_d : HasDerivAt (fun x => (1 / 3) * x * Real.tan x ^ 2 - (Real.tan x - x))
          (((1 / 3) * 1 * Real.tan s ^ 2 +
            (1 / 3) * s * (2 * Real.tan s * (1 / Real.cos s ^ 2))) - (1 / Real.cos s ^ 2 - 1)) s :=
        h1_d.sub h2_d
      rw [hsub_d.deriv]
      have hsec2 : 1 / Real.cos s ^ 2 - 1 = Real.tan s ^ 2 := by
        rw [Real.tan_eq_sin_div_cos]
        have hsq := Real.sin_sq_add_cos_sq s
        field_simp [hcs]
        nlinarith
      have hsimp : (1 / 3) * 1 * Real.tan s ^ 2 +
          (1 / 3) * s * (2 * Real.tan s * (1 / Real.cos s ^ 2)) - (1 / Real.cos s ^ 2 - 1) =
          (2 / 3) * Real.tan s * (s / Real.cos s ^ 2 - Real.tan s) := by
        rw [hsec2]
        ring
      rw [hsimp]
      have hinner_pos := hsec_sub s ⟨hs.1, lt_trans hs.2 h1⟩
      positivity
  have hlt := hmono_g ⟨le_rfl, h0.le⟩ ⟨h0.le, le_rfl⟩ h0
  simp only [mul_zero, zero_mul, Real.tan_zero, sub_zero] at hlt
  linarith

private lemma integral_tan_sq {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    (∫ s in (0 : ℝ)..θ, Real.tan s ^ 2) = Real.tan θ - θ := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) θ,
      HasDerivAt (fun x => Real.tan x - x) (Real.tan s ^ 2) s := by
    intro s hs
    rw [Set.uIcc_of_le h0.le] at hs
    have hcs : Real.cos s ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 h1⟩).ne'
    have hd := (Real.hasDerivAt_tan hcs).sub (hasDerivAt_id s)
    refine hd.congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos]
    have hsq := Real.sin_sq_add_cos_sq s
    field_simp [hcs]
    nlinarith
  have hcont_t2 : ContinuousOn (fun s => Real.tan s ^ 2) (Set.Icc 0 θ) := by
    intro s hs
    have hcs : Real.cos s ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 h1⟩).ne'
    exact ((Real.continuousAt_tan.mpr hcs).pow 2).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont_t2.intervalIntegrable_of_Icc h0.le)
  simpa [Real.tan_zero] using hftc

private lemma rad_diff_le (u ts tt : ℝ) (hts0 : 0 ≤ ts) (hts : ts ≤ tt)
    (h1mu : 0 < 1 - (u * tt) ^ 2) :
    1 - √(1 - (u * ts) ^ 2) ≤ (u ^ 2 / (1 + √(1 - (u * tt) ^ 2))) * ts ^ 2 := by
  have hsq : ts ^ 2 ≤ tt ^ 2 := by nlinarith
  have hs_rad_nn : 0 ≤ 1 - (u * ts) ^ 2 := by nlinarith [h1mu, sq_nonneg u]
  have hden_le : 1 + √(1 - (u * tt) ^ 2) ≤ 1 + √(1 - (u * ts) ^ 2) := by
    linarith [Real.sqrt_le_sqrt (show 1 - (u * tt) ^ 2 ≤ 1 - (u * ts) ^ 2 by nlinarith [sq_nonneg u])]
  have hdenom_pos : 0 < 1 + √(1 - (u * tt) ^ 2) := by linarith [Real.sqrt_nonneg (1 - (u * tt) ^ 2)]
  have hsum_pos : 0 < 1 + √(1 - (u * ts) ^ 2) := by linarith [Real.sqrt_nonneg (1 - (u * ts) ^ 2)]
  have hrat : 1 - √(1 - (u * ts) ^ 2) = (u * ts) ^ 2 / (1 + √(1 - (u * ts) ^ 2)) := by
    rw [eq_div_iff hsum_pos.ne']
    have hsq2 := Real.sq_sqrt hs_rad_nn
    nlinarith
  rw [hrat]
  have hdiv_le : (u * ts) ^ 2 / (1 + √(1 - (u * ts) ^ 2)) ≤
      (u * ts) ^ 2 / (1 + √(1 - (u * tt) ^ 2)) :=
    div_le_div_of_nonneg_left (sq_nonneg _) hdenom_pos hden_le
  calc
    (u * ts) ^ 2 / (1 + √(1 - (u * ts) ^ 2))
        ≤ (u * ts) ^ 2 / (1 + √(1 - (u * tt) ^ 2)) := hdiv_le
    _ = (u ^ 2 / (1 + √(1 - (u * tt) ^ 2))) * ts ^ 2 := by ring

/-- Exact three-clock ordering on the low-energy branch `0 < θ < π/2`, `|β| < cos θ`:
1. `0 < D_gap ≤ L(θ, β) / θ ≤ D_SR` everywhere.
2. At rest (`β = 0`): all three clocks equal `1`.
3. For any nonzero velocity (`β ≠ 0`): strict ordering `D_gap < L(θ, β) / θ < D_SR` AND
   the exact non-asymptotic strict bound
   `1 - (L(θ, β) / θ) / D_SR < (1 / 3) * (1 - D_gap / D_SR)`, proving that `1/3` is the
   continuum-limit ratio of leading Taylor coefficients rather than a universal finite-step factor. -/
theorem exact_three_clock_ordering {θ β : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2)
    (hsub : |β| < Real.cos θ) :
    (0 < dGap θ (qStar θ β) ∧
     dGap θ (qStar θ β) ≤ comovingPhase θ β / θ ∧
     comovingPhase θ β / θ ≤ dSR θ (qStar θ β)) ∧
    (β = 0 →
      dGap θ (qStar θ β) = 1 ∧
      comovingPhase θ β / θ = 1 ∧
      dSR θ (qStar θ β) = 1) ∧
    (β ≠ 0 →
      dGap θ (qStar θ β) < comovingPhase θ β / θ ∧
      comovingPhase θ β / θ < dSR θ (qStar θ β) ∧
      1 - (comovingPhase θ β / θ) / dSR θ (qStar θ β) <
        (1 / 3) * (1 - dGap θ (qStar θ β) / dSR θ (qStar θ β))) := by
  have hct_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hβ : |β| < 1 := lt_of_lt_of_le hsub hct_le
  have h1mb : 0 < 1 - β ^ 2 := by
    have := abs_lt.mp hβ
    nlinarith
  have hs_pos : 0 < √(1 - β ^ 2) := Real.sqrt_pos.mpr h1mb
  have hg_pos : 0 < gammaV β := div_pos one_pos hs_pos
  have hinv_g : 1 / gammaV β = √(1 - β ^ 2) := by
    unfold gammaV
    field_simp [hs_pos.ne']
  have hiff := abs_beta_lt_cos_iff hβ h0.le h1
  have hu_lt : |uParam β * Real.tan θ| < 1 := hiff.1.mp hsub
  have h1mu : 0 < 1 - (uParam β * Real.tan θ) ^ 2 := by
    have := abs_lt.mp hu_lt
    nlinarith
  have hsu_pos : 0 < √(1 - (uParam β * Real.tan θ) ^ 2) := Real.sqrt_pos.mpr h1mu
  have hq_id := qStar_and_eps_identity hβ h0.le h1 hsub
  have hcos_q : Real.cos (qStar θ β) = √(1 - (uParam β * Real.tan θ) ^ 2) := hq_id.1
  have hdsr_val : dSR θ (qStar θ β) = 1 / gammaV β := by
    unfold dSR
    rw [hq_id.2.2 h0, hinv_g]
  have hdgap_val : dGap θ (qStar θ β) = (1 / gammaV β) * √(1 - (uParam β * Real.tan θ) ^ 2) := by
    rw [dGap_eq_dSR_mul_cos h0 h1 (qStar θ β), hdsr_val, hcos_q]
  have hint : comovingPhase θ β =
      (1 / gammaV β) * ∫ s in (0 : ℝ)..θ, √(1 - (uParam β * Real.tan s) ^ 2) :=
    comovingPhase_integral hβ h0.le h1 hsub
  have htan_mono : ∀ s ∈ Set.Icc (0 : ℝ) θ, 0 ≤ Real.tan s ∧ Real.tan s ≤ Real.tan θ := by
    intro s hs
    have hnn : 0 ≤ Real.tan s :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two hs.1 (lt_of_le_of_lt hs.2 h1).le
    have hle : Real.tan s ≤ Real.tan θ :=
      Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [hs.1, Real.pi_pos], lt_of_le_of_lt hs.2 h1⟩
        ⟨by linarith [h0, Real.pi_pos], h1⟩ hs.2
    exact ⟨hnn, hle⟩
  have hcont_f : ContinuousOn (fun s => √(1 - (uParam β * Real.tan s) ^ 2)) (Set.Icc 0 θ) := by
    intro s hs
    have hcs : Real.cos s ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 h1⟩).ne'
    have ht : ContinuousAt (fun x => 1 - (uParam β * Real.tan x) ^ 2) s :=
      continuousAt_const.sub ((continuousAt_const.mul (Real.continuousAt_tan.mpr hcs)).pow 2)
    exact ht.sqrt.continuousWithinAt
  have hint_f : IntervalIntegrable (fun s => √(1 - (uParam β * Real.tan s) ^ 2)) volume 0 θ :=
    hcont_f.intervalIntegrable_of_Icc h0.le
  have hle_lo : ∀ s ∈ Set.Icc (0 : ℝ) θ,
      √(1 - (uParam β * Real.tan θ) ^ 2) ≤ √(1 - (uParam β * Real.tan s) ^ 2) := by
    intro s hs
    obtain ⟨ht0, htle⟩ := htan_mono s hs
    apply Real.sqrt_le_sqrt
    have hsq : Real.tan s ^ 2 ≤ Real.tan θ ^ 2 := by nlinarith
    nlinarith [sq_nonneg (uParam β)]
  have hle_hi : ∀ s ∈ Set.Icc (0 : ℝ) θ,
      √(1 - (uParam β * Real.tan s) ^ 2) ≤ 1 := by
    intro s _
    calc
      √(1 - (uParam β * Real.tan s) ^ 2) ≤ √1 :=
        Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (uParam β * Real.tan s)])
      _ = 1 := Real.sqrt_one
  have hlo_int : θ * √(1 - (uParam β * Real.tan θ) ^ 2) ≤
      ∫ s in (0 : ℝ)..θ, √(1 - (uParam β * Real.tan s) ^ 2) := by
    calc
      θ * √(1 - (uParam β * Real.tan θ) ^ 2)
          = ∫ _s in (0 : ℝ)..θ, √(1 - (uParam β * Real.tan θ) ^ 2) := by
            simp [intervalIntegral.integral_const]
      _ ≤ ∫ s in (0 : ℝ)..θ, √(1 - (uParam β * Real.tan s) ^ 2) :=
            intervalIntegral.integral_mono_on h0.le intervalIntegrable_const hint_f hle_lo
  have hhi_int : (∫ s in (0 : ℝ)..θ, √(1 - (uParam β * Real.tan s) ^ 2)) ≤ θ := by
    calc
      ∫ s in (0 : ℝ)..θ, √(1 - (uParam β * Real.tan s) ^ 2)
          ≤ ∫ _s in (0 : ℝ)..θ, (1 : ℝ) :=
            intervalIntegral.integral_mono_on h0.le hint_f intervalIntegrable_const hle_hi
      _ = θ := by simp [intervalIntegral.integral_const]
  have hord : 0 < dGap θ (qStar θ β) ∧
      dGap θ (qStar θ β) ≤ comovingPhase θ β / θ ∧
      comovingPhase θ β / θ ≤ dSR θ (qStar θ β) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hdgap_val]
      positivity
    · rw [hdgap_val, hint]
      rw [le_div_iff₀ h0]
      have := mul_le_mul_of_nonneg_left hlo_int (div_pos one_pos hg_pos).le
      linarith
    · rw [hdsr_val, hint]
      rw [div_le_iff₀ h0]
      have := mul_le_mul_of_nonneg_left hhi_int (div_pos one_pos hg_pos).le
      linarith
  refine ⟨hord, ?_, ?_⟩
  · intro hβ0
    subst hβ0
    have hu0 : uParam 0 = 0 := by unfold uParam; simp
    have hg0 : gammaV 0 = 1 := by unfold gammaV; simp
    rw [hdgap_val, hdsr_val, hint, hu0, hg0]
    simp [h0.ne']
  · intro hβne
    have hu_ne : uParam β ≠ 0 := by
      unfold uParam
      exact mul_ne_zero hg_pos.ne' hβne
    have hu_sq_pos : 0 < uParam β ^ 2 := sq_pos_of_ne_zero hu_ne
    have hhalf_mem : θ / 2 ∈ Set.Icc (0 : ℝ) θ := ⟨by linarith, by linarith⟩
    have htan_half_pos : 0 < Real.tan (θ / 2) := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
        (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩)
    have htan_half_lt : Real.tan (θ / 2) < Real.tan θ :=
      Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith⟩
        ⟨by linarith [Real.pi_pos], h1⟩ (by linarith)
    have hstrict_lo_pt : √(1 - (uParam β * Real.tan θ) ^ 2) <
        √(1 - (uParam β * Real.tan (θ / 2)) ^ 2) := by
      apply Real.sqrt_lt_sqrt h1mu.le
      have hsq : Real.tan (θ / 2) ^ 2 < Real.tan θ ^ 2 := by nlinarith
      nlinarith
    have hstrict_hi_pt : √(1 - (uParam β * Real.tan (θ / 2)) ^ 2) < 1 := by
      calc
        √(1 - (uParam β * Real.tan (θ / 2)) ^ 2) < √1 := by
          apply Real.sqrt_lt_sqrt
          · have hsq_t : Real.tan (θ / 2) ^ 2 ≤ Real.tan θ ^ 2 := by nlinarith
            nlinarith [h1mu, sq_nonneg (uParam β)]
          · nlinarith [sq_pos_of_pos htan_half_pos]
        _ = 1 := Real.sqrt_one
    have hlo_lt : θ * √(1 - (uParam β * Real.tan θ) ^ 2) <
        ∫ s in (0 : ℝ)..θ, √(1 - (uParam β * Real.tan s) ^ 2) := by
      calc
        θ * √(1 - (uParam β * Real.tan θ) ^ 2)
            = ∫ _s in (0 : ℝ)..θ, √(1 - (uParam β * Real.tan θ) ^ 2) := by
              simp [intervalIntegral.integral_const]
        _ < ∫ s in (0 : ℝ)..θ, √(1 - (uParam β * Real.tan s) ^ 2) :=
              intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
                h0 continuousOn_const hcont_f (fun x hx => hle_lo x ⟨hx.1.le, hx.2⟩)
                ⟨θ / 2, hhalf_mem, hstrict_lo_pt⟩
    have hhi_lt : (∫ s in (0 : ℝ)..θ, √(1 - (uParam β * Real.tan s) ^ 2)) < θ := by
      calc
        ∫ s in (0 : ℝ)..θ, √(1 - (uParam β * Real.tan s) ^ 2)
            < ∫ _s in (0 : ℝ)..θ, (1 : ℝ) :=
              intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
                h0 hcont_f continuousOn_const (fun x hx => hle_hi x ⟨hx.1.le, hx.2⟩)
                ⟨θ / 2, hhalf_mem, hstrict_hi_pt⟩
        _ = θ := by simp [intervalIntegral.integral_const]
    -- Exact `< 1/3` ratio bound via `1 - √(1 - y) = y / (1 + √(1 - y))` and `∫₀^θ tan² s ds = tan θ - θ`
    have htan2_int : (∫ s in (0 : ℝ)..θ, Real.tan s ^ 2) = Real.tan θ - θ :=
      integral_tan_sq h0 h1
    have hdenom_pos : 0 < 1 + √(1 - (uParam β * Real.tan θ) ^ 2) := by linarith
    have hdiff_le : ∀ s ∈ Set.Icc (0 : ℝ) θ,
        1 - √(1 - (uParam β * Real.tan s) ^ 2) ≤
          (uParam β ^ 2 / (1 + √(1 - (uParam β * Real.tan θ) ^ 2))) * Real.tan s ^ 2 := by
      intro s hs
      obtain ⟨ht0, htle⟩ := htan_mono s hs
      exact rad_diff_le (uParam β) (Real.tan s) (Real.tan θ) ht0 htle h1mu
    have hcont_t2 : ContinuousOn (fun s => Real.tan s ^ 2) (Set.Icc 0 θ) := by
      intro s hs
      have hcs : Real.cos s ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 h1⟩).ne'
      exact ((Real.continuousAt_tan.mpr hcs).pow 2).continuousWithinAt
    have hint_diff : (∫ s in (0 : ℝ)..θ, (1 - √(1 - (uParam β * Real.tan s) ^ 2))) ≤
        (uParam β ^ 2 / (1 + √(1 - (uParam β * Real.tan θ) ^ 2))) * (Real.tan θ - θ) := by
      calc
        ∫ s in (0 : ℝ)..θ, (1 - √(1 - (uParam β * Real.tan s) ^ 2))
            ≤ ∫ s in (0 : ℝ)..θ,
                (uParam β ^ 2 / (1 + √(1 - (uParam β * Real.tan θ) ^ 2))) * Real.tan s ^ 2 :=
              intervalIntegral.integral_mono_on h0.le (intervalIntegrable_const.sub hint_f)
                ((hcont_t2.intervalIntegrable_of_Icc h0.le).const_mul _) hdiff_le
        _ = (uParam β ^ 2 / (1 + √(1 - (uParam β * Real.tan θ) ^ 2))) *
              ∫ s in (0 : ℝ)..θ, Real.tan s ^ 2 :=
              intervalIntegral.integral_const_mul _ _
        _ = (uParam β ^ 2 / (1 + √(1 - (uParam β * Real.tan θ) ^ 2))) * (Real.tan θ - θ) := by
              rw [htan2_int]
    have htan_strict := tan_sub_self_lt_third_mul_tan_sq h0 h1
    have hfactor_pos : 0 < uParam β ^ 2 / (1 + √(1 - (uParam β * Real.tan θ) ^ 2)) :=
      div_pos hu_sq_pos hdenom_pos
    have hstrict_int : (∫ s in (0 : ℝ)..θ, (1 - √(1 - (uParam β * Real.tan s) ^ 2))) <
        (1 / 3) * θ * (1 - √(1 - (uParam β * Real.tan θ) ^ 2)) := by
      have hrat_th : 1 - √(1 - (uParam β * Real.tan θ) ^ 2) =
          (uParam β ^ 2 / (1 + √(1 - (uParam β * Real.tan θ) ^ 2))) * Real.tan θ ^ 2 := by
        have hsq := Real.sq_sqrt h1mu.le
        set r := √(1 - (uParam β * Real.tan θ) ^ 2)
        field_simp [hdenom_pos.ne']
        linear_combination -hsq
      calc
        ∫ s in (0 : ℝ)..θ, (1 - √(1 - (uParam β * Real.tan s) ^ 2))
            ≤ (uParam β ^ 2 / (1 + √(1 - (uParam β * Real.tan θ) ^ 2))) * (Real.tan θ - θ) :=
              hint_diff
        _ < (uParam β ^ 2 / (1 + √(1 - (uParam β * Real.tan θ) ^ 2))) *
              ((1 / 3) * θ * Real.tan θ ^ 2) :=
              mul_lt_mul_of_pos_left htan_strict hfactor_pos
        _ = (1 / 3) * θ * (1 - √(1 - (uParam β * Real.tan θ) ^ 2)) := by
              rw [hrat_th]
              ring
    have hsub_eq : (∫ s in (0 : ℝ)..θ, (1 - √(1 - (uParam β * Real.tan s) ^ 2))) =
        θ - ∫ s in (0 : ℝ)..θ, √(1 - (uParam β * Real.tan s) ^ 2) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint_f]
      simp [intervalIntegral.integral_const]
    have hinvg_ne : (1 / gammaV β) ≠ 0 := (div_pos one_pos hg_pos).ne'
    refine ⟨?_, ?_, ?_⟩
    · rw [hdgap_val, hint, lt_div_iff₀ h0]
      have := mul_lt_mul_of_pos_left hlo_lt (div_pos one_pos hg_pos)
      linarith
    · rw [hdsr_val, hint, div_lt_iff₀ h0]
      have := mul_lt_mul_of_pos_left hhi_lt (div_pos one_pos hg_pos)
      linarith
    · rw [hdgap_val, hdsr_val, hint]
      have h1_simp : ((1 / gammaV β) * ∫ s in (0 : ℝ)..θ, √(1 - (uParam β * Real.tan s) ^ 2)) / θ /
          (1 / gammaV β) =
          (∫ s in (0 : ℝ)..θ, √(1 - (uParam β * Real.tan s) ^ 2)) / θ := by
        field_simp [hinvg_ne, h0.ne']
      have h2_simp : (1 / gammaV β) * √(1 - (uParam β * Real.tan θ) ^ 2) / (1 / gammaV β) =
          √(1 - (uParam β * Real.tan θ) ^ 2) := by
        field_simp [hinvg_ne]
      rw [h1_simp, h2_simp]
      rw [hsub_eq] at hstrict_int
      have hdiv_lt : (θ - ∫ s in (0 : ℝ)..θ, √(1 - (uParam β * Real.tan s) ^ 2)) / θ <
          ((1 / 3) * θ * (1 - √(1 - (uParam β * Real.tan θ) ^ 2))) / θ :=
        div_lt_div_of_pos_right hstrict_int h0
      have hlhs : 1 - (∫ s in (0 : ℝ)..θ, √(1 - (uParam β * Real.tan s) ^ 2)) / θ =
          (θ - ∫ s in (0 : ℝ)..θ, √(1 - (uParam β * Real.tan s) ^ 2)) / θ := by
        field_simp [h0.ne']
      have hrhs : ((1 / 3) * θ * (1 - √(1 - (uParam β * Real.tan θ) ^ 2))) / θ =
          (1 / 3) * (1 - √(1 - (uParam β * Real.tan θ) ^ 2)) := by
        field_simp [h0.ne']
      linarith

end InnerSegmentation

#print axioms InnerSegmentation.hasDerivAt_betaG_q
#print axioms InnerSegmentation.canonical_and_effective_inertia_identities
#print axioms InnerSegmentation.hasDerivAt_canonical_and_effective_momentum_vs_v
#print axioms InnerSegmentation.clock_inertia_identity
#print axioms InnerSegmentation.branch_symmetry_and_velocity_nogo
#print axioms InnerSegmentation.low_energy_branch_bijection_and_S_of_v
#print axioms InnerSegmentation.limit_point_half_pi_and_divergence
#print axioms InnerSegmentation.exact_three_clock_ordering
