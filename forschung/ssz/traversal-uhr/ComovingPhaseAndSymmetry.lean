import Mathlib
import FiniteTraversalClock
import MixedStateClock

open Real Complex Matrix MeasureTheory Filter Topology
open scoped Matrix

namespace InnerSegmentation

/-! # Integrated Comoving Phase and Symmetric Walk Unitary Conjugation

This module formalizes:
1. **Integrated Comoving Phase (Phase 3):**
   At fixed physical group velocity `|β| < 1`, with `γ = 1 / √(1 - β²)` and `u = γ β`:
   - `abs_beta_lt_cos_iff`: For `0 ≤ θ < π/2`, `|β| < cos θ ↔ |u tan θ| < 1 ↔ γ sin θ < 1`.
   - `qStar_and_eps_identity`: Setting `q*(θ, β) = arcsin(u tan θ)`, we prove
     `cos(q*) = √(1 - u² tan² θ) > 0`, `β_g(θ, q*) = β` (for `θ > 0`), and the smooth
     low-energy branch identity `ε(θ, q*(θ, β)) = arcsin(γ sin θ)` on `0 ≤ θ < π/2`.
   - `hasDerivAt_comovingPhase`: For `L(θ, β) = ε(θ, q*(θ, β)) - β q*(θ, β)`,
     `HasDerivAt (fun s => L s β) ((1 / γ) * √(1 - u² tan² s)) s` for `0 < s < π/2`
     with `|β| < cos s` (and smooth continuation `L_smooth(s, β) = arcsin(γ sin s) - β arcsin(u tan s)`
     has `HasDerivAt` on the entire closed interval `[0, θ]`, including `s = 0`).
   - `comovingPhase_integral`: Exact FTC integral representation
     `L(θ, β) = (1 / γ) * ∫ s in (0 : ℝ)..θ, √(1 - u² tan² s)`.
   - `comovingPhase_upper_bound_and_coeffs`: Exact non-asymptotic bound
     `L(θ, β) ≤ (θ / γ) * (1 - u² θ² / 6)` (exhibiting the `-1/6` vs `-1/2` vs `0` leading
     separation of the three clocks) plus the exact 4th-order termwise integral coefficient
     identity `∫₀^θ (1 - u² s² / 2 - (u²/3 + u⁴/8) s⁴) ds = θ (1 - u² θ² / 6 - (u²/15 + u⁴/40) θ⁴)`.
2. **Operator Ordering & Unitary Invariance (Phase 4):**
   Comparing `U_phys θ q = diag(e^{-iq}, e^{+iq}) * coin θ` with the symmetric split-step walk
   `U_sym θ q = S_half q * coin θ * S_half q` where `S_half q = diag(e^{-iq/2}, e^{+iq/2})`:
   - `S_half_unitary`: `S_half q` is unitary.
   - `U_sym_unitary_conj`: `U_sym θ q = (S_half q)ᴴ * U_phys θ q * S_half q`.
   - `U_sym_eigenstate_bloch_and_mass_invariance`: On `vSym θ q = (S_half q)ᴴ *ᵥ vPlus θ q`,
     `U_sym` has the **exact same eigenvalue** `e^{-i ε(θ, q)}`, `⟨σ_z⟩` and `D_Strom` are
     invariant, the transverse Bloch vector rotates to `(⟨σ_x⟩_sym, ⟨σ_y⟩_sym) = (D_SR, 0)`,
     AND the conjugated mass-coupling operator `M_sym q = (S_half q)ᴴ * σ_x * S_half q`
     equals `cos q • σ_x - sin q • σ_y` and STILL has expectation value `D_gap = D_SR cos q`.
-/

/-! ### 1. Integrated Comoving Phase `L(θ, β)` -/

/-- Lorentz factor `γ(β) = 1 / √(1 - β²)`. -/
noncomputable def gammaV (β : ℝ) : ℝ := 1 / √(1 - β ^ 2)

/-- Proper-velocity parameter `u(β) = γ(β) * β`. -/
noncomputable def uParam (β : ℝ) : ℝ := gammaV β * β

/-- Low-energy branch momentum `q*(θ, β) = arcsin(u(β) * tan θ)` at fixed group velocity `β`. -/
noncomputable def qStar (θ β : ℝ) : ℝ := Real.arcsin (uParam β * Real.tan θ)

/-- Dimensionless comoving phase `L(θ, β) = ε(θ, q*(θ, β)) - β * q*(θ, β)`. -/
noncomputable def comovingPhase (θ β : ℝ) : ℝ := eps θ (qStar θ β) - β * qStar θ β

/-- Smooth odd continuation of `comovingPhase` through `θ = 0`:
`L_smooth(θ, β) = arcsin(γ sin θ) - β * arcsin(u tan θ)`. -/
noncomputable def comovingPhaseSmooth (θ β : ℝ) : ℝ :=
  Real.arcsin (gammaV β * Real.sin θ) - β * qStar θ β

private lemma one_sub_beta_sq_pos {β : ℝ} (hβ : |β| < 1) : 0 < 1 - β ^ 2 := by
  have h := abs_lt.mp hβ
  nlinarith

private lemma gammaV_pos {β : ℝ} (hβ : |β| < 1) : 0 < gammaV β :=
  div_pos one_pos (Real.sqrt_pos.mpr (one_sub_beta_sq_pos hβ))

private lemma one_add_u_sq {β : ℝ} (hβ : |β| < 1) :
    1 + uParam β ^ 2 = gammaV β ^ 2 := by
  have hpos : 0 < 1 - β ^ 2 := one_sub_beta_sq_pos hβ
  unfold uParam gammaV
  have hsq : √(1 - β ^ 2) ^ 2 = 1 - β ^ 2 := Real.sq_sqrt hpos.le
  have hsne : √(1 - β ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hsne]
  nlinarith [hsq]

/-- Equivalence of the low-energy subluminal validity conditions for `0 ≤ θ < π/2` and `|β| < 1`:
`|β| < cos θ ↔ |u tan θ| < 1 ↔ γ sin θ < 1`. -/
theorem abs_beta_lt_cos_iff {θ β : ℝ} (hβ : |β| < 1) (h0 : 0 ≤ θ) (h1 : θ < Real.pi / 2) :
    (|β| < Real.cos θ ↔ |uParam β * Real.tan θ| < 1) ∧
    (|β| < Real.cos θ ↔ gammaV β * Real.sin θ < 1) := by
  have hct : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hst : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hpos : 0 < 1 - β ^ 2 := one_sub_beta_sq_pos hβ
  have hs : 0 < √(1 - β ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq_t := Real.sin_sq_add_cos_sq θ
  have hsq_b : √(1 - β ^ 2) ^ 2 = 1 - β ^ 2 := Real.sq_sqrt hpos.le
  have hkey : (|β| < Real.cos θ ↔ β ^ 2 < Real.cos θ ^ 2) := by
    constructor <;> intro h <;> nlinarith [abs_nonneg β, sq_abs β]
  have h1_iff : |uParam β * Real.tan θ| < 1 ↔ β ^ 2 < Real.cos θ ^ 2 := by
    have htan_nn : 0 ≤ Real.tan θ := Real.tan_nonneg_of_nonneg_of_le_pi_div_two h0 h1.le
    rw [abs_mul, abs_of_nonneg htan_nn]
    unfold uParam gammaV
    rw [abs_mul, abs_of_pos (div_pos one_pos hs), Real.tan_eq_sin_div_cos]
    have hden : 0 < √(1 - β ^ 2) * Real.cos θ := mul_pos hs hct
    have hlhs : 1 / √(1 - β ^ 2) * |β| * (Real.sin θ / Real.cos θ) =
        (|β| * Real.sin θ) / (√(1 - β ^ 2) * Real.cos θ) := by ring
    rw [hlhs, div_lt_one hden]
    have hnn1 : 0 ≤ |β| * Real.sin θ := mul_nonneg (abs_nonneg β) hst
    constructor
    · intro hlt
      have hsq : (|β| * Real.sin θ) ^ 2 < (√(1 - β ^ 2) * Real.cos θ) ^ 2 := by nlinarith
      rw [mul_pow, mul_pow, sq_abs, hsq_b] at hsq
      nlinarith [hsq_t]
    · intro hlt
      have hsq : (|β| * Real.sin θ) ^ 2 < (√(1 - β ^ 2) * Real.cos θ) ^ 2 := by
        rw [mul_pow, mul_pow, sq_abs, hsq_b]
        nlinarith [hsq_t]
      nlinarith
  have h2_iff : gammaV β * Real.sin θ < 1 ↔ β ^ 2 < Real.cos θ ^ 2 := by
    unfold gammaV
    have hlhs : 1 / √(1 - β ^ 2) * Real.sin θ = Real.sin θ / √(1 - β ^ 2) := by ring
    rw [hlhs, div_lt_one hs]
    constructor
    · intro hlt
      have hsq : Real.sin θ ^ 2 < √(1 - β ^ 2) ^ 2 := by nlinarith
      rw [hsq_b] at hsq
      nlinarith [hsq_t]
    · intro hlt
      have hsq : Real.sin θ ^ 2 < √(1 - β ^ 2) ^ 2 := by
        rw [hsq_b]
        nlinarith [hsq_t]
      nlinarith
  exact ⟨hkey.trans h1_iff.symm, hkey.trans h2_iff.symm⟩

/-- Smooth low-energy branch identities at `q*(θ, β)`:
`cos(q*) = √(1 - u² tan² θ)`, `ε(θ, q*) = arcsin(γ sin θ)` on `0 ≤ θ < π/2`,
and `β_g(θ, q*) = β` for `θ > 0`. -/
theorem qStar_and_eps_identity {θ β : ℝ} (hβ : |β| < 1)
    (h0 : 0 ≤ θ) (h1 : θ < Real.pi / 2) (hsub : |β| < Real.cos θ) :
    Real.cos (qStar θ β) = √(1 - (uParam β * Real.tan θ) ^ 2) ∧
    eps θ (qStar θ β) = Real.arcsin (gammaV β * Real.sin θ) ∧
    (0 < θ → betaG θ (qStar θ β) = β) := by
  have hiff := abs_beta_lt_cos_iff hβ h0 h1
  have hu : |uParam β * Real.tan θ| < 1 := hiff.1.mp hsub
  have hg_sin_lt : gammaV β * Real.sin θ < 1 := hiff.2.mp hsub
  have hg : 0 < gammaV β := gammaV_pos hβ
  have hst : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hct : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hcos_q : Real.cos (qStar θ β) = √(1 - (uParam β * Real.tan θ) ^ 2) :=
    Real.cos_arcsin (uParam β * Real.tan θ)
  have hprod_eq : Real.cos θ * √(1 - (uParam β * Real.tan θ) ^ 2) =
      √(1 - (gammaV β * Real.sin θ) ^ 2) := by
    have hinside : Real.cos θ ^ 2 * (1 - (uParam β * Real.tan θ) ^ 2) =
        1 - (gammaV β * Real.sin θ) ^ 2 := by
      rw [mul_pow, Real.tan_eq_sin_div_cos]
      have hsq_t := Real.sin_sq_add_cos_sq θ
      have h1u := one_add_u_sq hβ
      field_simp [hct.ne']
      nlinarith
    rw [← Real.sqrt_sq hct.le, ← Real.sqrt_mul (sq_nonneg _), hinside]
  have heps_eq : eps θ (qStar θ β) = Real.arcsin (gammaV β * Real.sin θ) := by
    unfold eps
    rw [hcos_q, hprod_eq]
    have hnn : 0 ≤ gammaV β * Real.sin θ := mul_nonneg hg.le hst
    rw [← Real.cos_arcsin (gammaV β * Real.sin θ)]
    apply Real.arccos_cos
    · exact Real.arcsin_nonneg.mpr hnn
    · linarith [Real.arcsin_le_pi_div_two (gammaV β * Real.sin θ), Real.pi_pos]
  refine ⟨hcos_q, heps_eq, ?_⟩
  intro hθpos
  unfold betaG
  rw [heps_eq, Real.sin_arcsin (by linarith [mul_nonneg hg.le hst]) hg_sin_lt.le]
  have hsin_q : Real.sin (qStar θ β) = uParam β * Real.tan θ :=
    Real.sin_arcsin (abs_lt.mp hu).1.le (abs_lt.mp hu).2.le
  rw [hsin_q, Real.tan_eq_sin_div_cos]
  unfold uParam
  have hst_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθpos (by linarith)
  field_simp [hct.ne', hg.ne', hst_pos.ne']

/-- Exact derivative of `comovingPhaseSmooth` everywhere on `[0, θ]` (including `s = 0`!):
`d/ds L_smooth(s, β) = (1 / γ) * √(1 - u² tan² s)`. -/
theorem hasDerivAt_comovingPhaseSmooth {s β : ℝ} (hβ : |β| < 1)
    (h0 : 0 ≤ s) (h1 : s < Real.pi / 2) (hsub : |β| < Real.cos s) :
    HasDerivAt (fun t => comovingPhaseSmooth t β)
      ((1 / gammaV β) * √(1 - (uParam β * Real.tan s) ^ 2)) s := by
  have hiff := abs_beta_lt_cos_iff hβ h0 h1
  have hu : |uParam β * Real.tan s| < 1 := hiff.1.mp hsub
  have hg_sin_lt : gammaV β * Real.sin s < 1 := hiff.2.mp hsub
  have hg : 0 < gammaV β := gammaV_pos hβ
  have hct : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hst_nn : 0 ≤ Real.sin s := Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith)
  have hg_sin_gt : -1 < gammaV β * Real.sin s := by linarith [mul_nonneg hg.le hst_nn]
  have hd1 : HasDerivAt (fun t : ℝ => Real.arcsin (gammaV β * Real.sin t))
      ((1 / √(1 - (gammaV β * Real.sin s) ^ 2)) * (gammaV β * Real.cos s)) s := by
    have hinner : HasDerivAt (fun t : ℝ => gammaV β * Real.sin t) (gammaV β * Real.cos s) s :=
      (Real.hasDerivAt_sin s).const_mul (gammaV β)
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_arcsin hg_sin_gt.ne' hg_sin_lt.ne).comp s hinner
  have hd2 : HasDerivAt (fun t : ℝ => β * qStar t β)
      (β * ((1 / √(1 - (uParam β * Real.tan s) ^ 2)) * (uParam β / Real.cos s ^ 2))) s := by
    have htan : HasDerivAt Real.tan (1 / Real.cos s ^ 2) s := Real.hasDerivAt_tan hct.ne'
    have hinner : HasDerivAt (fun t : ℝ => uParam β * Real.tan t)
        (uParam β / Real.cos s ^ 2) s := by
      convert htan.const_mul (uParam β) using 1
      ring
    have hcomp : HasDerivAt (fun t : ℝ => qStar t β)
        ((1 / √(1 - (uParam β * Real.tan s) ^ 2)) * (uParam β / Real.cos s ^ 2)) s := by
      simpa only [qStar, Function.comp_def] using
        (Real.hasDerivAt_arcsin (abs_lt.mp hu).1.ne' (abs_lt.mp hu).2.ne).comp s hinner
    exact hcomp.const_mul β
  have hdiff : HasDerivAt (fun t => comovingPhaseSmooth t β)
      ((1 / √(1 - (gammaV β * Real.sin s) ^ 2)) * (gammaV β * Real.cos s) -
        β * ((1 / √(1 - (uParam β * Real.tan s) ^ 2)) * (uParam β / Real.cos s ^ 2))) s :=
    hd1.sub hd2
  convert hdiff using 1
  have hprod_eq : Real.cos s * √(1 - (uParam β * Real.tan s) ^ 2) =
      √(1 - (gammaV β * Real.sin s) ^ 2) := by
    have hinside : Real.cos s ^ 2 * (1 - (uParam β * Real.tan s) ^ 2) =
        1 - (gammaV β * Real.sin s) ^ 2 := by
      rw [mul_pow, Real.tan_eq_sin_div_cos]
      have hsq_t := Real.sin_sq_add_cos_sq s
      have h1u := one_add_u_sq hβ
      field_simp [hct.ne']
      nlinarith
    rw [← Real.sqrt_sq hct.le, ← Real.sqrt_mul (sq_nonneg _), hinside]
  have hu_pos : 0 < 1 - (uParam β * Real.tan s) ^ 2 := by
    have := abs_lt.mp hu; nlinarith
  set su := √(1 - (uParam β * Real.tan s) ^ 2)
  have hsu_ne : su ≠ 0 := (Real.sqrt_pos.mpr hu_pos).ne'
  have hsq_u : su ^ 2 = 1 - (uParam β * Real.tan s) ^ 2 := Real.sq_sqrt hu_pos.le
  rw [← hprod_eq]
  change 1 / gammaV β * su =
    1 / (Real.cos s * su) * (gammaV β * Real.cos s) -
      β * (1 / su * (uParam β / Real.cos s ^ 2))
  have hsq_t := Real.sin_sq_add_cos_sq s
  have hgb : gammaV β ^ 2 * (1 - β ^ 2) = 1 := by
    unfold gammaV
    have hpos := one_sub_beta_sq_pos hβ
    rw [div_pow, one_pow, Real.sq_sqrt hpos.le]
    field_simp [hpos.ne']
  have hsu_cos : Real.cos s ^ 2 * su ^ 2 = Real.cos s ^ 2 - gammaV β ^ 2 * β ^ 2 * Real.sin s ^ 2 := by
    rw [hsq_u, mul_pow, Real.tan_eq_sin_div_cos]
    unfold uParam
    field_simp [hct.ne']
  unfold uParam
  field_simp [hg.ne', hct.ne', hsu_ne]
  nlinarith [hsu_cos, hsq_t, hgb]

/-- Exact derivative of `comovingPhase` on the open low-energy branch `0 < s < π/2, |β| < cos s`. -/
theorem hasDerivAt_comovingPhase {s β : ℝ} (hβ : |β| < 1)
    (h0 : 0 < s) (h1 : s < Real.pi / 2) (hsub : |β| < Real.cos s) :
    HasDerivAt (fun t => comovingPhase t β)
      ((1 / gammaV β) * √(1 - (uParam β * Real.tan s) ^ 2)) s := by
  have hd := hasDerivAt_comovingPhaseSmooth hβ h0.le h1 hsub
  apply hd.congr_of_eventuallyEq
  have hopen : IsOpen {t : ℝ | 0 < t ∧ t < Real.pi / 2 ∧ |β| < Real.cos t} := by
    refine (isOpen_lt continuous_const continuous_id).inter
      ((isOpen_lt continuous_id continuous_const).inter
        (isOpen_lt continuous_const Real.continuous_cos))
  filter_upwards [hopen.mem_nhds ⟨h0, h1, hsub⟩] with t ht
  unfold comovingPhase comovingPhaseSmooth
  rw [(qStar_and_eps_identity hβ ht.1.le ht.2.1 ht.2.2).2.1]

/-- **Exact Integral Representation of the Comoving Phase:**
For `|β| < 1`, `0 ≤ θ < π/2`, and `|β| < cos θ`,
`L(θ, β) = (1 / γ) * ∫ s in (0 : ℝ)..θ, √(1 - u² tan² s)`. -/
theorem comovingPhase_integral {θ β : ℝ} (hβ : |β| < 1)
    (h0 : 0 ≤ θ) (h1 : θ < Real.pi / 2) (hsub : |β| < Real.cos θ) :
    comovingPhase θ β =
      (1 / gammaV β) * ∫ s in (0 : ℝ)..θ, √(1 - (uParam β * Real.tan s) ^ 2) := by
  have hcos_mono : ∀ s ∈ Set.uIcc (0 : ℝ) θ, |β| < Real.cos s := by
    intro s hs
    rw [Set.uIcc_of_le h0] at hs
    have hle : Real.cos θ ≤ Real.cos s :=
      Real.strictAntiOn_cos.antitoneOn ⟨hs.1, by linarith [hs.2]⟩ ⟨h0, by linarith⟩ hs.2
    linarith
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) θ,
      HasDerivAt (fun t => comovingPhaseSmooth t β)
        ((1 / gammaV β) * √(1 - (uParam β * Real.tan s) ^ 2)) s := by
    intro s hs
    have hsub_s := hcos_mono s hs
    rw [Set.uIcc_of_le h0] at hs
    exact hasDerivAt_comovingPhaseSmooth hβ hs.1 (lt_of_le_of_lt hs.2 h1) hsub_s
  have hcont : ContinuousOn (fun s => (1 / gammaV β) * √(1 - (uParam β * Real.tan s) ^ 2))
      (Set.uIcc (0 : ℝ) θ) := by
    apply ContinuousOn.mul continuousOn_const
    apply ContinuousOn.sqrt
    apply ContinuousOn.sub continuousOn_const
    apply ContinuousOn.pow
    apply ContinuousOn.mul continuousOn_const
    intro s hs
    rw [Set.uIcc_of_le h0] at hs
    have hct : Real.cos s ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 h1⟩).ne'
    exact (Real.continuousAt_tan.mpr hct).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
  have hzero : comovingPhaseSmooth 0 β = 0 := by
    simp [comovingPhaseSmooth, qStar, Real.sin_zero, Real.tan_zero, Real.arcsin_zero]
  have hmatch : comovingPhase θ β = comovingPhaseSmooth θ β := by
    unfold comovingPhase comovingPhaseSmooth
    rw [(qStar_and_eps_identity hβ h0 h1 hsub).2.1]
  calc
    comovingPhase θ β = comovingPhaseSmooth θ β - comovingPhaseSmooth 0 β := by
      rw [hmatch, hzero, sub_zero]
    _ = ∫ s in (0 : ℝ)..θ, (1 / gammaV β) * √(1 - (uParam β * Real.tan s) ^ 2) := hftc.symm
    _ = (1 / gammaV β) * ∫ s in (0 : ℝ)..θ, √(1 - (uParam β * Real.tan s) ^ 2) :=
      intervalIntegral.integral_const_mul _ _

/-- **Three-Clock Leading-Order Separation:**
For `0 < θ < π/2`, `|β| < cos θ`:
1. `L(θ, β) ≤ (θ / γ) * (1 - u² θ² / 6)` (non-asymptotic integral bound for the comoving phase).
2. `D_gap / D_SR ≤ 1 - u² θ² / 2` (three times stronger 2nd-order deficit than `L / θ`, vs `0` for `D_Strom`).
3. Exact 4th-order termwise integral coefficient identity matching
   `θ * (1 - u² θ² / 6 - (u² / 15 + u⁴ / 40) θ⁴)`. -/
theorem comovingPhase_three_clock_comparison {θ β : ℝ} (hβ : |β| < 1)
    (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (hsub : |β| < Real.cos θ) :
    comovingPhase θ β ≤ (θ / gammaV β) * (1 - uParam β ^ 2 * θ ^ 2 / 6) ∧
    dGap θ (qStar θ β) / dSR θ (qStar θ β) ≤ 1 - uParam β ^ 2 * θ ^ 2 / 2 ∧
    (∫ s in (0 : ℝ)..θ, (1 - uParam β ^ 2 * s ^ 2 / 2 -
        (uParam β ^ 2 / 3 + uParam β ^ 4 / 8) * s ^ 4)) =
      θ * (1 - uParam β ^ 2 * θ ^ 2 / 6 - (uParam β ^ 2 / 15 + uParam β ^ 4 / 40) * θ ^ 4) := by
  have hg : 0 < gammaV β := gammaV_pos hβ
  have hle_tan : ∀ s : ℝ, 0 ≤ s → s < Real.pi / 2 → s ≤ Real.tan s := by
    intro s hs0 hs1
    have hmono : MonotoneOn (fun t : ℝ => Real.tan t - t) (Set.Ico 0 (Real.pi / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ico 0 (Real.pi / 2))
      · intro t ht
        have hct : Real.cos t ≠ 0 :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩).ne'
        exact ((Real.continuousAt_tan.mpr hct).sub continuousAt_id).continuousWithinAt
      · intro t ht
        rw [interior_Ico] at ht
        have hct : Real.cos t ≠ 0 :=
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩).ne'
        exact ((Real.hasDerivAt_tan hct).sub (hasDerivAt_id' t)).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ico] at ht
        have hct : 0 < Real.cos t := Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1], ht.2⟩
        have hd : HasDerivAt (fun x : ℝ => Real.tan x - x) (1 / Real.cos t ^ 2 - 1) t :=
          (Real.hasDerivAt_tan hct.ne').sub (hasDerivAt_id' t)
        rw [hd.deriv]
        have hcsq : Real.cos t ^ 2 ≤ 1 := by nlinarith [Real.cos_le_one t, Real.neg_one_le_cos t]
        have hge : 1 ≤ 1 / Real.cos t ^ 2 := by
          rw [le_div_iff₀ (sq_pos_of_pos hct), one_mul]
          exact hcsq
        linarith
    have h0mem : (0 : ℝ) ∈ Set.Ico 0 (Real.pi / 2) := ⟨le_rfl, by linarith [Real.pi_pos]⟩
    have hsmem : s ∈ Set.Ico 0 (Real.pi / 2) := ⟨hs0, hs1⟩
    have h := hmono h0mem hsmem hs0
    simp only [Real.tan_zero, sub_zero] at h
    linarith
  have hsqrt_le : ∀ x : ℝ, x ≤ 1 → √(1 - x) ≤ 1 - x / 2 := by
    intro x hx
    have hnn : 0 ≤ 1 - x := by linarith
    have hrhs : 0 ≤ 1 - x / 2 := by linarith
    have hsq : √(1 - x) ^ 2 ≤ (1 - x / 2) ^ 2 := by
      rw [Real.sq_sqrt hnn]
      nlinarith [sq_nonneg x]
    nlinarith [Real.sqrt_nonneg (1 - x)]
  have hbound1 : comovingPhase θ β ≤ (θ / gammaV β) * (1 - uParam β ^ 2 * θ ^ 2 / 6) := by
    rw [comovingPhase_integral hβ h0.le h1 hsub]
    have hcont_lhs : ContinuousOn (fun s => √(1 - (uParam β * Real.tan s) ^ 2)) (Set.uIcc 0 θ) := by
      apply ContinuousOn.sqrt
      apply ContinuousOn.sub continuousOn_const
      apply ContinuousOn.pow
      apply ContinuousOn.mul continuousOn_const
      intro s hs
      rw [Set.uIcc_of_le h0.le] at hs
      have hct : Real.cos s ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith [hs.1], lt_of_le_of_lt hs.2 h1⟩).ne'
      exact (Real.continuousAt_tan.mpr hct).continuousWithinAt
    have hcont_rhs : ContinuousOn (fun s => 1 - uParam β ^ 2 * s ^ 2 / 2) (Set.uIcc 0 θ) := by
      fun_prop
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) θ,
        √(1 - (uParam β * Real.tan s) ^ 2) ≤ 1 - uParam β ^ 2 * s ^ 2 / 2 := by
      intro s hs
      have hs1 : s < Real.pi / 2 := lt_of_le_of_lt hs.2 h1
      have hsub_s : |β| < Real.cos s := by
        have hle : Real.cos θ ≤ Real.cos s :=
          Real.strictAntiOn_cos.antitoneOn ⟨hs.1, by linarith [hs.2]⟩ ⟨h0.le, by linarith⟩ hs.2
        linarith
      have hu_s : |uParam β * Real.tan s| < 1 := (abs_beta_lt_cos_iff hβ hs.1 hs1).1.mp hsub_s
      have hu2_le : (uParam β * Real.tan s) ^ 2 ≤ 1 := by
        have := abs_lt.mp hu_s; nlinarith
      have htan_ge : s ≤ Real.tan s := hle_tan s hs.1 hs1
      have hsq_ge : s ^ 2 ≤ Real.tan s ^ 2 := by nlinarith [hs.1]
      calc
        √(1 - (uParam β * Real.tan s) ^ 2)
          ≤ 1 - (uParam β * Real.tan s) ^ 2 / 2 := hsqrt_le _ hu2_le
        _ ≤ 1 - uParam β ^ 2 * s ^ 2 / 2 := by
            rw [mul_pow]
            nlinarith [sq_nonneg (uParam β)]
    have hint_le := intervalIntegral.integral_mono_on h0.le
      (hcont_lhs.intervalIntegrable (μ := volume))
      (hcont_rhs.intervalIntegrable (μ := volume)) hpt
    have hint_rhs : (∫ s in (0 : ℝ)..θ, (1 - uParam β ^ 2 * s ^ 2 / 2)) =
        θ * (1 - uParam β ^ 2 * θ ^ 2 / 6) := by
      have hF : ∀ s ∈ Set.uIcc (0 : ℝ) θ,
          HasDerivAt (fun t : ℝ => t - uParam β ^ 2 * t ^ 3 / 6)
            (1 - uParam β ^ 2 * s ^ 2 / 2) s := by
        intro s _
        have d2 : HasDerivAt (fun t : ℝ => uParam β ^ 2 * t ^ 3 / 6)
            (uParam β ^ 2 * (3 * s ^ 2) / 6) s :=
          ((hasDerivAt_pow 3 s).const_mul (uParam β ^ 2)).div_const 6
        convert (hasDerivAt_id' s).sub d2 using 1
        ring
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (hcont_rhs.intervalIntegrable (μ := volume))
      rw [hftc]
      ring
    rw [hint_rhs] at hint_le
    have hmul := mul_le_mul_of_nonneg_left hint_le (div_nonneg zero_le_one hg.le)
    calc
      1 / gammaV β * ∫ s in (0 : ℝ)..θ, √(1 - (uParam β * Real.tan s) ^ 2)
        ≤ 1 / gammaV β * (θ * (1 - uParam β ^ 2 * θ ^ 2 / 6)) := hmul
      _ = θ / gammaV β * (1 - uParam β ^ 2 * θ ^ 2 / 6) := by ring
  have hbound2 : dGap θ (qStar θ β) / dSR θ (qStar θ β) ≤ 1 - uParam β ^ 2 * θ ^ 2 / 2 := by
    rw [dGap_div_dSR h0 h1 (qStar θ β), (qStar_and_eps_identity hβ h0.le h1 hsub).1]
    have hu : |uParam β * Real.tan θ| < 1 := (abs_beta_lt_cos_iff hβ h0.le h1).1.mp hsub
    have hu2_le : (uParam β * Real.tan θ) ^ 2 ≤ 1 := by
      have := abs_lt.mp hu; nlinarith
    have htan_ge : θ ≤ Real.tan θ := hle_tan θ h0.le h1
    have hsq_ge : θ ^ 2 ≤ Real.tan θ ^ 2 := by nlinarith [h0]
    calc
      √(1 - (uParam β * Real.tan θ) ^ 2)
        ≤ 1 - (uParam β * Real.tan θ) ^ 2 / 2 := hsqrt_le _ hu2_le
      _ ≤ 1 - uParam β ^ 2 * θ ^ 2 / 2 := by
          rw [mul_pow]
          nlinarith [sq_nonneg (uParam β)]
  have hint4 : (∫ s in (0 : ℝ)..θ, (1 - uParam β ^ 2 * s ^ 2 / 2 -
        (uParam β ^ 2 / 3 + uParam β ^ 4 / 8) * s ^ 4)) =
      θ * (1 - uParam β ^ 2 * θ ^ 2 / 6 - (uParam β ^ 2 / 15 + uParam β ^ 4 / 40) * θ ^ 4) := by
    have hF : ∀ s ∈ Set.uIcc (0 : ℝ) θ,
        HasDerivAt (fun t : ℝ => t - uParam β ^ 2 * t ^ 3 / 6 -
            (uParam β ^ 2 / 15 + uParam β ^ 4 / 40) * t ^ 5)
          (1 - uParam β ^ 2 * s ^ 2 / 2 - (uParam β ^ 2 / 3 + uParam β ^ 4 / 8) * s ^ 4) s := by
      intro s _
      have d2 : HasDerivAt (fun t : ℝ => uParam β ^ 2 * t ^ 3 / 6)
          (uParam β ^ 2 * (3 * s ^ 2) / 6) s :=
        ((hasDerivAt_pow 3 s).const_mul (uParam β ^ 2)).div_const 6
      have d4 : HasDerivAt (fun t : ℝ => (uParam β ^ 2 / 15 + uParam β ^ 4 / 40) * t ^ 5)
          ((uParam β ^ 2 / 15 + uParam β ^ 4 / 40) * (5 * s ^ 4)) s :=
        (hasDerivAt_pow 5 s).const_mul _
      convert ((hasDerivAt_id' s).sub d2).sub d4 using 1
      ring
    have hcont4 : ContinuousOn (fun s : ℝ => 1 - uParam β ^ 2 * s ^ 2 / 2 -
        (uParam β ^ 2 / 3 + uParam β ^ 4 / 8) * s ^ 4) (Set.uIcc 0 θ) := by fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont4.intervalIntegrable (μ := volume))]
    ring
  exact ⟨hbound1, hbound2, hint4⟩

/-! ### 2. Operator Ordering & Unitary Conjugation (`U_phys` vs `U_sym`) -/

/-- Half-shift diagonal unitary `S_half q = diag(e^{-iq/2}, e^{+iq/2})`. -/
noncomputable def S_half (q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![Complex.exp (-(Complex.I * ((q : ℂ) / 2))),
    Complex.exp (Complex.I * ((q : ℂ) / 2))]

/-- Symmetric split-step Fourier walk `U_sym θ q = S_half q * coin θ * S_half q`. -/
noncomputable def U_sym (θ q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  S_half q * ReferenceQuantumWalk.coin θ * S_half q

/-- Conjugated eigenstate `vSym θ q = (S_half q)ᴴ *ᵥ vPlus θ q`. -/
noncomputable def vSym (θ q : ℝ) : Fin 2 → ℂ := (S_half q)ᴴ *ᵥ vPlus θ q

/-- Conjugated mass-coupling operator `M_sym q = (S_half q)ᴴ * σ_x * S_half q`. -/
noncomputable def M_sym (q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (S_half q)ᴴ * sigmaX * S_half q

private lemma conj_exp_I_half (q : ℝ) :
    starRingEnd ℂ (Complex.exp (Complex.I * ((q : ℂ) / 2))) =
      Complex.exp (-(Complex.I * ((q : ℂ) / 2))) := by
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]

private lemma conj_exp_neg_I_half (q : ℝ) :
    starRingEnd ℂ (Complex.exp (-(Complex.I * ((q : ℂ) / 2)))) =
      Complex.exp (Complex.I * ((q : ℂ) / 2)) := by
  rw [← Complex.exp_conj]
  congr 1
  simp [Complex.conj_I, Complex.conj_ofReal, map_ofNat]

private lemma normSq_exp_I_half (q : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * ((q : ℂ) / 2))) = 1 := by
  have he : Complex.exp (Complex.I * ((q : ℂ) / 2)) =
      (Real.cos (q / 2) : ℂ) + Complex.I * (Real.sin (q / 2) : ℂ) := by
    rw [show Complex.I * ((q : ℂ) / 2) = ((q / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
    simp [mul_comm]
  rw [he]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [Real.cos_sq_add_sin_sq (q / 2)]

private lemma normSq_exp_neg_I_half (q : ℝ) :
    Complex.normSq (Complex.exp (-(Complex.I * ((q : ℂ) / 2)))) = 1 := by
  rw [← conj_exp_I_half, Complex.normSq_conj, normSq_exp_I_half]

/-- `S_half q` is unitary: `(S_half q)ᴴ * S_half q = 1` and `S_half q * (S_half q)ᴴ = 1`. -/
theorem S_half_unitary (q : ℝ) :
    (S_half q)ᴴ * S_half q = 1 ∧ S_half q * (S_half q)ᴴ = 1 := by
  have h1 : Complex.exp (Complex.I * ((q : ℂ) / 2)) *
      Complex.exp (-(Complex.I * ((q : ℂ) / 2))) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have h2 : Complex.exp (-(Complex.I * ((q : ℂ) / 2))) *
      Complex.exp (Complex.I * ((q : ℂ) / 2)) = 1 := by
    rw [mul_comm]; exact h1
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S_half, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal]
    · rw [conj_exp_neg_I_half, h1]
    · rw [conj_exp_I_half, h2]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S_half, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal]
    · rw [conj_exp_neg_I_half, h2]
    · rw [conj_exp_I_half, h1]

/-- Exact unitary conjugation: `U_sym θ q = (S_half q)ᴴ * U_phys θ q * S_half q`. -/
theorem U_sym_unitary_conj (θ q : ℝ) :
    U_sym θ q = (S_half q)ᴴ * U_phys θ q * S_half q := by
  have hsq : S_half q * S_half q =
      Matrix.diagonal ![Complex.exp (-Complex.I * q), Complex.exp (Complex.I * q)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [S_half, Matrix.mul_apply, Matrix.diagonal]
    · rw [← Complex.exp_add]; congr 1; ring
    · rw [← Complex.exp_add]; congr 1; ring
  have hU : U_phys θ q = S_half q * S_half q * ReferenceQuantumWalk.coin θ := by
    unfold U_phys
    rw [hsq]
  rw [hU]
  calc
    U_sym θ q = S_half q * ReferenceQuantumWalk.coin θ * S_half q := rfl
    _ = ((S_half q)ᴴ * S_half q) * S_half q * ReferenceQuantumWalk.coin θ * S_half q := by
        rw [(S_half_unitary q).1, Matrix.one_mul]
    _ = (S_half q)ᴴ * (S_half q * S_half q * ReferenceQuantumWalk.coin θ) * S_half q := by
        simp only [Matrix.mul_assoc]

/-- Exact formula for the conjugated mass-coupling operator:
`M_sym q = (S_half q)ᴴ * σ_x * S_half q = cos q • σ_x - sin q • σ_y`. -/
theorem M_sym_eq_rotated_pauli (q : ℝ) :
    M_sym q = (Real.cos q : ℂ) • sigmaX - (Real.sin q : ℂ) • sigmaY := by
  have he1 : Complex.exp (Complex.I * ((q : ℂ) / 2)) *
      Complex.exp (Complex.I * ((q : ℂ) / 2)) =
      (Real.cos q : ℂ) + Complex.I * (Real.sin q : ℂ) := by
    rw [← Complex.exp_add, show Complex.I * ((q : ℂ) / 2) +
      Complex.I * ((q : ℂ) / 2) = (q : ℂ) * Complex.I by ring,
      Complex.exp_mul_I]
    simp [mul_comm]
  have he2 : Complex.exp (-(Complex.I * ((q : ℂ) / 2))) *
      Complex.exp (-(Complex.I * ((q : ℂ) / 2))) =
      (Real.cos q : ℂ) - Complex.I * (Real.sin q : ℂ) := by
    rw [← Complex.exp_add, show -(Complex.I * ((q : ℂ) / 2)) +
      -(Complex.I * ((q : ℂ) / 2)) = ((-q : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp [sub_eq_add_neg, mul_comm]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [M_sym, S_half, sigmaX, sigmaY, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two, Matrix.diagonal]
  · rw [conj_exp_neg_I_half, he1]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin]; ring
  · rw [conj_exp_I_half, he2]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin]; ring

/-- **Phase 4 Main Theorem (Eigenvalue, Bloch Rotation, and Mass-Response Invariance):**
On `vSym θ q = (S_half q)ᴴ *ᵥ vPlus θ q`:
1. `U_sym θ q` has the **exact same eigenvalue** `e^{-i ε(θ, q)}`.
2. `S_sym = S`, `J_sym = J` (so `⟨σ_z⟩` and `D_Strom = D_SR` are unchanged).
3. The transverse Bloch vector rotates cleanly to `(⟨σ_x⟩_sym, ⟨σ_y⟩_sym) = (D_SR, 0)`.
4. Yet the expectation value of the transformed mass-coupling operator `M_sym q`
   is **STILL** `D_gap = D_SR * cos q` — unitary conjugation cannot eliminate `cos q`. -/
theorem U_sym_eigenstate_bloch_and_mass_invariance {θ : ℝ}
    (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (q : ℝ) :
    let v := vSym θ q
    let S := Complex.normSq (v 0) + Complex.normSq (v 1)
    let J := Complex.normSq (v 0) - Complex.normSq (v 1)
    let sx := 2 * (starRingEnd ℂ (v 0) * v 1).re / S
    let sy := 2 * (starRingEnd ℂ (v 0) * v 1).im / S
    let mExp := (dotProduct (star v) ((M_sym q).mulVec v)).re / S
    (U_sym θ q).mulVec v = Complex.exp (-Complex.I * eps θ q) • v ∧
    0 < S ∧
    J / S = betaG θ q ∧
    √(S ^ 2 - J ^ 2) / S = dSR θ q ∧
    sx = dSR θ q ∧
    sy = 0 ∧
    mExp = dGap θ q := by
  dsimp only
  have htr := walk_eigenstate_bloch_trinity h0 h1 q
  have heig : (U_sym θ q).mulVec (vSym θ q) =
      Complex.exp (-Complex.I * eps θ q) • vSym θ q := by
    unfold vSym
    rw [U_sym_unitary_conj, Matrix.mulVec_mulVec]
    have hmul : (S_half q)ᴴ * U_phys θ q * S_half q * (S_half q)ᴴ = (S_half q)ᴴ * U_phys θ q := by
      calc
        (S_half q)ᴴ * U_phys θ q * S_half q * (S_half q)ᴴ
          = (S_half q)ᴴ * U_phys θ q * (S_half q * (S_half q)ᴴ) := by simp only [Matrix.mul_assoc]
        _ = (S_half q)ᴴ * U_phys θ q := by rw [(S_half_unitary q).2, Matrix.mul_one]
    rw [hmul, ← Matrix.mulVec_mulVec, walk_eigenstate_eq h0 h1 q, Matrix.mulVec_smul]
  have hv0 : vSym θ q 0 = Complex.exp (Complex.I * ((q : ℂ) / 2)) * vPlus θ q 0 := by
    simp [vSym, S_half, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.diagonal]
    left
    exact conj_exp_neg_I_half q
  have hv1 : vSym θ q 1 = Complex.exp (-(Complex.I * ((q : ℂ) / 2))) * vPlus θ q 1 := by
    simp [vSym, S_half, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      Matrix.diagonal]
    left
    exact conj_exp_I_half q
  have hρ0 : Complex.normSq (vSym θ q 0) = Complex.normSq (vPlus θ q 0) := by
    rw [hv0, map_mul, normSq_exp_I_half, one_mul]
  have hρ1 : Complex.normSq (vSym θ q 1) = Complex.normSq (vPlus θ q 1) := by
    rw [hv1, map_mul, normSq_exp_neg_I_half, one_mul]
  have hcross : starRingEnd ℂ (vSym θ q 0) * vSym θ q 1 =
      ((Real.cos q : ℂ) - Complex.I * (Real.sin q : ℂ)) *
        (starRingEnd ℂ (vPlus θ q 0) * vPlus θ q 1) := by
    rw [hv0, hv1, map_mul, conj_exp_I_half]
    have he2 : Complex.exp (-(Complex.I * ((q : ℂ) / 2))) *
        Complex.exp (-(Complex.I * ((q : ℂ) / 2))) =
        (Real.cos q : ℂ) - Complex.I * (Real.sin q : ℂ) := by
      rw [← Complex.exp_add, show -(Complex.I * ((q : ℂ) / 2)) +
        -(Complex.I * ((q : ℂ) / 2)) = ((-q : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_mul_I]
      simp [sub_eq_add_neg, mul_comm]
    calc
      Complex.exp (-(Complex.I * ((q : ℂ) / 2))) * starRingEnd ℂ (vPlus θ q 0) *
          (Complex.exp (-(Complex.I * ((q : ℂ) / 2))) * vPlus θ q 1)
        = (Complex.exp (-(Complex.I * ((q : ℂ) / 2))) *
            Complex.exp (-(Complex.I * ((q : ℂ) / 2)))) *
            (starRingEnd ℂ (vPlus θ q 0) * vPlus θ q 1) := by ring
      _ = _ := by rw [he2]
  set S0 := Complex.normSq (vPlus θ q 0) + Complex.normSq (vPlus θ q 1)
  have hS0_pos : 0 < S0 := htr.1
  set w : ℂ := starRingEnd ℂ (vPlus θ q 0) * vPlus θ q 1
  have hre0 : 2 * w.re = S0 * (dSR θ q * Real.cos q) := by
    have h1' : 2 * w.re / S0 = dSR θ q * Real.cos q := by
      rw [← dGap_eq_dSR_mul_cos h0 h1 q]
      exact htr.2.2.2.1
    rw [← h1']
    field_simp [hS0_pos.ne']
  have him0 : 2 * w.im = S0 * (dSR θ q * Real.sin q) := by
    have h1' : 2 * w.im / S0 = dSR θ q * Real.sin q := htr.2.2.2.2.1
    rw [← h1']
    field_simp [hS0_pos.ne']
  have hre_sym : 2 * (starRingEnd ℂ (vSym θ q 0) * vSym θ q 1).re = S0 * dSR θ q := by
    rw [hcross]
    simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    have hsq_q := Real.sin_sq_add_cos_sq q
    linear_combination Real.cos q * hre0 + Real.sin q * him0 + S0 * dSR θ q * hsq_q
  have him_sym : 2 * (starRingEnd ℂ (vSym θ q 0) * vSym θ q 1).im = 0 := by
    rw [hcross]
    simp only [Complex.mul_im, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination Real.cos q * him0 - Real.sin q * hre0
  have hsx_sym : 2 * (starRingEnd ℂ (vSym θ q 0) * vSym θ q 1).re /
      (Complex.normSq (vSym θ q 0) + Complex.normSq (vSym θ q 1)) = dSR θ q := by
    rw [hρ0, hρ1]
    change 2 * (starRingEnd ℂ (vSym θ q 0) * vSym θ q 1).re / S0 = dSR θ q
    rw [hre_sym]
    field_simp [hS0_pos.ne']
  have hsy_sym : 2 * (starRingEnd ℂ (vSym θ q 0) * vSym θ q 1).im /
      (Complex.normSq (vSym θ q 0) + Complex.normSq (vSym θ q 1)) = 0 := by
    rw [hρ0, hρ1]
    change 2 * (starRingEnd ℂ (vSym θ q 0) * vSym θ q 1).im / S0 = 0
    rw [him_sym, zero_div]
  have hm_re : (dotProduct (star (vSym θ q)) ((M_sym q).mulVec (vSym θ q))).re =
      Real.cos q * (2 * (starRingEnd ℂ (vSym θ q 0) * vSym θ q 1).re) -
      Real.sin q * (2 * (starRingEnd ℂ (vSym θ q 0) * vSym θ q 1).im) := by
    rw [M_sym_eq_rotated_pauli]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, sigmaX, sigmaY,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re]
    ring
  have hmExp : (dotProduct (star (vSym θ q)) ((M_sym q).mulVec (vSym θ q))).re /
      (Complex.normSq (vSym θ q 0) + Complex.normSq (vSym θ q 1)) = dGap θ q := by
    rw [hm_re, hre_sym, him_sym, hρ0, hρ1, dGap_eq_dSR_mul_cos h0 h1 q]
    change (Real.cos q * (S0 * dSR θ q) - Real.sin q * 0) / S0 = dSR θ q * Real.cos q
    field_simp [hS0_pos.ne']
    ring
  refine ⟨heig, ?_, ?_, ?_, hsx_sym, hsy_sym, hmExp⟩
  · rw [hρ0, hρ1]; exact htr.1
  · rw [hρ0, hρ1]; exact htr.2.1
  · rw [hρ0, hρ1]; exact htr.2.2.1

end InnerSegmentation

#print axioms InnerSegmentation.abs_beta_lt_cos_iff
#print axioms InnerSegmentation.qStar_and_eps_identity
#print axioms InnerSegmentation.hasDerivAt_comovingPhaseSmooth
#print axioms InnerSegmentation.hasDerivAt_comovingPhase
#print axioms InnerSegmentation.comovingPhase_integral
#print axioms InnerSegmentation.comovingPhase_three_clock_comparison
#print axioms InnerSegmentation.S_half_unitary
#print axioms InnerSegmentation.U_sym_unitary_conj
#print axioms InnerSegmentation.M_sym_eq_rotated_pauli
#print axioms InnerSegmentation.U_sym_eigenstate_bloch_and_mass_invariance
