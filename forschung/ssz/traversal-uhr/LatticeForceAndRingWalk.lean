import Mathlib
import ReferenceQuantumWalk
import FiniteTraversalClock
import DynamicalInertiaAndBranches

open Real Complex Matrix MeasureTheory Filter Topology Set
open scoped Matrix BigOperators

namespace InnerSegmentation

/-! # Discrete Lattice Force Coupling, Ring Walk, and Inner/Outer IBP Separation

This module formalizes (zero `sorry`, `-DwarningAsError=true`, standard axioms only):

1. **Direct bridge from archived `ReferenceQuantumWalk.update` on `ℤ` to `U_phys` (`lineStep_planeWave_eq_U_phys`):**
   On a plane wave `planeWave q v`, one step of `ReferenceQuantumWalk.update` acts identically by
   `U_phys θ q *ᵥ v`.
2. **Discrete Peierls uniform-force coupling (`peierlsKick_shifts_quasimomentum`,
   `adiabatic_work_energy_and_effective_force_mismatch`):**
   - Applying the unitary linear-potential phase kick `e^{i δq n}` shifts canonical quasimomentum
     **exactly** by `q ↦ q + δq` while preserving local spinor density.
   - Along the Peierls-forced trajectory `q(t) = q₀ + (F a / ℏ) t` (`dp/dt = F`):
     - Canonical energy `E(t) = (ℏ/τ) ε(θ, q(t))` obeys the exact work-energy theorem `dE/dt = v_g F`.
     - Group velocity obeys `dv_g/dt = F / m_{∥,kan}` (Bloch turnaround at `q = π/2`).
     - Effective momentum `P_eff(t) = (ℏ/a) cos θ sin(q(t))` and effective energy
       `E_eff(t) = (ℏ/τ) sin(ε(θ, q(t)))` instead experience `dP_eff/dt = F cos θ cos q` and
       `dE_eff/dt = v_g (F cos θ cos q)` — proving the exact force mismatch `F_eff ≠ F`.
3. **Discrete translation symmetry & non-additivity of `P_eff` (`translation_symmetry_and_effective_nonadditivity`):**
   `ReferenceQuantumWalk.update` commutes with integer lattice translation; two-body translation
   invariance conserves total canonical quasimomentum `q₁ + q₂ (mod 2π)`, whereas
   `P_eff(q₁ + q₂) ≠ P_eff(q₁) + P_eff(q₂)` (explicit witness `q₁ = q₂ = π/4`).
4. **True periodic Ring Walk on `ZMod N` (`ringStep_unitary_and_reversible`,
   `ringStep_quantized_bloch_eigenmode`, `ring_rotating_detector_sagnac_coupling`):**
   - Exact unitarity, reversibility, and probability conservation on `ZMod N` for every `N ≥ 1`.
   - Exact quantized Bloch eigenmodes `q_m = 2π m / N` with eigenvalue `e^{-i ε(θ, q_m)}`.
   - Exact counter-propagating rotating-detector Sagnac phase splitting `Φ₋ - Φ₊ = 2 q_m β_D`.
5. **Inner/outer integration-by-parts separation (`inner_outer_ibp_separation`):**
   Exact product-rule + IBP decomposition of `∫ w(t) (-d/dt log D(t)) dt` into boundary,
   inner-segmentation, and outer-segmentation integrals, plus exact cancellation of the outer
   channel on constant-potential circular platforms (`S_out' ≡ 0`).
6. **Exact structural bridge to original SSZ `N' = 4(1 + Ξ)`, `D = 4/N'` (`ssz_original_N_prime_clock_bridge`):**
   Proves that at finite lattice phase `0 < |q| < π/2`, a single scalar `N' = 4(1 + Ξ)` cannot
   simultaneously match `D_Strom` and `D_gap`, and expresses `m_{∥,kan}/m_{i,0} = (1+Ξ_Strom)²(1+Ξ_gap)`.
-/

/-! ### 1. Archived `ReferenceQuantumWalk.update` on `ℤ` and Peierls Force Coupling -/

/-- Homogeneous 1D quantum-walk step on `ℤ` directly instantiating `ReferenceQuantumWalk.update`. -/
noncomputable def lineStep (θ : ℝ) :
    ReferenceQuantumWalk.State ℤ → ReferenceQuantumWalk.State ℤ :=
  ReferenceQuantumWalk.update (fun n : ℤ => n - 1) (fun n : ℤ => n + 1) (fun _ => θ)

/-- Spatial lattice translation by `+1` site on `ℤ`: `(T ψ)(n) = ψ(n - 1)`. -/
def latticeTranslate (ψ : ReferenceQuantumWalk.State ℤ) : ReferenceQuantumWalk.State ℤ :=
  fun n => ψ (n - 1)

/-- Plane-wave spinor state `ψ(n) = e^{i q n} v` on `ℤ`. -/
noncomputable def planeWave (q : ℝ) (v : Fin 2 → ℂ) : ReferenceQuantumWalk.State ℤ :=
  fun n j => Complex.exp (Complex.I * ((q * (n : ℝ) : ℝ) : ℂ)) * v j

/-- Unitary discrete Peierls / uniform linear-potential kick `(K_{δq} ψ)(n) = e^{i δq n} ψ(n)`. -/
noncomputable def peierlsKick (δq : ℝ) (ψ : ReferenceQuantumWalk.State ℤ) :
    ReferenceQuantumWalk.State ℤ :=
  fun n j => Complex.exp (Complex.I * ((δq * (n : ℝ) : ℝ) : ℂ)) * ψ n j

/-- Direct connection between `ReferenceQuantumWalk.update` on `ℤ` and the Fourier step matrix
`U_phys θ q`: one lattice step on `planeWave q v` equals `planeWave q (U_phys θ q *ᵥ v)`. -/
theorem lineStep_planeWave_eq_U_phys (θ q : ℝ) (v : Fin 2 → ℂ) :
    lineStep θ (planeWave q v) = planeWave q (U_phys θ q *ᵥ v) := by
  funext n j
  have hsub : Complex.exp (Complex.I * ((q : ℂ) * ((n : ℂ) - 1))) =
      Complex.exp (Complex.I * ((q : ℂ) * (n : ℂ))) * Complex.exp (-(Complex.I * (q : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hadd : Complex.exp (Complex.I * ((q : ℂ) * ((n : ℂ) + 1))) =
      Complex.exp (Complex.I * ((q : ℂ) * (n : ℂ))) * Complex.exp (Complex.I * (q : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  fin_cases j
  · simp [lineStep, ReferenceQuantumWalk.update, ReferenceQuantumWalk.transport,
      ReferenceQuantumWalk.onSite, planeWave, U_phys, ReferenceQuantumWalk.coin,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hsub]
    ring
  · simp [lineStep, ReferenceQuantumWalk.update, ReferenceQuantumWalk.transport,
      ReferenceQuantumWalk.onSite, planeWave, U_phys, ReferenceQuantumWalk.coin,
      Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [hadd]
    ring

/-- The unitary Peierls kick preserves local spinor density at every site and shifts canonical
quasimomentum exactly by `q ↦ q + δq`; applied after `lineStep θ` on `vPlus θ q`, it produces
the exact eigenphase `e^{-i ε(θ, q)}` times the shifted plane wave `planeWave (q + δq) (vPlus θ q)`. -/
theorem peierlsKick_shifts_quasimomentum (θ q δq : ℝ)
    (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (ψ : ReferenceQuantumWalk.State ℤ) (v : Fin 2 → ℂ) :
    (∀ n : ℤ, ReferenceQuantumWalk.density (peierlsKick δq ψ n) =
      ReferenceQuantumWalk.density (ψ n)) ∧
    peierlsKick δq (planeWave q v) = planeWave (q + δq) v ∧
    peierlsKick δq (lineStep θ (planeWave q (vPlus θ q))) =
      fun n j => Complex.exp (-Complex.I * (eps θ q : ℂ)) * planeWave (q + δq) (vPlus θ q) n j := by
  have hnorm_exp (r : ℝ) : Complex.normSq (Complex.exp (Complex.I * (r : ℂ))) = 1 := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.normSq_apply, Complex.cos_ofReal_re, Complex.sin_ofReal_re,
      Complex.cos_ofReal_im, Complex.sin_ofReal_im]
    nlinarith [Real.cos_sq_add_sin_sq r]
  have hdens : ∀ n : ℤ, ReferenceQuantumWalk.density (peierlsKick δq ψ n) =
      ReferenceQuantumWalk.density (ψ n) := by
    intro n
    simp only [ReferenceQuantumWalk.density, peierlsKick, map_mul, hnorm_exp, one_mul]
  have hshift_gen (w : Fin 2 → ℂ) : peierlsKick δq (planeWave q w) = planeWave (q + δq) w := by
    funext n j
    simp only [peierlsKick, planeWave]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  refine ⟨hdens, hshift_gen v, ?_⟩
  rw [lineStep_planeWave_eq_U_phys, walk_eigenstate_eq h0 h1 q]
  funext n j
  have hsmul : planeWave q (Complex.exp (-Complex.I * (eps θ q : ℂ)) • vPlus θ q) n j =
      Complex.exp (-Complex.I * (eps θ q : ℂ)) * planeWave q (vPlus θ q) n j := by
    simp only [planeWave, Pi.smul_apply, smul_eq_mul]
    ring
  calc
    peierlsKick δq (planeWave q (Complex.exp (-Complex.I * (eps θ q : ℂ)) • vPlus θ q)) n j
        = Complex.exp (Complex.I * ((δq * (n : ℝ) : ℝ) : ℂ)) *
            (Complex.exp (-Complex.I * (eps θ q : ℂ)) * planeWave q (vPlus θ q) n j) := by
          simp only [peierlsKick, hsmul]
    _ = Complex.exp (-Complex.I * (eps θ q : ℂ)) *
          (peierlsKick δq (planeWave q (vPlus θ q)) n j) := by
          simp only [peierlsKick]
          ring
    _ = Complex.exp (-Complex.I * (eps θ q : ℂ)) * planeWave (q + δq) (vPlus θ q) n j := by
          rw [hshift_gen (vPlus θ q)]

/-- Adiabatic dynamics under uniform Peierls force `F` (`q(t) = q₀ + (F c τ / ℏ) t`, `dp/dt = F`):
1. Canonical energy `E(t) = (ℏ/τ) ε(θ, q(t))` satisfies exact work-energy balance `dE/dt = v_g F`.
2. Group velocity `v_g(t) = c β_g(θ, q(t))` accelerates as `dv_g/dt = F / m_{∥,kan}` (when `cos q(t) ≠ 0`).
3. Effective momentum `P_eff(t)` and effective energy `E_eff(t)` instead obey
   `dP_eff/dt = F cos θ cos q(t)` and `dE_eff/dt = v_g(t) (F cos θ cos q(t))`, exhibiting the
   exact force-coupling mismatch `F_eff = F cos θ cos q(t)` (which vanishes at `q = π/2`). -/
theorem adiabatic_work_energy_and_effective_force_mismatch {hbar c τ θ F q0 t : ℝ}
    (hh : 0 < hbar) (hc : 0 < c) (hτ : 0 < τ)
    (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    let qOfT : ℝ → ℝ := fun s => q0 + F * (c * τ) / hbar * s
    HasDerivAt (fun s => hbar / τ * eps θ (qOfT s)) (c * betaG θ (qOfT t) * F) t ∧
    (Real.cos (qOfT t) ≠ 0 →
      HasDerivAt (fun s => c * betaG θ (qOfT s)) (F / mCan hbar c τ θ (qOfT t)) t) ∧
    HasDerivAt (fun s => hbar / (c * τ) * Real.cos θ * Real.sin (qOfT s))
      (F * Real.cos θ * Real.cos (qOfT t)) t ∧
    HasDerivAt (fun s => hbar / τ * Real.sin (eps θ (qOfT s)))
      (c * betaG θ (qOfT t) * (F * Real.cos θ * Real.cos (qOfT t))) t := by
  intro qOfT
  have hq_d : HasDerivAt qOfT (F * (c * τ) / hbar) t := by
    have h1' := (hasDerivAt_id t).const_mul (F * (c * τ) / hbar)
    simpa [qOfT] using h1'.const_add q0
  have heps_d : HasDerivAt (fun s => eps θ (qOfT s))
      (betaG θ (qOfT t) * (F * (c * τ) / hbar)) t :=
    (hasDerivAt_eps_q h0 h1 (qOfT t)).comp t hq_d
  have hbeta_d : HasDerivAt (fun s => betaG θ (qOfT s))
      ((Real.cos θ * Real.sin θ ^ 2 * Real.cos (qOfT t) / Real.sin (eps θ (qOfT t)) ^ 3) *
        (F * (c * τ) / hbar)) t :=
    (hasDerivAt_betaG_q h0 h1 (qOfT t)).comp t hq_d
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (heps_d.const_mul (hbar / τ)).congr_deriv ?_
    field_simp [hh.ne', hτ.ne']
  · intro hcq
    refine (hbeta_d.const_mul c).congr_deriv ?_
    have hst : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
    have hct : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
    have hse : 0 < Real.sin (eps θ (qOfT t)) := sin_eps_pos h0 h1 (qOfT t)
    unfold mCan mEffRest segFactor
    field_simp [hh.ne', hc.ne', hτ.ne', hst.ne', hct.ne', hcq, hse.ne']
  · have hsin_d : HasDerivAt (fun s => Real.sin (qOfT s))
        (Real.cos (qOfT t) * (F * (c * τ) / hbar)) t :=
      (Real.hasDerivAt_sin (qOfT t)).comp t hq_d
    refine (hsin_d.const_mul (hbar / (c * τ) * Real.cos θ)).congr_deriv ?_
    field_simp [hh.ne', hc.ne', hτ.ne']
  · have hse_d : HasDerivAt (fun s => Real.sin (eps θ (qOfT s)))
        (Real.cos (eps θ (qOfT t)) * (betaG θ (qOfT t) * (F * (c * τ) / hbar))) t :=
      heps_d.sin
    refine (hse_d.const_mul (hbar / τ)).congr_deriv ?_
    rw [cos_eps h0 h1 (qOfT t)]
    field_simp [hh.ne', hτ.ne']

/-! ### 2. Discrete Translation Symmetry and Non-Additivity of Effective Momentum -/

/-- Discrete spatial translation commutes with `lineStep θ`, yields the exact additive phase
`e^{-i(q₁ + q₂)}` on two-body plane waves, while effective momentum `P_eff(q) = (ℏ/a) cos θ sin q`
violates linear additivity (`P_eff(π/4 + π/4) < P_eff(π/4) + P_eff(π/4)`). -/
theorem translation_symmetry_and_effective_nonadditivity {hbar a θ : ℝ}
    (hh : 0 < hbar) (ha : 0 < a) (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    (∀ ψ : ReferenceQuantumWalk.State ℤ,
      latticeTranslate (lineStep θ ψ) = lineStep θ (latticeTranslate ψ)) ∧
    (∀ q : ℝ, ∀ v : Fin 2 → ℂ,
      latticeTranslate (planeWave q v) =
        fun n j => Complex.exp (-Complex.I * (q : ℂ)) * planeWave q v n j) ∧
    (∀ q1 q2 : ℝ,
      Complex.exp (-Complex.I * (q1 : ℂ)) * Complex.exp (-Complex.I * (q2 : ℂ)) =
        Complex.exp (-Complex.I * ((q1 + q2 : ℝ) : ℂ))) ∧
    (hbar / a * Real.cos θ * Real.sin (Real.pi / 4 + Real.pi / 4) <
      hbar / a * Real.cos θ * Real.sin (Real.pi / 4) +
      hbar / a * Real.cos θ * Real.sin (Real.pi / 4)) := by
  have hct : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ψ
    funext n j
    fin_cases j
    · simp [latticeTranslate, lineStep, ReferenceQuantumWalk.update,
        ReferenceQuantumWalk.transport, ReferenceQuantumWalk.onSite]
    · simp only [latticeTranslate, lineStep, ReferenceQuantumWalk.update,
        ReferenceQuantumWalk.transport, ReferenceQuantumWalk.onSite, Fin.isValue]
      have hidx : n - 1 + 1 = n + 1 - 1 := by ring
      rw [hidx]
  · intro q v
    funext n j
    simp only [latticeTranslate, planeWave]
    rw [← mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  · intro q1 q2
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · have hsum : Real.pi / 4 + Real.pi / 4 = Real.pi / 2 := by ring
    rw [hsum, Real.sin_pi_div_two, Real.sin_pi_div_four]
    have hsqrt2 : (1 : ℝ) < √2 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    have hfac : 0 < hbar / a * Real.cos θ := by positivity
    have h12 : (1 : ℝ) < √2 / 2 + √2 / 2 := by linarith
    nlinarith

/-! ### 3. Periodic Discrete Ring Walk on `ZMod N` and Rotating Detector Coupling -/

/-- Periodic discrete quantum-walk step on the `N`-site ring `ZMod N`, directly instantiating
`ReferenceQuantumWalk.update` with cyclic shift equivalences `x ↦ x - 1` and `x ↦ x + 1`. -/
noncomputable def ringStep (N : ℕ) [NeZero N] (θ : ℝ) :
    ReferenceQuantumWalk.State (ZMod N) → ReferenceQuantumWalk.State (ZMod N) :=
  ReferenceQuantumWalk.update (Equiv.subRight (1 : ZMod N)) (Equiv.addRight (1 : ZMod N))
    (fun _ => θ)

/-- Quantized Bloch ring mode on `ZMod N` with lattice phase `q_m = 2π m / N`. -/
noncomputable def ringMode (N : ℕ) [NeZero N] (m : ℤ) (v : Fin 2 → ℂ) :
    ReferenceQuantumWalk.State (ZMod N) :=
  fun x j =>
    Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) * (x.val : ℝ) / (N : ℝ) : ℝ) : ℂ)) * v j

/-- Exact unitarity, reversibility, and probability conservation of the periodic `N`-site ring
walk `ringStep N θ` for every `N ≥ 1`. -/
theorem ringStep_unitary_and_reversible (N : ℕ) [NeZero N] (θ : ℝ)
    (ψ : ReferenceQuantumWalk.State (ZMod N)) :
    ReferenceQuantumWalk.probability (ringStep N θ ψ) = ReferenceQuantumWalk.probability ψ ∧
    Function.LeftInverse
      (ReferenceQuantumWalk.undo (Equiv.subRight (1 : ZMod N)) (Equiv.addRight (1 : ZMod N))
        (fun _ => θ))
      (ringStep N θ) ∧
    Function.RightInverse
      (ReferenceQuantumWalk.undo (Equiv.subRight (1 : ZMod N)) (Equiv.addRight (1 : ZMod N))
        (fun _ => θ))
      (ringStep N θ) := by
  refine ⟨ReferenceQuantumWalk.probability_update _ _ _ ψ, ?_⟩
  exact ReferenceQuantumWalk.update_reversible _ _ _

/-- Helper: cyclic `ZMod N` phase shift `exp(i 2π m (x ± 1).val / N) = exp(i 2π m x.val / N) * exp(±i 2π m / N)`. -/
private lemma ring_phase_shift (N : ℕ) [NeZero N] (m : ℤ) (x : ZMod N) :
    Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) * ((x - 1).val : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) * (x.val : ℝ) / (N : ℝ) : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ)) ∧
    Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) * ((x + 1).val : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) * (x.val : ℝ) / (N : ℝ) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hNneC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hperiod : ∀ k : ℤ, Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ)) = 1 := by
    intro k
    have : Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this]
    exact Complex.exp_int_mul_two_pi_mul_I k
  have hsub_mod : ∃ k : ℤ, ((x - 1).val : ℤ) - ((x.val : ℤ) - 1) = k * (N : ℤ) := by
    have hzero : ((((x - 1).val : ℤ) - ((x.val : ℤ) - 1) : ℤ) : ZMod N) = 0 := by
      simp [Int.cast_sub]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hzero
    exact ⟨k, by linarith⟩
  have hadd_mod : ∃ k : ℤ, ((x + 1).val : ℤ) - ((x.val : ℤ) + 1) = k * (N : ℤ) := by
    have hzero : ((((x + 1).val : ℤ) - ((x.val : ℤ) + 1) : ℤ) : ZMod N) = 0 := by
      simp [Int.cast_sub]
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp hzero
    exact ⟨k, by linarith⟩
  constructor
  · obtain ⟨k, hk⟩ := hsub_mod
    have hkC : (((x - 1).val : ℕ) : ℂ) = ((x.val : ℕ) : ℂ) - 1 + (k : ℂ) * (N : ℂ) := by
      exact_mod_cast (show ((x - 1).val : ℤ) = (x.val : ℤ) - 1 + k * (N : ℤ) by linarith)
    rw [← Complex.exp_add]
    have hdiff : Complex.I * ((2 * Real.pi * (m : ℝ) * ((x - 1).val : ℝ) / (N : ℝ) : ℝ) : ℂ) =
        (Complex.I * ((2 * Real.pi * (m : ℝ) * (x.val : ℝ) / (N : ℝ) : ℝ) : ℂ) +
          -Complex.I * ((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ)) +
          Complex.I * ((2 * Real.pi * ((m * k : ℤ) : ℝ) : ℝ) : ℂ) := by
      push_cast
      rw [hkC]
      field_simp [hNneC]
      ring
    rw [hdiff, Complex.exp_add, hperiod (m * k), mul_one]
  · obtain ⟨k, hk⟩ := hadd_mod
    have hkC : (((x + 1).val : ℕ) : ℂ) = ((x.val : ℕ) : ℂ) + 1 + (k : ℂ) * (N : ℂ) := by
      exact_mod_cast (show ((x + 1).val : ℤ) = (x.val : ℤ) + 1 + k * (N : ℤ) by linarith)
    rw [← Complex.exp_add]
    have hdiff : Complex.I * ((2 * Real.pi * (m : ℝ) * ((x + 1).val : ℝ) / (N : ℝ) : ℝ) : ℂ) =
        (Complex.I * ((2 * Real.pi * (m : ℝ) * (x.val : ℝ) / (N : ℝ) : ℝ) : ℂ) +
          Complex.I * ((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ)) +
          Complex.I * ((2 * Real.pi * ((m * k : ℤ) : ℝ) : ℝ) : ℂ) := by
      push_cast
      rw [hkC]
      field_simp [hNneC]
    rw [hdiff, Complex.exp_add, hperiod (m * k), mul_one]

/-- Exact quantized Bloch eigenmodes on the periodic `N`-site ring `ZMod N`:
for every integer winding number `m`, `ringMode N m (vPlus θ q_m)` with `q_m = 2π m / N` is an
exact eigenstate of `ringStep N θ` with eigenvalue `e^{-i ε(θ, q_m)}`. -/
theorem ringStep_quantized_bloch_eigenmode (N : ℕ) [NeZero N] (m : ℤ) {θ : ℝ}
    (h0 : 0 < θ) (h1 : θ < Real.pi / 2) :
    let qm : ℝ := 2 * Real.pi * (m : ℝ) / (N : ℝ)
    (∀ v : Fin 2 → ℂ, ringStep N θ (ringMode N m v) = ringMode N m (U_phys θ qm *ᵥ v)) ∧
    ringStep N θ (ringMode N m (vPlus θ qm)) =
      fun x j => Complex.exp (-Complex.I * (eps θ qm : ℂ)) * ringMode N m (vPlus θ qm) x j := by
  intro qm
  have hact : ∀ v : Fin 2 → ℂ, ringStep N θ (ringMode N m v) = ringMode N m (U_phys θ qm *ᵥ v) := by
    intro v
    funext x j
    obtain ⟨hsub, hadd⟩ := ring_phase_shift N m x
    have hsub_c : Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) * (((x - 1).cast : ℝ) : ℂ) / (N : ℂ))) =
        Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) * ((x.cast : ℝ) : ℂ) / (N : ℂ))) *
          Complex.exp (-(Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (N : ℂ)))) := by
      rw [ZMod.cast_eq_val, ZMod.cast_eq_val, Complex.ofReal_natCast, Complex.ofReal_natCast]
      push_cast at hsub
      simpa only [neg_mul] using hsub
    have hadd_c : Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) * (((x + 1).cast : ℝ) : ℂ) / (N : ℂ))) =
        Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) * ((x.cast : ℝ) : ℂ) / (N : ℂ))) *
          Complex.exp (Complex.I * (2 * (Real.pi : ℂ) * (m : ℂ) / (N : ℂ))) := by
      rw [ZMod.cast_eq_val, ZMod.cast_eq_val, Complex.ofReal_natCast, Complex.ofReal_natCast]
      push_cast at hadd
      exact hadd
    fin_cases j
    · simp [ringStep, ReferenceQuantumWalk.update, ReferenceQuantumWalk.transport,
        ReferenceQuantumWalk.onSite, ringMode, U_phys, ReferenceQuantumWalk.coin,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, qm]
      rw [hsub_c]
      ring
    · simp [ringStep, ReferenceQuantumWalk.update, ReferenceQuantumWalk.transport,
        ReferenceQuantumWalk.onSite, ringMode, U_phys, ReferenceQuantumWalk.coin,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, qm]
      rw [hadd_c]
      ring
  refine ⟨hact, ?_⟩
  rw [hact (vPlus θ qm), walk_eigenstate_eq h0 h1 qm]
  funext x j
  simp only [ringMode, Pi.smul_apply, smul_eq_mul]
  ring

/-- Counter-propagating quantized ring modes `±q_m` (`q_m = 2π m / N`) coupled to a rotating
detector at angular speed `Ω` (`β_D = R Ω / c`, circumference `L = N a`):
- Exact symmetry `ε(θ, -q_m) = ε(θ, q_m)` and opposite group velocities `β_g(θ, -q_m) = -β_g(θ, q_m)`.
- Exact per-step comoving detector phases `Φ_± = ε(θ, q_m) ∓ q_m β_D`.
- Exact per-step Sagnac phase splitting `Φ₋ - Φ₊ = 2 q_m β_D = (4π m / N) β_D` (independent of `θ`),
  and mean phase `(Φ₊ + Φ₋) / 2 = ε(θ, q_m)`. -/
theorem ring_rotating_detector_sagnac_coupling (N : ℕ) [NeZero N] (m : ℤ)
    {θ βD : ℝ} (_h0 : 0 < θ) (_h1 : θ < Real.pi / 2) :
    let qm : ℝ := 2 * Real.pi * (m : ℝ) / (N : ℝ)
    let phiPlus : ℝ := eps θ qm - qm * βD
    let phiMinus : ℝ := eps θ (-qm) - (-qm) * βD
    eps θ (-qm) = eps θ qm ∧
    betaG θ (-qm) = -betaG θ qm ∧
    phiMinus - phiPlus = 4 * Real.pi * (m : ℝ) / (N : ℝ) * βD ∧
    (phiPlus + phiMinus) / 2 = eps θ qm := by
  intro qm phiPlus phiMinus
  have heps_even : eps θ (-qm) = eps θ qm := by
    unfold eps
    rw [Real.cos_neg]
  have hbeta_odd : betaG θ (-qm) = -betaG θ qm := by
    unfold betaG
    rw [heps_even, Real.sin_neg]
    ring
  refine ⟨heps_even, hbeta_odd, ?_, ?_⟩
  · dsimp only [phiPlus, phiMinus]
    rw [heps_even]
    dsimp only [qm]
    ring
  · dsimp only [phiPlus, phiMinus]
    rw [heps_even]
    ring

/-! ### 4. Inner/Outer Integration-by-Parts Separation -/

/-- Exact product-rule and integration-by-parts separation for `D(t) = (S_in(t) * S_out(t))⁻¹`
against any `C¹` test weight `w(t)` on `[t₀, t₁]`:
`∫ w (-d/dt log D) = [w log(S_in S_out)]_{t₀}^{t₁} - ∫ w' log S_in - ∫ w' log S_out`.
Moreover, when outer segmentation is constant (`S_out(t) = S₀ > 0`, e.g. constant-radius rotating
platform in a static gravitational potential), the outer contribution cancels identically and the
integrated rate isolates `S_in` alone. -/
theorem inner_outer_ibp_separation {w w' S_in dS_in S_out dS_out : ℝ → ℝ} {t0 t1 : ℝ}
    (hw : ∀ t ∈ Set.uIcc t0 t1, HasDerivAt w (w' t) t)
    (hSi_pos : ∀ t ∈ Set.uIcc t0 t1, 0 < S_in t)
    (hSo_pos : ∀ t ∈ Set.uIcc t0 t1, 0 < S_out t)
    (hSi : ∀ t ∈ Set.uIcc t0 t1, HasDerivAt S_in (dS_in t) t)
    (hSo : ∀ t ∈ Set.uIcc t0 t1, HasDerivAt S_out (dS_out t) t)
    (hw'_int : IntervalIntegrable w' volume t0 t1)
    (hlogSi'_int : IntervalIntegrable (fun t => dS_in t / S_in t) volume t0 t1)
    (hlogSo'_int : IntervalIntegrable (fun t => dS_out t / S_out t) volume t0 t1) :
    (∫ t in t0..t1, w t * (dS_in t / S_in t + dS_out t / S_out t)) =
      (w t1 * Real.log (S_in t1 * S_out t1) - w t0 * Real.log (S_in t0 * S_out t0)) -
      (∫ t in t0..t1, w' t * Real.log (S_in t)) -
      (∫ t in t0..t1, w' t * Real.log (S_out t)) ∧
    ((∃ S0 : ℝ, 0 < S0 ∧ ∀ t ∈ Set.uIcc t0 t1, S_out t = S0 ∧ dS_out t = 0) →
      (∫ t in t0..t1, w t * (dS_in t / S_in t + dS_out t / S_out t)) =
        (w t1 * Real.log (S_in t1) - w t0 * Real.log (S_in t0)) -
        (∫ t in t0..t1, w' t * Real.log (S_in t))) := by
  have hlogSi_d : ∀ t ∈ Set.uIcc t0 t1,
      HasDerivAt (fun s => Real.log (S_in s)) (dS_in t / S_in t) t :=
    fun t ht => (hSi t ht).log (hSi_pos t ht).ne'
  have hlogSo_d : ∀ t ∈ Set.uIcc t0 t1,
      HasDerivAt (fun s => Real.log (S_out s)) (dS_out t / S_out t) t :=
    fun t ht => (hSo t ht).log (hSo_pos t ht).ne'
  have hprod_d : ∀ t ∈ Set.uIcc t0 t1,
      HasDerivAt (fun s => Real.log (S_in s) + Real.log (S_out s))
        (dS_in t / S_in t + dS_out t / S_out t) t :=
    fun t ht => (hlogSi_d t ht).add (hlogSo_d t ht)
  have hcont_w : ContinuousOn w (Set.uIcc t0 t1) :=
    fun t ht => (hw t ht).continuousAt.continuousWithinAt
  have hcont_logSi : ContinuousOn (fun s => Real.log (S_in s)) (Set.uIcc t0 t1) :=
    fun t ht => (hlogSi_d t ht).continuousAt.continuousWithinAt
  have hcont_logSo : ContinuousOn (fun s => Real.log (S_out s)) (Set.uIcc t0 t1) :=
    fun t ht => (hlogSo_d t ht).continuousAt.continuousWithinAt
  have hint_w_logSi' : IntervalIntegrable (fun t => w t * (dS_in t / S_in t)) volume t0 t1 :=
    hlogSi'_int.continuousOn_mul hcont_w
  have hint_w_logSo' : IntervalIntegrable (fun t => w t * (dS_out t / S_out t)) volume t0 t1 :=
    hlogSo'_int.continuousOn_mul hcont_w
  have hint_w'_logSi : IntervalIntegrable (fun t => w' t * Real.log (S_in t)) volume t0 t1 :=
    hw'_int.mul_continuousOn hcont_logSi
  have hint_w'_logSo : IntervalIntegrable (fun t => w' t * Real.log (S_out t)) volume t0 t1 :=
    hw'_int.mul_continuousOn hcont_logSo
  have hibp_in := intervalIntegral.integral_mul_deriv_eq_deriv_mul hw hlogSi_d
    hw'_int hlogSi'_int
  have hibp_out := intervalIntegral.integral_mul_deriv_eq_deriv_mul hw hlogSo_d
    hw'_int hlogSo'_int
  have hlog_t1 : Real.log (S_in t1 * S_out t1) = Real.log (S_in t1) + Real.log (S_out t1) :=
    Real.log_mul (hSi_pos t1 Set.right_mem_uIcc).ne' (hSo_pos t1 Set.right_mem_uIcc).ne'
  have hlog_t0 : Real.log (S_in t0 * S_out t0) = Real.log (S_in t0) + Real.log (S_out t0) :=
    Real.log_mul (hSi_pos t0 Set.left_mem_uIcc).ne' (hSo_pos t0 Set.left_mem_uIcc).ne'
  have hsplit : (∫ t in t0..t1, w t * (dS_in t / S_in t + dS_out t / S_out t)) =
      (∫ t in t0..t1, w t * (dS_in t / S_in t)) +
      (∫ t in t0..t1, w t * (dS_out t / S_out t)) := by
    have hcongr : (∫ t in t0..t1, w t * (dS_in t / S_in t + dS_out t / S_out t)) =
        ∫ t in t0..t1, (w t * (dS_in t / S_in t) + w t * (dS_out t / S_out t)) :=
      intervalIntegral.integral_congr (fun t _ => by ring)
    rw [hcongr, intervalIntegral.integral_add hint_w_logSi' hint_w_logSo']
  have hmain : (∫ t in t0..t1, w t * (dS_in t / S_in t + dS_out t / S_out t)) =
      (w t1 * Real.log (S_in t1 * S_out t1) - w t0 * Real.log (S_in t0 * S_out t0)) -
      (∫ t in t0..t1, w' t * Real.log (S_in t)) -
      (∫ t in t0..t1, w' t * Real.log (S_out t)) := by
    rw [hsplit, hibp_in, hibp_out, hlog_t1, hlog_t0]
    ring
  refine ⟨hmain, ?_⟩
  rintro ⟨S0, _, hconst⟩
  have hzero_out : (∫ t in t0..t1, w t * (dS_out t / S_out t)) = 0 := by
    have hc : ∀ t ∈ Set.uIcc t0 t1, w t * (dS_out t / S_out t) = 0 := by
      intro t ht
      rw [(hconst t ht).2, zero_div, mul_zero]
    rw [intervalIntegral.integral_congr hc, intervalIntegral.integral_zero]
  rw [hsplit, hzero_out, add_zero, hibp_in]

/-! ### 5. Exact Structural Bridge to Original SSZ `N' = 4(1 + Ξ)`, `D = 4 / N'` -/

/-- Exact bridge from the original SSZ segmentation equations `N' = 4(1 + Ξ)` and `D = 4 / N'`
to the discrete reference walk:
1. Matching `D = D_Strom` defines `1 + Ξ_Strom = S = sin ε / sin θ`; matching `D = D_gap` defines
   `1 + Ξ_gap = S / cos q`.
2. Their ratio equals `1 / cos q`, which is strictly `> 1` for every nonzero low-energy lattice
   phase `0 < |q| < π/2` — proving that a single scalar `N' = 4(1 + Ξ)` cannot match both walk
   clocks simultaneously at finite step size.
3. The Clock-Inertia Identity expresses the canonical inertia ratio purely in terms of the two
   effective SSZ densities: `m_{∥,kan} / m_{i,0} = (1 + Ξ_Strom)² * (1 + Ξ_gap)`. -/
theorem ssz_original_N_prime_clock_bridge {hbar c τ θ q : ℝ}
    (hh : 0 < hbar) (hc : 0 < c) (hτ : 0 < τ)
    (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (hq_pos : 0 < |q|) (hq_lt : |q| < Real.pi / 2) :
    let XiStrom : ℝ := segFactor θ q - 1
    let XiGap : ℝ := 1 / dGap θ q - 1
    let NpStrom : ℝ := 4 * (1 + XiStrom)
    let NpGap : ℝ := 4 * (1 + XiGap)
    4 / NpStrom = dSR θ q ∧
    4 / NpGap = dGap θ q ∧
    (1 + XiGap) / (1 + XiStrom) = 1 / Real.cos q ∧
    1 + XiStrom < 1 + XiGap ∧
    mCan hbar c τ θ q / mRestCan hbar c τ θ = (1 + XiStrom) ^ 2 * (1 + XiGap) := by
  intro XiStrom XiGap NpStrom NpGap
  have hq_ioo : q ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) := abs_lt.mp hq_lt
  have hcq_pos : 0 < Real.cos q := Real.cos_pos_of_mem_Ioo hq_ioo
  have hcq_lt_one : Real.cos q < 1 := by
    have hsq := Real.sin_sq_add_cos_sq q
    have hq_ne : q ≠ 0 := abs_pos.mp hq_pos
    have hsin_ne : Real.sin q ≠ 0 := by
      rcases lt_or_gt_of_ne hq_ne with hneg | hpos
      · have : 0 < Real.sin (-q) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hq_ioo.1])
        rw [Real.sin_neg] at this
        linarith
      · exact (Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [hq_ioo.2])).ne'
    have hsin_sq : 0 < Real.sin q ^ 2 := sq_pos_of_ne_zero hsin_ne
    nlinarith
  have hst : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hse : 0 < Real.sin (eps θ q) := sin_eps_pos h0 h1 q
  have hsf_pos : 0 < segFactor θ q := div_pos hse hst
  have hcid := clock_inertia_identity hh hc hτ h0 h1 hcq_pos.ne'
  have hdg_pos : 0 < dGap θ q := by
    rw [hcid.2.2.2]
    exact div_pos hcq_pos hsf_pos
  have h1s : 1 + XiStrom = segFactor θ q := by dsimp [XiStrom]; ring
  have h1g : 1 + XiGap = 1 / dGap θ q := by dsimp [XiGap]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [NpStrom]
    rw [h1s, hcid.2.2.1]
    have hdsr_pos : 0 < dSR θ q := by
      rw [dSR_eq_sin_div_sin h0 h1 q]
      exact div_pos hst hse
    field_simp [hdsr_pos.ne']
  · dsimp only [NpGap]
    rw [h1g]
    field_simp [hdg_pos.ne']
  · rw [h1s, h1g, hcid.2.2.2]
    field_simp [hcq_pos.ne', hsf_pos.ne']
  · rw [h1s, h1g, hcid.2.2.2]
    have : segFactor θ q < segFactor θ q / Real.cos q := by
      rw [lt_div_iff₀ hcq_pos]
      nlinarith
    simpa [div_div_eq_mul_div] using this
  · rw [h1s, h1g]
    have hprod := hcid.1
    have hdiv := congrArg (fun x => x / dGap θ q) hprod
    field_simp [hdg_pos.ne'] at hdiv ⊢
    linarith

end InnerSegmentation

#print axioms InnerSegmentation.lineStep_planeWave_eq_U_phys
#print axioms InnerSegmentation.peierlsKick_shifts_quasimomentum
#print axioms InnerSegmentation.adiabatic_work_energy_and_effective_force_mismatch
#print axioms InnerSegmentation.translation_symmetry_and_effective_nonadditivity
#print axioms InnerSegmentation.ringStep_unitary_and_reversible
#print axioms InnerSegmentation.ringStep_quantized_bloch_eigenmode
#print axioms InnerSegmentation.ring_rotating_detector_sagnac_coupling
#print axioms InnerSegmentation.inner_outer_ibp_separation
#print axioms InnerSegmentation.ssz_original_N_prime_clock_bridge
