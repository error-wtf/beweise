import Mathlib
import FiniteTraversalClock

open Real

namespace InnerSegmentation

/-! # Conditional Segmentation Inertia, Relativistic Force Law, and Exact Finite-Walk Mass Shell

This module formalizes:
1. **Conditional derivation of `γ` from work-energy dynamics (without assuming `γ`):**
   Assuming `E(v) = m c² S(v)`, `p(v) = m v S(v)`, `S(0) = 1`, and `dE/dv = v dp/dv`:
   - `work_energy_ode_from_segmentation`: `E'(v) = v p'(v) ↔ (c² - v²) S'(v) = v S(v)`.
   - `segmentation_ode_unique_lorentz`: Any differentiable `S` on `(-c, c)` solving
     `(c² - v²) S'(v) = v S(v)` with `S(0) = 1` satisfies
     `S(v) = 1 / √(1 - v² / c²)`, `Ξ_in(v) = S(v) - 1`, and `D(v) = 1 / S(v) = √(1 - v² / c²)`.
2. **3D Vector Relativistic Force Law and Stationary Rotation:**
   For `v : ℝ → (Fin 3 → ℝ)` with `‖v(t)‖² < c²`, `S(t) = 1 / √(1 - ‖v(t)‖² / c²)`,
   and `p(t) = m S(t) v(t)`:
   - `hasDerivAt_S_vec`: `S'(t) = (S(t)³ / c²) (v(t) · a)`.
   - `relativistic_force_law`: `p'(t) = m S a + (m S³ / c²) (v · a) v`.
   - `force_parallel_inertia`: For parallel acceleration `a = λ v`, `F = m S³ a` (`m_∥ = m S³`).
   - `force_perp_and_stationary_rotation`: For `v · a = 0`, `S'(t) = 0` and `F = m S a` (`m_⊥ = m S`).
3. **Exact Finite-Walk Mass Shell and Canonical-vs.-Effective Comparison:**
   For `𝓔 = (ħ / τ) sin ε`, `𝓟 = (ħ / (c τ)) cos θ sin q`, `𝓜 = (ħ / (c² τ)) sin θ`:
   - `finite_walk_mass_shell`: `𝓔² - c² 𝓟² = 𝓜² c⁴`, `c β_g = c² 𝓟 / 𝓔`, and
     `𝓔 / (𝓜 c²) = sin ε / sin θ = 1 / D_SR = 1 / √(1 - β_g²)`.
   - `canonical_vs_effective_strict_ineq`: At finite step (`0 < θ < π/2`, `0 < q < π`),
     `𝓔 < ħ ε / τ`, `𝓟 < ħ q / (c τ)`, and `𝓜 < ħ θ / (c² τ)`.
   - `canonical_mass_shell_violation_at_half_pi`: At `q = π / 2`, canonical `(E, p)` obeys
     `E² - c² p² = 0 ≠ m² c⁴` for all `m > 0`, contrasting sharply with the effective shell.
-/

/-! ### 1. Conditional Work-Energy Derivation of `S(v) = γ(v)` -/

/-- Under `E(v) = m c² S(v)` and `p(v) = m v S(v)`, the work relation `dE/dv = v dp/dv`
is equivalent to `(c² - v²) S'(v) = v S(v)`. -/
theorem work_energy_ode_from_segmentation {S : ℝ → ℝ} {dS m c v : ℝ}
    (hm : m ≠ 0) (hS : HasDerivAt S dS v) :
    let E := fun u => m * c ^ 2 * S u
    let p := fun u => m * u * S u
    HasDerivAt E (m * c ^ 2 * dS) v ∧
    HasDerivAt p (m * S v + m * v * dS) v ∧
    (m * c ^ 2 * dS = v * (m * S v + m * v * dS) ↔ (c ^ 2 - v ^ 2) * dS = v * S v) := by
  dsimp only
  have hE : HasDerivAt (fun u => m * c ^ 2 * S u) (m * c ^ 2 * dS) v := hS.const_mul (m * c ^ 2)
  have hmv : HasDerivAt (fun u => m * u) m v := by
    simpa only [mul_one] using (hasDerivAt_id' v).const_mul m
  have hp : HasDerivAt (fun u => m * u * S u) (m * S v + m * v * dS) v := by
    convert hmv.mul hS using 1
  refine ⟨hE, hp, ?_⟩
  constructor
  · intro h
    have hmul : m * ((c ^ 2 - v ^ 2) * dS - v * S v) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hm0 | hdiff
    · exact absurd hm0 hm
    · linarith
  · intro h
    linear_combination m * h

/-- **Unique Solution of the Segmentation Work-Energy ODE:** Any function `S` differentiable
on `(-c, c)` satisfying `(c² - v²) S'(v) = v S(v)` and `S(0) = 1` equals `1 / √(1 - v² / c²)`
everywhere on `(-c, c)` (and hence `D = 1 / S = √(1 - v² / c²)` and `Ξ_in = S - 1`). -/
theorem segmentation_ode_unique_lorentz {S : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hS0 : S 0 = 1)
    (hODE : ∀ u, |u| < c → ∃ dS, HasDerivAt S dS u ∧ (c ^ 2 - u ^ 2) * dS = u * S u)
    {v : ℝ} (hv : |v| < c) :
    S v = 1 / √(1 - v ^ 2 / c ^ 2) ∧
    1 / S v = √(1 - v ^ 2 / c ^ 2) ∧
    S v - 1 = 1 / √(1 - v ^ 2 / c ^ 2) - 1 := by
  let g : ℝ → ℝ := fun u => √(1 - u ^ 2 / c ^ 2) * S u
  have hg_deriv : ∀ u ∈ Set.Ioo (-c) c, HasDerivAt g 0 u := by
    intro u hu
    have habs : |u| < c := abs_lt.mpr hu
    obtain ⟨dS, hdS, heq⟩ := hODE u habs
    have hpos : 0 < 1 - u ^ 2 / c ^ 2 := by
      have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
      have hu2 : u ^ 2 < c ^ 2 := by nlinarith [hu.1, hu.2]
      rw [sub_pos, div_lt_one hc2]
      exact hu2
    have hinner : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / c ^ 2) (-(2 * u / c ^ 2)) u := by
      have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / c ^ 2) ((2 * u ^ 1) / c ^ 2) u :=
        (hasDerivAt_pow 2 u).div_const (c ^ 2)
      convert (hasDerivAt_const u (1 : ℝ)).sub h1 using 1
      ring
    have hsqrt : HasDerivAt (fun t : ℝ => √(1 - t ^ 2 / c ^ 2))
        (-(2 * u / c ^ 2) / (2 * √(1 - u ^ 2 / c ^ 2))) u :=
      hinner.sqrt hpos.ne'
    have hprod : HasDerivAt g
        (-(2 * u / c ^ 2) / (2 * √(1 - u ^ 2 / c ^ 2)) * S u +
          √(1 - u ^ 2 / c ^ 2) * dS) u := hsqrt.mul hdS
    convert hprod using 1
    set su := √(1 - u ^ 2 / c ^ 2)
    have hsne : su ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsq : su ^ 2 = 1 - u ^ 2 / c ^ 2 := Real.sq_sqrt hpos.le
    have hc2ne : c ^ 2 ≠ 0 := (sq_pos_of_pos hc).ne'
    have hsq' : c ^ 2 * su ^ 2 = c ^ 2 - u ^ 2 := by
      rw [hsq]; field_simp [hc2ne]
    field_simp [hsne, hc2ne]
    linear_combination -dS * hsq' - heq
  have h0mem : (0 : ℝ) ∈ Set.Ioo (-c) c := ⟨by linarith, hc⟩
  have hvmem : v ∈ Set.Ioo (-c) c := abs_lt.mp hv
  have hconst : g v = g 0 := by
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) v, HasDerivAt g 0 u := by
      intro u hu
      apply hg_deriv u
      rw [Set.mem_uIcc] at hu
      rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact ⟨by linarith [hvmem.1], by linarith [hvmem.2]⟩
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hftc
    linarith
  have hg0 : g 0 = 1 := by
    simp [g, hS0]
  have hgv : √(1 - v ^ 2 / c ^ 2) * S v = 1 := hconst.trans hg0
  have hvpos : 0 < 1 - v ^ 2 / c ^ 2 := by
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    have hv2 : v ^ 2 < c ^ 2 := by nlinarith [hvmem.1, hvmem.2]
    rw [sub_pos, div_lt_one hc2]
    exact hv2
  set sv := √(1 - v ^ 2 / c ^ 2)
  have hsne : sv ≠ 0 := (Real.sqrt_pos.mpr hvpos).ne'
  have hSv : S v = 1 / sv := by
    field_simp [hsne]
    linarith [hgv]
  refine ⟨hSv, ?_, ?_⟩
  · rw [hSv, one_div_one_div]
  · rw [hSv]

/-! ### 2. 3D Vector Relativistic Force Law, Longitudinal/Transverse Inertia & Stationary Rotation -/

/-- Standard Euclidean dot product on `ℝ³ = Fin 3 → ℝ`. -/
def dot3 (u w : Fin 3 → ℝ) : ℝ := u 0 * w 0 + u 1 * w 1 + u 2 * w 2

/-- Squared Euclidean norm `‖v‖² = v · v` on `ℝ³`. -/
def normSq3 (v : Fin 3 → ℝ) : ℝ := dot3 v v

/-- 3D segmentation factor `S_vec(c, v) = 1 / √(1 - ‖v‖² / c²)`. -/
noncomputable def sVec (c : ℝ) (v : Fin 3 → ℝ) : ℝ := 1 / √(1 - normSq3 v / c ^ 2)

/-- Exact time derivative `dS/dt = (S³ / c²) (v · a)` for 3D velocity `v(t)`. -/
theorem hasDerivAt_S_vec {v : ℝ → Fin 3 → ℝ} {a : Fin 3 → ℝ} {c t : ℝ}
    (hc : 0 < c) (hsub : normSq3 (v t) < c ^ 2)
    (hv : ∀ i : Fin 3, HasDerivAt (fun s => v s i) (a i) t) :
    HasDerivAt (fun s => sVec c (v s))
      (sVec c (v t) ^ 3 / c ^ 2 * dot3 (v t) a) t := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hpos : 0 < 1 - normSq3 (v t) / c ^ 2 := by
    rw [sub_pos, div_lt_one hc2]
    exact hsub
  have hsq_i (i : Fin 3) : HasDerivAt (fun s => v s i * v s i) (2 * (v t i * a i)) t := by
    convert (hv i).mul (hv i) using 1
    ring
  have hnsq : HasDerivAt (fun s => normSq3 (v s)) (2 * dot3 (v t) a) t := by
    unfold normSq3 dot3
    convert ((hsq_i 0).add (hsq_i 1)).add (hsq_i 2) using 1
    ring
  have hinner : HasDerivAt (fun s => 1 - normSq3 (v s) / c ^ 2)
      (-(2 * dot3 (v t) a / c ^ 2)) t := by
    convert (hasDerivAt_const t (1 : ℝ)).sub (hnsq.div_const (c ^ 2)) using 1
    ring
  have hsqrt : HasDerivAt (fun s => √(1 - normSq3 (v s) / c ^ 2))
      (-(2 * dot3 (v t) a / c ^ 2) / (2 * √(1 - normSq3 (v t) / c ^ 2))) t :=
    hinner.sqrt hpos.ne'
  have hsne : √(1 - normSq3 (v t) / c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hdiv : HasDerivAt (fun s => sVec c (v s))
      (-(-(2 * dot3 (v t) a / c ^ 2) / (2 * √(1 - normSq3 (v t) / c ^ 2))) /
        √(1 - normSq3 (v t) / c ^ 2) ^ 2) t := by
    have hinv : HasDerivAt (fun s => (√(1 - normSq3 (v s) / c ^ 2))⁻¹)
        (-(-(2 * dot3 (v t) a / c ^ 2) / (2 * √(1 - normSq3 (v t) / c ^ 2))) /
          √(1 - normSq3 (v t) / c ^ 2) ^ 2) t := hsqrt.inv hsne
    simpa only [sVec, one_div] using hinv
  convert hdiv using 1
  unfold sVec
  field_simp [hsne, hc2.ne']

/-- **3D Relativistic Force Law:** For `p(t) = m S(v(t)) v(t)`, each component satisfies
`F_i = m S a_i + (m S³ / c²) (v · a) v_i`. -/
theorem relativistic_force_law {v : ℝ → Fin 3 → ℝ} {a : Fin 3 → ℝ} {m c t : ℝ}
    (hc : 0 < c) (hsub : normSq3 (v t) < c ^ 2)
    (hv : ∀ i : Fin 3, HasDerivAt (fun s => v s i) (a i) t) (i : Fin 3) :
    HasDerivAt (fun s => m * sVec c (v s) * v s i)
      (m * sVec c (v t) * a i + m * sVec c (v t) ^ 3 / c ^ 2 * dot3 (v t) a * v t i) t := by
  have hS := hasDerivAt_S_vec hc hsub hv
  have hmS := hS.const_mul m
  have hp := hmS.mul (hv i)
  convert hp using 1
  ring

/-- **Longitudinal Inertia (`F_∥ = m S³ a_∥`):** When acceleration is parallel to velocity
(`a_i = λ v_i`), the relativistic force simplifies exactly to `m S³ a_i`. -/
theorem force_parallel_inertia {v a : Fin 3 → ℝ} {m c lam : ℝ}
    (hc : 0 < c) (hsub : normSq3 v < c ^ 2)
    (hpar : ∀ i : Fin 3, a i = lam * v i) (i : Fin 3) :
    m * sVec c v * a i + m * sVec c v ^ 3 / c ^ 2 * dot3 v a * v i =
      m * sVec c v ^ 3 * a i := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  have hpos : 0 < 1 - normSq3 v / c ^ 2 := by
    rw [sub_pos, div_lt_one hc2]
    exact hsub
  have hdot : dot3 v a = lam * normSq3 v := by
    unfold normSq3 dot3
    rw [hpar 0, hpar 1, hpar 2]
    ring
  rw [hdot, hpar i]
  unfold sVec
  set sv := √(1 - normSq3 v / c ^ 2)
  have hsne : sv ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsq : c ^ 2 * sv ^ 2 = c ^ 2 - normSq3 v := by
    have h := Real.sq_sqrt hpos.le
    change sv ^ 2 = 1 - normSq3 v / c ^ 2 at h
    rw [h]; field_simp [hc2.ne']
  field_simp [hsne, hc2.ne']
  linear_combination m * lam * v i * hsq

/-- **Transverse Inertia (`F_⊥ = m S a_⊥`) and Stationary Rotation (`v · a = 0 ⇒ dS/dt = 0`):**
When velocity and acceleration are orthogonal, the inner segmentation density is stationary
(`S'(t) = 0`) and the force equals `m S a`. -/
theorem force_perp_and_stationary_rotation {v : ℝ → Fin 3 → ℝ} {a : Fin 3 → ℝ} {m c t : ℝ}
    (hc : 0 < c) (hsub : normSq3 (v t) < c ^ 2)
    (hv : ∀ i : Fin 3, HasDerivAt (fun s => v s i) (a i) t)
    (horth : dot3 (v t) a = 0) :
    HasDerivAt (fun s => sVec c (v s)) 0 t ∧
    ∀ i : Fin 3, HasDerivAt (fun s => m * sVec c (v s) * v s i) (m * sVec c (v t) * a i) t := by
  constructor
  · simpa [horth] using hasDerivAt_S_vec hc hsub hv
  · intro i
    simpa [horth] using relativistic_force_law (m := m) hc hsub hv i

/-! ### 3. Exact Finite-Walk Mass Shell and Canonical vs. Effective Quantities -/

/-- Effective finite-walk energy `𝓔 = (ħ / τ) sin ε`. -/
noncomputable def effEnergy (hbar τ θ q : ℝ) : ℝ := hbar / τ * Real.sin (eps θ q)

/-- Effective finite-walk momentum `𝓟 = (ħ / (c τ)) cos θ sin q`. -/
noncomputable def effMomentum (hbar c τ θ q : ℝ) : ℝ :=
  hbar / (c * τ) * Real.cos θ * Real.sin q

/-- Effective finite-walk mass `𝓜 = (ħ / (c² τ)) sin θ`. -/
noncomputable def effMass (hbar c τ θ : ℝ) : ℝ := hbar / (c ^ 2 * τ) * Real.sin θ

/-- **Exact Finite-Walk Mass Shell Theorem:** At arbitrary finite step `τ > 0` (`a = c τ`),
`𝓔² - c² 𝓟² = 𝓜² c⁴`, `c β_g = c² 𝓟 / 𝓔`, and `𝓔 / (𝓜 c²) = sin ε / sin θ = 1 / D_SR`. -/
theorem finite_walk_mass_shell {hbar c τ θ : ℝ} (hh : 0 < hbar) (hc : 0 < c) (hτ : 0 < τ)
    (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (q : ℝ) :
    let E := effEnergy hbar τ θ q
    let P := effMomentum hbar c τ θ q
    let M := effMass hbar c τ θ
    E ^ 2 - c ^ 2 * P ^ 2 = M ^ 2 * c ^ 4 ∧
    c * betaG θ q = c ^ 2 * P / E ∧
    E / (M * c ^ 2) = Real.sin (eps θ q) / Real.sin θ ∧
    E / (M * c ^ 2) = 1 / dSR θ q := by
  dsimp only
  have hse : 0 < Real.sin (eps θ q) := sin_eps_pos h0 h1 q
  have hst : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hsub := sin_eps_sq_sub_beta_num h0 h1 q
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold effEnergy effMomentum effMass
    field_simp [hc.ne', hτ.ne']
    nlinarith [hsub]
  · unfold effEnergy effMomentum betaG
    field_simp [hh.ne', hc.ne', hτ.ne', hse.ne']
  · unfold effEnergy effMass
    field_simp [hh.ne', hc.ne', hτ.ne', hst.ne']
  · rw [dSR_eq_sin_div_sin h0 h1 q]
    unfold effEnergy effMass
    field_simp [hh.ne', hc.ne', hτ.ne', hst.ne', hse.ne']

/-- **Canonical vs. Effective Strict Separation:** At finite step size (`0 < θ < π/2`, `0 < q < π`),
effective energy, momentum, and mass are all strictly smaller than their canonical walk
counterparts `E = ħ ε / τ`, `p = ħ q / (c τ)`, and `m = ħ θ / (c² τ)`. -/
theorem canonical_vs_effective_strict_ineq {hbar c τ θ q : ℝ}
    (hh : 0 < hbar) (hc : 0 < c) (hτ : 0 < τ)
    (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (hq0 : 0 < q) :
    effEnergy hbar τ θ q < hbar * eps θ q / τ ∧
    effMomentum hbar c τ θ q < hbar * q / (c * τ) ∧
    effMass hbar c τ θ < hbar * θ / (c ^ 2 * τ) := by
  have heps_pos : 0 < eps θ q := by
    have hnn : 0 ≤ eps θ q := Real.arccos_nonneg _
    have hne : eps θ q ≠ 0 := by
      intro hzero
      have hse := sin_eps_pos h0 h1 q
      rw [hzero, Real.sin_zero] at hse
      exact lt_irrefl 0 hse
    exact lt_of_le_of_ne hnn hne.symm
  have hsin_eps : Real.sin (eps θ q) < eps θ q := Real.sin_lt heps_pos
  have hsin_q : Real.sin q < q := Real.sin_lt hq0
  have hsin_t : Real.sin θ < θ := Real.sin_lt h0
  have hct_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hct_pos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  refine ⟨?_, ?_, ?_⟩
  · unfold effEnergy
    rw [div_mul_eq_mul_div]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsin_eps hh) hτ
  · unfold effMomentum
    have hcs : Real.cos θ * Real.sin q < q := by
      rcases le_or_gt 0 (Real.sin q) with hs | hs
      · calc
          Real.cos θ * Real.sin q ≤ 1 * Real.sin q := mul_le_mul_of_nonneg_right hct_le hs
          _ = Real.sin q := one_mul _
          _ < q := hsin_q
      · have : Real.cos θ * Real.sin q < 0 := mul_neg_of_pos_of_neg hct_pos hs
        linarith
    have h1' : hbar / (c * τ) * Real.cos θ * Real.sin q =
        hbar * (Real.cos θ * Real.sin q) / (c * τ) := by ring
    rw [h1']
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hcs hh) (mul_pos hc hτ)
  · unfold effMass
    rw [div_mul_eq_mul_div]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hsin_t hh) (mul_pos (sq_pos_of_pos hc) hτ)

/-- **Canonical Mass-Shell Violation Counterexample:** At `q = π / 2`, `ε(θ, π/2) = π / 2`, so
the canonical pair `(E, p) = (ħ ε / τ, ħ q / (c τ))` satisfies `E² - c² p² = 0 ≠ m² c⁴`
for every positive mass `m > 0`, whereas the effective pair `(𝓔, 𝓟, 𝓜)` stays on-shell. -/
theorem canonical_mass_shell_violation_at_half_pi {hbar c τ θ : ℝ}
    (hh : 0 < hbar) (hc : 0 < c) (hτ : 0 < τ) (h0 : 0 < θ) :
    let E_can := hbar * eps θ (Real.pi / 2) / τ
    let p_can := hbar * (Real.pi / 2) / (c * τ)
    let m_can := hbar * θ / (c ^ 2 * τ)
    eps θ (Real.pi / 2) = Real.pi / 2 ∧
    E_can ^ 2 - c ^ 2 * p_can ^ 2 = 0 ∧
    E_can ^ 2 - c ^ 2 * p_can ^ 2 ≠ m_can ^ 2 * c ^ 4 := by
  dsimp only
  have heps : eps θ (Real.pi / 2) = Real.pi / 2 := by
    simp [eps, Real.cos_pi_div_two, Real.arccos_zero]
  have hzero : (hbar * eps θ (Real.pi / 2) / τ) ^ 2 -
      c ^ 2 * (hbar * (Real.pi / 2) / (c * τ)) ^ 2 = 0 := by
    rw [heps]
    field_simp [hc.ne', hτ.ne']
    ring
  refine ⟨heps, hzero, ?_⟩
  rw [hzero]
  have hmpos : 0 < (hbar * θ / (c ^ 2 * τ)) ^ 2 * c ^ 4 := by positivity
  linarith

end InnerSegmentation

#print axioms InnerSegmentation.work_energy_ode_from_segmentation
#print axioms InnerSegmentation.segmentation_ode_unique_lorentz
#print axioms InnerSegmentation.hasDerivAt_S_vec
#print axioms InnerSegmentation.relativistic_force_law
#print axioms InnerSegmentation.force_parallel_inertia
#print axioms InnerSegmentation.force_perp_and_stationary_rotation
#print axioms InnerSegmentation.finite_walk_mass_shell
#print axioms InnerSegmentation.canonical_vs_effective_strict_ineq
#print axioms InnerSegmentation.canonical_mass_shell_violation_at_half_pi
