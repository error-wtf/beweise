import Mathlib

open Real

namespace InnerSegmentation

/-! # Inner/Outer Segmentation Decomposition, Gauge Ambiguity, and Stationary Metric Factorization

This module formalizes:
1. **Logarithmic additive decomposition**: Under `D(t) = 1 / (S_in(t) * S_out(t))`,
   `-d/dt log D(t) = d/dt log S_in(t) + d/dt log S_out(t)` (actual `HasDerivAt`)
   and path endpoint difference `-log (D₂ / D₁) = log (S_in,₂ / S_in,₁) + log (S_out,₂ / S_out,₁)`.
2. **Gauge non-identifiability**: Any rescaling `(S_in, S_out) ↦ (h * S_in, S_out / h)`
   with `h > 0` leaves `D_total` invariant; conversely, any two positive factorizations of
   the same `D_total` are related by a unique positive gauge factor `h`.
3. **Stationary rotating metric factorization**: Along a fixed circle of
   `ds² = -A c² dt² + B (dφ - ϖ dt)²` (`A > 0, B > 0`), with the local velocity
   relative to the ZAMO / normal observer `v_local = √B (Ω - ϖ) / √A`,
   we have `√(A - (B / c²) (Ω - ϖ)²) = √A * √(1 - v_local² / c²) = 1 / (S_out * S_in)`.
4. **Coordinate-velocity counter-control**: Substituting naive coordinate velocity
   `v_coord = √B * Ω` into `√A * √(1 - v_coord² / c²)` fails to match
   `√(A - (B / c²) Ω²)` whenever `A ≠ 1`, `B > 0`, `Ω ≠ 0` (even for static `ϖ = 0`).
5. **Three-platform acceleration separation**: At fixed tangential speed `|v| < c`,
   platforms of different radii `R₁ ≠ R₂` have identical SR clock rate `√(1 - (v/c)²)`
   while their proper centripetal accelerations `a_proper = γ² v² / R` scale as `R₂ / R₁`.
-/

/-- Differential logarithmic decomposition of multiplicative inner/outer segmentation. -/
theorem log_decomposition_deriv {S_in S_out : ℝ → ℝ} {dS_in dS_out t : ℝ}
    (h_in_pos : 0 < S_in t) (h_out_pos : 0 < S_out t)
    (hd_in : HasDerivAt S_in dS_in t) (hd_out : HasDerivAt S_out dS_out t) :
    let D := fun s => 1 / (S_in s * S_out s)
    HasDerivAt (fun s => -Real.log (D s)) (dS_in / S_in t + dS_out / S_out t) t ∧
    HasDerivAt (fun s => Real.log (S_in s) + Real.log (S_out s))
      (dS_in / S_in t + dS_out / S_out t) t := by
  dsimp only
  have hprod_pos : 0 < S_in t * S_out t := mul_pos h_in_pos h_out_pos
  have hD_pos : 0 < 1 / (S_in t * S_out t) := div_pos one_pos hprod_pos
  have hd_prod : HasDerivAt (fun s => S_in s * S_out s)
      (dS_in * S_out t + S_in t * dS_out) t := hd_in.mul hd_out
  have hd_inv : HasDerivAt (fun s => (S_in s * S_out s)⁻¹)
      (-(dS_in * S_out t + S_in t * dS_out) / (S_in t * S_out t) ^ 2) t :=
    hd_prod.inv hprod_pos.ne'
  have hd_D : HasDerivAt (fun s => 1 / (S_in s * S_out s))
      (-(dS_in * S_out t + S_in t * dS_out) / (S_in t * S_out t) ^ 2) t := by
    simpa only [one_div] using hd_inv
  have hd_neg_logD : HasDerivAt (fun s => -Real.log (1 / (S_in s * S_out s)))
      (dS_in / S_in t + dS_out / S_out t) t := by
    convert (hd_D.log hD_pos.ne').neg using 1
    field_simp [h_in_pos.ne', h_out_pos.ne']
  have hd_sum : HasDerivAt (fun s => Real.log (S_in s) + Real.log (S_out s))
      (dS_in / S_in t + dS_out / S_out t) t :=
    (hd_in.log h_in_pos.ne').add (hd_out.log h_out_pos.ne')
  exact ⟨hd_neg_logD, hd_sum⟩

/-- Integrated endpoint form along any path from state 1 to state 2. -/
theorem log_decomposition_path {Si1 Si2 So1 So2 : ℝ}
    (h1 : 0 < Si1) (h2 : 0 < Si2) (h3 : 0 < So1) (h4 : 0 < So2) :
    let D1 := 1 / (Si1 * So1)
    let D2 := 1 / (Si2 * So2)
    (-(Real.log (D2 / D1))) = Real.log (Si2 / Si1) + Real.log (So2 / So1) := by
  dsimp only
  have h13 : 0 < Si1 * So1 := mul_pos h1 h3
  have h24 : 0 < Si2 * So2 := mul_pos h2 h4
  have hratio : (1 / (Si2 * So2)) / (1 / (Si1 * So1)) = (Si1 * So1) / (Si2 * So2) := by
    field_simp [h13.ne', h24.ne']
  rw [hratio, Real.log_div h13.ne' h24.ne', Real.log_mul h1.ne' h3.ne',
      Real.log_mul h2.ne' h4.ne', Real.log_div h2.ne' h1.ne', Real.log_div h4.ne' h3.ne']
  ring

/-- **Gauge ambiguity (identifiability limit):** Any positive factor `h > 0` leaves
`D_total = 1 / (S_in * S_out)` invariant; conversely any two factorizations with equal
`D_total` differ by a unique positive gauge factor `h`. -/
theorem gauge_ambiguity {Si So h : ℝ} (hh : 0 < h) :
    1 / ((h * Si) * (So / h)) = 1 / (Si * So) := by
  have hhne : h ≠ 0 := hh.ne'
  field_simp [hhne]

theorem gauge_factor_exists {Si1 So1 Si2 So2 : ℝ}
    (hSi1 : 0 < Si1) (hSo1 : 0 < So1) (hSi2 : 0 < Si2) (hSo2 : 0 < So2)
    (heq : 1 / (Si1 * So1) = 1 / (Si2 * So2)) :
    ∃ h : ℝ, 0 < h ∧ Si2 = h * Si1 ∧ So2 = So1 / h := by
  refine ⟨Si2 / Si1, div_pos hSi2 hSi1, ?_, ?_⟩
  · field_simp [hSi1.ne']
  · have hprod : Si1 * So1 = Si2 * So2 := by
      have h1 : Si1 * So1 ≠ 0 := (mul_pos hSi1 hSo1).ne'
      have h2 : Si2 * So2 ≠ 0 := (mul_pos hSi2 hSo2).ne'
      field_simp [h1, h2] at heq
      linarith
    field_simp [hSi1.ne', hSi2.ne']
    linarith

/-- **Stationary rotating metric factorization:** For `ds² = -A c² dt² + B (dφ - ϖ dt)²`,
defining `v_local = √B (Ω - ϖ) / √A` relative to the normal (ZAMO) observer yields an exact
multiplicative factorization `dτ/dt = √A * √(1 - v_local² / c²) = 1 / (S_out * S_in)`. -/
theorem stationary_metric_factorization {A B c Ω ϖ : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hc : 0 < c)
    (hsub : (√B * (Ω - ϖ) / √A) ^ 2 < c ^ 2) :
    let v_local := √B * (Ω - ϖ) / √A
    let S_out := 1 / √A
    let S_in := 1 / √(1 - v_local ^ 2 / c ^ 2)
    √(A - B / c ^ 2 * (Ω - ϖ) ^ 2) = √A * √(1 - v_local ^ 2 / c ^ 2) ∧
    √(A - B / c ^ 2 * (Ω - ϖ) ^ 2) = 1 / (S_in * S_out) := by
  dsimp only
  have hsA : 0 < √A := Real.sqrt_pos.mpr hA
  have h1 : 0 < 1 - (√B * (Ω - ϖ) / √A) ^ 2 / c ^ 2 := by
    have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
    rw [sub_pos, div_lt_one hc2]
    exact hsub
  have hinside : A - B / c ^ 2 * (Ω - ϖ) ^ 2 =
      A * (1 - (√B * (Ω - ϖ) / √A) ^ 2 / c ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hB.le, Real.sq_sqrt hA.le]
    field_simp [hA.ne', hc.ne']
  have hfac : √(A - B / c ^ 2 * (Ω - ϖ) ^ 2) =
      √A * √(1 - (√B * (Ω - ϖ) / √A) ^ 2 / c ^ 2) := by
    rw [hinside, Real.sqrt_mul hA.le]
  refine ⟨hfac, ?_⟩
  rw [hfac]
  have hs1 : √(1 - (√B * (Ω - ϖ) / √A) ^ 2 / c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  field_simp [hsA.ne', hs1]

/-- **Coordinate vs. local velocity mismatch:** Even in a static metric (`ϖ = 0`), naive
factorization with coordinate velocity `v_coord = √B * Ω` disagrees with the true metric
clock rate `√(A - (B / c²) Ω²)` whenever `A ≠ 1`, `B > 0`, and `Ω ≠ 0`. -/
theorem coord_vs_local_velocity_mismatch {A B c Ω : ℝ}
    (hA : 0 < A) (hAne1 : A ≠ 1) (hB : 0 < B) (hc : 0 < c) (hΩ : Ω ≠ 0)
    (h1 : 0 ≤ A - B / c ^ 2 * Ω ^ 2)
    (h2 : 0 ≤ 1 - (√B * Ω) ^ 2 / c ^ 2) :
    √(A - B / c ^ 2 * Ω ^ 2) ≠ √A * √(1 - (√B * Ω) ^ 2 / c ^ 2) := by
  intro heq
  have hsq := congrArg (fun x => x ^ 2) heq
  rw [mul_pow, Real.sq_sqrt h1, Real.sq_sqrt hA.le, Real.sq_sqrt h2,
      mul_pow, Real.sq_sqrt hB.le] at hsq
  have hdiff : (1 - A) * (B / c ^ 2 * Ω ^ 2) = 0 := by
    have hc2 : c ^ 2 ≠ 0 := (sq_pos_of_pos hc).ne'
    field_simp [hc2] at hsq ⊢
    linarith
  rcases mul_eq_zero.mp hdiff with hA1 | hterm
  · exact hAne1 (by linarith)
  · have hpos : 0 < B / c ^ 2 * Ω ^ 2 := by positivity
    linarith

/-- **Three-platform acceleration test:** At identical tangential speed `|v| < c` (`v ≠ 0`),
two rotating platforms of radii `R₁, R₂ > 0` have the exact same SR clock rate while their
proper centripetal accelerations `a_proper = γ² v² / R` satisfy `a₁ / a₂ = R₂ / R₁`. -/
theorem three_platform_acceleration_invariance {c v R1 R2 : ℝ}
    (hc : 0 < c) (hv : |v| < c) (hv0 : v ≠ 0) (hR1 : 0 < R1) (hR2 : 0 < R2) :
    let D_SR := √(1 - (v / c) ^ 2)
    let γ := 1 / D_SR
    let a1 := γ ^ 2 * v ^ 2 / R1
    let a2 := γ ^ 2 * v ^ 2 / R2
    0 < D_SR ∧
    a1 / a2 = R2 / R1 ∧
    (R1 ≠ R2 → a1 ≠ a2) := by
  dsimp only
  have hβ : |v / c| < 1 := by
    rw [abs_div, abs_of_pos hc, div_lt_one hc]
    exact hv
  have hsq : 0 < 1 - (v / c) ^ 2 := by
    have h1 := (abs_lt.mp hβ).1
    have h2 := (abs_lt.mp hβ).2
    nlinarith
  have hDpos : 0 < √(1 - (v / c) ^ 2) := Real.sqrt_pos.mpr hsq
  have hγpos : 0 < 1 / √(1 - (v / c) ^ 2) := div_pos one_pos hDpos
  have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv0
  set K : ℝ := (1 / √(1 - (v / c) ^ 2)) ^ 2 * v ^ 2
  have hnum : 0 < K := mul_pos (sq_pos_of_pos hγpos) hv2
  have hrat : (K / R1) / (K / R2) = R2 / R1 := by
    field_simp [hnum.ne', hR1.ne', hR2.ne']
  refine ⟨hDpos, hrat, ?_⟩
  intro hne heq
  have h1 : R2 / R1 = 1 := by
    rw [← hrat, heq, div_self (div_pos hnum hR2).ne']
  have hR : R2 = R1 := (div_eq_one_iff_eq hR1.ne').mp h1
  exact hne hR.symm

end InnerSegmentation

#print axioms InnerSegmentation.log_decomposition_deriv
#print axioms InnerSegmentation.log_decomposition_path
#print axioms InnerSegmentation.gauge_ambiguity
#print axioms InnerSegmentation.gauge_factor_exists
#print axioms InnerSegmentation.stationary_metric_factorization
#print axioms InnerSegmentation.coord_vs_local_velocity_mismatch
#print axioms InnerSegmentation.three_platform_acceleration_invariance
