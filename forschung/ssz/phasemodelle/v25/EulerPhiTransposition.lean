import Mathlib

/-!
# SSZ V17 – Euler–φ-Transposition: von der reversiblen Segmentierung zur relativistischen Tensorgeometrie

Aus der logarithmischen Spirale `r = r₀ e^{kθ}` mit goldenem Viertelphasen-Wachstum `k = 2 ln φ/π` folgt der
Euler-Operator `z(θ + π/2) = iφ · z(θ)`, also `T = iφ`. Bewiesen wird:

* `Tⁿ = φⁿ iⁿ`: die Phase kehrt nach vier Schritten zurück, die Skalierung schreitet fort (`T⁴ = φ⁴`);
  `T⁻¹ = −i/φ`; der Skalierungsschritt `n` ist aus dem Radienverhältnis rekonstruierbar;
* reziproke Skalierung `(u,w) ↦ (φⁿu, φ⁻ⁿw)` im Minkowski-Lichtkegel erhält `−du dw`;
* mit der Rapidität `η = n ln φ` ist das genau ein Lorentz-Boost; `γ = cosh(n ln φ) = (φⁿ+φ⁻ⁿ)/2`,
  `E_kin = mc²(cosh(n ln φ) − 1)`;
* der allgemeine 3D-Boost `Λ(η, n̂)` erhält die Minkowski-Metrik; Boosts in verschiedene Richtungen
  kommutieren nicht, und ihr Produkt ist kein reiner Boost (Thomas–Wigner-Rotation).

Grenzen: Ganzzahliges `n` liefert nur eine Untergruppe kollinearer Boosts; eine Quantisierung der
Geschwindigkeit folgt nicht. `Λ` erhält zunächst die Minkowski-Metrik – Gravitation erfordert eine
ortsabhängige, gekrümmte Geometrie. Die Identifikation des SSZ-Skalierungsschritts mit einer
Rapidität ist die hier *vorausgesetzte* Brücke, keine aus der Segmentierung abgeleitete Dynamik.
-/

open Matrix Real

-- Notation `φ` = `Real.goldenRatio` (Mathlib-Scope `goldenRatio`; `open Real` allein aktiviert sie nicht).
open scoped goldenRatio

namespace CarmenCore.V25

/-- Euler-φ-Operator `T = iφ`: Vierteldrehung und goldene Skalierung in einem Schritt. -/
noncomputable def eulerPhiOp : ℂ := Complex.I * (Real.goldenRatio : ℝ)

theorem eulerPhi_pow (n : ℕ) : eulerPhiOp ^ n = (φ : ℝ) ^ n * Complex.I ^ n := by
  rw [eulerPhiOp, mul_pow]
  ring

/-- Vierzyklus: nach vier Schritten ist die Phase zurück, die Skalierung um `φ⁴` fortgeschritten. -/
theorem eulerPhi_four_cycle (n : ℕ) : eulerPhiOp ^ (n + 4) = ((φ : ℝ) ^ 4) * eulerPhiOp ^ n := by
  rw [eulerPhi_pow, eulerPhi_pow, pow_add, pow_add, Complex.I_pow_four]
  ring

theorem eulerPhi_phase_returns : eulerPhiOp ^ 4 = ((φ : ℝ) ^ 4 : ℂ) := by
  rw [eulerPhi_pow, Complex.I_pow_four, mul_one]

theorem eulerPhi_inverse : eulerPhiOp⁻¹ = -(Complex.I / (φ : ℝ)) := by
  rw [eulerPhiOp, mul_inv, Complex.inv_I, div_eq_mul_inv]
  ring

theorem eulerPhi_inverse_mul : eulerPhiOp * eulerPhiOp⁻¹ = 1 := by
  have hne : eulerPhiOp ≠ 0 := by
    rw [eulerPhiOp]
    intro h0
    rcases mul_eq_zero.mp h0 with h1 | h1
    · exact Complex.I_ne_zero h1
    · exact Real.goldenRatio_ne_zero (Complex.ofReal_eq_zero.mp h1)
  exact mul_inv_cancel₀ hne

/-- Der Skalierungsschritt `n` ist aus dem Radienverhältnis rekonstruierbar: `n = ln(R_n/R₀)/ln φ`. -/
theorem step_from_radius (n : ℕ) (R0 : ℝ) (hR0 : 0 < R0) : Real.log (((φ : ℝ) ^ n * R0) / R0) / Real.log φ = n := by
  have hφ1 : (φ : ℝ) ≠ 1 := ne_of_gt Real.one_lt_goldenRatio
  have hneg : (φ : ℝ) ≠ -1 := by linarith [Real.goldenRatio_pos]
  have hlogφ : Real.log φ ≠ 0 := by
    intro h
    rcases Real.log_eq_zero.mp h with h0 | h1 | h2
    · exact Real.goldenRatio_ne_zero h0
    · exact hφ1 h1
    · exact hneg h2
  have hcancel : ((φ : ℝ) ^ n * R0) / R0 = (φ : ℝ) ^ n := by field_simp
  rw [hcancel, Real.log_pow]
  field_simp

/-- Reziproke Skalierung im Minkowski-Lichtkegel erhält das Intervall `−du dw`. -/
theorem reciprocal_scaling_invariant (n : ℕ) (du dw : ℝ) :
    -(((φ : ℝ) ^ n) * du) * ((((φ : ℝ)⁻¹) ^ n) * dw) = -(du * dw) := by
  have hpow : ((φ : ℝ) ^ n) * (((φ : ℝ)⁻¹) ^ n) = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ Real.goldenRatio_ne_zero, one_pow]
  calc -(((φ : ℝ) ^ n) * du) * ((((φ : ℝ)⁻¹) ^ n) * dw)
      = -(((φ : ℝ) ^ n) * (((φ : ℝ)⁻¹) ^ n) * (du * dw)) := by ring
    _ = -(du * dw) := by rw [hpow, one_mul]

/-- Boost in Lichtkegel-Koordinaten zurückgerechnet auf `(ct, x)`. -/
noncomputable def boost2 (η : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![Real.cosh η, Real.sinh η; Real.sinh η, Real.cosh η]

theorem boost2_lightcone (η ct x : ℝ) :
    (boost2 η *ᵥ ![ct, x]) 0 + (boost2 η *ᵥ ![ct, x]) 1 = Real.exp η * (ct + x) ∧
      (boost2 η *ᵥ ![ct, x]) 0 - (boost2 η *ᵥ ![ct, x]) 1 = Real.exp (-η) * (ct - x) := by
  constructor
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, boost2, Real.cosh_eq, Real.sinh_eq]
    ring
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, boost2, Real.cosh_eq, Real.sinh_eq,
      Real.exp_neg]
    ring

theorem rapidity_golden (n : ℕ) :
    Real.exp (n * Real.log φ) = (φ : ℝ) ^ n ∧ Real.exp (-(n * Real.log φ)) = ((φ : ℝ)⁻¹) ^ n := by
  constructor
  · rw [← Real.log_pow, Real.exp_log (pow_pos Real.goldenRatio_pos n)]
  · rw [Real.exp_neg, ← Real.log_pow, Real.exp_log (pow_pos Real.goldenRatio_pos n), inv_pow]

theorem lorentz_factor_golden (n : ℕ) : Real.cosh (n * Real.log φ) = ((φ : ℝ) ^ n + ((φ : ℝ)⁻¹) ^ n) / 2 := by
  rw [Real.cosh_eq, (rapidity_golden n).1, (rapidity_golden n).2]

theorem beta_golden (n : ℕ) :
    Real.tanh (n * Real.log φ) = ((φ : ℝ) ^ n - ((φ : ℝ)⁻¹) ^ n) / ((φ : ℝ) ^ n + ((φ : ℝ)⁻¹) ^ n) := by
  rw [Real.tanh_eq, (rapidity_golden n).1, (rapidity_golden n).2]

/-- Kinetische Energie im goldenen Skalierungsparameter. -/
theorem kinetic_energy_golden (n : ℕ) (m c : ℝ) :
    m * c ^ 2 * (Real.cosh (n * Real.log φ) - 1) = (m * c ^ 2 / 2) * ((φ : ℝ) ^ n + ((φ : ℝ)⁻¹) ^ n - 2) := by
  rw [lorentz_factor_golden]
  ring

/-- Minkowski-Metrik `diag(−1,1,1,1)`. -/
def minkowski : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j => if i = j then (if (i : ℕ) = 0 then -1 else 1) else 0

/-- Richtung, indiziert mit `Fin 4` (Index 0 ist die Zeitkomponente). -/
noncomputable def dirExt (dir : Fin 3 → ℝ) (k : Fin 4) : ℝ :=
  if h : (k : ℕ) = 0 then 0 else dir ⟨(k : ℕ) - 1, by omega⟩

/-- Allgemeiner Lorentz-Boost mit Rapidität `η` in Richtung `dir`. -/
noncomputable def boost3 (η : ℝ) (dir : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j =>
    if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then Real.cosh η
    else if (i : ℕ) = 0 then Real.sinh η * dirExt dir j
    else if (j : ℕ) = 0 then Real.sinh η * dirExt dir i
    else (if i = j then 1 else 0) + (Real.cosh η - 1) * dirExt dir i * dirExt dir j

/-- `Λ(η, n̂)ᵀ η_M Λ(η, n̂) = η_M` für Einheitsrichtungen. -/
theorem boost3_lorentz (η : ℝ) (dir : Fin 3 → ℝ) (hdir : ∑ i, dir i ^ 2 = 1) :
    (boost3 η dir)ᵀ * minkowski * boost3 η dir = minkowski := by
  ext i j
  have h1 : dir 0 ^ 2 + dir 1 ^ 2 + dir 2 ^ 2 = 1 := by
    simpa [Fin.sum_univ_three] using hdir
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_four, boost3, minkowski, dirExt]
  · -- (0, 0)
    linear_combination (Real.sinh η * Real.sinh η) * h1 - Real.cosh_sq_sub_sinh_sq η
  · -- (0, 1)
    linear_combination (Real.sinh η * dir 0 * (Real.cosh η - 1)) * h1
  · -- (0, 2)
    linear_combination (Real.sinh η * dir 1 * (Real.cosh η - 1)) * h1
  · -- (0, 3)
    linear_combination (Real.sinh η * dir 2 * (Real.cosh η - 1)) * h1
  · -- (1, 0)
    linear_combination (Real.sinh η * dir 0 * (Real.cosh η - 1)) * h1
  · -- (1, 1)
    linear_combination (dir 0 * dir 0) * ((Real.cosh η - 1) ^ 2 * h1) +
      (dir 0 * dir 0) * Real.cosh_sq_sub_sinh_sq η
  · -- (1, 2)
    linear_combination (dir 0 * dir 1) * ((Real.cosh η - 1) ^ 2 * h1) +
      (dir 0 * dir 1) * Real.cosh_sq_sub_sinh_sq η
  · -- (1, 3)
    linear_combination (dir 0 * dir 2) * ((Real.cosh η - 1) ^ 2 * h1) +
      (dir 0 * dir 2) * Real.cosh_sq_sub_sinh_sq η
  · -- (2, 0)
    linear_combination (Real.sinh η * dir 1 * (Real.cosh η - 1)) * h1
  · -- (2, 1)
    linear_combination (dir 1 * dir 0) * ((Real.cosh η - 1) ^ 2 * h1) +
      (dir 1 * dir 0) * Real.cosh_sq_sub_sinh_sq η
  · -- (2, 2)
    linear_combination (dir 1 * dir 1) * ((Real.cosh η - 1) ^ 2 * h1) +
      (dir 1 * dir 1) * Real.cosh_sq_sub_sinh_sq η
  · -- (2, 3)
    linear_combination (dir 1 * dir 2) * ((Real.cosh η - 1) ^ 2 * h1) +
      (dir 1 * dir 2) * Real.cosh_sq_sub_sinh_sq η
  · -- (3, 0)
    linear_combination (Real.sinh η * dir 2 * (Real.cosh η - 1)) * h1
  · -- (3, 1)
    linear_combination (dir 2 * dir 0) * ((Real.cosh η - 1) ^ 2 * h1) +
      (dir 2 * dir 0) * Real.cosh_sq_sub_sinh_sq η
  · -- (3, 2)
    linear_combination (dir 2 * dir 1) * ((Real.cosh η - 1) ^ 2 * h1) +
      (dir 2 * dir 1) * Real.cosh_sq_sub_sinh_sq η
  · -- (3, 3)
    linear_combination (dir 2 * dir 2) * ((Real.cosh η - 1) ^ 2 * h1) +
      (dir 2 * dir 2) * Real.cosh_sq_sub_sinh_sq η

/-- Die Einträge `(B_x B_y)₁₂ = sinh²η` und `(B_x B_y)₂₁ = 0` des Produkts der beiden
Einheitsboosts (Hilfslemma für die Nichteigenschaft als reiner Boost). -/
theorem composition_asymmetry_aux (η : ℝ) :
    (boost3 η ![1, 0, 0] * boost3 η ![0, 1, 0]) 1 2 = Real.sinh η ^ 2 ∧
      (boost3 η ![1, 0, 0] * boost3 η ![0, 1, 0]) 2 1 = 0 := by
  constructor
  · simp [Matrix.mul_apply, Fin.sum_univ_four, boost3, dirExt]
    ring
  · simp [Matrix.mul_apply, Fin.sum_univ_four, boost3, dirExt]

/-- Reine Boosts sind symmetrisch. -/
theorem boost3_symm (η : ℝ) (dir : Fin 3 → ℝ) : (boost3 η dir)ᵀ = boost3 η dir := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.transpose_apply, boost3] <;> ring

/-- Boosts in verschiedene Richtungen kommutieren nicht. -/
theorem boosts_do_not_commute (η : ℝ) (hη : η ≠ 0) :
    boost3 η ![1, 0, 0] * boost3 η ![0, 1, 0] ≠ boost3 η ![0, 1, 0] * boost3 η ![1, 0, 0] := by
  intro h
  have h12 := (composition_asymmetry_aux η).1
  have hx : (boost3 η ![0, 1, 0] * boost3 η ![1, 0, 0]) 1 2 = 0 := by
    simp [Matrix.mul_apply, Fin.sum_univ_four, boost3, dirExt]
  rw [← h] at hx
  rw [hx] at h12
  have h2 : Real.sinh η * Real.sinh η = 0 := by
    rw [← pow_two]
    exact h12.symm
  exact hη (Real.sinh_eq_zero.mp (mul_self_eq_zero.mp h2))

/-- Das Produkt zweier Boosts in verschiedene Richtungen ist kein reiner Boost
(asymmetrischer Raumteil: Thomas–Wigner-Rotation). -/
theorem composition_not_pure_boost (η : ℝ) (hη : η ≠ 0) :
    ¬ ∃ (η' : ℝ) (dir : Fin 3 → ℝ), boost3 η ![1, 0, 0] * boost3 η ![0, 1, 0] = boost3 η' dir := by
  rintro ⟨η', dir, h⟩
  have hs : (boost3 η' dir)ᵀ = boost3 η' dir := boost3_symm η' dir
  rw [← h] at hs
  have h12 := (composition_asymmetry_aux η).1
  have h21 := (composition_asymmetry_aux η).2
  have key : (boost3 η ![1, 0, 0] * boost3 η ![0, 1, 0]) 1 2 =
      (boost3 η ![1, 0, 0] * boost3 η ![0, 1, 0]) 2 1 := by
    have hts := congrArg (fun Q : Matrix (Fin 4) (Fin 4) ℝ => Q 1 2) hs
    rw [Matrix.transpose_apply] at hts
    exact hts.symm
  rw [h12, h21] at key
  have h2 : Real.sinh η * Real.sinh η = 0 := by
    rw [← pow_two]
    exact key
  exact hη (Real.sinh_eq_zero.mp (mul_self_eq_zero.mp h2))

/-- Der asymmetrische Term des Produkts: `(B_x B_y)₁₂ = sinh²η`, `(B_x B_y)₂₁ = 0`. -/
theorem composition_asymmetry (η : ℝ) :
    (boost3 η ![1, 0, 0] * boost3 η ![0, 1, 0]) 1 2 = Real.sinh η ^ 2 ∧
      (boost3 η ![1, 0, 0] * boost3 η ![0, 1, 0]) 2 1 = 0 :=
  composition_asymmetry_aux η

end CarmenCore.V25
