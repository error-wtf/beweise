import Mathlib

/-!
# MultidimensionalEulerController — Räumliche Richtung, `S³`-Halbsphäre & Mixer-Presets (V26)

Strikte Trennung zwischen:
- räumlichem Bewegungswinkel `α`,
- kinematischem Euler-Winkel `θ_E` (`β = cos θ_E`, `D = sin θ_E`),
- Geschwindigkeit `v = (vₓ, vᵧ, v_z)` mit `‖v‖² < c²`.

Alle Aussagen sind ohne `sorry` und ausschließlich auf `[propext, Classical.choice, Quot.sound]` bewiesen.
-/

set_option autoImplicit false
open Real

namespace SSZ.V26.MultiEuler

noncomputable def vx (c β α : ℝ) : ℝ := c * β * Real.cos α
noncomputable def vy (c β α : ℝ) : ℝ := c * β * Real.sin α
noncomputable def factorD (β : ℝ) : ℝ := √(1 - β ^ 2)

/-- Die räumliche Geschwindigkeitsnorm ist unter jeder Drehung `α` invariant. -/
theorem speed_sq_rotation_invariant (c β α : ℝ) :
    vx c β α ^ 2 + vy c β α ^ 2 = (c * β) ^ 2 := by
  unfold vx vy
  calc (c * β * Real.cos α) ^ 2 + (c * β * Real.sin α) ^ 2
      = (c * β) ^ 2 * (Real.cos α ^ 2 + Real.sin α ^ 2) := by ring
    _ = (c * β) ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
    _ = (c * β) ^ 2 := mul_one _

/-- **2D-Invariante auf der oberen Einheitssphäre `S²`:** `vₓ²/c² + vᵧ²/c² + D² = 1`. -/
theorem sphere_invariant_2d {c β : ℝ} (hc : c ≠ 0) (hβ : |β| < 1) (α : ℝ) :
    vx c β α ^ 2 / c ^ 2 + vy c β α ^ 2 / c ^ 2 + factorD β ^ 2 = 1 := by
  have h1 : 0 < 1 - β ^ 2 := by
    have := (abs_lt.mp hβ).1; have := (abs_lt.mp hβ).2; nlinarith
  rw [← add_div, speed_sq_rotation_invariant, factorD, Real.sq_sqrt h1.le]
  field_simp [hc]
  ring

/-- **3D-Invariante auf der oberen Einheitssphäre `S³`:** `(v₀² + v₁² + v₂²)/c² + D² = 1`. -/
theorem sphere_invariant_3d {c : ℝ} (hc : c ≠ 0) (v : Fin 3 → ℝ)
    (hv : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < c ^ 2) :
    (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / c ^ 2 +
      (√(1 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / c ^ 2)) ^ 2 = 1 := by
  have hle : (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / c ^ 2 ≤ 1 := by
    rw [div_le_one (sq_pos_of_ne_zero hc)]; exact hv.le
  rw [Real.sq_sqrt (sub_nonneg.mpr hle)]
  ring

/-- **Bijektion** zwischen dem offenen 3D-Einheitsball und der offenen oberen Einheitshalbsphäre `S³₊`. -/
noncomputable def openBallEquivUpperHemisphere :
    {v : Fin 3 → ℝ // v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 1} ≃
    {p : Fin 4 → ℝ // p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 1 ∧ 0 < p 3} where
  toFun v :=
    ⟨![v.1 0, v.1 1, v.1 2, √(1 - (v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2))], by
      have hpos : 0 < 1 - (v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2) := sub_pos.mpr v.2
      refine ⟨?_, Real.sqrt_pos.mpr hpos⟩
      change v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2 +
          (√(1 - (v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2))) ^ 2 = 1
      rw [Real.sq_sqrt hpos.le]; ring⟩
  invFun p :=
    ⟨![p.1 0, p.1 1, p.1 2], by
      change p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2 < 1
      have hsq : 0 < p.1 3 ^ 2 := sq_pos_of_pos p.2.2
      linarith [p.2.1]⟩
  left_inv v := by
    apply Subtype.ext; funext i; fin_cases i <;> rfl
  right_inv p := by
    apply Subtype.ext; funext i; fin_cases i
    · rfl
    · rfl
    · rfl
    · change √(1 - (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2)) = p.1 3
      rw [show 1 - (p.1 0 ^ 2 + p.1 1 ^ 2 + p.1 2 ^ 2) = p.1 3 ^ 2 by linarith [p.2.1]]
      exact Real.sqrt_sq p.2.2.le

/-- **Koordinatensingularität bei `β = 0`:** die Bewegungsrichtung `α` hat keinen Einfluss. -/
theorem direction_singular_at_zero (c α₁ α₂ : ℝ) :
    vx c 0 α₁ = vx c 0 α₂ ∧ vy c 0 α₁ = vy c 0 α₂ := by
  simp [vx, vy]

/-- Exakte Werte des Relativistic-Presets (`β = 3/5 ⇒ D = 4/5, γ = 5/4, Σ/T₀ = 25/8`). -/
theorem preset_relativistic :
    factorD (3 / 5) = 4 / 5 ∧
    (factorD (3 / 5))⁻¹ = 5 / 4 ∧
    2 / (1 - (3 / 5 : ℝ) ^ 2) = 25 / 8 := by
  have hd : factorD (3 / 5) = 4 / 5 := by
    unfold factorD
    rw [show (1 : ℝ) - (3 / 5) ^ 2 = (4 / 5) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact ⟨hd, by rw [hd]; norm_num, by norm_num⟩

end SSZ.V26.MultiEuler
