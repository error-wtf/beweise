import Mathlib

/-!
# Erratum zu `SpiralScalingCorrections.scaling_threshold_shifts`

Die am 18.12.2026 eingefrorene Aussage (Änderungsprotokoll, Skelett `SpiralScalingCorrections.lean`) lautete ohne
die Voraussetzung `ℓ ≤ s₀`:

    ∀ s₀ ℓ : ℝ, 0 < s₀ → 0 < ℓ →
      ⌈ln(φ·s₀/ℓ)/ln φ⌉₊ = ⌈ln(s₀/ℓ)/ln φ⌉₊ + 1.

Sie ist **falsch**: Für `s₀ = 1` und `ℓ = φ^(3/2)` steht links `⌈−1/2⌉₊ = 0` und rechts `⌈−3/2⌉₊ + 1 = 1`.
`Nat.ceil (x + 1) = Nat.ceil x + 1` gilt für reelles `x` nur für `x ≥ 0`, nicht für `x ≤ −1`.

Die korrigierte Aussage im Modul trägt die Voraussetzung `ℓ ≤ s₀` (der Zweck der Aussage – Skalierungsschritte
von `s₀` bis herab zu `ℓ` – verlangt ohnehin `ℓ ≤ s₀`). Die ursprüngliche Aussage bleibt hier als widerlegt
dokumentiert. HERMES / ZCode, 18.12.2026.
-/

open Real
open scoped goldenRatio

namespace CarmenCore.V25.SpiralScalingCorrectionsErratum

/-- Gegenbeispiel zur ursprünglich eingefrorenen Aussage (ohne `ℓ ≤ s₀`), mit `s₀ = 1`, `ℓ = φ^(3/2)`. -/
theorem scaling_threshold_shifts_original_false :
    ¬ ∀ (s0 ℓ : ℝ), 0 < s0 → 0 < ℓ →
      Nat.ceil (Real.log ((φ : ℝ) * s0 / ℓ) / Real.log φ)
        = Nat.ceil (Real.log (s0 / ℓ) / Real.log φ) + 1 := by
  intro h
  have hφ : (0 : ℝ) < φ := Real.goldenRatio_pos
  have hL : (0 : ℝ) < Real.log φ := Real.log_pos Real.one_lt_goldenRatio
  have hL0 : Real.log φ ≠ 0 := hL.ne'
  have hℓ : (0 : ℝ) < φ ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hφ _
  have hlogl : Real.log (φ ^ ((3 : ℝ) / 2)) = ((3 : ℝ) / 2) * Real.log φ := Real.log_rpow hφ _
  have hl : Real.log ((φ : ℝ) * 1 / φ ^ ((3 : ℝ) / 2)) = -((1 : ℝ) / 2) * Real.log φ := by
    rw [Real.log_div (mul_ne_zero hφ.ne' one_ne_zero) hℓ.ne', Real.log_mul hφ.ne' one_ne_zero, Real.log_one,
      hlogl]
    ring
  have hr : Real.log (1 / φ ^ ((3 : ℝ) / 2)) = -((3 : ℝ) / 2) * Real.log φ := by
    rw [Real.log_div one_ne_zero hℓ.ne', Real.log_one, hlogl]
    ring
  have key := h 1 (φ ^ ((3 : ℝ) / 2)) (by norm_num) hℓ
  have d1 : -((1 : ℝ) / 2) * Real.log φ / Real.log φ = -((1 : ℝ) / 2) := by field_simp
  have d2 : -((3 : ℝ) / 2) * Real.log φ / Real.log φ = -((3 : ℝ) / 2) := by field_simp
  rw [hl, hr, d1, d2] at key
  have c1 : Nat.ceil (-((1 : ℝ) / 2)) = 0 := Nat.ceil_eq_zero.mpr (by norm_num)
  have c2 : Nat.ceil (-((3 : ℝ) / 2)) = 0 := Nat.ceil_eq_zero.mpr (by norm_num)
  rw [c1, c2] at key
  norm_num at key

end CarmenCore.V25.SpiralScalingCorrectionsErratum
