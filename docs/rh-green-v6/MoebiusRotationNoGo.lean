import Mathlib
import ArithmeticThetaSeparation

/-!
# Revision 6 — Möbius Rotation No-Go Theorem

Formalizes the exact pointwise limit of Möbius-preconditioned real-part exclusion:
- For every `M Z : ℂ` with `M ≠ 0`, `Re(M * Z) / ‖M‖ ≤ ‖Z‖`.
- Therefore, `‖M‖ * D < Re(M * Z)` (with `0 ≤ D`) implies `D < ‖Z‖`:
  pure pointwise phase rotation improves the real-part criterion `Re(Z) > D`
  but cannot beat the rotation-invariant modulus criterion `‖Z‖ > D`.
- Conversely, for any `Z ≠ 0`, there exists a unit phase `u : ℂ` (`‖u‖ = 1`)
  achieving `(u * Z).re = ‖Z‖`.
- Applies both to `zeta_ne_zero_of_moebius_trapezoid` from Revision 5.

Zero `sorry`, standard axioms only. Note: the classical Prime Number Theorem
is already proved; this module addresses pointwise exclusion geometry and does
NOT prove RH or any RH-equivalent error bound.
-/

noncomputable section
namespace GreenV6.MoebiusNoGo

open Complex GreenV5.Arithmetic

/-- Pointwise phase-rotation bound: for `M ≠ 0`, `Re(M * Z) / ‖M‖ ≤ ‖Z‖`. -/
theorem re_mul_div_norm_le {M Z : ℂ} (hM : M ≠ 0) :
    (M * Z).re / ‖M‖ ≤ ‖Z‖ := by
  have hMp : 0 < ‖M‖ := norm_pos_iff.mpr hM
  rw [div_le_iff₀ hMp]
  calc (M * Z).re ≤ ‖M * Z‖ := Complex.re_le_norm (M * Z)
    _ = ‖M‖ * ‖Z‖ := norm_mul M Z
    _ = ‖Z‖ * ‖M‖ := mul_comm _ _

/-- **Rotation unit identity**: for `M ≠ 0`, `Re(M * Z) / ‖M‖ = Re((M / ‖M‖) * Z)`. -/
theorem re_mul_div_norm_eq_unit_re {M Z : ℂ} (hM : M ≠ 0) :
    (M * Z).re / ‖M‖ = ((M / (‖M‖ : ℂ)) * Z).re := by
  have hMp : 0 < ‖M‖ := norm_pos_iff.mpr hM
  rw [show (M / (‖M‖ : ℂ)) * Z = (M * Z) * (((‖M‖ : ℝ)⁻¹ : ℝ) : ℂ) by
    rw [Complex.ofReal_inv]; ring]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, div_eq_mul_inv]

/-- **Möbius Rotation No-Go**: the pointwise preconditioned real-part criterion
`‖M‖ * D < Re(M * Z)` (with `0 ≤ D`) implies the rotation-invariant modulus
criterion `D < ‖Z‖` (and `M ≠ 0`). -/
theorem moebius_re_implies_modulus {M Z : ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hpos : ‖M‖ * D < (M * Z).re) :
    M ≠ 0 ∧ D < ‖Z‖ := by
  have _ := hD
  have hM : M ≠ 0 := by
    intro h0
    subst h0
    simp at hpos
  refine ⟨hM, ?_⟩
  have hMp : 0 < ‖M‖ := norm_pos_iff.mpr hM
  have h1 : D < (M * Z).re / ‖M‖ := (lt_div_iff₀ hMp).mpr (by linarith)
  exact h1.trans_le (re_mul_div_norm_le hM)

/-- Every nonzero `Z : ℂ` admits a unit-modulus phase `u` with `Re(u * Z) = ‖Z‖`. -/
theorem exists_phase_achieving_modulus {Z : ℂ} (hZ : Z ≠ 0) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (u * Z).re = ‖Z‖ := by
  refine ⟨star Z / (‖Z‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg Z),
      div_self (norm_ne_zero_iff.mpr hZ)]
  · have hZp : (‖Z‖ : ℝ) ≠ 0 := norm_ne_zero_iff.mpr hZ
    rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul']
    have hsq : (((‖Z‖ : ℝ) ^ 2 : ℝ) : ℂ) / ((‖Z‖ : ℝ) : ℂ) = ((‖Z‖ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_div]; congr 1; field_simp [hZp]
    rw [show (((‖Z‖ : ℝ) : ℂ) ^ 2) = (((‖Z‖ : ℝ) ^ 2 : ℝ) : ℂ) by push_cast; rfl,
      hsq, Complex.ofReal_re]

/-- Direct modulus exclusion criterion `‖ζ(s) - Z_N(s)‖ ≤ D_N(s) ∧ D_N(s) < ‖Z_N(s)‖ ⇒ ζ(s) ≠ 0`. -/
theorem zeta_ne_zero_of_modulus_trapezoid {N : ℕ} {s : ℂ}
    (hrem : ‖riemannZeta s - Z_N N s‖ ≤ D_N N s)
    (hmod : D_N N s < ‖Z_N N s‖) :
    riemannZeta s ≠ 0 := by
  intro hz
  rw [hz, zero_sub, norm_neg] at hrem
  linarith

/-- Equivalence of pointwise optimal preconditioned real-part exclusion and modulus exclusion:
for `0 ≤ D`, `(∃ M : ℂ, ‖M‖ * D < Re(M * Z)) ↔ D < ‖Z‖`. -/
theorem exists_moebius_re_iff_modulus {Z : ℂ} {D : ℝ} (hD : 0 ≤ D) :
    (∃ M : ℂ, ‖M‖ * D < (M * Z).re) ↔ D < ‖Z‖ := by
  constructor
  · rintro ⟨M, hM⟩; exact (moebius_re_implies_modulus hD hM).2
  · intro hlt
    have hZ : Z ≠ 0 := by
      intro h0; subst h0; simp at hlt; linarith
    obtain ⟨u, hu_norm, hu_re⟩ := exists_phase_achieving_modulus hZ
    exact ⟨u, by rw [hu_norm, one_mul, hu_re]; exact hlt⟩

/-- **Application to Revision 5**: any pointwise Möbius-preconditioned trapezoid pass
already implies the unpreconditioned modulus pass `D_N(s) < ‖Z_N(s)‖`. -/
theorem moebius_trapezoid_implies_modulus_pass {H N : ℕ} {s : ℂ}
    (hD : 0 ≤ D_N N s)
    (hpos : ‖moebiusPoly H s‖ * D_N N s < (moebiusPoly H s * Z_N N s).re) :
    D_N N s < ‖Z_N N s‖ :=
  (moebius_re_implies_modulus hD hpos).2

end GreenV6.MoebiusNoGo
