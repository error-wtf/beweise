module

public import Mathlib.Analysis.PSeriesComplex
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.MellinTransform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
public import ThetaSeriesMellin

/-! # The theta-mode value series is a zeta-weighted constant

Where `ThetaSeriesMellin` proved absolute summability, this module fixes the
value: for `1 < Re s` the mode series along `c = π (n+1)²` equals
`s(s-1)/4 · π^(-s/2) · Γ(s/2) · ζ(s)` — the previously numeric identity,
now kernel-checked. The split `(π m²)^(-s/2) = π^(-s/2) · m^(-s)` is done
in `Complex.log` normal form for positive real bases; the zeta bridge uses
`zeta_eq_tsum_one_div_nat_cpow` together with `Summable.tsum_eq_zero_add`
(the `n = 0` slot vanishes since `0^s = 0`). A pinned evaluation at
`s = 2` gives exactly `π/12`, matching the Xi normalization.
-/

@[expose] public section

namespace ThetaZetaMellin

open Complex ThetaSeriesMellin

/-- Complex logarithm of an ofReal product splits for positive real factors. -/
theorem log_ofReal_mul_ofReal (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Complex.log ((a * b : ℝ) : ℂ) = Complex.log (a : ℂ) + Complex.log (b : ℂ) := by
  rw [Complex.ofReal_mul, Complex.log_ofReal_mul ha (Complex.ofReal_ne_zero.mpr hb.ne'),
    Complex.ofReal_log ha.le]

/-- A complex power at an ofReal product splits for positive real factors. -/
theorem cpow_ofReal_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℂ) :
    ((a * b : ℝ) : ℂ) ^ w = (a : ℂ) ^ w * (b : ℂ) ^ w := by
  have h1 : ((a * b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero ha.ne' hb.ne')
  have h2 : ((b : ℂ) ≠ 0) := Complex.ofReal_ne_zero.mpr hb.ne'
  rw [Complex.cpow_def_of_ne_zero h1, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ha.ne'),
    Complex.cpow_def_of_ne_zero h2, log_ofReal_mul_ofReal a b ha hb, add_mul, Complex.exp_add]

/-- The square slot: `(z²)^(-s/2) = z^(-s)` for positive real `z`. -/
theorem cpow_ofReal_sq {z : ℝ} (hz : 0 < z) (s : ℂ) :
    ((z ^ 2 : ℝ) : ℂ) ^ (-(s / 2)) = (z : ℂ) ^ (-(s)) := by
  have h0 : ((z : ℂ) ≠ 0) := Complex.ofReal_ne_zero.mpr hz.ne'
  have hlog2 : Complex.log ((z * z : ℝ) : ℂ) = Complex.log (z : ℂ) + Complex.log (z : ℂ) := by
    rw [Complex.ofReal_mul, Complex.log_ofReal_mul hz h0, Complex.ofReal_log hz.le]
  have hmove : (Complex.log (z : ℂ) + Complex.log (z : ℂ)) * (-(s / 2)) =
      Complex.log (z : ℂ) * (-(s)) := by ring
  rw [pow_two, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (mul_ne_zero hz.ne' hz.ne')),
    hlog2, hmove, ← Complex.cpow_def_of_ne_zero h0]

/-- **The mode series is a zeta-weighted constant** (kernel-checked value identity,
`1 < Re s`): previously only confirmed numerically, now proved. -/
theorem thetaModeMellinValue_series_tsum_eq_zeta (s : ℂ) (hs : 1 < s.re) :
    ∑' n : ℕ, thetaModeMellinValue s (Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2)) =
      s * (s - 1) / 4 * (Real.pi : ℂ) ^ (-(s / 2)) * Gamma (s / 2) * riemannZeta s := by
  have hs0 : s ≠ 0 := by intro he; rw [he] at hs; norm_num at hs
  have hsplit : ∀ n : ℕ, thetaModeMellinValue s (Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2)) =
      s * (s - 1) / 4 * (Real.pi : ℂ) ^ (-(s / 2)) * Gamma (s / 2) *
        (1 / (((n + 1 : ℕ) : ℂ) ^ s)) := by
    intro n
    have hbp : 0 < (((n + 1 : ℕ) : ℝ) ^ 2) := by positivity
    have hzp : 0 < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [thetaModeMellinValue, cpow_ofReal_mul Real.pi_pos hbp, cpow_ofReal_sq hzp,
      Complex.ofReal_natCast, Complex.cpow_neg (((n + 1 : ℕ) : ℂ)) s, inv_eq_one_div]
    ring
  have hsum0 : Summable (fun m : ℕ => 1 / ((m : ℂ) ^ s)) :=
    (Complex.summable_one_div_nat_cpow).mpr hs
  have hzetafull : ∑' m : ℕ, 1 / ((m : ℂ) ^ s) = riemannZeta s :=
    (zeta_eq_tsum_one_div_nat_cpow hs).symm
  have hshiftsum : ∑' m : ℕ, 1 / ((m : ℂ) ^ s) =
      ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) ^ s) := by
    rw [hsum0.tsum_eq_zero_add]
    simp only [Nat.cast_zero, Complex.zero_cpow hs0, div_zero, zero_add]
  calc ∑' n : ℕ, thetaModeMellinValue s (Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2)) =
      s * (s - 1) / 4 * (Real.pi : ℂ) ^ (-(s / 2)) * Gamma (s / 2) *
        ∑' n : ℕ, 1 / (((n + 1 : ℕ) : ℂ) ^ s) := by
        rw [funext hsplit, tsum_mul_left]
    _ = s * (s - 1) / 4 * (Real.pi : ℂ) ^ (-(s / 2)) * Gamma (s / 2) * riemannZeta s := by
        rw [← hzetafull, ← hshiftsum]

/-- Kernel evaluation point: at `s = 2` the mode series is exactly `π/12`. -/
theorem thetaModeMellinValue_series_tsum_at_two :
    ∑' n : ℕ, thetaModeMellinValue (2 : ℂ) (Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2)) =
      (Real.pi : ℂ) / 12 := by
  have hπ : ((Real.pi : ℂ) ≠ 0) := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [thetaModeMellinValue_series_tsum_eq_zeta (2 : ℂ) (by norm_num), riemannZeta_two]
  norm_num [Gamma_one, Complex.cpow_neg_one]
  field_simp [hπ]
  norm_num

#print axioms thetaModeMellinValue_series_tsum_eq_zeta
#print axioms thetaModeMellinValue_series_tsum_at_two
#print axioms cpow_ofReal_mul
#print axioms cpow_ofReal_sq

end ThetaZetaMellin
