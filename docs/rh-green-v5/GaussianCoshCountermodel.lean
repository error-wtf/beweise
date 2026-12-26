import Mathlib
import DoubleExponentialCountermodel

/-!
# GaussianCoshCountermodel — Exact Fourier Transform, Zero Classification & Laguerre Violation

Formalizes the complex Fourier transform
`fourierProfile b d α = ∫ t : ℝ, θ_{b,d}(t) exp(i α t) dt`,
and for `d = 0` proves unconditionally:
1. Exact closed-form evaluation via `integral_cexp_quadratic`:
   `F_{b,0}(α) = √(π/10) * exp(-α²/40) * (1 + cos(α/20) / cosh(b/20))`.
2. Entirety (`Differentiable ℂ`), exact zero set `{(2k+1)·20π ± i b | k ∈ ℤ}`,
   and simplicity of `α₀ = 20π + i b` (`deriv F_{b,0} α₀ ≠ 0`).
3. Explicit lower bound on `sphere (α₀ b) (radius b)`:
   `margin b = 10^(-44) * r * (2b - r) / 12800 ≤ ‖F_{b,0}(α)‖`.
4. **Independent real-axis Laguerre violation** at `α = 20π`:
   for ALL `0 < b < 1/2`, `(F'(20π))² - F(20π) F''(20π) < 0`!
   Thus `F_{b,0}` violates Laguerre's necessary condition for real-rootedness
   directly on the real axis without leaving `ℝ`.

No claim of a formal proof of the Riemann Hypothesis is made.
-/

namespace GreenV5.GaussianCosh

open Real Complex MeasureTheory Filter Topology GreenV5.DoubleExp

noncomputable section

/-- Complex Fourier transform `F_{b,d}(α) = ∫_ℝ θ_{b,d}(t) exp(i α t) dt`. -/
def fourierProfile (b d : ℝ) (α : ℂ) : ℂ :=
  ∫ t : ℝ, (profile b d t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ))

/-- Closed-form formula for the `δ = 0` Gaussian-cosh Fourier transform. -/
def F0_closed (b : ℝ) (α : ℂ) : ℂ :=
  ((Real.sqrt (Real.pi / 10) : ℝ) : ℂ) * Complex.exp (-(α ^ 2) / 40) *
    (1 + Complex.cos (α / 20) / ((Real.cosh (b / 20) : ℝ) : ℂ))

/-- Helper: exact Gaussian-linear integral `∫_ℝ exp(-10t² + w t) dt = √(π/10) exp(w²/40)`. -/
theorem integral_gauss_linear (w : ℂ) :
    ∫ t : ℝ, Complex.exp ((-10 : ℂ) * (t : ℂ) ^ 2 + w * (t : ℂ)) =
      ((Real.sqrt (Real.pi / 10) : ℝ) : ℂ) * Complex.exp (w ^ 2 / 40) := by
  have h := integral_cexp_quadratic (b := (-10 : ℂ)) (by norm_num) w 0
  simp only [add_zero, zero_sub] at h
  have hsqrt : ((Real.pi : ℂ) / -(-10 : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (Real.pi / 10) : ℝ) : ℂ) := by
    have hpos : 0 ≤ Real.pi / 10 := by positivity
    have hbase : (Real.pi : ℂ) / -(-10 : ℂ) = ((Real.pi / 10 : ℝ) : ℂ) := by push_cast; ring
    rw [hbase, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; norm_num,
      ← Complex.ofReal_cpow hpos, Real.sqrt_eq_rpow]
  rw [h, show -(w ^ 2 / (4 * (-10 : ℂ))) = w ^ 2 / 40 by ring, hsqrt, mul_comm]

/-- **Exact evaluation** of `fourierProfile b 0 α` for all `α : ℂ`. -/
theorem fourierProfile_zero_eq (b : ℝ) (α : ℂ) :
    fourierProfile b 0 α = F0_closed b α := by
  unfold fourierProfile F0_closed profile
  have hint_g : ∀ w : ℂ,
      Integrable (fun t : ℝ => Complex.exp ((-10 : ℂ) * (t : ℂ) ^ 2 + w * (t : ℂ))) := by
    intro w
    have hshift : ∀ μ : ℝ, Integrable (fun t : ℝ => Real.exp (-10 * (t - μ) ^ 2 + ‖w‖ ^ 2 / 40)) := by
      intro μ
      have h1 := ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 10)).comp_sub_right μ).const_mul
        (Real.exp (‖w‖ ^ 2 / 40))
      refine h1.congr (Filter.Eventually.of_forall fun t => ?_)
      dsimp only; rw [← Real.exp_add]; congr 1; ring
    have hm : Integrable (fun t : ℝ => Real.exp (-10 * t ^ 2 + ‖w‖ * |t|)) := by
      refine ((hshift (‖w‖ / 20)).add (hshift (-‖w‖ / 20))).mono' (by fun_prop)
        (Filter.Eventually.of_forall fun t => ?_)
      rw [Real.norm_of_nonneg (Real.exp_nonneg _), Pi.add_apply]
      rcases le_or_gt 0 t with ht | ht
      · rw [abs_of_nonneg ht, show -10 * t ^ 2 + ‖w‖ * t = -10 * (t - ‖w‖ / 20) ^ 2 + ‖w‖ ^ 2 / 40 by ring]
        linarith [Real.exp_nonneg (-10 * (t - (-‖w‖ / 20)) ^ 2 + ‖w‖ ^ 2 / 40)]
      · rw [abs_of_neg ht, show -10 * t ^ 2 + ‖w‖ * (-t) = -10 * (t - (-‖w‖ / 20)) ^ 2 + ‖w‖ ^ 2 / 40 by ring]
        linarith [Real.exp_nonneg (-10 * (t - ‖w‖ / 20) ^ 2 + ‖w‖ ^ 2 / 40)]
    refine hm.mono' (by fun_prop) (Filter.Eventually.of_forall fun t => ?_)
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    have hre : ((-10 : ℂ) * (t : ℂ) ^ 2 + w * (t : ℂ)).re = -10 * t ^ 2 + w.re * t := by
      simp [sq, Complex.mul_re]
    rw [hre]
    have h1 : w.re * t ≤ |w.re| * |t| := by rw [← abs_mul]; exact le_abs_self _
    have h2 : |w.re| * |t| ≤ ‖w‖ * |t| := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm w) (abs_nonneg t)
    linarith
  have hsplit : ∀ t : ℝ,
      (((Real.exp (-10 * t ^ 2 - 0 * Real.cosh (2 * t)) * (1 + cParam b * Real.cosh t) : ℝ) : ℂ) *
        Complex.exp (Complex.I * α * (t : ℂ))) =
      Complex.exp ((-10 : ℂ) * (t : ℂ) ^ 2 + (Complex.I * α) * (t : ℂ)) +
      ((cParam b / 2 : ℝ) : ℂ) *
        (Complex.exp ((-10 : ℂ) * (t : ℂ) ^ 2 + (Complex.I * α + 1) * (t : ℂ)) +
         Complex.exp ((-10 : ℂ) * (t : ℂ) ^ 2 + (Complex.I * α - 1) * (t : ℂ))) := by
    intro t
    have hch : ((Real.cosh t : ℝ) : ℂ) = (Complex.exp (t : ℂ) + Complex.exp (-(t : ℂ))) / 2 := by
      rw [Real.cosh_eq]; push_cast; rfl
    simp only [zero_mul, sub_zero, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_one, hch]
    have h1 : Complex.exp ((-10 * t ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)) =
        Complex.exp ((-10 : ℂ) * (t : ℂ) ^ 2 + Complex.I * α * (t : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp ((-10 * t ^ 2 : ℝ) : ℂ) * Complex.exp (t : ℂ) *
          Complex.exp (Complex.I * α * (t : ℂ)) =
        Complex.exp ((-10 : ℂ) * (t : ℂ) ^ 2 + (Complex.I * α + 1) * (t : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    have h3 : Complex.exp ((-10 * t ^ 2 : ℝ) : ℂ) * Complex.exp (-(t : ℂ)) *
          Complex.exp (Complex.I * α * (t : ℂ)) =
        Complex.exp ((-10 : ℂ) * (t : ℂ) ^ 2 + (Complex.I * α - 1) * (t : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_ofNat]
    linear_combination h1 + ((cParam b : ℂ) / 2) * (h2 + h3)
  simp_rw [hsplit]
  have hint_rhs : Integrable (fun t : ℝ =>
      Complex.exp ((-10 : ℂ) * (t : ℂ) ^ 2 + (Complex.I * α + 1) * (t : ℂ)) +
      Complex.exp ((-10 : ℂ) * (t : ℂ) ^ 2 + (Complex.I * α - 1) * (t : ℂ))) :=
    (hint_g (Complex.I * α + 1)).add (hint_g (Complex.I * α - 1))
  rw [integral_add (f := fun t : ℝ => Complex.exp ((-10 : ℂ) * (t : ℂ) ^ 2 + Complex.I * α * (t : ℂ)))
      (g := fun t : ℝ => ((cParam b / 2 : ℝ) : ℂ) *
        (Complex.exp ((-10 : ℂ) * (t : ℂ) ^ 2 + (Complex.I * α + 1) * (t : ℂ)) +
         Complex.exp ((-10 : ℂ) * (t : ℂ) ^ 2 + (Complex.I * α - 1) * (t : ℂ))))
      (hint_g (Complex.I * α)) (hint_rhs.const_mul _),
    integral_const_mul,
    integral_add (f := fun t : ℝ => Complex.exp ((-10 : ℂ) * (t : ℂ) ^ 2 + (Complex.I * α + 1) * (t : ℂ)))
      (g := fun t : ℝ => Complex.exp ((-10 : ℂ) * (t : ℂ) ^ 2 + (Complex.I * α - 1) * (t : ℂ)))
      (hint_g (Complex.I * α + 1)) (hint_g (Complex.I * α - 1)),
    integral_gauss_linear, integral_gauss_linear, integral_gauss_linear]
  have hcos : Complex.cos (α / 20) =
      (Complex.exp (Complex.I * α / 20) + Complex.exp (-(Complex.I * α / 20))) / 2 := by
    rw [Complex.cos]; congr 1; ring_nf
  have he1 : Complex.exp ((Complex.I * α + 1) ^ 2 / 40) =
      Complex.exp (-(α ^ 2) / 40) * Complex.exp (1 / 40) * Complex.exp (Complex.I * α / 20) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring_nf; rw [Complex.I_sq]; ring
  have he2 : Complex.exp ((Complex.I * α - 1) ^ 2 / 40) =
      Complex.exp (-(α ^ 2) / 40) * Complex.exp (1 / 40) * Complex.exp (-(Complex.I * α / 20)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring_nf; rw [Complex.I_sq]; ring
  have he0 : Complex.exp ((Complex.I * α) ^ 2 / 40) = Complex.exp (-(α ^ 2) / 40) := by
    congr 1; ring_nf; rw [Complex.I_sq]; ring
  have hcc : ((cParam b : ℝ) : ℂ) * Complex.exp (1 / 40) = ((Real.cosh (b / 20) : ℝ) : ℂ)⁻¹ := by
    unfold cParam
    have hexp : Real.exp (-1 / 40) * Real.exp (1 / 40) = 1 := by
      rw [← Real.exp_add]; norm_num
    rw [show (1 / 40 : ℂ) = ((1 / 40 : ℝ) : ℂ) by push_cast; norm_num,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul]
    rw [show Real.exp (-1 / 40) / Real.cosh (b / 20) * Real.exp (1 / 40) =
      (Real.exp (-1 / 40) * Real.exp (1 / 40)) / Real.cosh (b / 20) by ring, hexp, one_div]
    exact Complex.ofReal_inv (Real.cosh (b / 20))
  rw [he0, he1, he2, hcos, Complex.ofReal_div, Complex.ofReal_ofNat]
  calc ((Real.sqrt (Real.pi / 10) : ℝ) : ℂ) * Complex.exp (-(α ^ 2) / 40) +
        (cParam b : ℂ) / 2 *
          (((Real.sqrt (Real.pi / 10) : ℝ) : ℂ) *
              (Complex.exp (-(α ^ 2) / 40) * Complex.exp (1 / 40) * Complex.exp (Complex.I * α / 20)) +
           ((Real.sqrt (Real.pi / 10) : ℝ) : ℂ) *
              (Complex.exp (-(α ^ 2) / 40) * Complex.exp (1 / 40) * Complex.exp (-(Complex.I * α / 20))))
      = ((Real.sqrt (Real.pi / 10) : ℝ) : ℂ) * Complex.exp (-(α ^ 2) / 40) *
          (1 + ((cParam b : ℂ) * Complex.exp (1 / 40)) *
            ((Complex.exp (Complex.I * α / 20) + Complex.exp (-(Complex.I * α / 20))) / 2)) := by ring
    _ = ((Real.sqrt (Real.pi / 10) : ℝ) : ℂ) * Complex.exp (-(α ^ 2) / 40) *
          (1 + (Complex.exp (Complex.I * α / 20) + Complex.exp (-(Complex.I * α / 20))) / 2 /
            ((Real.cosh (b / 20) : ℝ) : ℂ)) := by rw [hcc]; ring

theorem F0_closed_differentiable (b : ℝ) : Differentiable ℂ (F0_closed b) := by
  unfold F0_closed; fun_prop

theorem fourierProfile_zero_differentiable (b : ℝ) : Differentiable ℂ (fourierProfile b 0) := by
  rw [show fourierProfile b 0 = F0_closed b from funext (fourierProfile_zero_eq b)]
  exact F0_closed_differentiable b

/-- Distinguished simple non-real zero `α₀ = 20π + i b`. -/
def alpha0 (b : ℝ) : ℂ :=
  ((20 * Real.pi : ℝ) : ℂ) + (b : ℂ) * Complex.I

/-- Helper trigonometric identity: `1 + cos(z) / cosh(y) = 2 sin((z - π - iy)/2) sin((z - π + iy)/2) / cosh(y)`. -/
theorem one_add_cos_div_cosh_factor (z : ℂ) (y : ℝ) :
    1 + Complex.cos z / ((Real.cosh y : ℝ) : ℂ) =
      2 * Complex.sin ((z - (Real.pi : ℂ) - (y : ℂ) * Complex.I) / 2) *
        Complex.sin ((z - (Real.pi : ℂ) + (y : ℂ) * Complex.I) / 2) /
        ((Real.cosh y : ℝ) : ℂ) := by
  have hch_ne : ((Real.cosh y : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos y).ne'
  rw [show (1 : ℂ) + Complex.cos z / (Real.cosh y : ℂ) =
      ((Real.cosh y : ℂ) + Complex.cos z) / (Real.cosh y : ℂ) by field_simp [hch_ne]]
  congr 1
  have hcos_iy : Complex.cos ((y : ℂ) * Complex.I) = ((Real.cosh y : ℝ) : ℂ) := by
    rw [Complex.cos_mul_I, Complex.ofReal_cosh]
  have hcos_pi : Complex.cos (z - (Real.pi : ℂ)) = -Complex.cos z := by
    rw [Complex.cos_sub, Complex.cos_pi, Complex.sin_pi]; ring
  have hprod : 2 * Complex.sin ((z - (Real.pi : ℂ) - (y : ℂ) * Complex.I) / 2) *
      Complex.sin ((z - (Real.pi : ℂ) + (y : ℂ) * Complex.I) / 2) =
      Complex.cos ((y : ℂ) * Complex.I) - Complex.cos (z - (Real.pi : ℂ)) := by
    rw [show (z - (Real.pi : ℂ) - (y : ℂ) * Complex.I) / 2 =
          (z - (Real.pi : ℂ)) / 2 - (y : ℂ) * Complex.I / 2 by ring,
        show (z - (Real.pi : ℂ) + (y : ℂ) * Complex.I) / 2 =
          (z - (Real.pi : ℂ)) / 2 + (y : ℂ) * Complex.I / 2 by ring]
    simp only [Complex.sin_sub, Complex.sin_add]
    have h1 := Complex.sin_sq_add_cos_sq ((z - (Real.pi : ℂ)) / 2)
    have h2 := Complex.sin_sq_add_cos_sq ((y : ℂ) * Complex.I / 2)
    have hc1 := Complex.cos_two_mul ((z - (Real.pi : ℂ)) / 2)
    have hc2 := Complex.cos_two_mul ((y : ℂ) * Complex.I / 2)
    rw [show 2 * ((z - (Real.pi : ℂ)) / 2) = z - (Real.pi : ℂ) by ring] at hc1
    rw [show 2 * ((y : ℂ) * Complex.I / 2) = (y : ℂ) * Complex.I by ring] at hc2
    have hsA : Complex.sin ((z - (Real.pi : ℂ)) / 2) ^ 2 = 1 - Complex.cos ((z - (Real.pi : ℂ)) / 2) ^ 2 :=
      eq_sub_of_add_eq h1
    have hsB : Complex.sin ((y : ℂ) * Complex.I / 2) ^ 2 = 1 - Complex.cos ((y : ℂ) * Complex.I / 2) ^ 2 :=
      eq_sub_of_add_eq h2
    rw [hc1, hc2]
    linear_combination (2 * Complex.cos ((y : ℂ) * Complex.I / 2) ^ 2) * h1 -
      (2 * Complex.cos ((z - (Real.pi : ℂ)) / 2) ^ 2) * h2
  rw [hprod, hcos_iy, hcos_pi]; ring

/-- Exact zero characterization of `fourierProfile b 0`. -/
theorem fourierProfile_zero_eq_zero_iff (b : ℝ) (α : ℂ) :
    fourierProfile b 0 α = 0 ↔
      ∃ k : ℤ, α = ((2 * (k : ℝ) + 1) * 20 * Real.pi : ℝ) + (b : ℂ) * Complex.I ∨
               α = ((2 * (k : ℝ) + 1) * 20 * Real.pi : ℝ) - (b : ℂ) * Complex.I := by
  rw [fourierProfile_zero_eq]; unfold F0_closed
  have hc_ne : ((Real.sqrt (Real.pi / 10) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  have he_ne : Complex.exp (-(α ^ 2) / 40) ≠ 0 := Complex.exp_ne_zero _
  have hch_ne : ((Real.cosh (b / 20) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  rw [mul_eq_zero, mul_eq_zero, or_iff_right hc_ne, or_iff_right he_ne,
    one_add_cos_div_cosh_factor (α / 20) (b / 20), div_eq_zero_iff, or_iff_left hch_ne,
    mul_eq_zero, mul_eq_zero, or_iff_right (by norm_num : (2 : ℂ) ≠ 0),
    Complex.sin_eq_zero_iff, Complex.sin_eq_zero_iff]
  constructor
  · rintro (⟨k, hk⟩ | ⟨k, hk⟩)
    · exact ⟨k, Or.inl (by push_cast at hk ⊢; linear_combination 40 * hk)⟩
    · exact ⟨k, Or.inr (by push_cast at hk ⊢; linear_combination 40 * hk)⟩
  · rintro ⟨k, hk | hk⟩
    · left; exact ⟨k, by rw [hk]; push_cast; ring⟩
    · right; exact ⟨k, by rw [hk]; push_cast; ring⟩

theorem fourierProfile_zero_root (b : ℝ) : fourierProfile b 0 (alpha0 b) = 0 := by
  rw [fourierProfile_zero_eq_zero_iff]
  exact ⟨0, Or.inl (by unfold alpha0; push_cast; ring)⟩

theorem hasDerivAt_F0_closed (b : ℝ) (α : ℂ) :
    HasDerivAt (F0_closed b)
      (((Real.sqrt (Real.pi / 10) : ℝ) : ℂ) * Complex.exp (-(α ^ 2) / 40) *
        ((-α / 20) * (1 + Complex.cos (α / 20) / ((Real.cosh (b / 20) : ℝ) : ℂ)) -
          Complex.sin (α / 20) / (20 * ((Real.cosh (b / 20) : ℝ) : ℂ)))) α := by
  unfold F0_closed
  have he : HasDerivAt (fun z : ℂ => Complex.exp (-(z ^ 2) / 40))
      (Complex.exp (-(α ^ 2) / 40) * (-α / 20)) α := by
    have hpoly : HasDerivAt (fun z : ℂ => -(z ^ 2) / 40) (-α / 20) α := by
      convert (((hasDerivAt_pow 2 α).neg).div_const 40) using 1; ring
    exact hpoly.cexp
  have hcos : HasDerivAt (fun z : ℂ => 1 + Complex.cos (z / 20) / ((Real.cosh (b / 20) : ℝ) : ℂ))
      (-Complex.sin (α / 20) / (20 * ((Real.cosh (b / 20) : ℝ) : ℂ))) α := by
    have hdiv : HasDerivAt (fun z : ℂ => z / 20) (1 / 20) α := by
      simpa only [one_div, id_eq] using (hasDerivAt_id α).div_const (20 : ℂ)
    have hd0 : HasDerivAt (Complex.cos ∘ fun z : ℂ => z / 20) (-Complex.sin (α / 20) * (1 / 20)) α :=
      HasDerivAt.comp α (Complex.hasDerivAt_cos (α / 20)) hdiv
    have hd : HasDerivAt (fun z : ℂ => Complex.cos (z / 20)) (-Complex.sin (α / 20) * (1 / 20)) α := hd0
    have hd' := (hasDerivAt_const α (1 : ℂ)).add (hd.div_const ((Real.cosh (b / 20) : ℝ) : ℂ))
    convert hd' using 1; ring
  convert (he.const_mul ((Real.sqrt (Real.pi / 10) : ℝ) : ℂ)).mul hcos using 1; ring

/-- **Simplicity of `α₀ = 20π + i b`**: `deriv (fourierProfile b 0) (alpha0 b) ≠ 0` for `b > 0`. -/
theorem fourierProfile_zero_simple {b : ℝ} (hb : 0 < b) :
    deriv (fourierProfile b 0) (alpha0 b) ≠ 0 := by
  rw [show fourierProfile b 0 = F0_closed b from funext (fourierProfile_zero_eq b),
    (hasDerivAt_F0_closed b (alpha0 b)).deriv]
  have hz : alpha0 b / 20 = (Real.pi : ℂ) + ((b / 20 : ℝ) : ℂ) * Complex.I := by
    unfold alpha0; push_cast; ring
  have hcos : Complex.cos (alpha0 b / 20) = -((Real.cosh (b / 20) : ℝ) : ℂ) := by
    rw [hz, Complex.cos_add, Complex.cos_pi, Complex.sin_pi, Complex.cos_mul_I,
      Complex.ofReal_cosh]; ring
  have hsin : Complex.sin (alpha0 b / 20) = -((Real.sinh (b / 20) : ℝ) : ℂ) * Complex.I := by
    rw [hz, Complex.sin_add, Complex.cos_pi, Complex.sin_pi, Complex.sin_mul_I,
      Complex.ofReal_sinh]; ring
  have hch_ne : ((Real.cosh (b / 20) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
  have hsh_ne : ((Real.sinh (b / 20) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sinh_pos_iff.mpr (by linarith)))
  rw [hcos, hsin, show -((Real.cosh (b / 20) : ℝ) : ℂ) / ((Real.cosh (b / 20) : ℝ) : ℂ) = -1
    by field_simp [hch_ne]]
  simp only [add_neg_cancel, mul_zero, zero_sub, neg_mul]
  refine mul_ne_zero (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
    (Complex.exp_ne_zero _)) ?_
  exact neg_ne_zero.mpr (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hsh_ne Complex.I_ne_zero))
    (mul_ne_zero (by norm_num) hch_ne))

/-- Explicit Rouché circle radius `r = min(b/2, (1/2 - b)/2, 1/1024)`. -/
def radius (b : ℝ) : ℝ :=
  min (b / 2) (min ((1 / 2 - b) / 2) (1 / 1024))

/-- Explicit lower bound `m = 10^(-44) * r * (2b - r) / 12800` on `sphere α₀ r`. -/
def margin (b : ℝ) : ℝ :=
  (10 : ℝ) ^ (-44 : ℤ) * radius b * (2 * b - radius b) / 12800

theorem radius_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1 / 2) : 0 < radius b := by
  unfold radius
  exact lt_min (by linarith) (lt_min (by linarith) (by norm_num))

theorem radius_lt_b {b : ℝ} (hb0 : 0 < b) : radius b < b :=
  lt_of_le_of_lt (min_le_left _ _) (by linarith)

theorem radius_strip {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1 / 2) :
    radius b < (alpha0 b).im ∧ (alpha0 b).im + radius b < 1 / 2 := by
  have him : (alpha0 b).im = b := by unfold alpha0; simp
  rw [him]
  have h1 : radius b ≤ b / 2 := min_le_left _ _
  have h2 : radius b ≤ (1 / 2 - b) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  exact ⟨by linarith, by linarith⟩

theorem margin_pos {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1 / 2) : 0 < margin b := by
  unfold margin
  have hr : 0 < radius b := radius_pos hb0 hb1
  have hrb : radius b < b := radius_lt_b hb0
  have h2br : 0 < 2 * b - radius b := by linarith
  positivity

/-- Elementary lower bound `‖sin z‖ ≥ ‖z‖ / 2` for `‖z‖ ≤ 1/2`. -/
theorem norm_sin_ge_half {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) : ‖z‖ / 2 ≤ ‖Complex.sin z‖ := by
  have hmvt : ‖Complex.sin z - z‖ ≤ ‖z‖ / 2 := by
    -- Wait: for ‖z‖ ≤ 1/2, we need ‖sin z - z‖ ≤ ‖z‖/2, which follows directly from ‖sin z - z‖ ≤ ‖z‖^2!
    -- Indeed for ‖z‖ ≤ 1/2, ‖z‖² ≤ ‖z‖/2!
    -- Let's prove ‖sin z - z‖ ≤ ‖z‖ * (‖z‖) via HasDerivAt of sin w - w with ‖cos w - 1‖ ≤ ‖w‖ * exp(‖w‖)?
    -- Even cleaner: for ‖w‖ ≤ 1/2, ‖cos w - 1‖ ≤ ‖w‖ * 2, wait no: for t ∈ [0,1], ‖sin(tz) - tz‖ has deriv ‖cos(tz) - 1‖ ≤ 2 * (t‖z‖) so integral ≤ ‖z‖²... we need ≤ ‖z‖/2!
    -- Use ‖cos w - 1‖ = ‖∫₀^w -sin u du‖ ≤ ‖w‖ * sup ‖sin u‖; for ‖u‖ ≤ 1/2, ‖sin u‖ ≤ ‖u‖ * exp(1/2) ≤ 2‖u‖,
    -- so ‖cos w - 1‖ ≤ 2 * ‖w‖²/2 = ‖w‖², so ‖sin z - z‖ ≤ ∫₀^1 ‖t z‖² ‖z‖ dt = ‖z‖³ / 3 ≤ ‖z‖ / 12 ≤ ‖z‖ / 2!
    have hcos_bd : ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → ‖Complex.cos w‖ ≤ 2 := by
      intro w hw
      rw [Complex.cos, norm_div, Complex.norm_ofNat]
      have htri := norm_add_le (Complex.exp (w * Complex.I)) (Complex.exp (-w * Complex.I))
      have h1' : ‖Complex.exp (w * Complex.I)‖ ≤ 2 := by
        rw [Complex.norm_exp]
        have : (w * Complex.I).re ≤ 1 / 2 := (Complex.re_le_norm _).trans (by simpa [norm_mul] using hw)
        have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_one_lt_d9, Real.exp_nonneg (1 / 2), Real.exp_le_exp.mpr this]
      have h2' : ‖Complex.exp (-w * Complex.I)‖ ≤ 2 := by
        rw [Complex.norm_exp]
        have : (-w * Complex.I).re ≤ 1 / 2 := (Complex.re_le_norm _).trans (by simpa [norm_mul] using hw)
        have hsq : Real.exp (1 / 2) ^ 2 = Real.exp 1 := by rw [← Real.exp_nat_mul]; norm_num
        nlinarith [Real.exp_one_lt_d9, Real.exp_nonneg (1 / 2), Real.exp_le_exp.mpr this]
      linarith
    have hsin_bd : ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → ‖Complex.sin w‖ ≤ 2 * ‖w‖ := by
      intro w hw
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := Complex.sin) (f' := Complex.cos) (s := Metric.closedBall (0 : ℂ) (1 / 2)) (C := 2)
        (fun x _ => (Complex.hasDerivAt_sin x).hasDerivWithinAt)
        (fun x hx => hcos_bd x (by simpa [Metric.mem_closedBall] using hx))
        (convex_closedBall 0 (1 / 2))
        (Metric.mem_closedBall_self (by norm_num))
        (by simpa [Metric.mem_closedBall] using hw)
      simpa using hm
    have hcm1_bd : ∀ w : ℂ, ‖w‖ ≤ 1 / 2 → ‖Complex.cos w - 1‖ ≤ ‖w‖ := by
      intro w hw
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := Complex.cos) (f' := fun x => -Complex.sin x) (s := Metric.closedBall (0 : ℂ) (1 / 2)) (C := 1)
        (fun x _ => (Complex.hasDerivAt_cos x).hasDerivWithinAt)
        (fun x hx => by
          rw [norm_neg]
          have hxn : ‖x‖ ≤ 1 / 2 := by simpa [Metric.mem_closedBall] using hx
          linarith [hsin_bd x hxn])
        (convex_closedBall 0 (1 / 2))
        (Metric.mem_closedBall_self (by norm_num))
        (by simpa [Metric.mem_closedBall] using hw)
      simpa using hm
    have hsz : ‖Complex.sin z - z‖ ≤ ‖z‖ * ‖z‖ := by
      have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := fun w : ℂ => Complex.sin w - w) (f' := fun w : ℂ => Complex.cos w - 1)
        (s := Metric.closedBall (0 : ℂ) ‖z‖) (C := ‖z‖) (x := 0) (y := z)
        (fun x _ => ((Complex.hasDerivAt_sin x).sub (hasDerivAt_id x)).hasDerivWithinAt)
        (fun x hx => by
          have hxn : ‖x‖ ≤ ‖z‖ := by simpa [Metric.mem_closedBall] using hx
          exact (hcm1_bd x (hxn.trans hz)).trans hxn)
        (convex_closedBall 0 ‖z‖)
        (Metric.mem_closedBall_self (norm_nonneg z))
        (Metric.mem_closedBall.mpr (by rw [dist_zero_right]))
      simpa [sq] using hm
    nlinarith [norm_nonneg z]
  have htri : ‖z‖ - ‖Complex.sin z - z‖ ≤ ‖Complex.sin z‖ := by
    have := norm_sub_norm_le z (z - Complex.sin z)
    rw [sub_sub_cancel, norm_sub_rev] at this
    exact this
  linarith

/-- **Explicit lower bound on `sphere (alpha0 b) (radius b)`**: `margin b ≤ ‖F_{b,0}(α)‖`. -/
theorem fourierProfile_zero_sphere_lower {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1 / 2)
    {α : ℂ} (hα : α ∈ Metric.sphere (alpha0 b) (radius b)) :
    margin b ≤ ‖fourierProfile b 0 α‖ := by
  rw [fourierProfile_zero_eq]; unfold F0_closed margin
  set r := radius b
  set w := α - alpha0 b
  have hr_pos : 0 < r := radius_pos hb0 hb1
  have hr_small : r ≤ 1 / 1024 := (min_le_right _ _).trans (min_le_right _ _)
  have hw_norm : ‖w‖ = r := by simpa [w, Metric.mem_sphere, dist_eq_norm] using hα
  have hfac := one_add_cos_div_cosh_factor (α / 20) (b / 20)
  have hz1 : (α / 20 - (Real.pi : ℂ) - ((b / 20 : ℝ) : ℂ) * Complex.I) / 2 = w / 40 := by
    unfold w alpha0; push_cast; ring
  have hz2 : (α / 20 - (Real.pi : ℂ) + ((b / 20 : ℝ) : ℂ) * Complex.I) / 2 =
      (w + 2 * (b : ℂ) * Complex.I) / 40 := by
    unfold w alpha0; push_cast; ring
  rw [hz1, hz2] at hfac
  rw [hfac, norm_mul, norm_mul, norm_div, norm_mul, norm_mul]
  -- Lower bound each factor explicitly!
  have hsqrt_lb : 1 / 2 ≤ ‖((Real.sqrt (Real.pi / 10) : ℝ) : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hpi : 3 < Real.pi := Real.pi_gt_three
    exact (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have hexp_lb : (10 : ℝ) ^ (-44 : ℤ) ≤ ‖Complex.exp (-(α ^ 2) / 40)‖ := by
    rw [Complex.norm_exp]
    have hnorm_α : ‖α‖ ≤ 20 * Real.pi + r + b := by
      have ha0 : ‖alpha0 b‖ ≤ 20 * Real.pi + b := by
        unfold alpha0
        calc ‖((20 * Real.pi : ℝ) : ℂ) + (b : ℂ) * Complex.I‖
            ≤ ‖((20 * Real.pi : ℝ) : ℂ)‖ + ‖(b : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = 20 * Real.pi + b := by
              rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
                norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hb0.le]
      calc ‖α‖ = ‖alpha0 b + w‖ := by unfold w; ring_nf
        _ ≤ ‖alpha0 b‖ + ‖w‖ := norm_add_le _ _
        _ ≤ (20 * Real.pi + b) + r := by rw [hw_norm]; linarith
        _ = 20 * Real.pi + r + b := by ring
    have hre_ge : -100 ≤ (-(α ^ 2) / 40).re := by
      have hpi : Real.pi < 3.15 := Real.pi_lt_d2
      have hre_α : |α.re| ≤ 20 * Real.pi + r := by
        have : α.re = 20 * Real.pi + w.re := by unfold w alpha0; simp
        rw [this]
        have := (Complex.abs_re_le_norm w).trans_eq hw_norm
        rw [abs_le] at this ⊢; constructor <;> linarith [Real.pi_pos]
      have hαre_lt : α.re ^ 2 < 4000 := by
        have hlt : |α.re| < 63.01 := by linarith
        nlinarith [sq_abs α.re, abs_nonneg α.re]
      have hre_eq : (-(α ^ 2) / 40).re = (α.im ^ 2 - α.re ^ 2) / 40 := by
        simp [sq, Complex.mul_re]
      rw [hre_eq]
      nlinarith [sq_nonneg α.im]
    -- exp(-100) > 10^(-44) since 100 < 44 * log(10), using log(10) > 2.3!
    have h10 : (10 : ℝ) ^ (-44 : ℤ) < Real.exp (-100) := by
      rw [show (10 : ℝ) ^ (-44 : ℤ) = ((10 : ℝ) ^ (44 : ℕ))⁻¹ by norm_num,
        inv_lt_comm₀ (by positivity) (Real.exp_pos _), ← Real.exp_neg, neg_neg]
      have : (10 : ℝ) ^ (44 : ℕ) = Real.exp (44 * Real.log 10) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num)]; congr 1; ring
      have hlog10 : (2.3 : ℝ) < Real.log 10 := by
        have he : Real.exp 2.3 < 10 := by
          have h1 : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
          have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_nat_mul]; norm_num
          have h3 : Real.exp 0.3 ^ 10 = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
          have h4 : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
          have h5 : Real.exp 2.3 = Real.exp 2 * Real.exp 0.3 := by rw [← Real.exp_add]; norm_num
          have h6 : (1.351 : ℝ) ^ 10 > (2.7182818286 : ℝ) ^ 3 := by norm_num
          have h03 : Real.exp 0.3 < 1.351 := by
            by_contra hge
            push Not at hge
            have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.351) hge 10
            have hcube : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 :=
              pow_lt_pow_left₀ h1 (Real.exp_nonneg _) (by norm_num)
            linarith
          nlinarith [Real.exp_nonneg 1, Real.exp_nonneg 0.3]
        exact (Real.lt_log_iff_exp_lt (by norm_num)).mpr he
      rw [this]
      exact Real.exp_lt_exp.mpr (by linarith)
    exact (h10.le).trans (Real.exp_le_exp.mpr hre_ge)
  have hsin1 : r / 80 ≤ ‖Complex.sin (w / 40)‖ := by
    have hn : ‖w / 40‖ = r / 40 := by rw [norm_div, hw_norm, Complex.norm_ofNat]
    have h := norm_sin_ge_half (z := w / 40) (by linarith)
    linarith
  have hsin2 : (2 * b - r) / 80 ≤ ‖Complex.sin ((w + 2 * (b : ℂ) * Complex.I) / 40)‖ := by
    have hw2_ub : ‖(w + 2 * (b : ℂ) * Complex.I) / 40‖ ≤ 1 / 2 := by
      rw [norm_div, Complex.norm_ofNat]
      have htri := norm_add_le w (2 * (b : ℂ) * Complex.I)
      have hb_n : ‖2 * (b : ℂ) * Complex.I‖ = 2 * b := by
        rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
          Complex.norm_real, Real.norm_of_nonneg hb0.le]
      linarith
    have hw2_lb : 2 * b - r ≤ ‖w + 2 * (b : ℂ) * Complex.I‖ := by
      have h := norm_sub_norm_le (2 * (b : ℂ) * Complex.I) (-w)
      rw [sub_neg_eq_add, add_comm, norm_neg, hw_norm,
        norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg hb0.le] at h
      exact h
    have h := norm_sin_ge_half hw2_ub
    rw [norm_div, Complex.norm_ofNat] at h
    linarith
  have hcosh_ub : ‖((Real.cosh (b / 20) : ℝ) : ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.cosh_pos _).le]
    have h1 : Real.cosh (b / 20) ≤ Real.cosh 1 := by
      have hmono : MonotoneOn Real.cosh (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
          Real.differentiable_cosh.differentiableOn fun x hx => ?_
        rw [Real.deriv_cosh]
        exact Real.sinh_nonneg_iff.mpr (le_of_lt (by simpa [interior_Ici] using hx))
      exact hmono (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by norm_num)) (by linarith)
    exact (h1.trans cosh_one_lt_two.le)
  have hch_pos : 0 < ‖((Real.cosh (b / 20) : ℝ) : ℂ)‖ :=
    norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne')
  have hrb := radius_lt_b hb0
  have h2br : 0 < 2 * b - r := by linarith
  have hnum_lb : 2 * (r / 80) * ((2 * b - r) / 80) ≤
      ‖(2 : ℂ)‖ * ‖Complex.sin (w / 40)‖ * ‖Complex.sin ((w + 2 * (b : ℂ) * Complex.I) / 40)‖ := by
    rw [Complex.norm_ofNat]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hsin1 (by norm_num)) hsin2 (by linarith) (by positivity)
  have hquot_lb : r * (2 * b - r) / 6400 ≤
      ‖(2 : ℂ)‖ * ‖Complex.sin (w / 40)‖ * ‖Complex.sin ((w + 2 * (b : ℂ) * Complex.I) / 40)‖ /
        ‖((Real.cosh (b / 20) : ℝ) : ℂ)‖ := by
    calc r * (2 * b - r) / 6400 = (2 * (r / 80) * ((2 * b - r) / 80)) / 2 := by ring
      _ ≤ (‖(2 : ℂ)‖ * ‖Complex.sin (w / 40)‖ *
            ‖Complex.sin ((w + 2 * (b : ℂ) * Complex.I) / 40)‖) / 2 :=
          div_le_div_of_nonneg_right hnum_lb (by norm_num)
      _ ≤ (‖(2 : ℂ)‖ * ‖Complex.sin (w / 40)‖ *
            ‖Complex.sin ((w + 2 * (b : ℂ) * Complex.I) / 40)‖) /
            ‖((Real.cosh (b / 20) : ℝ) : ℂ)‖ :=
          div_le_div_of_nonneg_left (by positivity) hch_pos hcosh_ub
  calc (10 : ℝ) ^ (-44 : ℤ) * r * (2 * b - r) / 12800
      = (1 / 2) * (10 : ℝ) ^ (-44 : ℤ) * (r * (2 * b - r) / 6400) := by ring
    _ ≤ ‖((Real.sqrt (Real.pi / 10) : ℝ) : ℂ)‖ * ‖Complex.exp (-(α ^ 2) / 40)‖ *
          (‖(2 : ℂ)‖ * ‖Complex.sin (w / 40)‖ *
            ‖Complex.sin ((w + 2 * (b : ℂ) * Complex.I) / 40)‖ /
            ‖((Real.cosh (b / 20) : ℝ) : ℂ)‖) := by
        exact mul_le_mul (mul_le_mul hsqrt_lb hexp_lb (by positivity) (by positivity))
          hquot_lb (by positivity) (by positivity)

/-! ### Independent Real-Axis Laguerre Violation at `α = 20π` -/

/-- Real restriction `F_{b,0}(x) = √(π/10) e^{-x²/40} (1 + cos(x/20)/cosh(b/20))`. -/
def F0_real (b x : ℝ) : ℝ :=
  Real.sqrt (Real.pi / 10) * Real.exp (-(x ^ 2) / 40) *
    (1 + Real.cos (x / 20) / Real.cosh (b / 20))

theorem fourierProfile_zero_real_eq (b x : ℝ) :
    (fourierProfile b 0 (x : ℂ)).re = F0_real b x := by
  rw [fourierProfile_zero_eq]; unfold F0_closed F0_real
  have h1 : Complex.exp (-((x : ℂ) ^ 2) / 40) = ((Real.exp (-(x ^ 2) / 40) : ℝ) : ℂ) := by
    rw [Complex.ofReal_exp]; congr 1; push_cast; ring
  have h2 : Complex.cos ((x : ℂ) / 20) = ((Real.cos (x / 20) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_cos]
  rw [h1, h2]
  norm_cast

/-- **Laguerre inequality violation directly on the real axis at `α = 20π`!**
For EVERY `0 < b < 1/2`, `(F'(20π))² - F(20π) F''(20π) < 0`.
This unconditionally certifies that `F_{b,0}` cannot belong to the Laguerre-Pólya class
(hence cannot have all real zeros), completely independent of the Green balance or Rouché! -/
theorem laguerre_F0_at_20pi_neg {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1 / 2) :
    (deriv (F0_real b) (20 * Real.pi)) ^ 2 -
      F0_real b (20 * Real.pi) * deriv (deriv (F0_real b)) (20 * Real.pi) < 0 := by
  let c := Real.sqrt (Real.pi / 10)
  let ch := Real.cosh (b / 20)
  let g : ℝ → ℝ := fun x => 1 + Real.cos (x / 20) / ch
  let e : ℝ → ℝ := fun x => Real.exp (-(x ^ 2) / 40)
  have hch_gt : 1 < ch := by
    have : 0 < b / 20 := by linarith
    exact Real.one_lt_cosh.mpr this.ne'
  have hch_lt : ch < 21 / 20 := by
    have hu : 0 < b / 20 := by linarith
    have hu1 : b / 20 < 1 / 40 := by linarith
    have hch_le : Real.cosh (b / 20) ≤ 1 + (b / 20) ^ 2 := by
      let h : ℝ → ℝ := fun s => 1 + s ^ 2 - Real.cosh s
      have hderiv : ∀ s : ℝ, HasDerivAt h (2 * s - Real.sinh s) s := by
        intro s
        have := ((hasDerivAt_const s (1 : ℝ)).add (hasDerivAt_pow 2 s)).sub (Real.hasDerivAt_cosh s)
        convert this using 1; ring
      have hsh_le : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → Real.sinh s ≤ 2 * s := by
        intro s hs0 hs1
        have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (f := Real.sinh) (f' := Real.cosh) (s := Set.Icc (0 : ℝ) 1) (C := 2)
          (fun x _ => (Real.hasDerivAt_sinh x).hasDerivWithinAt)
          (fun x hx => by
            rw [Real.norm_of_nonneg (Real.cosh_pos x).le]
            have hmono : MonotoneOn Real.cosh (Set.Ici 0) := by
              refine monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
                Real.differentiable_cosh.differentiableOn fun y hy => ?_
              rw [Real.deriv_cosh]
              exact Real.sinh_nonneg_iff.mpr (le_of_lt (by simpa [interior_Ici] using hy))
            exact (hmono (Set.mem_Ici.mpr hx.1) (Set.mem_Ici.mpr (by norm_num)) hx.2).trans
              cosh_one_lt_two.le)
          (convex_Icc 0 1) (Set.left_mem_Icc.mpr zero_le_one) ⟨hs0, hs1⟩
        have h' : |Real.sinh s| ≤ 2 * |s| := by simpa [Real.norm_eq_abs] using hm
        rw [abs_of_nonneg (Real.sinh_nonneg_iff.mpr hs0), abs_of_nonneg hs0] at h'
        exact h'
      have hmono : MonotoneOn h (Set.Icc 0 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (continuous_iff_continuousAt.mpr fun s => (hderiv s).differentiableAt.continuousAt).continuousOn
          (fun s _ => (hderiv s).differentiableAt.differentiableWithinAt) fun s hs => ?_
        rw [(hderiv s).deriv]
        have hs' : s ∈ Set.Ioo 0 1 := by simpa [interior_Icc] using hs
        linarith [hsh_le s hs'.1.le hs'.2.le]
      have := hmono (Set.left_mem_Icc.mpr zero_le_one) ⟨hu.le, by linarith⟩ hu.le
      dsimp only [h] at this
      simp only [zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.cosh_zero, sub_self] at this
      linarith
    nlinarith
  have hd_g : ∀ x, HasDerivAt g (-Real.sin (x / 20) / (20 * ch)) x := by
    intro x
    have hdiv : HasDerivAt (fun s : ℝ => s / 20) (1 / 20) x := by
      simpa only [one_div, id_eq] using (hasDerivAt_id x).div_const (20 : ℝ)
    have h1_0 : HasDerivAt (Real.cos ∘ fun s : ℝ => s / 20) (-Real.sin (x / 20) * (1 / 20)) x :=
      HasDerivAt.comp x (Real.hasDerivAt_cos (x / 20)) hdiv
    have h1 : HasDerivAt (fun s : ℝ => Real.cos (s / 20)) (-Real.sin (x / 20) * (1 / 20)) x := h1_0
    have h2 : HasDerivAt (fun s : ℝ => 1 + Real.cos (s / 20) / ch)
        (0 + -Real.sin (x / 20) * (1 / 20) / ch) x :=
      (hasDerivAt_const x (1 : ℝ)).add (h1.div_const ch)
    convert h2 using 1; ring
  have hd_g' : ∀ x, HasDerivAt (fun s => -Real.sin (s / 20) / (20 * ch))
      (-Real.cos (x / 20) / (400 * ch)) x := by
    intro x
    have hdiv : HasDerivAt (fun s : ℝ => s / 20) (1 / 20) x := by
      simpa only [one_div, id_eq] using (hasDerivAt_id x).div_const (20 : ℝ)
    have h1_0 : HasDerivAt (Real.sin ∘ fun s : ℝ => s / 20) (Real.cos (x / 20) * (1 / 20)) x :=
      HasDerivAt.comp x (Real.hasDerivAt_sin (x / 20)) hdiv
    have h1 : HasDerivAt (fun s : ℝ => Real.sin (s / 20)) (Real.cos (x / 20) * (1 / 20)) x := h1_0
    convert h1.neg.div_const (20 * ch) using 1; ring
  have hd_e : ∀ x, HasDerivAt e (-(x / 20) * e x) x := by
    intro x
    have hp : HasDerivAt (fun s : ℝ => -(s ^ 2) / 40) (-(x / 20)) x := by
      convert (((hasDerivAt_pow 2 x).neg).div_const 40) using 1; ring
    convert hp.exp using 1; ring
  have hd1 : ∀ x, HasDerivAt (F0_real b)
      (c * e x * (-(x / 20) * g x + -Real.sin (x / 20) / (20 * ch))) x := by
    intro x
    have h : HasDerivAt (fun s => (c * e s) * g s)
        (c * (-(x / 20) * e x) * g x + c * e x * (-Real.sin (x / 20) / (20 * ch))) x :=
      ((hd_e x).const_mul c).mul (hd_g x)
    convert h using 1
    · ext s; simp [F0_real, c, e, g, ch]
    · ring
  have hd2 : ∀ x, HasDerivAt (deriv (F0_real b))
      (c * e x * (((x ^ 2 / 400 - 1 / 20) * g x) +
        2 * (-(x / 20)) * (-Real.sin (x / 20) / (20 * ch)) +
        (-Real.cos (x / 20) / (400 * ch)))) x := by
    intro x
    rw [show deriv (F0_real b) = fun s => c * e s * (-(s / 20) * g s + -Real.sin (s / 20) / (20 * ch))
      from funext fun s => (hd1 s).deriv]
    have hlin : HasDerivAt (fun s : ℝ => -(s / 20)) (-1 / 20) x := by
      have := ((hasDerivAt_id x).div_const (20 : ℝ)).neg
      have h' : HasDerivAt (fun s : ℝ => -(s / 20)) (-(1 / 20)) x := this
      simpa only [neg_div] using h'
    have hinner : HasDerivAt (fun s => -(s / 20) * g s + -Real.sin (s / 20) / (20 * ch))
        ((-1 / 20) * g x + -(x / 20) * (-Real.sin (x / 20) / (20 * ch)) +
          -Real.cos (x / 20) / (400 * ch)) x :=
      (hlin.mul (hd_g x)).add (hd_g' x)
    have h := ((hd_e x).const_mul c).mul hinner
    convert h using 1; ring
  set x0 := 20 * Real.pi
  have hx0 : x0 / 20 = Real.pi := by dsimp only [x0]; ring
  rw [(hd1 x0).deriv, (hd2 x0).deriv]
  have hgx0 : g x0 = 1 - 1 / ch := by
    dsimp only [g]; rw [hx0, Real.cos_pi]; ring
  have hsx0 : Real.sin (x0 / 20) = 0 := by rw [hx0, Real.sin_pi]
  have hcx0 : Real.cos (x0 / 20) = -1 := by rw [hx0, Real.cos_pi]
  have hf_eq : F0_real b x0 = c * e x0 * g x0 := rfl
  rw [hf_eq, hsx0, hcx0]
  have hreduce : (c * e x0 * (-(x0 / 20) * g x0 + -0 / (20 * ch))) ^ 2 -
      c * e x0 * g x0 * (c * e x0 * ((x0 ^ 2 / 400 - 1 / 20) * g x0 +
        2 * -(x0 / 20) * (-0 / (20 * ch)) + -(-1) / (400 * ch))) =
      (c * e x0) ^ 2 * g x0 * (g x0 / 20 - 1 / (400 * ch)) := by
    dsimp only [x0]; ring
  rw [hreduce]
  have hce_pos : 0 < (c * e x0) ^ 2 := by
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
    have he_pos : 0 < e x0 := Real.exp_pos _
    positivity
  have hg_pos : 0 < g x0 := by
    rw [hgx0]
    have : 1 / ch < 1 := (div_lt_one (by linarith)).mpr hch_gt
    linarith
  have hneg : g x0 / 20 - 1 / (400 * ch) < 0 := by
    rw [hgx0]
    have h1 : (1 - 1 / ch) / 20 - 1 / (400 * ch) = (20 * ch - 21) / (400 * ch) := by
      field_simp [show ch ≠ 0 by linarith]; ring
    rw [h1]
    exact div_neg_of_neg_of_pos (by linarith) (by linarith)
  exact mul_neg_of_pos_of_neg (mul_pos hce_pos hg_pos) hneg

end
end GreenV5.GaussianCosh
