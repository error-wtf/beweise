import Mathlib

/-!
# DoubleExponentialCountermodel — Analytic Properties of `θ_{b,δ}(t)`

Formalizes the doubly exponential countermodel family
`θ_{b,δ}(t) = exp(-10 t² - δ cosh(2t)) (1 + c_b cosh t)` with `c_b = exp(-1/40) / cosh(b/20)`,
proving unconditionally (with zero `sorry` and standard axioms only):
- evenness, strict positivity, `C^∞` smoothness;
- explicit two-sided double-exponential decay bounds for `δ > 0`;
- exact closed-form derivatives `L', L'', L''', L''''` of `L(t) = log(1 + c_b cosh t)`;
- uniform bounds `0 ≤ L''(t) ≤ 1`, `|L''''(t)| ≤ 4`, `|L'''(t)| ≤ 4|t|`, `0 ≤ L'(t) ≤ t` (`t ≥ 0`);
- unconditional discharge of `Φ' ≥ 19t + 2δ sinh(2t)`, `P ≥ 19 + 4δ cosh(2t)`,
  `P < 22` on `[0, 1/2]` (`0 ≤ δ ≤ 1/4`), strict convexity of `Φ`, and **`T(t) > 27t`** for all `t > 0`;
- integrability of `|t|^k θ_{b,δ}(t) exp(B|t|)` for all `k : ℕ`, `B : ℝ`, `δ ≥ 0`.

No claim of a formal proof of the Riemann Hypothesis is made.
-/

namespace GreenV5.DoubleExp

open Real MeasureTheory Filter Topology

noncomputable section

/-- Amplitude parameter `c_b = exp(-1/40) / cosh(b/20)`. -/
def cParam (b : ℝ) : ℝ :=
  Real.exp (-1 / 40) / Real.cosh (b / 20)

theorem cParam_pos (b : ℝ) : 0 < cParam b := by
  unfold cParam
  exact div_pos (Real.exp_pos _) (Real.cosh_pos _)

theorem cParam_lt_one (b : ℝ) : cParam b < 1 := by
  unfold cParam
  have h1 : Real.exp (-1 / 40) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have h2 : 1 ≤ Real.cosh (b / 20) := Real.one_le_cosh _
  exact (div_lt_one (Real.cosh_pos _)).mpr (lt_of_lt_of_le h1 h2)

/-- The doubly exponential countermodel profile `θ_{b,δ}(t)`. -/
def profile (b d t : ℝ) : ℝ :=
  Real.exp (-10 * t ^ 2 - d * Real.cosh (2 * t)) * (1 + cParam b * Real.cosh t)

/-- `L(t) = log(1 + c_b cosh t)`. -/
def logTerm (b t : ℝ) : ℝ :=
  Real.log (1 + cParam b * Real.cosh t)

/-- Negative logarithm `Φ_{b,δ}(t) = -log θ_{b,δ}(t) = 10t² + δ cosh(2t) - L(t)`. -/
def Phi (b d t : ℝ) : ℝ :=
  10 * t ^ 2 + d * Real.cosh (2 * t) - logTerm b t

/-- `P_{b,δ}(t) = Φ''(t)`. -/
def P_fn (b d t : ℝ) : ℝ :=
  deriv (deriv (Phi b d)) t

/-- `T_{b,δ}(t) = 2 Φ'(t) - Φ'''(t) / Φ''(t)`. -/
def T_fn (b d t : ℝ) : ℝ :=
  2 * deriv (Phi b d) t - deriv (P_fn b d) t / P_fn b d t

theorem denom_pos (b t : ℝ) : 0 < 1 + cParam b * Real.cosh t := by
  have hc := cParam_pos b
  have hch := Real.cosh_pos t
  positivity

theorem profile_even (b d t : ℝ) : profile b d (-t) = profile b d t := by
  simp [profile, mul_neg, Real.cosh_neg]

theorem profile_pos (b d t : ℝ) : 0 < profile b d t := by
  unfold profile
  exact mul_pos (Real.exp_pos _) (denom_pos b t)

theorem profile_smooth (b d : ℝ) : ContDiff ℝ ⊤ (profile b d) := by
  unfold profile
  fun_prop

theorem profile_eq_exp_neg_Phi (b d t : ℝ) :
    profile b d t = Real.exp (-Phi b d t) := by
  unfold profile Phi logTerm
  have hpos := denom_pos b t
  calc Real.exp (-10 * t ^ 2 - d * Real.cosh (2 * t)) * (1 + cParam b * Real.cosh t)
      = Real.exp (-10 * t ^ 2 - d * Real.cosh (2 * t)) *
          Real.exp (Real.log (1 + cParam b * Real.cosh t)) := by rw [Real.exp_log hpos]
    _ = Real.exp (-(10 * t ^ 2 + d * Real.cosh (2 * t) - Real.log (1 + cParam b * Real.cosh t))) := by
        rw [← Real.exp_add]; congr 1; ring

theorem cosh_eq_abs_bounds (t : ℝ) :
    Real.exp |t| / 2 ≤ Real.cosh t ∧ Real.cosh t ≤ Real.exp |t| := by
  have habs : Real.cosh t = Real.cosh |t| := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, Real.cosh_neg]
  rw [habs, Real.cosh_eq]
  have h1 : 0 < Real.exp (-|t|) := Real.exp_pos _
  have h2 : Real.exp (-|t|) ≤ Real.exp |t| := Real.exp_le_exp.mpr (by linarith [abs_nonneg t])
  constructor <;> linarith

theorem cosh_two_bounds (t : ℝ) :
    Real.exp (2 * |t|) / 2 ≤ Real.cosh (2 * t) ∧
    Real.cosh (2 * t) ≤ (Real.exp (2 * |t|) + 1) / 2 := by
  have habs : Real.cosh (2 * t) = Real.cosh (2 * |t|) := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
    · rw [abs_of_neg ht, mul_neg, Real.cosh_neg]
  rw [habs, Real.cosh_eq]
  have h1 : 0 < Real.exp (-(2 * |t|)) := Real.exp_pos _
  have h2 : Real.exp (-(2 * |t|)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [abs_nonneg t])
  constructor <;> linarith

/-- Explicit upper double-exponential decay bound for `d ≥ 0`. -/
theorem double_exp_upper {b d : ℝ} (hd : 0 ≤ d) (t : ℝ) :
    profile b d t ≤ 2 * Real.exp (-(d / 2) * Real.exp (2 * |t|) - 10 * t ^ 2 + |t|) := by
  unfold profile
  have hc1 := cParam_lt_one b
  have hch_t := (cosh_eq_abs_bounds t).2
  have hch_2 := (cosh_two_bounds t).1
  have hfac : 1 + cParam b * Real.cosh t ≤ 2 * Real.exp |t| := by
    have hge1 : 1 ≤ Real.exp |t| := Real.one_le_exp (abs_nonneg t)
    have hmul : cParam b * Real.cosh t ≤ Real.exp |t| := by
      calc cParam b * Real.cosh t ≤ 1 * Real.cosh t :=
            mul_le_mul_of_nonneg_right hc1.le (Real.cosh_pos t).le
        _ ≤ Real.exp |t| := by linarith
    linarith
  have hexp : Real.exp (-10 * t ^ 2 - d * Real.cosh (2 * t)) ≤
      Real.exp (-(d / 2) * Real.exp (2 * |t|) - 10 * t ^ 2) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  calc Real.exp (-10 * t ^ 2 - d * Real.cosh (2 * t)) * (1 + cParam b * Real.cosh t)
      ≤ Real.exp (-(d / 2) * Real.exp (2 * |t|) - 10 * t ^ 2) * (2 * Real.exp |t|) :=
        mul_le_mul hexp hfac (denom_pos b t).le (Real.exp_nonneg _)
    _ = 2 * Real.exp (-(d / 2) * Real.exp (2 * |t|) - 10 * t ^ 2 + |t|) := by
        rw [Real.exp_add]; ring

/-- Explicit lower double-exponential decay bound for `d ≥ 0`. -/
theorem double_exp_lower {b d : ℝ} (hd : 0 ≤ d) (t : ℝ) :
    Real.exp (-(d / 2) * Real.exp (2 * |t|) - d / 2 - 10 * t ^ 2) ≤ profile b d t := by
  unfold profile
  have hch_2 := (cosh_two_bounds t).2
  have hfac : 1 ≤ 1 + cParam b * Real.cosh t := by
    have h1 := cParam_pos b; have h2 := Real.cosh_pos t
    linarith [mul_pos h1 h2]
  have hexp : Real.exp (-(d / 2) * Real.exp (2 * |t|) - d / 2 - 10 * t ^ 2) ≤
      Real.exp (-10 * t ^ 2 - d * Real.cosh (2 * t)) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  calc Real.exp (-(d / 2) * Real.exp (2 * |t|) - d / 2 - 10 * t ^ 2)
      = Real.exp (-(d / 2) * Real.exp (2 * |t|) - d / 2 - 10 * t ^ 2) * 1 := by ring
    _ ≤ Real.exp (-10 * t ^ 2 - d * Real.cosh (2 * t)) * (1 + cParam b * Real.cosh t) :=
        mul_le_mul hexp hfac (by norm_num) (Real.exp_nonneg _)

/-- Two-sided logarithmic double-exponential asymptotics `log θ_{b,δ}(t) = -(δ/2)e^{2|t|} - 10t² + O(|t|)`. -/
theorem log_profile_double_exp_asymp {b d : ℝ} (hd : 0 ≤ d) (t : ℝ) :
    -(d / 2) * Real.exp (2 * |t|) - d / 2 - 10 * t ^ 2 ≤ Real.log (profile b d t) ∧
    Real.log (profile b d t) ≤
      Real.log 2 - (d / 2) * Real.exp (2 * |t|) - 10 * t ^ 2 + |t| := by
  constructor
  · rw [Real.le_log_iff_exp_le (profile_pos b d t)]
    exact double_exp_lower hd t
  · have hup : profile b d t ≤
        2 * Real.exp (-(d / 2) * Real.exp (2 * |t|) - 10 * t ^ 2 + |t|) := double_exp_upper hd t
    have hlog := Real.log_le_log (profile_pos b d t) hup
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp] at hlog
    linarith

/-! ### Exact derivatives and uniform bounds for `L(t) = log(1 + c cosh t)` -/

def logTerm1 (b t : ℝ) : ℝ :=
  cParam b * Real.sinh t / (1 + cParam b * Real.cosh t)

def logTerm2 (b t : ℝ) : ℝ :=
  cParam b * (cParam b + Real.cosh t) / (1 + cParam b * Real.cosh t) ^ 2

def logTerm3 (b t : ℝ) : ℝ :=
  -cParam b * (2 * cParam b ^ 2 + cParam b * Real.cosh t - 1) * Real.sinh t /
    (1 + cParam b * Real.cosh t) ^ 3

def logTerm4 (b t : ℝ) : ℝ :=
  cParam b * (4 * cParam b ^ 3 * Real.cosh t ^ 2 - 6 * cParam b ^ 3 +
    cParam b ^ 2 * Real.cosh t ^ 3 - 4 * cParam b ^ 2 * Real.cosh t -
    4 * cParam b * Real.cosh t ^ 2 + 4 * cParam b + Real.cosh t) /
    (1 + cParam b * Real.cosh t) ^ 4

theorem hasDerivAt_logTerm (b t : ℝ) : HasDerivAt (logTerm b) (logTerm1 b t) t := by
  unfold logTerm logTerm1
  have hden : HasDerivAt (fun s => 1 + cParam b * Real.cosh s) (cParam b * Real.sinh t) t := by
    convert (hasDerivAt_const t (1 : ℝ)).add ((Real.hasDerivAt_cosh t).const_mul (cParam b)) using 1
    ring
  simpa only [div_eq_mul_inv] using hden.log (denom_pos b t).ne'

theorem hasDerivAt_logTerm1 (b t : ℝ) : HasDerivAt (logTerm1 b) (logTerm2 b t) t := by
  unfold logTerm1 logTerm2
  have hnum : HasDerivAt (fun s => cParam b * Real.sinh s) (cParam b * Real.cosh t) t :=
    (Real.hasDerivAt_sinh t).const_mul (cParam b)
  have hden : HasDerivAt (fun s => 1 + cParam b * Real.cosh s) (cParam b * Real.sinh t) t := by
    convert (hasDerivAt_const t (1 : ℝ)).add ((Real.hasDerivAt_cosh t).const_mul (cParam b)) using 1
    ring
  have h := hnum.div hden (denom_pos b t).ne'
  have hcs := Real.cosh_sq_sub_sinh_sq t
  have hs2 : Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 := by linarith
  convert h using 1
  have hd := (denom_pos b t).ne'
  field_simp [hd]
  rw [hs2]; ring

theorem hasDerivAt_logTerm2 (b t : ℝ) : HasDerivAt (logTerm2 b) (logTerm3 b t) t := by
  unfold logTerm2 logTerm3
  have hnum : HasDerivAt (fun s => cParam b * (cParam b + Real.cosh s))
      (cParam b * Real.sinh t) t := by
    convert ((hasDerivAt_const t (cParam b)).add (Real.hasDerivAt_cosh t)).const_mul (cParam b) using 1
    ring
  have hd1 : HasDerivAt (fun s => 1 + cParam b * Real.cosh s) (cParam b * Real.sinh t) t := by
    convert (hasDerivAt_const t (1 : ℝ)).add ((Real.hasDerivAt_cosh t).const_mul (cParam b)) using 1
    ring
  have hden : HasDerivAt (fun s => (1 + cParam b * Real.cosh s) ^ 2)
      (2 * (1 + cParam b * Real.cosh t) * (cParam b * Real.sinh t)) t := by
    convert hd1.pow 2 using 1; norm_num
  have hd := (denom_pos b t).ne'
  have h := hnum.div hden (pow_ne_zero 2 hd)
  convert h using 1
  field_simp [hd]; ring

theorem hasDerivAt_logTerm3 (b t : ℝ) : HasDerivAt (logTerm3 b) (logTerm4 b t) t := by
  unfold logTerm3 logTerm4
  have hA : HasDerivAt (fun s => -cParam b * (2 * cParam b ^ 2 + cParam b * Real.cosh s - 1))
      (-cParam b * (cParam b * Real.sinh t)) t := by
    have h1 := ((hasDerivAt_const t (2 * cParam b ^ 2)).add
      ((Real.hasDerivAt_cosh t).const_mul (cParam b))).sub (hasDerivAt_const t (1 : ℝ))
    convert h1.const_mul (-cParam b) using 1; ring
  have hnum := hA.mul (Real.hasDerivAt_sinh t)
  have hd1 : HasDerivAt (fun s => 1 + cParam b * Real.cosh s) (cParam b * Real.sinh t) t := by
    convert (hasDerivAt_const t (1 : ℝ)).add ((Real.hasDerivAt_cosh t).const_mul (cParam b)) using 1
    ring
  have hden : HasDerivAt (fun s => (1 + cParam b * Real.cosh s) ^ 3)
      (3 * (1 + cParam b * Real.cosh t) ^ 2 * (cParam b * Real.sinh t)) t := by
    convert hd1.pow 3 using 1
  have hd := (denom_pos b t).ne'
  have h := hnum.div hden (pow_ne_zero 3 hd)
  have hcs := Real.cosh_sq_sub_sinh_sq t
  have hs2 : Real.sinh t ^ 2 = Real.cosh t ^ 2 - 1 := by linarith
  convert h using 1
  simp only [Pi.mul_apply]
  field_simp [hd]
  rw [hs2]; ring

/-- Uniform bound `0 ≤ L''(t) ≤ 1` for all `t ∈ ℝ`. -/
theorem logTerm2_bounds (b t : ℝ) : 0 ≤ logTerm2 b t ∧ logTerm2 b t ≤ 1 := by
  unfold logTerm2
  have hc0 := cParam_pos b
  have hch1 := Real.one_le_cosh t
  have hd := denom_pos b t
  constructor
  · positivity
  · rw [div_le_one (pow_pos hd 2)]
    nlinarith [mul_nonneg (sq_nonneg (cParam b)) (show 0 ≤ Real.cosh t ^ 2 - 1 by nlinarith)]

/-- Uniform bound `|L''''(t)| ≤ 4` for all `t ∈ ℝ`. -/
theorem logTerm4_abs_le_four (b t : ℝ) : |logTerm4 b t| ≤ 4 := by
  unfold logTerm4
  set c := cParam b
  set u := Real.cosh t
  set x := c * u
  set s := c ^ 2
  have hc0 : 0 < c := cParam_pos b
  have hc1 : c < 1 := cParam_lt_one b
  have hu1 : 1 ≤ u := Real.one_le_cosh t
  have hx0 : 0 < x := by positivity
  have hs0 : 0 < s := by positivity
  have hs1 : s < 1 := by nlinarith
  have hd_pos : 0 < (1 + x) ^ 4 := by positivity
  have hnum_eq :
      c * (4 * c ^ 3 * u ^ 2 - 6 * c ^ 3 + c ^ 2 * u ^ 3 - 4 * c ^ 2 * u -
        4 * c * u ^ 2 + 4 * c + u) =
      -6 * s ^ 2 + 4 * s * x ^ 2 - 4 * s * x + 4 * s + x ^ 3 - 4 * x ^ 2 + x := by
    dsimp only [x, s]; ring
  rw [hnum_eq, abs_div, abs_of_pos hd_pos, div_le_iff₀ hd_pos, abs_le]
  constructor
  · have hpos : 0 ≤ 4 * (1 + x) ^ 4 +
        (-6 * s ^ 2 + 4 * s * x ^ 2 - 4 * s * x + 4 * s + x ^ 3 - 4 * x ^ 2 + x) := by
      have h1 : -6 * s ^ 2 + 4 * s ≥ -2 := by nlinarith
      have h2 : 4 * s * x ^ 2 ≥ 0 := by positivity
      have h3 : -4 * s * x ≥ -4 * x := by nlinarith
      nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
    linarith
  · have hpos : 0 ≤ 4 * (1 + x) ^ 4 -
        (-6 * s ^ 2 + 4 * s * x ^ 2 - 4 * s * x + 4 * s + x ^ 3 - 4 * x ^ 2 + x) := by
      have h1 : -4 * s * x ^ 2 ≥ -4 * x ^ 2 := by nlinarith [sq_nonneg x]
      have h2 : -4 * s ≥ -4 := by linarith
      have h3 : 6 * s ^ 2 ≥ 0 := by positivity
      have h4 : 4 * s * x ≥ 0 := by positivity
      nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
    linarith

/-- Mean-value consequence `|L'''(t)| ≤ 4|t|` for all `t ∈ ℝ`. -/
theorem logTerm3_abs_le_four_mul (b t : ℝ) : |logTerm3 b t| ≤ 4 * |t| := by
  have h0 : logTerm3 b 0 = 0 := by simp [logTerm3]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := logTerm3 b) (f' := logTerm4 b) (s := Set.univ) (C := 4)
    (fun x _ => (hasDerivAt_logTerm3 b x).hasDerivWithinAt)
    (fun x _ => by simpa [Real.norm_eq_abs] using logTerm4_abs_le_four b x)
    convex_univ (Set.mem_univ 0) (Set.mem_univ t)
  simpa [h0, Real.norm_eq_abs] using hmvt

/-- Mean-value consequence `0 ≤ L'(t) ≤ t` for all `t ≥ 0`. -/
theorem logTerm1_bounds (b t : ℝ) (ht : 0 ≤ t) : 0 ≤ logTerm1 b t ∧ logTerm1 b t ≤ t := by
  constructor
  · unfold logTerm1
    have hc := cParam_pos b
    have hs : 0 ≤ Real.sinh t := Real.sinh_nonneg_iff.mpr ht
    have hd := denom_pos b t
    positivity
  · have h0 : logTerm1 b 0 = 0 := by simp [logTerm1]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := logTerm1 b) (f' := logTerm2 b) (s := Set.univ) (C := 1)
      (fun x _ => (hasDerivAt_logTerm1 b x).hasDerivWithinAt)
      (fun x _ => by
        rw [Real.norm_eq_abs, abs_of_nonneg (logTerm2_bounds b x).1]
        exact (logTerm2_bounds b x).2)
      convex_univ (Set.mem_univ 0) (Set.mem_univ t)
    have hle : |logTerm1 b t| ≤ |t| := by simpa [h0, Real.norm_eq_abs] using hmvt
    rw [abs_of_nonneg ht] at hle
    exact (abs_le.mp hle).2

/-! ### Exact derivatives of `Φ`, `P`, `T` and unconditional discharge of Rev 4 bounds -/

theorem hasDerivAt_Phi (b d t : ℝ) :
    HasDerivAt (Phi b d) (20 * t + 2 * d * Real.sinh (2 * t) - logTerm1 b t) t := by
  unfold Phi
  have h1 : HasDerivAt (fun s : ℝ => 10 * s ^ 2) (20 * t) t := by
    convert (hasDerivAt_pow 2 t).const_mul (10 : ℝ) using 1; ring
  have h2 : HasDerivAt (fun s : ℝ => d * Real.cosh (2 * s)) (2 * d * Real.sinh (2 * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa only [mul_one, id_eq] using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hc : HasDerivAt (fun s : ℝ => Real.cosh (2 * s)) (Real.sinh (2 * t) * 2) t :=
      (Real.hasDerivAt_cosh (2 * t)).comp t hlin
    convert hc.const_mul d using 1; ring
  have h12 : HasDerivAt (fun s : ℝ => 10 * s ^ 2 + d * Real.cosh (2 * s))
      (20 * t + 2 * d * Real.sinh (2 * t)) t := h1.add h2
  exact h12.sub (hasDerivAt_logTerm b t)

theorem deriv_Phi_eq (b d t : ℝ) :
    deriv (Phi b d) t = 20 * t + 2 * d * Real.sinh (2 * t) - logTerm1 b t :=
  (hasDerivAt_Phi b d t).deriv

theorem hasDerivAt_deriv_Phi (b d t : ℝ) :
    HasDerivAt (deriv (Phi b d)) (20 + 4 * d * Real.cosh (2 * t) - logTerm2 b t) t := by
  have hfun : deriv (Phi b d) = fun s => 20 * s + 2 * d * Real.sinh (2 * s) - logTerm1 b s :=
    funext (deriv_Phi_eq b d)
  rw [hfun]
  have h1 : HasDerivAt (fun s : ℝ => 20 * s) 20 t := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id t).const_mul (20 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => 2 * d * Real.sinh (2 * s)) (4 * d * Real.cosh (2 * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa only [mul_one, id_eq] using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hs : HasDerivAt (fun s : ℝ => Real.sinh (2 * s)) (Real.cosh (2 * t) * 2) t :=
      (Real.hasDerivAt_sinh (2 * t)).comp t hlin
    convert hs.const_mul (2 * d) using 1; ring
  have h12 : HasDerivAt (fun s : ℝ => 20 * s + 2 * d * Real.sinh (2 * s))
      (20 + 4 * d * Real.cosh (2 * t)) t := h1.add h2
  exact h12.sub (hasDerivAt_logTerm1 b t)

theorem P_fn_eq (b d t : ℝ) :
    P_fn b d t = 20 + 4 * d * Real.cosh (2 * t) - logTerm2 b t :=
  (hasDerivAt_deriv_Phi b d t).deriv

theorem hasDerivAt_P_fn (b d t : ℝ) :
    HasDerivAt (P_fn b d) (8 * d * Real.sinh (2 * t) - logTerm3 b t) t := by
  have hfun : P_fn b d = fun s => 20 + 4 * d * Real.cosh (2 * s) - logTerm2 b s :=
    funext (P_fn_eq b d)
  rw [hfun]
  have h2 : HasDerivAt (fun s : ℝ => 4 * d * Real.cosh (2 * s)) (8 * d * Real.sinh (2 * t)) t := by
    have hlin : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa only [mul_one, id_eq] using (hasDerivAt_id t).const_mul (2 : ℝ)
    have hc : HasDerivAt (fun s : ℝ => Real.cosh (2 * s)) (Real.sinh (2 * t) * 2) t :=
      (Real.hasDerivAt_cosh (2 * t)).comp t hlin
    convert hc.const_mul (4 * d) using 1; ring
  have h12 : HasDerivAt (fun s : ℝ => 20 + 4 * d * Real.cosh (2 * s))
      (8 * d * Real.sinh (2 * t)) t := by
    convert (hasDerivAt_const t (20 : ℝ)).add h2 using 1; ring
  exact h12.sub (hasDerivAt_logTerm2 b t)

theorem deriv_P_fn_eq (b d t : ℝ) :
    deriv (P_fn b d) t = 8 * d * Real.sinh (2 * t) - logTerm3 b t :=
  (hasDerivAt_P_fn b d t).deriv

theorem Phi_deriv_ge {b d t : ℝ} (ht : 0 ≤ t) :
    19 * t + 2 * d * Real.sinh (2 * t) ≤ deriv (Phi b d) t := by
  rw [deriv_Phi_eq]
  linarith [(logTerm1_bounds b t ht).2]

theorem P_fn_ge {b d : ℝ} (t : ℝ) :
    19 + 4 * d * Real.cosh (2 * t) ≤ P_fn b d t := by
  rw [P_fn_eq]
  linarith [(logTerm2_bounds b t).2]

theorem P_fn_ge_19 {b d : ℝ} (hd : 0 ≤ d) (t : ℝ) : 19 ≤ P_fn b d t := by
  have h := P_fn_ge t (b := b) (d := d)
  have hch := Real.cosh_pos (2 * t)
  nlinarith

theorem Phi_strictConvexOn {b d : ℝ} (hd : 0 ≤ d) :
    StrictConvexOn ℝ Set.univ (Phi b d) := by
  refine strictConvexOn_of_deriv2_pos convex_univ ?_ ?_
  · exact (continuous_iff_continuousAt.mpr
      (fun x => (hasDerivAt_Phi b d x).differentiableAt.continuousAt)).continuousOn
  · intro x _
    have h := P_fn_ge_19 hd x (b := b)
    change 0 < deriv (deriv (Phi b d)) x
    exact lt_of_lt_of_le (by norm_num) h

/-- Elementary bound `cosh 1 < 2`. -/
theorem cosh_one_lt_two : Real.cosh 1 < 2 := by
  rw [Real.cosh_eq]
  have h1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h2 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  linarith

/-- On `[0, 1/2]` with `0 ≤ δ ≤ 1/4`, `P_{b,δ}(t) < 22`. -/
theorem P_fn_lt_22 {b d t : ℝ} (hd1 : d ≤ 1 / 4) (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    P_fn b d t < 22 := by
  rw [P_fn_eq]
  have hL := (logTerm2_bounds b t).1
  have hch_le : Real.cosh (2 * t) ≤ Real.cosh 1 := by
    have hmono : MonotoneOn Real.cosh (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) Real.continuous_cosh.continuousOn
        Real.differentiable_cosh.differentiableOn fun x hx => ?_
      rw [Real.deriv_cosh]
      exact Real.sinh_nonneg_iff.mpr (le_of_lt (by simpa [interior_Ici] using hx))
    exact hmono (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by norm_num)) (by linarith)
  have hch2 := cosh_one_lt_two
  have h1 : 4 * d * Real.cosh (2 * t) ≤ Real.cosh (2 * t) := by
    nlinarith [Real.cosh_pos (2 * t)]
  linarith

/-- Elementary hyperbolic inequality `sinh u ≤ u * cosh u` for all `u ≥ 0`. -/
theorem sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) : Real.sinh u ≤ u * Real.cosh u := by
  let g : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
  have hg0 : g 0 = 0 := by simp [g]
  have hderiv : ∀ x : ℝ, HasDerivAt g (x * Real.sinh x) x := by
    intro x
    have h1 := ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x)
    convert h1 using 1
    · ext s; simp [g]
    · simp only [id_eq, one_mul]; ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun x => (hderiv x).differentiableAt.continuousAt).continuousOn
      (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [(hderiv x).deriv]
    have hx0 : 0 ≤ x := le_of_lt (by simpa [interior_Ici] using hx)
    exact mul_nonneg hx0 (Real.sinh_nonneg_iff.mpr hx0)
  have hge : g 0 ≤ g u := hmono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hu) hu
  dsimp only [g] at hg0 hge
  linarith

/-- Unconditional discharge of `T_{b,δ}(t) > 27t` for ALL `t > 0`, `b : ℝ`, `δ ≥ 0`! -/
theorem T_fn_gt_27 {b d t : ℝ} (hd : 0 ≤ d) (ht : 0 < t) :
    27 * t < T_fn b d t := by
  unfold T_fn
  have hp : 19 ≤ P_fn b d t := P_fn_ge_19 hd t
  have ha : 19 * t ≤ deriv (Phi b d) t := by
    have h1 := Phi_deriv_ge ht.le (b := b) (d := d)
    have hsh : 0 ≤ Real.sinh (2 * t) := Real.sinh_nonneg_iff.mpr (by linarith)
    nlinarith
  have hq : deriv (P_fn b d) t ≤ 4 * t * P_fn b d t + 4 * t := by
    rw [deriv_P_fn_eq]
    have hL3 : -logTerm3 b t ≤ 4 * t := by
      have h := logTerm3_abs_le_four_mul b t
      rw [abs_of_pos ht] at h
      linarith [(abs_le.mp h).1]
    have hsinh : Real.sinh (2 * t) ≤ 2 * t * Real.cosh (2 * t) := sinh_le_mul_cosh (by linarith)
    have hPge := P_fn_ge t (b := b) (d := d)
    nlinarith
  have hPpos : 0 < P_fn b d t := by linarith
  rw [lt_sub_iff_add_lt, add_comm, ← lt_sub_iff_add_lt, div_lt_iff₀ hPpos]
  nlinarith [mul_le_mul_of_nonneg_right ha hPpos.le]

/-- Moment integrability for all `k : ℕ`, `B : ℝ`, `δ ≥ 0`. -/
theorem profile_pow_exp_integrable {b d B : ℝ} (hd : 0 ≤ d) (k : ℕ) :
    Integrable (fun t : ℝ => |t| ^ k * profile b d t * Real.exp (B * |t|)) := by
  let M := |B| + 1
  have hshift_int : ∀ μ : ℝ, Integrable (fun t : ℝ => Real.exp (-(t - μ) ^ 2 + M ^ 2 / 4)) := by
    intro μ
    have h1 := ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).comp_sub_right μ).const_mul
      (Real.exp (M ^ 2 / 4))
    refine h1.congr (Filter.Eventually.of_forall fun t => ?_)
    dsimp only
    rw [← Real.exp_add]; congr 1; ring
  have hgauss : Integrable (fun t : ℝ => Real.exp (-t ^ 2 + M * |t|)) := by
    refine ((hshift_int (M / 2)).add (hshift_int (-M / 2))).mono' (by fun_prop)
      (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), Pi.add_apply]
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht, show -t ^ 2 + M * t = -(t - M / 2) ^ 2 + M ^ 2 / 4 by ring]
      linarith [Real.exp_nonneg (-(t - (-M / 2)) ^ 2 + M ^ 2 / 4)]
    · rw [abs_of_neg ht, show -t ^ 2 + M * (-t) = -(t - (-M / 2)) ^ 2 + M ^ 2 / 4 by ring]
      linarith [Real.exp_nonneg (-(t - M / 2) ^ 2 + M ^ 2 / 4)]
  have hpow : ∀ t : ℝ, |t| ^ k * Real.exp (-9 * t ^ 2) ≤ 2 * (k.factorial : ℝ) := by
    intro t
    have h4 : (t ^ 2) ^ k ≤ (k.factorial : ℝ) * Real.exp (t ^ 2) := by
      have := Real.pow_div_factorial_le_exp (t ^ 2) (sq_nonneg t) k
      have hfp : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      have := (div_le_iff₀ hfp).mp this
      linarith
    have hbase : |t| ^ k ≤ 1 + (t ^ 2) ^ k := by
      by_cases hle : |t| ≤ 1
      · linarith [pow_le_one₀ (abs_nonneg t) hle (n := k), pow_nonneg (sq_nonneg t) k]
      · have hge : 1 ≤ |t| := le_of_not_ge hle
        have hsq : |t| ≤ t ^ 2 := by nlinarith [sq_abs t]
        linarith [pow_le_pow_left₀ (abs_nonneg t) hsq k]
    have hfact1 : (1 : ℝ) ≤ (k.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k
    calc |t| ^ k * Real.exp (-9 * t ^ 2)
        ≤ (1 + (t ^ 2) ^ k) * Real.exp (-9 * t ^ 2) :=
          mul_le_mul_of_nonneg_right hbase (Real.exp_nonneg _)
      _ ≤ (1 + (k.factorial : ℝ) * Real.exp (t ^ 2)) * Real.exp (-9 * t ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_nonneg _)
      _ = Real.exp (-9 * t ^ 2) + (k.factorial : ℝ) * Real.exp (-8 * t ^ 2) := by
          rw [add_mul, one_mul, mul_assoc, ← Real.exp_add]; congr 3; ring
      _ ≤ 1 + (k.factorial : ℝ) * 1 := by
          have := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t] : -9 * t ^ 2 ≤ 0)
          have := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t] : -8 * t ^ 2 ≤ 0)
          nlinarith
      _ ≤ 2 * (k.factorial : ℝ) := by linarith
  have hmaj : Integrable (fun t : ℝ => 4 * (k.factorial : ℝ) * Real.exp (-t ^ 2 + M * |t|)) :=
    hgauss.const_mul (4 * (k.factorial : ℝ))
  refine hmaj.mono' (by unfold profile; fun_prop) (Filter.Eventually.of_forall fun t => ?_)
  have hup := double_exp_upper hd t (b := b)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (pow_nonneg (abs_nonneg t) k)
    (profile_pos b d t).le) (Real.exp_nonneg _))]
  have hde : Real.exp (-(d / 2) * Real.exp (2 * |t|) - 10 * t ^ 2 + |t|) * Real.exp (B * |t|) ≤
      Real.exp (-9 * t ^ 2) * Real.exp (-t ^ 2 + M * |t|) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have h1 : 0 ≤ (d / 2) * Real.exp (2 * |t|) := by positivity
    have h2 : B * |t| ≤ |B| * |t| := mul_le_mul_of_nonneg_right (le_abs_self B) (abs_nonneg t)
    dsimp only [M]; linarith
  calc |t| ^ k * profile b d t * Real.exp (B * |t|)
      ≤ |t| ^ k * (2 * Real.exp (-(d / 2) * Real.exp (2 * |t|) - 10 * t ^ 2 + |t|)) *
          Real.exp (B * |t|) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hup (pow_nonneg (abs_nonneg t) k)) (Real.exp_nonneg _)
    _ = 2 * (|t| ^ k * (Real.exp (-(d / 2) * Real.exp (2 * |t|) - 10 * t ^ 2 + |t|) *
          Real.exp (B * |t|))) := by ring
    _ ≤ 2 * (|t| ^ k * (Real.exp (-9 * t ^ 2) * Real.exp (-t ^ 2 + M * |t|))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hde (pow_nonneg (abs_nonneg t) k)) (by norm_num)
    _ = 2 * (|t| ^ k * Real.exp (-9 * t ^ 2)) * Real.exp (-t ^ 2 + M * |t|) := by ring
    _ ≤ 2 * (2 * (k.factorial : ℝ)) * Real.exp (-t ^ 2 + M * |t|) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hpow t) (by norm_num)) (Real.exp_nonneg _)
    _ = 4 * (k.factorial : ℝ) * Real.exp (-t ^ 2 + M * |t|) := by ring

end
end GreenV5.DoubleExp
