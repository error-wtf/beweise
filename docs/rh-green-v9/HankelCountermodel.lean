import Mathlib
import TruncatedMoebiusDivisorSeam
import SmoothTwoMomentProducer
import InfiniteConvolutionRealized
import MultiplicativeCountermodel
import HankelMoments

/-!
# HankelCountermodel — Revision 9: Regularity of `S_∞`, Double Partial Summation & Countermodels

Formalizes Items 4 and 5 (and the `V_μ` Mertens-fluctuation reduction) of **Revision 9**:

1. **Realized `φ_∞ ∈ C_c^∞(ℝ)` and `S_∞ ∈ C²(ℝ)`:**
   - `phiInf v := if 0 < v then psiInf (log (v / eB)) else 0` (`ContDiff ℝ (⊤ : ℕ∞) phiInf`, supported in `[aStarInf, bStarInf]`).
   - `fInf := deriv phiInf`, `SInf := SOf fInf`, `SInf1`, `SInf2`.
   - `fourier_decay_of_Ck_compact`: general `k`-fold IBP Fourier decay on `C^k_c([aStarInf, bStarInf])`.
   - Poisson summation on `h_r(v) = v^r f_∞^{(r)}(v)` (`r = 0, 1, 2`) with `k = r + 3` proves
     `|SInf_r v| ≤ K_r * v²` for all `v > 0` (`r = 0, 1, 2`), giving full `C²` regularity on ALL of `ℝ`
     including at the origin `v = 0`!
   - Instantiates `moment0_SInf_eq_neg_one`, `moment1_SInf_eq_neg_gamma_sub_log_B`, `hankel_double_integral_SInf`.
2. **General 1D Abel summation & 2D double partial summation (`general_hankel_double_summation`):**
   - For ANY `λ : ℕ → ℝ`, `c : ℝ`, `D ≥ 0` with `|∑_{1 ≤ n ≤ u} λ n - c u| ≤ D` on `[0, H]`:
     `|∑_{a,d ≤ H} λ(a) λ(d) S_∞(ad / X) - c² (γ - ell/2) X| ≤ C_S (c² √X + |c| √X D + D²)`.
3. **Quantitative Hankel Theorem for `λ_P` (`hankel_VP_asymptotic`):**
   - `|V_P(X) - c_P² (γ - ell/2) X| ≤ K_S (c_P B_P X^{3/4} + B_P² X^{1/2} + c_P² X^{1/2})`.
4. **Dynamic countermodel `P(X) = {p prime : p ≤ ⌊log log X⌋₊}`:**
   - `hankel_VP_dyn_lower_bound`: `∃ c₀ > 0, ∃ X₀, ∀ X ≥ X₀, V_{P(X)}(X) ≥ c₀ · X / (log X)^{2 log 3}`.
   - `hankel_VP_dyn_not_sqrt_plus_eps`: rules out `V_{P(X)}(X) ≤ C · X^{1/2 + ε}` for every `ε ∈ (0, 1/2)` and `C : ℝ`!
5. **Möbius reduction (`hankel_Vmu_le_mertens_sq`):**
   - `|V_μ(X)| ≤ C_S · D²` for `D = sup_{u ≤ H} |M(u)|` (keeping `V_μ(X) ≤ C_ε X^{1/2+ε}` and `RiemannHypothesis` strictly **OPEN**!).

Zero `sorry`, standard axioms only.
-/

set_option autoImplicit false
open scoped BigOperators ArithmeticFunction Nat
open Finset MeasureTheory Set Real Filter

namespace GreenV9.HankelCounter

open GreenV7.A11Seam GreenV7.SmoothProducer
open GreenV8.InfConvReal
open GreenV9.MultCounter GreenV9.HankelMoments

/-! ### 1. Realized Smooth Window `phiInf`, `fInf`, and `SInf ∈ C²(ℝ)` -/

noncomputable def phiInf : ℝ → ℝ := phiOf psiInf
noncomputable def fInf : ℝ → ℝ := deriv phiInf
noncomputable def SInf : ℝ → ℝ := SOf fInf
noncomputable def SInf1 : ℝ → ℝ :=
  fun v => if 0 < v then ∑' k : ℕ, if k = 0 then (0 : ℝ) else (k : ℝ) * iteratedDeriv 1 fInf ((k : ℝ) * v) else 0
noncomputable def SInf2 : ℝ → ℝ :=
  fun v => if 0 < v then ∑' k : ℕ, if k = 0 then (0 : ℝ) else (k : ℝ) ^ 2 * iteratedDeriv 2 fInf ((k : ℝ) * v) else 0

theorem phiInf_eq_zero_outside {v : ℝ} (hv : v ≤ aStarInf ∨ bStarInf ≤ v) : phiInf v = 0 := by
  have hB0 : 0 < eB := by unfold eB; norm_num
  unfold phiInf phiOf
  split_ifs with hv0
  · refine psiInf_support ?_
    rcases hv with hlo | hhi
    · have hlog := Real.log_le_log (div_pos hv0 hB0) ((div_le_iff₀ hB0).mpr (by unfold aStarInf at hlo; rw [mul_comm] at hlo; exact hlo))
      rw [Real.log_exp] at hlog
      rw [abs_of_nonpos (by linarith [ell_pos])]; linarith
    · have hdiv : Real.exp (ell / 2) ≤ v / eB := by
        rw [le_div_iff₀ hB0]; unfold bStarInf at hhi; linarith
      have hlog := Real.log_le_log (Real.exp_pos _) hdiv
      rw [Real.log_exp] at hlog
      rw [abs_of_nonneg (by linarith [ell_pos])]; exact hlog
  · rfl

theorem phiInf_contDiff_top : ContDiff ℝ (⊤ : ℕ∞) phiInf := by
  have hB0 : 0 < eB := by unfold eB; norm_num
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hv : v < aStarInf
  · have hloc : phiInf =ᶠ[nhds v] fun _ => 0 :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hv) fun w hw => phiInf_eq_zero_outside (Or.inl hw.le)
    exact contDiffAt_const.congr_of_eventuallyEq hloc
  · have hv0 : 0 < v := lt_of_lt_of_le aStarInf_pos (le_of_not_gt hv)
    have hloc : phiInf =ᶠ[nhds v] fun w => psiInf (Real.log (w / eB)) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hv0) fun w hw => by
        unfold phiInf phiOf; exact ite_eq_left hw
    have hcomp : ContDiffAt ℝ (⊤ : ℕ∞) (fun w : ℝ => psiInf (Real.log (w / eB))) v :=
      psiInf_contDiff_top.contDiffAt.comp v
        ((Real.contDiffAt_log.mpr (div_pos hv0 hB0).ne').comp v (contDiffAt_id.div_const eB))
    exact hcomp.congr_of_eventuallyEq hloc

theorem fInf_contDiff_top : ContDiff ℝ (⊤ : ℕ∞) fInf :=
  (contDiff_infty_iff_deriv.mp phiInf_contDiff_top).2

theorem fInf_iteratedDeriv_continuous (r : ℕ) : Continuous (iteratedDeriv r fInf) :=
  fInf_contDiff_top.continuous_iteratedDeriv r (by simp)

theorem fInf_iteratedDeriv_hasDerivAt (r : ℕ) (v : ℝ) :
    HasDerivAt (iteratedDeriv r fInf) (iteratedDeriv (r + 1) fInf v) v := by
  rw [iteratedDeriv_succ]
  exact ((fInf_contDiff_top.differentiable_iteratedDeriv r (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top r))) v).hasDerivAt

theorem fInf_iteratedDeriv_supp (r : ℕ) {v : ℝ} (hv : v ≤ aStarInf ∨ bStarInf ≤ v) :
    iteratedDeriv r fInf v = 0 := by
  have hzero_open : ∀ k : ℕ, ∀ w : ℝ, (w < aStarInf ∨ bStarInf < w) → iteratedDeriv k fInf w = 0 := by
    intro k; induction k with
    | zero =>
      intro w hw; simp only [iteratedDeriv_zero]
      have hloc : phiInf =ᶠ[nhds w] fun _ => 0 := by
        rcases hw with hl | hr
        · exact Filter.eventually_of_mem (isOpen_Iio.mem_nhds hl) fun u hu => phiInf_eq_zero_outside (Or.inl hu.le)
        · exact Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun u hu => phiInf_eq_zero_outside (Or.inr hu.le)
      exact (phiInf_contDiff_top.differentiable (by simp) w).hasDerivAt.unique
        ((hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq hloc)
    | succ k ih =>
      intro w hw
      have hloc : iteratedDeriv k fInf =ᶠ[nhds w] fun _ => 0 := by
        rcases hw with hl | hr
        · exact Filter.eventually_of_mem (isOpen_Iio.mem_nhds hl) fun u hu => ih u (Or.inl hu)
        · exact Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun u hu => ih u (Or.inr hu)
      exact (fInf_iteratedDeriv_hasDerivAt k w).unique
        ((hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq hloc)
  by_cases hl : v < aStarInf
  · exact hzero_open r v (Or.inl hl)
  · by_cases hr : bStarInf < v
    · exact hzero_open r v (Or.inr hr)
    · have heq : v = aStarInf ∨ v = bStarInf := by
        rcases hv with h1 | h2
        · exact Or.inl (le_antisymm h1 (le_of_not_gt hl))
        · exact Or.inr (le_antisymm (le_of_not_gt hr) h2)
      rcases heq with rfl | rfl
      · have ht : Tendsto (fun n : ℕ => aStarInf - 1 / ((n + 1 : ℕ) : ℝ)) atTop (nhds aStarInf) := by
          have := (tendsto_const_nhds (x := aStarInf)).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
          simpa [one_div] using this
        exact tendsto_nhds_unique ((fInf_iteratedDeriv_continuous r).continuousAt.tendsto.comp ht)
          (tendsto_const_nhds.congr fun n => (hzero_open r _ (Or.inl (by
            dsimp only; have : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
            linarith))).symm)
      · have ht : Tendsto (fun n : ℕ => bStarInf + 1 / ((n + 1 : ℕ) : ℝ)) atTop (nhds bStarInf) := by
          have := (tendsto_const_nhds (x := bStarInf)).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
          simpa [one_div] using this
        exact tendsto_nhds_unique ((fInf_iteratedDeriv_continuous r).continuousAt.tendsto.comp ht)
          (tendsto_const_nhds.congr fun n => (hzero_open r _ (Or.inr (by
            dsimp only; have : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
            linarith))).symm)

theorem fInf_integral_zero : ∫ v in aStarInf..bStarInf, fInf v = 0 := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v _ => (phiInf_contDiff_top.differentiable (by simp) v).hasDerivAt)
    ((fInf_iteratedDeriv_continuous 0).intervalIntegrable aStarInf bStarInf)
  simpa [fInf, phiInf_eq_zero_outside (Or.inl le_rfl), phiInf_eq_zero_outside (Or.inr le_rfl)] using h

/-! ### 2. General `C^k_c` Fourier Decay & Poisson Regularity of `S_∞` at `0` -/

/-- General `k`-fold IBP Fourier decay for any `h ∈ C^k_c([aStarInf, bStarInf])`. -/
theorem fourier_decay_of_Ck_compact (k : ℕ) {h : ℝ → ℝ}
    (hc : ContDiff ℝ (k : ℕ∞) h)
    (hsupp : ∀ v : ℝ, (v ≤ aStarInf ∨ bStarInf ≤ v) → h v = 0)
    {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖∫ v in aStarInf..bStarInf, Complex.exp (-(2 * Real.pi * ξ * v : ℝ) * Complex.I) * (h v : ℂ)‖ ≤
      (∫ v in aStarInf..bStarInf, |iteratedDeriv k h v|) / (2 * Real.pi * |ξ|) ^ k := by
  have hω_ne : (-(2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (show -(2 * Real.pi * ξ) ≠ 0 by
      have := Real.pi_pos; intro heq; apply hξ; nlinarith)) Complex.I_ne_zero
  set ω : ℂ := (-(2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I
  have hω_norm : ‖ω‖ = 2 * Real.pi * |ξ| := by
    dsimp [ω]; rw [norm_mul, Complex.norm_I, mul_one, norm_neg, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have hexp_d : ∀ v : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (ω * (t : ℂ)))
      (ω * Complex.exp (ω * (v : ℂ))) v := fun v => by
    have h1 : HasDerivAt (fun t : ℝ => ω * (t : ℂ)) ω v := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := v)).const_mul ω
    exact h1.cexp.congr_deriv (by ring)
  have hnorm_e : ∀ v : ℝ, ‖Complex.exp (ω * (v : ℂ))‖ = 1 := fun v => by
    rw [Complex.norm_exp]; dsimp [ω]; simp
  have hrew_exp : ∀ v : ℝ, Complex.exp (-(2 * Real.pi * ξ * v : ℝ) * Complex.I) = Complex.exp (ω * (v : ℂ)) := by
    intro v; dsimp [ω]; congr 1; push_cast; ring
  have hder_supp : ∀ j : ℕ, j ≤ k → ∀ v : ℝ, (v ≤ aStarInf ∨ bStarInf ≤ v) → iteratedDeriv j h v = 0 := by
    intro j; induction j with
    | zero => intro _ v hv; simpa using hsupp v hv
    | succ j ih =>
      intro hj v hv
      have hopen : ∀ w : ℝ, (w < aStarInf ∨ bStarInf < w) → iteratedDeriv (j + 1) h w = 0 := fun w hw => by
        have hloc : iteratedDeriv j h =ᶠ[nhds w] fun _ => 0 := by
          rcases hw with hl | hr
          · exact Filter.eventually_of_mem (isOpen_Iio.mem_nhds hl) fun u hu => ih (by omega) u (Or.inl hu.le)
          · exact Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) fun u hu => ih (by omega) u (Or.inr hu.le)
        rw [iteratedDeriv_succ]
        exact ((hc.differentiable_iteratedDeriv j (by exact_mod_cast (by omega : j < k))) w).hasDerivAt.unique
          ((hasDerivAt_const w (0 : ℝ)).congr_of_eventuallyEq hloc)
      have hcont_s : Continuous (iteratedDeriv (j + 1) h) :=
        hc.continuous_iteratedDeriv (j + 1) (by exact_mod_cast hj)
      by_cases hl : v < aStarInf
      · exact hopen v (Or.inl hl)
      · by_cases hr : bStarInf < v
        · exact hopen v (Or.inr hr)
        · rcases (show v = aStarInf ∨ v = bStarInf by
            rcases hv with h1 | h2
            · exact Or.inl (le_antisymm h1 (le_of_not_gt hl))
            · exact Or.inr (le_antisymm (le_of_not_gt hr) h2)) with rfl | rfl
          · have ht : Tendsto (fun n : ℕ => aStarInf - 1 / ((n + 1 : ℕ) : ℝ)) atTop (nhds aStarInf) := by
              have := (tendsto_const_nhds (x := aStarInf)).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
                (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
              simpa [one_div] using this
            exact tendsto_nhds_unique (hcont_s.continuousAt.tendsto.comp ht)
              (tendsto_const_nhds.congr fun n => (hopen _ (Or.inl (by
                dsimp only; have : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
                linarith))).symm)
          · have ht : Tendsto (fun n : ℕ => bStarInf + 1 / ((n + 1 : ℕ) : ℝ)) atTop (nhds bStarInf) := by
              have := (tendsto_const_nhds (x := bStarInf)).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
                (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)))
              simpa [one_div] using this
            exact tendsto_nhds_unique (hcont_s.continuousAt.tendsto.comp ht)
              (tendsto_const_nhds.congr fun n => (hopen _ (Or.inr (by
                dsimp only; have : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
                linarith))).symm)
  have hibp_iter : ∀ j : ℕ, j ≤ k →
      ω ^ j * ∫ v in aStarInf..bStarInf, Complex.exp (ω * (v : ℂ)) * (h v : ℂ) =
        (-1 : ℂ) ^ j * ∫ v in aStarInf..bStarInf, Complex.exp (ω * (v : ℂ)) * ((iteratedDeriv j h v : ℝ) : ℂ) := by
    intro j; induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hcj : Continuous (iteratedDeriv j h) := hc.continuous_iteratedDeriv j (by exact_mod_cast (by omega : j ≤ k))
      have hcj1 : Continuous (iteratedDeriv (j + 1) h) := hc.continuous_iteratedDeriv (j + 1) (by exact_mod_cast hj)
      have he_c : Continuous (fun v : ℝ => Complex.exp (ω * (v : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hi2 : IntervalIntegrable (fun v : ℝ => Complex.exp (ω * (v : ℂ)) * ((iteratedDeriv (j + 1) h v : ℝ) : ℂ))
          volume aStarInf bStarInf := (he_c.mul (Complex.continuous_ofReal.comp hcj1)).intervalIntegrable aStarInf bStarInf
      have hi1ω : IntervalIntegrable (fun v : ℝ => ω * (Complex.exp (ω * (v : ℂ)) * ((iteratedDeriv j h v : ℝ) : ℂ)))
          volume aStarInf bStarInf :=
        ((continuous_const (y := ω)).mul (he_c.mul (Complex.continuous_ofReal.comp hcj))).intervalIntegrable aStarInf bStarInf
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun v : ℝ => Complex.exp (ω * (v : ℂ)) * ((iteratedDeriv j h v : ℝ) : ℂ))
        (f' := fun v : ℝ => ω * (Complex.exp (ω * (v : ℂ)) * ((iteratedDeriv j h v : ℝ) : ℂ)) +
          Complex.exp (ω * (v : ℂ)) * ((iteratedDeriv (j + 1) h v : ℝ) : ℂ))
        (fun v _ => by
          have hd : HasDerivAt (iteratedDeriv j h) (iteratedDeriv (j + 1) h v) v := by
            rw [iteratedDeriv_succ]
            exact ((hc.differentiable_iteratedDeriv j (by exact_mod_cast (by omega : j < k))) v).hasDerivAt
          exact ((hexp_d v).mul hd.ofReal_comp).congr_deriv (by ring))
        (((continuous_const (y := ω)).mul (he_c.mul (Complex.continuous_ofReal.comp hcj))).add
          (he_c.mul (Complex.continuous_ofReal.comp hcj1)) |>.intervalIntegrable aStarInf bStarInf)
      rw [intervalIntegral.integral_add hi1ω hi2, intervalIntegral.integral_const_mul,
        hder_supp j (by omega) aStarInf (Or.inl le_rfl),
        hder_supp j (by omega) bStarInf (Or.inr le_rfl)] at hftc
      simp only [Complex.ofReal_zero, mul_zero, sub_self] at hftc
      have hstep : ω * ∫ v in aStarInf..bStarInf, Complex.exp (ω * (v : ℂ)) * ((iteratedDeriv j h v : ℝ) : ℂ) =
          -(∫ v in aStarInf..bStarInf, Complex.exp (ω * (v : ℂ)) * ((iteratedDeriv (j + 1) h v : ℝ) : ℂ)) := by
        linear_combination hftc
      calc ω ^ (j + 1) * ∫ v in aStarInf..bStarInf, Complex.exp (ω * (v : ℂ)) * (h v : ℂ)
          = ω * (ω ^ j * ∫ v in aStarInf..bStarInf, Complex.exp (ω * (v : ℂ)) * (h v : ℂ)) := by rw [pow_succ']; ring
        _ = ω * ((-1 : ℂ) ^ j * ∫ v in aStarInf..bStarInf, Complex.exp (ω * (v : ℂ)) * ((iteratedDeriv j h v : ℝ) : ℂ)) := by
            rw [ih (by omega)]
        _ = (-1 : ℂ) ^ j * (ω * ∫ v in aStarInf..bStarInf, Complex.exp (ω * (v : ℂ)) * ((iteratedDeriv j h v : ℝ) : ℂ)) := by ring
        _ = (-1 : ℂ) ^ (j + 1) * ∫ v in aStarInf..bStarInf, Complex.exp (ω * (v : ℂ)) * ((iteratedDeriv (j + 1) h v : ℝ) : ℂ) := by
            rw [hstep, pow_succ]; ring
  simp_rw [hrew_exp]
  have hbd := congrArg norm (hibp_iter k le_rfl)
  rw [norm_mul, norm_pow, hω_norm, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hbd
  rw [le_div_iff₀ (pow_pos (by positivity : 0 < 2 * Real.pi * |ξ|) k)]
  calc ‖∫ v in aStarInf..bStarInf, Complex.exp (ω * (v : ℂ)) * (h v : ℂ)‖ * (2 * Real.pi * |ξ|) ^ k
      = (2 * Real.pi * |ξ|) ^ k * ‖∫ v in aStarInf..bStarInf, Complex.exp (ω * (v : ℂ)) * (h v : ℂ)‖ := mul_comm _ _
    _ = ‖∫ v in aStarInf..bStarInf, Complex.exp (ω * (v : ℂ)) * ((iteratedDeriv k h v : ℝ) : ℂ)‖ := hbd
    _ ≤ ∫ v in aStarInf..bStarInf, ‖Complex.exp (ω * (v : ℂ)) * ((iteratedDeriv k h v : ℝ) : ℂ)‖ :=
        intervalIntegral.norm_integral_le_integral_norm
          (f := fun v : ℝ => Complex.exp (ω * (v : ℂ)) * ((iteratedDeriv k h v : ℝ) : ℂ))
          aStarInf_lt_bStarInf.le
    _ = ∫ v in aStarInf..bStarInf, |iteratedDeriv k h v| :=
        intervalIntegral.integral_congr fun v _ => by rw [norm_mul, hnorm_e, one_mul, Complex.norm_real, Real.norm_eq_abs]

/-- **Poisson-summation vanishing bound for `h(v) = v^r f_∞^{(r)}(v)`:**
For any `h ∈ C^{r+3}_c([aStarInf, bStarInf])` with `∫ h = 0`, `|∑_{k ≥ 1} h(kv)| ≤ K · v^{r+2}` for all `v > 0`. -/
theorem periodized_decay_of_smooth_zero_int (r : ℕ) {h : ℝ → ℝ}
    (hc : ContDiff ℝ ((r + 3 : ℕ) : ℕ∞) h)
    (hsupp : ∀ v : ℝ, (v ≤ aStarInf ∨ bStarInf ≤ v) → h v = 0)
    (hint0 : ∫ v in aStarInf..bStarInf, h v = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ v : ℝ, 0 < v →
      |∑' k : ℕ, if k = 0 then (0 : ℝ) else h ((k : ℝ) * v)| ≤ K * v ^ (r + 2) := by
  set k : ℕ := r + 3
  set L1 : ℝ := ∫ v in aStarInf..bStarInf, |iteratedDeriv k h v|
  have hL1 : 0 ≤ L1 := intervalIntegral.integral_nonneg aStarInf_lt_bStarInf.le fun _ _ => abs_nonneg _
  have hs_exp : Summable (fun m : ℕ => (((m + 1 : ℕ) : ℝ) ^ k)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by omega : 1 < k)).comp_injective Nat.succ_injective
  set Z : ℝ := ∑' m : ℕ, (((m + 1 : ℕ) : ℝ) ^ k)⁻¹
  have hZ : 0 ≤ Z := tsum_nonneg fun _ => by positivity
  refine ⟨2 * L1 * Z / (2 * Real.pi) ^ k, by positivity, fun v hv => ?_⟩
  set q : ℝ := v⁻¹
  have hq : 0 < q := inv_pos.mpr hv
  let g : ℝ → ℂ := fun x => (h (x / q) : ℂ)
  have hg_cont : Continuous g := Complex.continuous_ofReal.comp (hc.continuous.comp (continuous_id.div_const q))
  have hg_supp : ∀ x : ℝ, (x ≤ aStarInf * q ∨ bStarInf * q ≤ x) → g x = 0 := fun x hx => by
    dsimp [g]; rw [hsupp (x / q) (by
      rcases hx with hl | hr
      · left; exact (div_le_iff₀ hq).mpr hl
      · right; exact (le_div_iff₀ hq).mpr hr), Complex.ofReal_zero]
  have hsum_eq : ((∑' m : ℕ, if m = 0 then (0 : ℝ) else h ((m : ℝ) * v) : ℝ) : ℂ) = ∑' j : ℤ, g (j : ℝ) := by
    have hfin_N : (∑' m : ℕ, if m = 0 then (0 : ℝ) else h ((m : ℝ) * v)) =
        ∑ m ∈ Finset.Icc 1 ⌊bStarInf * q⌋₊, h ((m : ℝ) * v) := by
      rw [tsum_eq_sum (s := Finset.Icc 1 ⌊bStarInf * q⌋₊)]
      · exact Finset.sum_congr rfl fun m hm => by
          have : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
          simp [this]
      · intro m hm
        by_cases hm0 : m = 0
        · simp [hm0]
        · simp only [hm0, ite_false]
          have hgt : ⌊bStarInf * q⌋₊ < m := by
            by_contra hle; push Not at hle; exact hm (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hm0, hle⟩)
          have hmv : bStarInf ≤ (m : ℝ) * v := by
            have h1 : bStarInf * q < (m : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt)
            calc bStarInf = (bStarInf * q) * v := by dsimp [q]; field_simp [hv.ne']
              _ ≤ (m : ℝ) * v := mul_le_mul_of_nonneg_right h1.le hv.le
          exact hsupp _ (Or.inr hmv)
    rw [hfin_N, Complex.ofReal_sum]
    rw [show (∑' j : ℤ, g (j : ℝ)) =
        ∑ j ∈ (Finset.Icc 1 ⌊bStarInf * q⌋₊).image (fun m : ℕ => (m : ℤ)), g (j : ℝ) from by
      refine tsum_eq_sum fun j hj => ?_
      by_cases hnn : 0 ≤ j
      · lift j to ℕ using hnn
        have hnot : j ∉ Finset.Icc 1 ⌊bStarInf * q⌋₊ := fun hm => hj (Finset.mem_image.mpr ⟨j, hm, rfl⟩)
        refine hg_supp (j : ℝ) ?_
        by_cases j0 : j = 0
        · left; subst j0; simp; exact (mul_pos aStarInf_pos hq).le
        · right
          have hgt : ⌊bStarInf * q⌋₊ < j := by
            by_contra hle; push Not at hle; exact hnot (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr j0, hle⟩)
          exact (Nat.lt_floor_add_one _).le.trans (by exact_mod_cast (Nat.succ_le_of_lt hgt))
      · exact hg_supp (j : ℝ) (Or.inl (by
          have : (j : ℝ) < 0 := by exact_mod_cast lt_of_not_ge hnn
          linarith [mul_pos aStarInf_pos hq]))]
    rw [Finset.sum_image (f := fun j : ℤ => g (j : ℝ)) (g := fun m : ℕ => (m : ℤ))
      (fun _ _ _ _ heq => Int.ofNat.inj heq)]
    exact Finset.sum_congr rfl fun m _ => by dsimp [g, q]; congr 2; push_cast; field_simp [hv.ne']
  have hFg : ∀ ξ : ℝ, FourierTransform.fourier g ξ =
      (q : ℂ) * ∫ u in aStarInf..bStarInf, Complex.exp (-(2 * Real.pi * (ξ * q) * u : ℝ) * Complex.I) * (h u : ℂ) := by
    intro ξ; rw [Real.fourier_eq']
    have hcv := MeasureTheory.Measure.integral_comp_mul_left
      (fun u : ℝ => Complex.exp (-(2 * Real.pi * (ξ * q) * u : ℝ) * Complex.I) * (h u : ℂ)) q⁻¹
    rw [inv_inv, abs_of_pos hq, Complex.real_smul] at hcv
    rw [show (∫ u in aStarInf..bStarInf, Complex.exp (-(2 * Real.pi * (ξ * q) * u : ℝ) * Complex.I) * (h u : ℂ)) =
        ∫ u : ℝ, Complex.exp (-(2 * Real.pi * (ξ * q) * u : ℝ) * Complex.I) * (h u : ℂ) by
      rw [intervalIntegral.integral_of_le aStarInf_lt_bStarInf.le,
        MeasureTheory.setIntegral_congr_set (Ioo_ae_eq_Ioc.symm.trans Ioo_ae_eq_Icc)]
      exact MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => by
        simp only [Set.mem_Icc, not_and_or, not_le] at hu
        rw [hsupp u (by rcases hu with hl | hr; exact Or.inl hl.le; exact Or.inr hr.le), Complex.ofReal_zero, mul_zero],
      ← hcv]
    congr 1; ext x; dsimp [g]; simp only [RCLike.conj_to_real]; congr 1
    · congr 2; dsimp [q]; push_cast; field_simp [hv.ne']
    · congr 2; dsimp [q]; rw [div_inv_eq_mul, mul_comm]
  have hFg0 : FourierTransform.fourier g 0 = 0 := by
    rw [hFg 0]; simp only [zero_mul, mul_zero, neg_zero, Complex.ofReal_zero, Complex.exp_zero, one_mul]
    rw [intervalIntegral.integral_ofReal, hint0, Complex.ofReal_zero, mul_zero]
  have hFg_bd : ∀ ξ : ℝ, ξ ≠ 0 → ‖FourierTransform.fourier g ξ‖ ≤
      (L1 / ((2 * Real.pi) ^ k * q ^ (k - 1))) * |ξ| ^ (-(k : ℝ)) := by
    intro ξ hξ
    rw [hFg ξ, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.le]
    have hdec := fourier_decay_of_Ck_compact k hc hsupp (mul_ne_zero hξ hq.ne')
    calc q * _ ≤ q * (L1 / (2 * Real.pi * |ξ * q|) ^ k) := mul_le_mul_of_nonneg_left hdec hq.le
      _ = (L1 / ((2 * Real.pi) ^ k * q ^ (k - 1))) * (|ξ| ^ k)⁻¹ := by
          rw [abs_mul, abs_of_pos hq, mul_pow, mul_pow, mul_pow,
            show q ^ k = q * q ^ (k - 1) by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']]
          field_simp [hq.ne', (abs_pos.mpr hξ).ne', Real.pi_pos.ne']
      _ = (L1 / ((2 * Real.pi) ^ k * q ^ (k - 1))) * |ξ| ^ (-(k : ℝ)) := by
          rw [← Real.rpow_natCast |ξ| k, ← Real.rpow_neg (abs_nonneg ξ)]
  have hg_O : g =O[cocompact ℝ] fun x : ℝ => |x| ^ (-(k : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound 0 ?_
    filter_upwards [(isCompact_Icc (a := aStarInf * q) (b := bStarInf * q)).compl_mem_cocompact] with x hx
    simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hx
    rw [hg_supp x (by rcases hx with hl | hr; exact Or.inl hl.le; exact Or.inr hr.le), norm_zero, zero_mul]
  have hFg_O : FourierTransform.fourier g =O[cocompact ℝ] fun ξ : ℝ => |ξ| ^ (-(k : ℝ)) := by
    refine Asymptotics.IsBigO.of_bound (L1 / ((2 * Real.pi) ^ k * q ^ (k - 1))) ?_
    filter_upwards [(isCompact_Icc (a := (-1 : ℝ)) (b := 1)).compl_mem_cocompact] with ξ hξ
    have hne : ξ ≠ 0 := fun h0 => hξ (by simp [h0])
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg ξ) _)]; exact hFg_bd ξ hne
  have hpois := Real.tsum_eq_tsum_fourier_of_rpow_decay hg_cont (b := (k : ℝ)) (by exact_mod_cast (by omega : 1 < k)) hg_O hFg_O 0
  have hfev : ∀ n : ℤ, fourier n ((0 : ℝ) : AddCircle (1 : ℝ)) = 1 := fun n => by simp [fourier_apply]
  simp only [zero_add, hfev, mul_one] at hpois
  have hnorm_id : |∑' m : ℕ, if m = 0 then (0 : ℝ) else h ((m : ℝ) * v)| =
      ‖∑' m : ℤ, FourierTransform.fourier g (m : ℝ)‖ := by
    have := congrArg norm hsum_eq; simpa [Complex.norm_real, Real.norm_eq_abs, hpois] using this
  rw [hnorm_id]
  set Kq : ℝ := L1 / ((2 * Real.pi) ^ k * q ^ (k - 1))
  have hKq : 0 ≤ Kq := by positivity
  let fn : ℤ → ℝ := fun m => ‖FourierTransform.fourier g (m : ℝ)‖
  have hpos_s : Summable (fun m : ℕ => fn ((m + 1 : ℕ) : ℤ)) :=
    (hs_exp.mul_left Kq).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
      have hm0 : (((m + 1 : ℕ) : ℤ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
      calc fn _ ≤ Kq * |(((m + 1 : ℕ) : ℤ) : ℝ)| ^ (-(k : ℝ)) := hFg_bd _ hm0
        _ = Kq * (((m + 1 : ℕ) : ℝ) ^ k)⁻¹ := by
            rw [Int.cast_natCast, abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)),
              Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]
  have hneg_s : Summable (fun m : ℕ => fn (-((m : ℤ) + 1))) :=
    (hs_exp.mul_left Kq).of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
      have hm0 : ((-((m : ℤ) + 1) : ℤ) : ℝ) ≠ 0 := by
        have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        intro heq; push_cast at heq this; linarith
      calc fn _ ≤ Kq * |((-((m : ℤ) + 1) : ℤ) : ℝ)| ^ (-(k : ℝ)) := hFg_bd _ hm0
        _ = Kq * (((m + 1 : ℕ) : ℝ) ^ k)⁻¹ := by
            rw [show ((-((m : ℤ) + 1) : ℤ) : ℝ) = -((m + 1 : ℕ) : ℝ) by push_cast; ring,
              abs_neg, abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)),
              Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]
  have hpos_0 : Summable (fun n : ℕ => fn (n : ℤ)) :=
    (summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hpos_s)
  have hZ_sum : Summable fn := Summable.of_nat_of_neg_add_one hpos_0 hneg_s
  calc ‖∑' m : ℤ, FourierTransform.fourier g (m : ℝ)‖
      ≤ ∑' m : ℤ, fn m := norm_tsum_le_tsum_norm hZ_sum
    _ = (∑' m : ℕ, fn ((m + 1 : ℕ) : ℤ)) + (∑' m : ℕ, fn (-((m : ℤ) + 1))) := by
        rw [tsum_of_nat_of_neg_add_one hpos_0 hneg_s, hpos_0.tsum_eq_zero_add]
        have hf0 : fn (0 : ℤ) = 0 := by dsimp [fn]; simp [hFg0]
        rw [Nat.cast_zero, hf0, zero_add]
    _ ≤ (∑' m : ℕ, Kq * (((m + 1 : ℕ) : ℝ) ^ k)⁻¹) + (∑' m : ℕ, Kq * (((m + 1 : ℕ) : ℝ) ^ k)⁻¹) :=
        add_le_add
          (hpos_s.tsum_le_tsum (fun m => by
            have hm0 : (((m + 1 : ℕ) : ℤ) : ℝ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
            calc _ ≤ Kq * |(((m + 1 : ℕ) : ℤ) : ℝ)| ^ (-(k : ℝ)) := hFg_bd _ hm0
              _ = Kq * (((m + 1 : ℕ) : ℝ) ^ k)⁻¹ := by
                  rw [Int.cast_natCast, abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)),
                    Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]) (hs_exp.mul_left Kq))
          (hneg_s.tsum_le_tsum (fun m => by
            have hm0 : ((-((m : ℤ) + 1) : ℤ) : ℝ) ≠ 0 := by
              have : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
              intro heq; push_cast at heq this; linarith
            calc _ ≤ Kq * |((-((m : ℤ) + 1) : ℤ) : ℝ)| ^ (-(k : ℝ)) := hFg_bd _ hm0
              _ = Kq * (((m + 1 : ℕ) : ℝ) ^ k)⁻¹ := by
                  rw [show ((-((m : ℤ) + 1) : ℤ) : ℝ) = -((m + 1 : ℕ) : ℝ) by push_cast; ring,
                    abs_neg, abs_of_pos (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ)),
                    Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]) (hs_exp.mul_left Kq))
    _ = 2 * L1 * Z / (2 * Real.pi) ^ k * v ^ (r + 2) := by
        rw [tsum_mul_left]; dsimp [Kq, q, k, Z]
        rw [inv_pow]; field_simp [Real.pi_pos.ne', hv.ne']; ring

/-- **Full `C²` regularity of `S_∞` on ALL of `ℝ` (including the origin `v = 0`!):**
`|SInf v| ≤ K0 v²`, `|SInf1 v| ≤ K1 v²`, `|SInf2 v| ≤ K2 v²`, all continuous, bounded, and vanishing outside `(0, bStarInf)`. -/
theorem SInf_C2_regularity :
    Continuous SInf ∧ Continuous SInf1 ∧ Continuous SInf2 ∧
    (∀ v : ℝ, HasDerivAt SInf (SInf1 v) v) ∧
    (∀ v : ℝ, HasDerivAt SInf1 (SInf2 v) v) ∧
    (∃ M0 M1 M2 : ℝ, 0 ≤ M0 ∧ 0 ≤ M1 ∧ 0 ≤ M2 ∧
      (∀ v : ℝ, |SInf v| ≤ M0) ∧ (∀ v : ℝ, |SInf1 v| ≤ M1) ∧ (∀ v : ℝ, |SInf2 v| ≤ M2)) := by
  have hCD : ∀ r : ℕ, ContDiff ℝ (⊤ : ℕ∞) (iteratedDeriv r fInf) := fun r => by
    induction r with
    | zero => simpa using fInf_contDiff_top
    | succ r ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
  have h0_int : ∫ v in aStarInf..bStarInf, fInf v = 0 := fInf_integral_zero
  have h1_int : ∫ v in aStarInf..bStarInf, v * iteratedDeriv 1 fInf v = 0 := by
    have hi1a : IntervalIntegrable (fun v : ℝ => iteratedDeriv 0 fInf v) volume aStarInf bStarInf :=
      (fInf_iteratedDeriv_continuous 0).intervalIntegrable aStarInf bStarInf
    have hi1b : IntervalIntegrable (fun v : ℝ => v * iteratedDeriv 1 fInf v) volume aStarInf bStarInf :=
      (continuous_id.mul (fInf_iteratedDeriv_continuous 1)).intervalIntegrable aStarInf bStarInf
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun v : ℝ => v * fInf v)
      (f' := fun v : ℝ => iteratedDeriv 0 fInf v + v * iteratedDeriv 1 fInf v)
      (fun v _ => ((hasDerivAt_id v).mul (fInf_iteratedDeriv_hasDerivAt 0 v)).congr_deriv (by simp [iteratedDeriv_zero]))
      (((fInf_iteratedDeriv_continuous 0).add (continuous_id.mul (fInf_iteratedDeriv_continuous 1))).intervalIntegrable aStarInf bStarInf)
    rw [intervalIntegral.integral_add hi1a hi1b,
      show ∫ v in aStarInf..bStarInf, iteratedDeriv 0 fInf v = 0 from by simpa using h0_int,
      show fInf aStarInf = 0 from by simpa [iteratedDeriv_zero] using fInf_iteratedDeriv_supp 0 (Or.inl le_rfl),
      show fInf bStarInf = 0 from by simpa [iteratedDeriv_zero] using fInf_iteratedDeriv_supp 0 (Or.inr le_rfl)] at hftc
    simp at hftc; simpa [iteratedDeriv_one] using hftc
  have h2_int : ∫ v in aStarInf..bStarInf, v ^ 2 * iteratedDeriv 2 fInf v = 0 := by
    have hi2a : IntervalIntegrable (fun v : ℝ => 2 * v * iteratedDeriv 1 fInf v) volume aStarInf bStarInf :=
      ((continuous_const.mul continuous_id).mul (fInf_iteratedDeriv_continuous 1)).intervalIntegrable aStarInf bStarInf
    have hi2b : IntervalIntegrable (fun v : ℝ => v ^ 2 * iteratedDeriv 2 fInf v) volume aStarInf bStarInf :=
      ((continuous_pow 2).mul (fInf_iteratedDeriv_continuous 2)).intervalIntegrable aStarInf bStarInf
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun v : ℝ => v ^ 2 * iteratedDeriv 1 fInf v)
      (f' := fun v : ℝ => 2 * v * iteratedDeriv 1 fInf v + v ^ 2 * iteratedDeriv 2 fInf v)
      (fun v _ => ((hasDerivAt_pow 2 v).mul (fInf_iteratedDeriv_hasDerivAt 1 v)).congr_deriv (by ring))
      ((((continuous_const.mul continuous_id).mul (fInf_iteratedDeriv_continuous 1)).add
        ((continuous_pow 2).mul (fInf_iteratedDeriv_continuous 2))).intervalIntegrable aStarInf bStarInf)
    rw [intervalIntegral.integral_add hi2a hi2b,
      show ∫ v in aStarInf..bStarInf, 2 * v * iteratedDeriv 1 fInf v = 2 * ∫ v in aStarInf..bStarInf, v * iteratedDeriv 1 fInf v by
        rw [← intervalIntegral.integral_const_mul]; exact intervalIntegral.integral_congr fun v _ => by ring,
      h1_int, fInf_iteratedDeriv_supp 1 (Or.inl le_rfl), fInf_iteratedDeriv_supp 1 (Or.inr le_rfl)] at hftc
    simp at hftc; exact hftc
  obtain ⟨K0, hK0, hbd0_raw⟩ := periodized_decay_of_smooth_zero_int 0 (h := fun v => v ^ 0 * iteratedDeriv 0 fInf v)
    (by simpa using fInf_contDiff_top.of_le (by simp))
    (fun v hv => by simp [fInf_iteratedDeriv_supp 0 hv])
    (by simpa using h0_int)
  obtain ⟨K1, hK1, hbd1_raw⟩ := periodized_decay_of_smooth_zero_int 1 (h := fun v => v ^ 1 * iteratedDeriv 1 fInf v)
    (((contDiff_id.pow 1).mul (hCD 1)).of_le (by simp))
    (fun v hv => by simp [fInf_iteratedDeriv_supp 1 hv])
    (by simpa using h1_int)
  obtain ⟨K2, hK2, hbd2_raw⟩ := periodized_decay_of_smooth_zero_int 2 (h := fun v => v ^ 2 * iteratedDeriv 2 fInf v)
    (((contDiff_id.pow 2).mul (hCD 2)).of_le (by simp))
    (fun v hv => by simp [fInf_iteratedDeriv_supp 2 hv])
    (by simpa using h2_int)
  have hbd0 : ∀ v : ℝ, 0 < v → |SInf v| ≤ K0 * v ^ 2 := fun v hv => by
    have := hbd0_raw v hv; simpa [SInf, SOf, hv] using this
  have hbd1 : ∀ v : ℝ, 0 < v → |SInf1 v| ≤ K1 * v ^ 2 := fun v hv => by
    have h := hbd1_raw v hv
    have heq : (∑' k : ℕ, if k = 0 then (0 : ℝ) else ((k : ℝ) * v) ^ 1 * iteratedDeriv 1 fInf ((k : ℝ) * v)) =
        v * SInf1 v := by
      unfold SInf1; rw [ite_eq_left hv, ← tsum_mul_left]
      exact tsum_congr fun k => by split_ifs <;> ring
    rw [heq, abs_mul, abs_of_pos hv, show v ^ (1 + 2) = v * v ^ 2 by ring] at h
    exact le_of_mul_le_mul_left (by linarith) hv
  have hbd2 : ∀ v : ℝ, 0 < v → |SInf2 v| ≤ K2 * v ^ 2 := fun v hv => by
    have h := hbd2_raw v hv
    have heq : (∑' k : ℕ, if k = 0 then (0 : ℝ) else ((k : ℝ) * v) ^ 2 * iteratedDeriv 2 fInf ((k : ℝ) * v)) =
        v ^ 2 * SInf2 v := by
      unfold SInf2; rw [ite_eq_left hv, ← tsum_mul_left]
      exact tsum_congr fun k => by split_ifs <;> ring
    rw [heq, abs_mul, abs_of_pos (sq_pos_of_pos hv), show v ^ (2 + 2) = v ^ 2 * v ^ 2 by ring] at h
    exact le_of_mul_le_mul_left (by linarith) (sq_pos_of_pos hv)
  -- Local finite-sum representation on (v/2, ∞) for all three functions
  have hfin_rep : ∀ (r : ℕ) (v : ℝ), 0 < v →
      ∃ K : ℕ, ∀ w ∈ Ioi (v / 2),
        (∑' k : ℕ, if k = 0 then (0 : ℝ) else (k : ℝ) ^ r * iteratedDeriv r fInf ((k : ℝ) * w)) =
          ∑ k ∈ Finset.Icc 1 K, (k : ℝ) ^ r * iteratedDeriv r fInf ((k : ℝ) * w) := by
    intro r v hv
    refine ⟨⌊bStarInf / (v / 2)⌋₊, fun w hw => ?_⟩
    have hw0 : 0 < w := lt_trans (by linarith) hw
    rw [tsum_eq_sum (s := Finset.Icc 1 ⌊bStarInf / (v / 2)⌋₊)]
    · exact Finset.sum_congr rfl fun k hk => by
        have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        simp [hk0]
    · intro k hk
      by_cases hk0 : k = 0
      · simp [hk0]
      · simp only [hk0, ite_false]
        have hgt : ⌊bStarInf / (v / 2)⌋₊ < k := by
          by_contra hle; push Not at hle; exact hk (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hk0, hle⟩)
        have hkw : bStarInf ≤ (k : ℝ) * w := by
          have h1 : bStarInf / (v / 2) < (k : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast hgt)
          calc bStarInf = (bStarInf / (v / 2)) * (v / 2) := by field_simp [(by linarith : v / 2 ≠ 0)]
            _ ≤ (k : ℝ) * w := mul_le_mul h1.le hw.le (by linarith) (Nat.cast_nonneg k)
        rw [fInf_iteratedDeriv_supp r (Or.inr hkw), mul_zero]
  have hS0_zero : ∀ v : ℝ, v ≤ 0 → SInf v = 0 := fun v hv => SOf_eq_zero_of_le_zero fInf hv
  have hS1_zero : ∀ v : ℝ, v ≤ 0 → SInf1 v = 0 := fun v hv => by unfold SInf1; rw [ite_eq_right (not_lt.mpr hv)]
  have hS2_zero : ∀ v : ℝ, v ≤ 0 → SInf2 v = 0 := fun v hv => by unfold SInf2; rw [ite_eq_right (not_lt.mpr hv)]
  have hS0_hi : ∀ v : ℝ, bStarInf ≤ v → SInf v = 0 := fun v hv => SOf_eq_zero_of_ge_bStar fInf (fun _ => fInf_iteratedDeriv_supp 0) hv
  have hS1_hi : ∀ v : ℝ, bStarInf ≤ v → SInf1 v = 0 := fun v hv => by
    unfold SInf1; split_ifs with hv0
    · refine (tsum_congr fun k => ?_).trans tsum_zero; split_ifs with hk0; · rfl
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      rw [fInf_iteratedDeriv_supp 1 (Or.inr (by nlinarith)), mul_zero]
    · rfl
  have hS2_hi : ∀ v : ℝ, bStarInf ≤ v → SInf2 v = 0 := fun v hv => by
    unfold SInf2; split_ifs with hv0
    · refine (tsum_congr fun k => ?_).trans tsum_zero; split_ifs with hk0; · rfl
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
      rw [fInf_iteratedDeriv_supp 2 (Or.inr (by nlinarith)), mul_zero]
    · rfl
  have hcont_at_zero : ∀ (F : ℝ → ℝ) (K : ℝ), 0 ≤ K →
      (∀ v : ℝ, v ≤ 0 → F v = 0) → (∀ v : ℝ, 0 < v → |F v| ≤ K * v ^ 2) → ContinuousAt F 0 := by
    intro F K hK h0 hbd
    rw [continuousAt_iff_continuous_left'_right']
    constructor
    · rw [ContinuousWithinAt, h0 0 le_rfl]
      exact tendsto_const_nhds.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun v hv => (h0 v hv.le).symm)
    · rw [ContinuousWithinAt, h0 0 le_rfl]
      have hsq : Tendsto (fun v : ℝ => K * v ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        have hp : Tendsto (fun v : ℝ => v ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
          simpa using ((continuous_pow 2).continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
        simpa using (tendsto_const_nhds (x := K)).mul hp
      exact squeeze_zero_norm' (by
        filter_upwards [self_mem_nhdsWithin] with v hv
        simpa [Real.norm_eq_abs] using hbd v hv) hsq
  have hcont_all : ∀ (r : ℕ) (F : ℝ → ℝ) (K : ℝ), 0 ≤ K →
      (∀ v : ℝ, v ≤ 0 → F v = 0) → (∀ v : ℝ, 0 < v → |F v| ≤ K * v ^ 2) →
      (∀ v : ℝ, 0 < v → F v = ∑' k : ℕ, if k = 0 then (0 : ℝ) else (k : ℝ) ^ r * iteratedDeriv r fInf ((k : ℝ) * v)) →
      Continuous F := by
    intro r F K hK h0 hbd heq
    rw [continuous_iff_continuousAt]; intro v
    by_cases hv : v < 0
    · exact continuousAt_const.congr (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hv) fun w hw => (h0 w hw.le).symm)
    · by_cases hv0 : v = 0
      · subst hv0; exact hcont_at_zero F K hK h0 hbd
      · have hvp : 0 < v := lt_of_le_of_ne (le_of_not_gt hv) (Ne.symm hv0)
        obtain ⟨M, hM⟩ := hfin_rep r v hvp
        have hcM : Continuous (fun w : ℝ => ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ r * iteratedDeriv r fInf ((k : ℝ) * w)) :=
          continuous_finsetSum _ fun k _ => continuous_const.mul ((fInf_iteratedDeriv_continuous r).comp (continuous_const.mul continuous_id))
        exact hcM.continuousAt.congr (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (by linarith : v / 2 < v)) fun w hw => by
          rw [heq w (lt_trans (by linarith) hw), hM w hw])
  have hc0 : Continuous SInf := hcont_all 0 SInf K0 hK0 hS0_zero hbd0 (fun v hv => by unfold SInf SOf; rw [ite_eq_left hv]; simp)
  have hc1 : Continuous SInf1 := hcont_all 1 SInf1 K1 hK1 hS1_zero hbd1 (fun v hv => by unfold SInf1; rw [ite_eq_left hv]; simp)
  have hc2 : Continuous SInf2 := hcont_all 2 SInf2 K2 hK2 hS2_zero hbd2 (fun v hv => by unfold SInf2; rw [ite_eq_left hv])
  have hder_zero : ∀ (F F' : ℝ → ℝ) (K : ℝ), 0 ≤ K →
      (∀ v : ℝ, v ≤ 0 → F v = 0) → (∀ v : ℝ, v ≤ 0 → F' v = 0) →
      (∀ v : ℝ, 0 < v → |F v| ≤ K * v ^ 2) → HasDerivAt F (F' 0) 0 := by
    intro F F' K hK h0 h0' hbd
    rw [h0' 0 le_rfl, hasDerivAt_iff_tendsto_slope_zero]
    have habs : Tendsto (fun t : ℝ => K * |t|) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
      have ht : Tendsto (fun t : ℝ => |t|) (nhdsWithin 0 ({0}ᶜ)) (nhds 0) := by
        simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      simpa using (tendsto_const_nhds (x := K)).mul ht
    refine squeeze_zero_norm' (a := fun t : ℝ => K * |t|) ?_ habs
    filter_upwards with t
    simp only [zero_add]
    by_cases ht : t ≤ 0
    · simp [h0 t ht, h0 0 le_rfl]; positivity
    · push Not at ht
      rw [smul_eq_mul, h0 0 le_rfl, sub_zero, Real.norm_eq_abs, abs_mul,
        show |t⁻¹| = t⁻¹ by rw [abs_inv, abs_of_pos ht]]
      calc t⁻¹ * |F t| ≤ t⁻¹ * (K * t ^ 2) := mul_le_mul_of_nonneg_left (hbd t ht) (inv_pos.mpr ht).le
        _ = K * t := by field_simp [ht.ne']
        _ = K * |t| := by rw [abs_of_pos ht]
  have hfin_at : ∀ (r : ℕ) (v : ℝ), 0 < v → ∀ w ∈ Ioi (v / 2),
      (∑' k : ℕ, if k = 0 then (0 : ℝ) else (k : ℝ) ^ r * iteratedDeriv r fInf ((k : ℝ) * w)) =
        ∑ k ∈ Finset.Icc 1 ⌊bStarInf / (v / 2)⌋₊, (k : ℝ) ^ r * iteratedDeriv r fInf ((k : ℝ) * w) := by
    intro r v hv w hw
    rw [tsum_eq_sum (s := Finset.Icc 1 ⌊bStarInf / (v / 2)⌋₊)]
    · exact Finset.sum_congr rfl fun k hk => by
        have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
        simp [hk0]
    · intro k hk
      by_cases hk0 : k = 0
      · simp [hk0]
      · simp only [hk0, ite_false]
        have hgt : ⌊bStarInf / (v / 2)⌋₊ < k := by
          by_contra hle; push Not at hle; exact hk (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hk0, hle⟩)
        have hkw : bStarInf ≤ (k : ℝ) * w := by
          have h1 : bStarInf / (v / 2) < (k : ℝ) := (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast (Nat.succ_le_of_lt hgt))
          calc bStarInf = (bStarInf / (v / 2)) * (v / 2) := by field_simp [(by linarith : v / 2 ≠ 0)]
            _ ≤ (k : ℝ) * w := mul_le_mul h1.le hw.le (by linarith) (Nat.cast_nonneg k)
        rw [fInf_iteratedDeriv_supp r (Or.inr hkw), mul_zero]
  have hd01 : ∀ v : ℝ, HasDerivAt SInf (SInf1 v) v := fun v => by
    by_cases hv : v < 0
    · rw [hS1_zero v hv.le]
      exact (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hv) fun w hw => hS0_zero w hw.le)
    · by_cases hv0 : v = 0
      · subst hv0; exact hder_zero SInf SInf1 K0 hK0 hS0_zero hS1_zero hbd0
      · have hvp : 0 < v := lt_of_le_of_ne (le_of_not_gt hv) (Ne.symm hv0)
        set M := ⌊bStarInf / (v / 2)⌋₊
        have hloc0 : SInf =ᶠ[nhds v] fun w => ∑ k ∈ Finset.Icc 1 M, fInf ((k : ℝ) * w) :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (by linarith : v / 2 < v)) fun w hw => by
            unfold SInf SOf; rw [ite_eq_left (lt_trans (by linarith) hw)]
            simpa using hfin_at 0 v hvp w hw
        have hsum1 : SInf1 v = ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * iteratedDeriv 1 fInf ((k : ℝ) * v) := by
          unfold SInf1; rw [ite_eq_left hvp]
          simpa [pow_one] using hfin_at 1 v hvp v (Set.mem_Ioi.mpr (by linarith))
        rw [hsum1]
        have hd_s : HasDerivAt (fun w : ℝ => ∑ k ∈ Finset.Icc 1 M, fInf ((k : ℝ) * w))
            (∑ k ∈ Finset.Icc 1 M, (k : ℝ) * iteratedDeriv 1 fInf ((k : ℝ) * v)) v :=
          HasDerivAt.fun_sum fun k _ =>
            ((fInf_iteratedDeriv_hasDerivAt 0 ((k : ℝ) * v)).comp v ((hasDerivAt_id v).const_mul (k : ℝ))).congr_deriv (by ring)
        exact hd_s.congr_of_eventuallyEq hloc0
  have hd12 : ∀ v : ℝ, HasDerivAt SInf1 (SInf2 v) v := fun v => by
    by_cases hv : v < 0
    · rw [hS2_zero v hv.le]
      exact (hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Iio.mem_nhds hv) fun w hw => hS1_zero w hw.le)
    · by_cases hv0 : v = 0
      · subst hv0; exact hder_zero SInf1 SInf2 K1 hK1 hS1_zero hS2_zero hbd1
      · have hvp : 0 < v := lt_of_le_of_ne (le_of_not_gt hv) (Ne.symm hv0)
        set M := ⌊bStarInf / (v / 2)⌋₊
        have hloc1 : SInf1 =ᶠ[nhds v] fun w => ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * iteratedDeriv 1 fInf ((k : ℝ) * w) :=
          Filter.eventually_of_mem (isOpen_Ioi.mem_nhds (by linarith : v / 2 < v)) fun w hw => by
            unfold SInf1; rw [ite_eq_left (lt_trans (by linarith) hw)]
            simpa [pow_one] using hfin_at 1 v hvp w hw
        have hsum2 : SInf2 v = ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 2 * iteratedDeriv 2 fInf ((k : ℝ) * v) := by
          unfold SInf2; rw [ite_eq_left hvp]
          exact hfin_at 2 v hvp v (Set.mem_Ioi.mpr (by linarith))
        rw [hsum2]
        have hd_s : HasDerivAt (fun w : ℝ => ∑ k ∈ Finset.Icc 1 M, (k : ℝ) * iteratedDeriv 1 fInf ((k : ℝ) * w))
            (∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ 2 * iteratedDeriv 2 fInf ((k : ℝ) * v)) v :=
          HasDerivAt.fun_sum fun k _ =>
            (((fInf_iteratedDeriv_hasDerivAt 1 ((k : ℝ) * v)).comp v ((hasDerivAt_id v).const_mul (k : ℝ))).const_mul (k : ℝ)).congr_deriv (by ring)
        exact hd_s.congr_of_eventuallyEq hloc1
  refine ⟨hc0, hc1, hc2, hd01, hd12,
    K0 * bStarInf ^ 2, K1 * bStarInf ^ 2, K2 * bStarInf ^ 2,
    by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro v
    by_cases hv : v ≤ 0; · rw [hS0_zero v hv, abs_zero]; positivity
    by_cases hhi : bStarInf ≤ v; · rw [hS0_hi v hhi, abs_zero]; positivity
    exact (hbd0 v (lt_of_not_ge hv)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_not_ge hv) (le_of_not_ge hhi) 2) hK0)
  · intro v
    by_cases hv : v ≤ 0; · rw [hS1_zero v hv, abs_zero]; positivity
    by_cases hhi : bStarInf ≤ v; · rw [hS1_hi v hhi, abs_zero]; positivity
    exact (hbd1 v (lt_of_not_ge hv)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_not_ge hv) (le_of_not_ge hhi) 2) hK1)
  · intro v
    by_cases hv : v ≤ 0; · rw [hS2_zero v hv, abs_zero]; positivity
    by_cases hhi : bStarInf ≤ v; · rw [hS2_hi v hhi, abs_zero]; positivity
    exact (hbd2 v (lt_of_not_ge hv)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_not_ge hv) (le_of_not_ge hhi) 2) hK2)

theorem moment0_SInf_eq_neg_one : ∫ v in (0 : ℝ)..bStarInf, SInf v = -1 := by
  obtain ⟨hc0, _, _, _, _, M0, _, _, hM0, _, _, hbd0, _, _⟩ := SInf_C2_regularity
  exact moment0_SOf_eq_neg_one (psiInfDeriv_continuous 0) (fun _ hx => psiInf_support hx)
    psiInf_integral_eq_one (fun v => (phiInf_contDiff_top.differentiable (by simp) v).hasDerivAt)
    (fInf_iteratedDeriv_continuous 0) hc0.continuousOn hM0 (fun v _ => hbd0 v)

theorem moment1_SInf_eq_neg_gamma_sub_log_B :
    ∫ v in (0 : ℝ)..bStarInf, SInf v * Real.log v = -Real.eulerMascheroniConstant - Real.log eB := by
  obtain ⟨hc0, _, _, _, _, M0, _, _, hM0, _, _, hbd0, _, _⟩ := SInf_C2_regularity
  exact moment1_SOf_eq_neg_gamma_sub_log_B (psiInfDeriv_continuous 0) psiInf_even
    (fun _ hx => psiInf_support hx) psiInf_integral_eq_one
    (fun v => (phiInf_contDiff_top.differentiable (by simp) v).hasDerivAt)
    (fInf_iteratedDeriv_continuous 0) hc0.continuousOn hM0 (fun v _ => hbd0 v)

theorem hankel_double_integral_SInf :
    ∫ x in (0 : ℝ)..√bStarInf, ∫ y in (0 : ℝ)..√bStarInf, SInf (x * y) = hankelLimit := by
  obtain ⟨hc0, _, _, _, _, M0, _, _, hM0, _, _, hbd0, _, _⟩ := SInf_C2_regularity
  exact hankel_double_integral_eq (fun _ => fInf_iteratedDeriv_supp 0) hc0.continuousOn hM0
    (fun v _ => hbd0 v) moment0_SInf_eq_neg_one moment1_SInf_eq_neg_gamma_sub_log_B

/-! ### 3. General 1D Abel Summation & 2D Double Partial Summation -/

/-- Exact 1D Abel summation identity:
`∑_{1 ≤ n ≤ H} λ(n) g(n) = c ∫_0^H g(u) du + E(H) g(H) - ∫_0^H E(u) g'(u) du`. -/
theorem abel_sum_eq_integral (lam : ℕ → ℝ) (c : ℝ) (H : ℕ) {g g' : ℝ → ℝ}
    (hder : ∀ u : ℝ, HasDerivAt g (g' u) u) (hcg' : Continuous g') :
    let E : ℝ → ℝ := fun u => (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, lam n) - c * u
    ∑ n ∈ Finset.Icc 1 H, lam n * g (n : ℝ) =
      c * (∫ u in (0 : ℝ)..(H : ℝ), g u) + E (H : ℝ) * g (H : ℝ) -
        ∫ u in (0 : ℝ)..(H : ℝ), E u * g' u := by
  intro E
  have hcg : Continuous g := continuous_iff_continuousAt.mpr fun u => (hder u).continuousAt
  let L : ℝ → ℝ := fun u => ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, lam n
  have hL_step_int : ∀ m : ℕ, IntervalIntegrable (fun u : ℝ => L u * g' u) volume (m : ℝ) ((m + 1 : ℕ) : ℝ) := fun m => by
    have heq : EqOn (fun u : ℝ => L u * g' u) (fun u : ℝ => (∑ n ∈ Finset.Icc 1 m, lam n) * g' u)
        (Ico (m : ℝ) ((m + 1 : ℕ) : ℝ)) := fun u hu => by
      dsimp [L]
      have hu2 : u < (m : ℝ) + 1 := by simpa [Nat.cast_add, Nat.cast_one] using hu.2
      rw [(Nat.floor_eq_iff (le_trans (Nat.cast_nonneg m) hu.1)).mpr ⟨hu.1, hu2⟩]
    refine ((hcg'.const_mul (∑ n ∈ Finset.Icc 1 m, lam n)).intervalIntegrable (m : ℝ) ((m + 1 : ℕ) : ℝ)).congr_ae ?_
    rw [Set.uIoc_of_le (by exact_mod_cast Nat.le_succ m), Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
    refine (Set.Countable.ae_notMem (Set.countable_singleton ((m + 1 : ℕ) : ℝ)) volume).mono fun u hne hu => ?_
    exact (heq ⟨hu.1.le, lt_of_le_of_ne hu.2 (by simpa using hne)⟩).symm
  have hL_int_nat : ∀ n : ℕ, IntervalIntegrable (fun u : ℝ => L u * g' u) volume (0 : ℝ) (n : ℝ) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => exact ih.trans (hL_step_int n)
  have hL_sum : ∫ u in (0 : ℝ)..(H : ℝ), L u * g' u =
      L (H : ℝ) * g (H : ℝ) - ∑ n ∈ Finset.Icc 1 H, lam n * g (n : ℝ) := by
    have hsplit : ∀ K : ℕ, ∫ u in (0 : ℝ)..(K : ℝ), L u * g' u =
        ∑ k ∈ Finset.range K, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), L u * g' u := fun K => by
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ← ih]
        exact (intervalIntegral.integral_add_adjacent_intervals (hL_int_nat K) (hL_step_int K)).symm
    have hstep : ∀ k : ℕ, ∫ u in (k : ℝ)..((k + 1 : ℕ) : ℝ), L u * g' u =
        (∑ n ∈ Finset.Icc 1 k, lam n) * (g ((k + 1 : ℕ) : ℝ) - g (k : ℝ)) := fun k => by
      have hae : (fun u : ℝ => L u * g' u) =ᵐ[volume.restrict (Ioc (k : ℝ) ((k + 1 : ℕ) : ℝ))]
          fun u : ℝ => (∑ n ∈ Finset.Icc 1 k, lam n) * g' u := by
        rw [Filter.EventuallyEq, MeasureTheory.ae_restrict_iff' measurableSet_Ioc]
        refine (Set.Countable.ae_notMem (Set.countable_singleton ((k + 1 : ℕ) : ℝ)) volume).mono fun u hne hu => ?_
        dsimp [L]
        have hu2 : u < (k : ℝ) + 1 := by
          have := lt_of_le_of_ne hu.2 (by simpa using hne)
          simpa [Nat.cast_add, Nat.cast_one] using this
        rw [(Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) hu.1.le)).mpr ⟨hu.1.le, hu2⟩]
      rw [intervalIntegral.integral_of_le (by exact_mod_cast Nat.le_succ k),
        MeasureTheory.integral_congr_ae hae,
        ← intervalIntegral.integral_of_le (by exact_mod_cast Nat.le_succ k),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hder u) (hcg'.intervalIntegrable _ _)]
    rw [hsplit H, Finset.sum_congr rfl fun k _ => hstep k]
    induction H with
    | zero => simp [L]
    | succ H ih =>
      rw [Finset.sum_range_succ, ih]
      have hL1 : L (H : ℝ) = ∑ n ∈ Finset.Icc 1 H, lam n := by simp [L]
      have hL2 : L ((H + 1 : ℕ) : ℝ) = ∑ n ∈ Finset.Icc 1 (H + 1), lam n := by
        dsimp [L]; rw [Nat.floor_natCast]
      have hIcc : Finset.Icc 1 (H + 1) = insert (H + 1) (Finset.Icc 1 H) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hsum_succ : ∑ n ∈ Finset.Icc 1 (H + 1), lam n = lam (H + 1) + ∑ n ∈ Finset.Icc 1 H, lam n := by
        rw [hIcc, Finset.sum_insert (by simp)]
      have hsum_g : ∑ n ∈ Finset.Icc 1 (H + 1), lam n * g (n : ℝ) =
          lam (H + 1) * g ((H + 1 : ℕ) : ℝ) + ∑ n ∈ Finset.Icc 1 H, lam n * g (n : ℝ) := by
        rw [hIcc, Finset.sum_insert (by simp)]
      rw [hL1, hL2, hsum_succ, hsum_g]; ring
  have hE_int : ∫ u in (0 : ℝ)..(H : ℝ), E u * g' u =
      (∫ u in (0 : ℝ)..(H : ℝ), L u * g' u) - c * ∫ u in (0 : ℝ)..(H : ℝ), u * g' u := by
    have hc_int : IntervalIntegrable (fun u : ℝ => (c * u) * g' u) volume (0 : ℝ) (H : ℝ) :=
      ((continuous_const.mul continuous_id).mul hcg').intervalIntegrable _ _
    rw [show (fun u : ℝ => E u * g' u) = fun u => L u * g' u - (c * u) * g' u by ext u; dsimp [E, L]; ring,
      intervalIntegral.integral_sub (hL_int_nat H) hc_int]
    congr 1; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by ring
  have hibp : ∫ u in (0 : ℝ)..(H : ℝ), u * g' u = (H : ℝ) * g (H : ℝ) - ∫ u in (0 : ℝ)..(H : ℝ), g u := by
    have hi_a : IntervalIntegrable (fun u : ℝ => g u) volume (0 : ℝ) (H : ℝ) := hcg.intervalIntegrable _ _
    have hi_b : IntervalIntegrable (fun u : ℝ => u * g' u) volume (0 : ℝ) (H : ℝ) :=
      (continuous_id.mul hcg').intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun u : ℝ => u * g u)
      (f' := fun u : ℝ => g u + u * g' u)
      (fun u _ => ((hasDerivAt_id u).mul (hder u)).congr_deriv (by simp))
      ((hcg.add (continuous_id.mul hcg')).intervalIntegrable 0 (H : ℝ))
    rw [intervalIntegral.integral_add hi_a hi_b] at hftc
    simp only [zero_mul, sub_zero] at hftc; linarith
  dsimp [E]; rw [hE_int, hL_sum, hibp]; ring

/-! ### 4. Quadratic Hankel Asymptotic, Dynamic Countermodel & `V_μ` Reduction -/

/-- Quadratic Hankel form `V_λ(X) = ∑_{1 ≤ a, d ≤ H} λ(a) λ(d) S_∞(ad / X)` with `H = ⌊√(b_* X)⌋₊`. -/
noncomputable def VQuad (lam : ℕ → ℝ) (X : ℝ) : ℝ :=
  let H := ⌊√(bStarInf * X)⌋₊
  ∑ a ∈ Finset.Icc 1 H, ∑ d ∈ Finset.Icc 1 H, lam a * lam d * SInf ((a : ℝ) * (d : ℝ) / X)

private theorem hankel_main_truncation {M0 X : ℝ} (hM0 : 0 ≤ M0) (hX0 : 0 < X)
    (hc0 : Continuous SInf) (hbd0 : ∀ v : ℝ, |SInf v| ≤ M0) :
    |(∫ u in (0 : ℝ)..(⌊√(bStarInf * X)⌋₊ : ℝ), ∫ v in (0 : ℝ)..(⌊√(bStarInf * X)⌋₊ : ℝ), SInf (u * v / X)) -
      hankelLimit * X| ≤ 2 * √bStarInf * M0 * √X := by
  have hB_s : 0 < bStarInf := bStarInf_pos
  set R : ℝ := √(bStarInf * X)
  set H : ℕ := ⌊R⌋₊
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hH_le : (H : ℝ) ≤ R := Nat.floor_le hR0
  have hH_gt : R - 1 < (H : ℝ) := by linarith [Nat.lt_floor_add_one R]
  have hfull : ∫ u in (0 : ℝ)..R, ∫ v in (0 : ℝ)..R, SInf (u * v / X) = hankelLimit * X := by
    have hsqX : 0 < √X := Real.sqrt_pos.mpr hX0
    have hsqX2 : √X * √X = X := Real.mul_self_sqrt hX0.le
    have hsplit_R : R = √bStarInf * √X := Real.sqrt_mul hB_s.le X
    rw [hsplit_R]
    have hcv_v : ∀ u : ℝ, ∫ v in (0 : ℝ)..(√bStarInf * √X), SInf (u * v / X) =
        √X * ∫ y in (0 : ℝ)..√bStarInf, SInf ((u / √X) * y) := fun u => by
      have := intervalIntegral.integral_comp_mul_right (f := fun v => SInf (u * v / X)) (a := (0 : ℝ)) (b := √bStarInf) hsqX.ne'
      simp only [zero_mul, smul_eq_mul] at this
      have heq_f : ∀ y : ℝ, SInf (u * (y * √X) / X) = SInf ((u / √X) * y) := fun y => by
        congr 1
        calc u * (y * √X) / X = u * (y * √X) / (√X * √X) := by rw [hsqX2]
          _ = (u / √X) * y := by field_simp [hsqX.ne']
      simp_rw [heq_f] at this
      rw [this]; field_simp [hsqX.ne']
    simp_rw [hcv_v, intervalIntegral.integral_const_mul]
    have hcv_u := intervalIntegral.integral_comp_mul_right
      (f := fun u => ∫ y in (0 : ℝ)..√bStarInf, SInf ((u / √X) * y)) (a := (0 : ℝ)) (b := √bStarInf) hsqX.ne'
    simp only [zero_mul, smul_eq_mul] at hcv_u
    have heq_u : ∀ x : ℝ, (∫ y in (0 : ℝ)..√bStarInf, SInf ((x * √X / √X) * y)) =
        ∫ y in (0 : ℝ)..√bStarInf, SInf (x * y) := fun x => by
      congr 1; ext y; rw [mul_div_cancel_right₀ _ hsqX.ne']
    simp_rw [heq_u] at hcv_u
    rw [show (∫ u in (0 : ℝ)..(√bStarInf * √X), ∫ y in (0 : ℝ)..√bStarInf, SInf ((u / √X) * y)) =
        √X * ∫ x in (0 : ℝ)..√bStarInf, ∫ y in (0 : ℝ)..√bStarInf, SInf (x * y) by
      rw [hcv_u]; field_simp [hsqX.ne'], hankel_double_integral_SInf]
    rw [← mul_assoc, hsqX2]; ring
  have hcont_seg : ∀ a b : ℝ, a ≤ b → Continuous (fun u : ℝ => ∫ v in a..b, SInf (u * v / X)) := fun a b hab => by
    simp_rw [intervalIntegral.integral_of_le hab]
    exact continuous_of_dominated (bound := fun _ => M0)
      (fun u => (hc0.comp ((continuous_const.mul continuous_id).div_const X)).aestronglyMeasurable)
      (fun u => Filter.Eventually.of_forall fun v => by simpa [Real.norm_eq_abs] using hbd0 _)
      (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
      (Filter.Eventually.of_forall fun v => hc0.comp ((continuous_id.mul continuous_const).div_const X))
  have hdiff : (∫ u in (0 : ℝ)..R, ∫ v in (0 : ℝ)..R, SInf (u * v / X)) -
      (∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ), SInf (u * v / X)) =
      (∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (H : ℝ)..R, SInf (u * v / X)) +
      (∫ u in (H : ℝ)..R, ∫ v in (0 : ℝ)..R, SInf (u * v / X)) := by
    have hS_ii : ∀ a b c : ℝ, IntervalIntegrable (fun v : ℝ => SInf (a * v / X)) volume b c := fun a b c =>
      (hc0.comp ((continuous_const.mul continuous_id).div_const X)).intervalIntegrable _ _
    have h1 := (intervalIntegral.integral_add_adjacent_intervals
      ((hcont_seg 0 R hR0).intervalIntegrable (μ := volume) 0 (H : ℝ))
      ((hcont_seg 0 R hR0).intervalIntegrable (μ := volume) (H : ℝ) R)).symm
    rw [h1]
    have h2 : (∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..R, SInf (u * v / X)) -
        (∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ), SInf (u * v / X)) =
        ∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (H : ℝ)..R, SInf (u * v / X) := by
      rw [← intervalIntegral.integral_sub
        ((hcont_seg 0 R hR0).intervalIntegrable (μ := volume) 0 (H : ℝ))
        ((hcont_seg 0 (H : ℝ) (Nat.cast_nonneg H)).intervalIntegrable (μ := volume) 0 (H : ℝ))]
      exact intervalIntegral.integral_congr fun u _ => by
        have := (intervalIntegral.integral_add_adjacent_intervals (hS_ii u 0 (H : ℝ)) (hS_ii u (H : ℝ) R)).symm
        linarith
    linarith
  rw [← hfull, abs_sub_comm, hdiff]
  have hstrip1 : |∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (H : ℝ)..R, SInf (u * v / X)| ≤ (H : ℝ) * ((R - (H : ℝ)) * M0) := by
    calc _ ≤ ∫ u in (0 : ℝ)..(H : ℝ), |∫ v in (H : ℝ)..R, SInf (u * v / X)| :=
            intervalIntegral.abs_integral_le_integral_abs (Nat.cast_nonneg H)
      _ ≤ ∫ _u in (0 : ℝ)..(H : ℝ), (R - (H : ℝ)) * M0 :=
            intervalIntegral.integral_mono_on (Nat.cast_nonneg H)
              ((hcont_seg (H : ℝ) R hH_le).abs.intervalIntegrable _ _)
              intervalIntegrable_const fun u _ => by
                calc |∫ v in (H : ℝ)..R, SInf (u * v / X)|
                    ≤ ∫ v in (H : ℝ)..R, |SInf (u * v / X)| := intervalIntegral.abs_integral_le_integral_abs hH_le
                  _ ≤ ∫ _v in (H : ℝ)..R, M0 := intervalIntegral.integral_mono_on hH_le
                      ((hc0.comp ((continuous_const.mul continuous_id).div_const X)).abs.intervalIntegrable _ _)
                      intervalIntegrable_const fun v _ => hbd0 _
                  _ = (R - (H : ℝ)) * M0 := by rw [intervalIntegral.integral_const, smul_eq_mul]
      _ = (H : ℝ) * ((R - (H : ℝ)) * M0) := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  have hstrip2 : |∫ u in (H : ℝ)..R, ∫ v in (0 : ℝ)..R, SInf (u * v / X)| ≤ (R - (H : ℝ)) * (R * M0) := by
    calc _ ≤ ∫ u in (H : ℝ)..R, |∫ v in (0 : ℝ)..R, SInf (u * v / X)| :=
            intervalIntegral.abs_integral_le_integral_abs hH_le
      _ ≤ ∫ _u in (H : ℝ)..R, R * M0 :=
            intervalIntegral.integral_mono_on hH_le
              ((hcont_seg 0 R hR0).abs.intervalIntegrable _ _)
              intervalIntegrable_const fun u _ => by
                calc |∫ v in (0 : ℝ)..R, SInf (u * v / X)|
                    ≤ ∫ v in (0 : ℝ)..R, |SInf (u * v / X)| := intervalIntegral.abs_integral_le_integral_abs hR0
                  _ ≤ ∫ _v in (0 : ℝ)..R, M0 := intervalIntegral.integral_mono_on hR0
                      ((hc0.comp ((continuous_const.mul continuous_id).div_const X)).abs.intervalIntegrable _ _)
                      intervalIntegrable_const fun v _ => hbd0 _
                  _ = R * M0 := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      _ = (R - (H : ℝ)) * (R * M0) := by rw [intervalIntegral.integral_const, smul_eq_mul]
  have hRH1 : R - (H : ℝ) ≤ 1 := by linarith
  have hRH0 : 0 ≤ R - (H : ℝ) := by linarith
  have hR_eq : R = √bStarInf * √X := Real.sqrt_mul hB_s.le X
  calc _ ≤ (H : ℝ) * ((R - (H : ℝ)) * M0) + (R - (H : ℝ)) * (R * M0) := (abs_add_le _ _).trans (add_le_add hstrip1 hstrip2)
    _ ≤ R * (1 * M0) + 1 * (R * M0) :=
        add_le_add
          (mul_le_mul hH_le (mul_le_mul_of_nonneg_right hRH1 hM0) (mul_nonneg hRH0 hM0) hR0)
          (mul_le_mul_of_nonneg_right hRH1 (mul_nonneg hR0 hM0))
    _ = 2 * √bStarInf * M0 * √X := by rw [hR_eq]; ring

/-- **Revision 9, Items 4 & 8 — General Double Partial Summation Hankel Theorem:**
For any `λ : ℕ → ℝ`, `c : ℝ`, `D ≥ 0` with `|∑_{1≤n≤u} λ n - c u| ≤ D` for all `u ∈ [0, H]`,
`|V_λ(X) - c² · hankelLimit · X| ≤ C_S · (c² √X + |c| √X · D + D²)` for all `X ≥ 1`. -/
theorem general_hankel_double_summation :
    ∃ CS : ℝ, 0 < CS ∧ ∀ (lam : ℕ → ℝ) (c D X : ℝ), 0 ≤ D → 1 ≤ X →
      (∀ u : ℝ, 0 ≤ u → u ≤ (⌊√(bStarInf * X)⌋₊ : ℝ) →
        |(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, lam n) - c * u| ≤ D) →
      |VQuad lam X - c ^ 2 * hankelLimit * X| ≤
        CS * (c ^ 2 * √X + |c| * √X * D + D ^ 2) := by
  obtain ⟨hc0, hc1, hc2, hd01, hd12, M0, M1, M2, hM0, hM1, hM2, hbd0, hbd1, hbd2⟩ := SInf_C2_regularity
  have hB_s : 0 < bStarInf := bStarInf_pos
  have hR_b : 0 < √bStarInf := Real.sqrt_pos.mpr hB_s
  set CS : ℝ := max 1 (2 * √bStarInf * M0 + 2 * (√bStarInf * M0 + bStarInf * √bStarInf * M1 / 2) +
    (M0 + 3 * bStarInf * M1 + bStarInf ^ 2 * M2 / 4))
  refine ⟨CS, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun lam c D X hD hX hE_bd => ?_⟩
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  set H : ℕ := ⌊√(bStarInf * X)⌋₊
  have hH_le : (H : ℝ) ≤ √(bStarInf * X) := Nat.floor_le (Real.sqrt_nonneg _)
  have hH_gt : √(bStarInf * X) - 1 < (H : ℝ) := by linarith [Nat.lt_floor_add_one √(bStarInf * X)]
  have hH2_le : (H : ℝ) ^ 2 ≤ bStarInf * X := by
    calc (H : ℝ) ^ 2 ≤ (√(bStarInf * X)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg H) hH_le 2
      _ = bStarInf * X := Real.sq_sqrt (mul_pos hB_s hX0).le
  let E : ℝ → ℝ := fun u => (∑ n ∈ Finset.Icc 1 ⌊u⌋₊, lam n) - c * u
  have hE : ∀ u ∈ Icc (0 : ℝ) (H : ℝ), |E u| ≤ D := fun u hu => hE_bd u hu.1 hu.2
  have hE_meas : Measurable E :=
    ((measurable_of_countable (fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, lam n)).comp
      (Monotone.measurable (fun _ _ h => Nat.floor_mono h))).sub (measurable_const.mul measurable_id)
  have hE_int : IntegrableOn E (Ioc (0 : ℝ) (H : ℝ)) volume :=
    (integrableOn_const (C := D) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
      hE_meas.aestronglyMeasurable
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          simpa [Real.norm_eq_abs] using hE u ⟨hu.1.le, hu.2⟩)
  -- Helper: E(u) * F(u) is integrable on (0, H] for any continuous F
  have hEF_int : ∀ {F : ℝ → ℝ}, Continuous F →
      IntervalIntegrable (fun u : ℝ => E u * F u) volume (0 : ℝ) (H : ℝ) := fun {F} hF => by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg H)]
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hF.continuousOn (s := Icc (0 : ℝ) (H : ℝ))
    refine (integrableOn_const (C := D * max B 0) (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)).mono'
      (hE_meas.aestronglyMeasurable.mul hF.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hE u ⟨hu.1.le, hu.2⟩)
      ((by simpa [Real.norm_eq_abs] using hB u ⟨hu.1.le, hu.2⟩ : |F u| ≤ B).trans (le_max_left _ _))
      (abs_nonneg _) hD
  -- Helper: E(u) * E(v) * G(u, v) is integrable on (0, H] × (0, H] for any continuous G
  have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) (H : ℝ))) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hmem_prod : ∀ᵐ p : ℝ × ℝ ∂((volume.restrict (Ioc (0 : ℝ) (H : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) (H : ℝ)))),
      p.1 ∈ Ioc (0 : ℝ) (H : ℝ) ∧ p.2 ∈ Ioc (0 : ℝ) (H : ℝ) := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)
  have hEEG_int : ∀ {G : ℝ × ℝ → ℝ}, Continuous G →
      Integrable (fun p : ℝ × ℝ => E p.1 * E p.2 * G p)
        ((volume.restrict (Ioc (0 : ℝ) (H : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) (H : ℝ)))) := fun {G} hG => by
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      hG.continuousOn (s := Icc (0 : ℝ) (H : ℝ) ×ˢ Icc (0 : ℝ) (H : ℝ))
    have hfin : Integrable (fun _ : ℝ × ℝ => D ^ 2 * max B 0)
        ((volume.restrict (Ioc (0 : ℝ) (H : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) (H : ℝ)))) :=
      integrable_const _
    refine hfin.mono' (((hE_meas.comp measurable_fst).mul (hE_meas.comp measurable_snd)).aestronglyMeasurable.mul
      hG.aestronglyMeasurable) ?_
    filter_upwards [hmem_prod] with p ⟨h1, h2⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    have hG_bd : |G p| ≤ max B 0 :=
      (by simpa [Real.norm_eq_abs] using hB p ⟨⟨h1.1.le, h1.2⟩, ⟨h2.1.le, h2.2⟩⟩ : |G p| ≤ B).trans (le_max_left _ _)
    have hEE : |E p.1| * |E p.2| ≤ D ^ 2 := by
      rw [sq]; exact mul_le_mul (hE p.1 ⟨h1.1.le, h1.2⟩) (hE p.2 ⟨h2.1.le, h2.2⟩) (abs_nonneg _) hD
    exact mul_le_mul hEE hG_bd (abs_nonneg _) (sq_nonneg D)
  -- Helper: E(v) * G(u, v) is integrable on (0, H] × (0, H] for any continuous G
  have hEG_int : ∀ {G : ℝ × ℝ → ℝ}, Continuous G →
      Integrable (fun p : ℝ × ℝ => E p.2 * G p)
        ((volume.restrict (Ioc (0 : ℝ) (H : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) (H : ℝ)))) := fun {G} hG => by
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      hG.continuousOn (s := Icc (0 : ℝ) (H : ℝ) ×ˢ Icc (0 : ℝ) (H : ℝ))
    have hfin : Integrable (fun _ : ℝ × ℝ => D * max B 0)
        ((volume.restrict (Ioc (0 : ℝ) (H : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) (H : ℝ)))) :=
      integrable_const _
    refine hfin.mono' ((hE_meas.comp measurable_snd).aestronglyMeasurable.mul hG.aestronglyMeasurable) ?_
    filter_upwards [hmem_prod] with p ⟨h1, h2⟩
    rw [Real.norm_eq_abs, abs_mul]
    have hG_bd : |G p| ≤ max B 0 :=
      (by simpa [Real.norm_eq_abs] using hB p ⟨⟨h1.1.le, h1.2⟩, ⟨h2.1.le, h2.2⟩⟩ : |G p| ≤ B).trans (le_max_left _ _)
    exact mul_le_mul (hE p.2 ⟨h2.1.le, h2.2⟩) hG_bd (abs_nonneg _) hD
  -- First apply 1D Abel summation in a for each fixed d
  have hstep1 : ∀ d : ℕ, ∑ a ∈ Finset.Icc 1 H, lam a * SInf ((a : ℝ) * (d : ℝ) / X) =
      c * (∫ u in (0 : ℝ)..(H : ℝ), SInf (u * (d : ℝ) / X)) +
      E (H : ℝ) * SInf ((H : ℝ) * (d : ℝ) / X) -
      ∫ u in (0 : ℝ)..(H : ℝ), E u * ((d : ℝ) / X * SInf1 (u * (d : ℝ) / X)) := fun d =>
    abel_sum_eq_integral lam c H
      (g := fun u => SInf (u * (d : ℝ) / X))
      (g' := fun u => (d : ℝ) / X * SInf1 (u * (d : ℝ) / X))
      (fun u => by
        have hin : HasDerivAt (fun w : ℝ => w * (d : ℝ) / X) ((d : ℝ) / X) u := by
          simpa [mul_div_assoc] using (hasDerivAt_id u).mul_const ((d : ℝ) / X)
        exact ((hd01 (u * (d : ℝ) / X)).comp u hin).congr_deriv (by ring))
      (continuous_const.mul (hc1.comp ((continuous_id.mul continuous_const).div_const X)))
  have habel_S : ∀ u : ℝ, ∑ d ∈ Finset.Icc 1 H, lam d * SInf (u * (d : ℝ) / X) =
      c * (∫ v in (0 : ℝ)..(H : ℝ), SInf (u * v / X)) +
      E (H : ℝ) * SInf (u * (H : ℝ) / X) -
      ∫ v in (0 : ℝ)..(H : ℝ), E v * (u / X * SInf1 (u * v / X)) := fun u =>
    abel_sum_eq_integral lam c H
      (g := fun v => SInf (u * v / X))
      (g' := fun v => u / X * SInf1 (u * v / X))
      (fun v => by
        have hin : HasDerivAt (fun w : ℝ => u * w / X) (u / X) v := by
          simpa [mul_div_right_comm] using (hasDerivAt_id v).const_mul (u / X)
        exact ((hd01 (u * v / X)).comp v hin).congr_deriv (by ring))
      (continuous_const.mul (hc1.comp ((continuous_const.mul continuous_id).div_const X)))
  have habel_S1 : ∀ u : ℝ, ∑ d ∈ Finset.Icc 1 H, lam d * ((d : ℝ) / X * SInf1 (u * (d : ℝ) / X)) =
      c * (∫ v in (0 : ℝ)..(H : ℝ), v / X * SInf1 (u * v / X)) +
      E (H : ℝ) * ((H : ℝ) / X * SInf1 (u * (H : ℝ) / X)) -
      ∫ v in (0 : ℝ)..(H : ℝ), E v * (1 / X * SInf1 (u * v / X) + u * v / X ^ 2 * SInf2 (u * v / X)) := fun u =>
    abel_sum_eq_integral lam c H
      (g := fun v => v / X * SInf1 (u * v / X))
      (g' := fun v => 1 / X * SInf1 (u * v / X) + u * v / X ^ 2 * SInf2 (u * v / X))
      (fun v => by
        have h1 : HasDerivAt (fun w : ℝ => w / X) (1 / X) v := (hasDerivAt_id v).div_const X
        have hin : HasDerivAt (fun w : ℝ => u * w / X) (u / X) v := by
          simpa [mul_div_right_comm] using (hasDerivAt_id v).const_mul (u / X)
        have h2 : HasDerivAt (fun w : ℝ => SInf1 (u * w / X)) (u / X * SInf2 (u * v / X)) v := by
          have hc := HasDerivAt.comp v (hd12 (u * v / X)) hin
          exact hc.congr_deriv (by ring)
        exact (h1.mul h2).congr_deriv (by field_simp [hX0.ne']))
      ((continuous_const.mul (hc1.comp ((continuous_const.mul continuous_id).div_const X))).add
        (((continuous_const.mul continuous_id).div_const (X ^ 2)).mul
          (hc2.comp ((continuous_const.mul continuous_id).div_const X))))
  -- Exact expansion: VQuad = T_MM + 2 T_ME + T_EE
  have hV_eq : VQuad lam X =
      c ^ 2 * (∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ), SInf (u * v / X)) +
      2 * c * (E (H : ℝ) * (∫ u in (0 : ℝ)..(H : ℝ), SInf (u * (H : ℝ) / X)) -
        ∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ), E v * (u / X * SInf1 (u * v / X))) +
      (E (H : ℝ) ^ 2 * SInf ((H : ℝ) * (H : ℝ) / X) -
        2 * E (H : ℝ) * (∫ u in (0 : ℝ)..(H : ℝ), E u * ((H : ℝ) / X * SInf1 (u * (H : ℝ) / X))) +
        ∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ),
          E u * E v * (1 / X * SInf1 (u * v / X) + u * v / X ^ 2 * SInf2 (u * v / X))) := by
    have hV0 : VQuad lam X = ∑ d ∈ Finset.Icc 1 H, lam d * ∑ a ∈ Finset.Icc 1 H, lam a * SInf ((a : ℝ) * (d : ℝ) / X) := by
      unfold VQuad; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun d _ => by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [hV0, Finset.sum_congr rfl fun d _ => congrArg (lam d * ·) (hstep1 d)]
    have hsplit_sum :
        ∑ d ∈ Finset.Icc 1 H, lam d *
          (c * (∫ u in (0 : ℝ)..(H : ℝ), SInf (u * (d : ℝ) / X)) +
           E (H : ℝ) * SInf ((H : ℝ) * (d : ℝ) / X) -
           ∫ u in (0 : ℝ)..(H : ℝ), E u * ((d : ℝ) / X * SInf1 (u * (d : ℝ) / X))) =
        c * (∑ d ∈ Finset.Icc 1 H, lam d * ∫ u in (0 : ℝ)..(H : ℝ), SInf (u * (d : ℝ) / X)) +
        E (H : ℝ) * (∑ d ∈ Finset.Icc 1 H, lam d * SInf ((H : ℝ) * (d : ℝ) / X)) -
        (∑ d ∈ Finset.Icc 1 H, lam d * ∫ u in (0 : ℝ)..(H : ℝ), E u * ((d : ℝ) / X * SInf1 (u * (d : ℝ) / X))) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d _ => by ring
    rw [hsplit_sum]
    have hT1 : ∑ d ∈ Finset.Icc 1 H, lam d * ∫ u in (0 : ℝ)..(H : ℝ), SInf (u * (d : ℝ) / X) =
        c * (∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ), SInf (u * v / X)) +
        E (H : ℝ) * (∫ u in (0 : ℝ)..(H : ℝ), SInf (u * (H : ℝ) / X)) -
        ∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ), E v * (u / X * SInf1 (u * v / X)) := by
      calc _ = ∑ d ∈ Finset.Icc 1 H, ∫ u in (0 : ℝ)..(H : ℝ), lam d * SInf (u * (d : ℝ) / X) :=
              Finset.sum_congr rfl fun d _ => (intervalIntegral.integral_const_mul _ _).symm
        _ = ∫ u in (0 : ℝ)..(H : ℝ), ∑ d ∈ Finset.Icc 1 H, lam d * SInf (u * (d : ℝ) / X) :=
              (intervalIntegral.integral_finsetSum fun d _ =>
                ((hc0.comp ((continuous_id.mul continuous_const).div_const X)).const_mul _).intervalIntegrable _ _).symm
        _ = ∫ u in (0 : ℝ)..(H : ℝ),
              (c * (∫ v in (0 : ℝ)..(H : ℝ), SInf (u * v / X)) +
               E (H : ℝ) * SInf (u * (H : ℝ) / X) -
               ∫ v in (0 : ℝ)..(H : ℝ), E v * (u / X * SInf1 (u * v / X))) :=
              intervalIntegral.integral_congr fun u _ => habel_S u
        _ = _ := by
              have hci1 : IntervalIntegrable (fun u : ℝ => ∫ v in (0 : ℝ)..(H : ℝ), SInf (u * v / X)) volume 0 (H : ℝ) := by
                have hc : Continuous (fun u : ℝ => ∫ v in (0 : ℝ)..(H : ℝ), SInf (u * v / X)) := by
                  simp_rw [intervalIntegral.integral_of_le (Nat.cast_nonneg H)]
                  refine continuous_of_dominated
                    (bound := fun _ => M0)
                    (fun u => (hc0.comp ((continuous_const.mul continuous_id).div_const X)).aestronglyMeasurable)
                    (fun u => Filter.Eventually.of_forall fun v => by simpa [Real.norm_eq_abs] using hbd0 _)
                    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
                    (Filter.Eventually.of_forall fun v => hc0.comp ((continuous_id.mul continuous_const).div_const X))
                exact hc.intervalIntegrable _ _
              have hci2 : IntervalIntegrable (fun u : ℝ => SInf (u * (H : ℝ) / X)) volume 0 (H : ℝ) :=
                (hc0.comp ((continuous_id.mul continuous_const).div_const X)).intervalIntegrable _ _
              have hci3 : IntervalIntegrable (fun u : ℝ => ∫ v in (0 : ℝ)..(H : ℝ), E v * (u / X * SInf1 (u * v / X))) volume 0 (H : ℝ) := by
                rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg H)]
                simp_rw [intervalIntegral.integral_of_le (Nat.cast_nonneg H)]
                exact (hEG_int (G := fun p => p.1 / X * SInf1 (p.1 * p.2 / X))
                  ((continuous_fst.div_const X).mul (hc1.comp ((continuous_fst.mul continuous_snd).div_const X)))).integral_prod_left
              rw [intervalIntegral.integral_sub ((hci1.const_mul c).add (hci2.const_mul (E (H : ℝ)))) hci3,
                intervalIntegral.integral_add (hci1.const_mul c) (hci2.const_mul (E (H : ℝ))),
                intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hT2 : ∑ d ∈ Finset.Icc 1 H, lam d * SInf ((H : ℝ) * (d : ℝ) / X) =
        c * (∫ u in (0 : ℝ)..(H : ℝ), SInf (u * (H : ℝ) / X)) +
        E (H : ℝ) * SInf ((H : ℝ) * (H : ℝ) / X) -
        ∫ u in (0 : ℝ)..(H : ℝ), E u * ((H : ℝ) / X * SInf1 (u * (H : ℝ) / X)) := by
      rw [habel_S (H : ℝ)]; congr 1; congr 1
      · congr 1; exact intervalIntegral.integral_congr fun u _ => by ring_nf
      · exact intervalIntegral.integral_congr fun u _ => by ring_nf
    have hT3 : ∑ d ∈ Finset.Icc 1 H, lam d * ∫ u in (0 : ℝ)..(H : ℝ), E u * ((d : ℝ) / X * SInf1 (u * (d : ℝ) / X)) =
        c * (∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ), E v * (u / X * SInf1 (u * v / X))) +
        E (H : ℝ) * (∫ u in (0 : ℝ)..(H : ℝ), E u * ((H : ℝ) / X * SInf1 (u * (H : ℝ) / X))) -
        ∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ),
          E u * E v * (1 / X * SInf1 (u * v / X) + u * v / X ^ 2 * SInf2 (u * v / X)) := by
      have hint_d : ∀ d : ℕ, IntervalIntegrable
          (fun u : ℝ => E u * (lam d * ((d : ℝ) / X * SInf1 (u * (d : ℝ) / X)))) volume 0 (H : ℝ) := fun d =>
        hEF_int (F := fun u => lam d * ((d : ℝ) / X * SInf1 (u * (d : ℝ) / X)))
          (continuous_const.mul (continuous_const.mul (hc1.comp ((continuous_id.mul continuous_const).div_const X))))
      calc _ = ∑ d ∈ Finset.Icc 1 H, ∫ u in (0 : ℝ)..(H : ℝ), E u * (lam d * ((d : ℝ) / X * SInf1 (u * (d : ℝ) / X))) :=
              Finset.sum_congr rfl fun d _ => by
                rw [← intervalIntegral.integral_const_mul]
                exact intervalIntegral.integral_congr fun u _ => by ring
        _ = ∫ u in (0 : ℝ)..(H : ℝ), E u * ∑ d ∈ Finset.Icc 1 H, lam d * ((d : ℝ) / X * SInf1 (u * (d : ℝ) / X)) := by
              rw [← intervalIntegral.integral_finsetSum (fun d _ => hint_d d)]
              exact intervalIntegral.integral_congr fun u _ => by rw [Finset.mul_sum]
        _ = ∫ u in (0 : ℝ)..(H : ℝ),
              (c * (E u * ∫ v in (0 : ℝ)..(H : ℝ), v / X * SInf1 (u * v / X)) +
               E (H : ℝ) * (E u * ((H : ℝ) / X * SInf1 (u * (H : ℝ) / X))) -
               ∫ v in (0 : ℝ)..(H : ℝ), E u * E v * (1 / X * SInf1 (u * v / X) + u * v / X ^ 2 * SInf2 (u * v / X))) :=
              intervalIntegral.integral_congr fun u _ => by
                rw [habel_S1 u, show E u * _ = c * (E u * ∫ v in (0 : ℝ)..(H : ℝ), v / X * SInf1 (u * v / X)) +
                  E (H : ℝ) * (E u * ((H : ℝ) / X * SInf1 (u * (H : ℝ) / X))) -
                  E u * ∫ v in (0 : ℝ)..(H : ℝ), E v * (1 / X * SInf1 (u * v / X) + u * v / X ^ 2 * SInf2 (u * v / X)) by ring]
                congr 1; rw [← intervalIntegral.integral_const_mul]
                exact intervalIntegral.integral_congr fun v _ => by ring
        _ = _ := by
              have hci1 : IntervalIntegrable (fun u : ℝ => E u * ∫ v in (0 : ℝ)..(H : ℝ), v / X * SInf1 (u * v / X)) volume 0 (H : ℝ) := by
                refine hEF_int ?_
                simp_rw [intervalIntegral.integral_of_le (Nat.cast_nonneg H)]
                exact continuous_of_dominated (bound := fun _ => (H : ℝ) / X * M1)
                  (fun u => ((continuous_id.div_const X).mul (hc1.comp ((continuous_const.mul continuous_id).div_const X))).aestronglyMeasurable)
                  (fun u => by
                    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
                    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (div_nonneg hv.1.le hX0.le)]
                    exact mul_le_mul (div_le_div_of_nonneg_right hv.2 hX0.le) (hbd1 _) (abs_nonneg _) (div_nonneg (Nat.cast_nonneg H) hX0.le))
                  (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
                  (Filter.Eventually.of_forall fun v => continuous_const.mul (hc1.comp ((continuous_id.mul continuous_const).div_const X)))
              have hci2 : IntervalIntegrable (fun u : ℝ => E u * ((H : ℝ) / X * SInf1 (u * (H : ℝ) / X))) volume 0 (H : ℝ) :=
                hEF_int (continuous_const.mul (hc1.comp ((continuous_id.mul continuous_const).div_const X)))
              have hci3 : IntervalIntegrable (fun u : ℝ => ∫ v in (0 : ℝ)..(H : ℝ),
                  E u * E v * (1 / X * SInf1 (u * v / X) + u * v / X ^ 2 * SInf2 (u * v / X))) volume 0 (H : ℝ) := by
                rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg H)]
                simp_rw [intervalIntegral.integral_of_le (Nat.cast_nonneg H)]
                exact (hEEG_int (G := fun p => 1 / X * SInf1 (p.1 * p.2 / X) + p.1 * p.2 / X ^ 2 * SInf2 (p.1 * p.2 / X))
                  ((continuous_const.mul (hc1.comp ((continuous_fst.mul continuous_snd).div_const X))).add
                    (((continuous_fst.mul continuous_snd).div_const (X ^ 2)).mul
                      (hc2.comp ((continuous_fst.mul continuous_snd).div_const X))))).integral_prod_left
              have hswap : (∫ u in (0 : ℝ)..(H : ℝ), E u * ∫ v in (0 : ℝ)..(H : ℝ), v / X * SInf1 (u * v / X)) =
                  ∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ), E v * (u / X * SInf1 (u * v / X)) := by
                simp_rw [intervalIntegral.integral_of_le (Nat.cast_nonneg H)]
                rw [show (∫ u in Ioc (0 : ℝ) (H : ℝ), E u * ∫ v in Ioc (0 : ℝ) (H : ℝ), v / X * SInf1 (u * v / X)) =
                    ∫ u in Ioc (0 : ℝ) (H : ℝ), ∫ v in Ioc (0 : ℝ) (H : ℝ), E u * (v / X * SInf1 (u * v / X)) from
                  setIntegral_congr_fun measurableSet_Ioc fun u _ => (integral_const_mul _ _).symm]
                have hsw := (hEG_int (G := fun p => p.1 / X * SInf1 (p.2 * p.1 / X))
                  ((continuous_fst.div_const X).mul (hc1.comp ((continuous_snd.mul continuous_fst).div_const X)))).swap
                have hsw' : Integrable (Function.uncurry fun u v : ℝ => E u * (v / X * SInf1 (u * v / X)))
                    ((volume.restrict (Ioc (0 : ℝ) (H : ℝ))).prod (volume.restrict (Ioc (0 : ℝ) (H : ℝ)))) :=
                  hsw.congr (Filter.Eventually.of_forall fun ⟨_, _⟩ => rfl)
                rw [MeasureTheory.integral_integral_swap hsw']
                exact setIntegral_congr_fun measurableSet_Ioc fun u _ =>
                  setIntegral_congr_fun measurableSet_Ioc fun v _ => by ring_nf
              rw [intervalIntegral.integral_sub ((hci1.const_mul c).add (hci2.const_mul (E (H : ℝ)))) hci3,
                intervalIntegral.integral_add (hci1.const_mul c) (hci2.const_mul (E (H : ℝ))),
                intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hswap]
    rw [hT1, hT2, hT3]; ring
  -- Bound main-term truncation: |∫_0^H ∫_0^H S(uv/X) du dv - hankelLimit * X| ≤ 2 √b_* M0 √X
  have hmain_err : |(∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ), SInf (u * v / X)) - hankelLimit * X| ≤
      2 * √bStarInf * M0 * √X :=
    hankel_main_truncation hM0 hX0 hc0 hbd0
  -- Bound the mixed term and pure error term
  have hH_eq_le : (H : ℝ) ≤ √bStarInf * √X := by rwa [← Real.sqrt_mul hB_s.le X]
  have hH3_le : (H : ℝ) ^ 3 / X ≤ bStarInf * √bStarInf * √X := by
    have h1 : (H : ℝ) ^ 3 ≤ (√bStarInf * √X) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg H) hH_eq_le 3
    have h2 : (√bStarInf * √X) ^ 3 = bStarInf * √bStarInf * (X * √X) := by
      have hb : (√bStarInf) ^ 2 = bStarInf := Real.sq_sqrt hB_s.le
      have hx : (√X) ^ 2 = X := Real.sq_sqrt hX0.le
      calc (√bStarInf * √X) ^ 3 = (√bStarInf) ^ 2 * √bStarInf * ((√X) ^ 2 * √X) := by ring
        _ = bStarInf * √bStarInf * (X * √X) := by rw [hb, hx]
    exact (div_le_iff₀ hX0).mpr (by linarith)
  have hmixed_err : |E (H : ℝ) * (∫ u in (0 : ℝ)..(H : ℝ), SInf (u * (H : ℝ) / X)) -
      ∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ), E v * (u / X * SInf1 (u * v / X))| ≤
      (√bStarInf * M0 + bStarInf * √bStarInf * M1 / 2) * √X * D := by
    have hb1 : |E (H : ℝ) * (∫ u in (0 : ℝ)..(H : ℝ), SInf (u * (H : ℝ) / X))| ≤ √bStarInf * M0 * √X * D := by
      rw [abs_mul]
      have hi : |∫ u in (0 : ℝ)..(H : ℝ), SInf (u * (H : ℝ) / X)| ≤ (H : ℝ) * M0 := by
        calc _ ≤ ∫ u in (0 : ℝ)..(H : ℝ), |SInf (u * (H : ℝ) / X)| := intervalIntegral.abs_integral_le_integral_abs (Nat.cast_nonneg H)
          _ ≤ ∫ _u in (0 : ℝ)..(H : ℝ), M0 := intervalIntegral.integral_mono_on (Nat.cast_nonneg H)
              ((hc0.comp ((continuous_id.mul continuous_const).div_const X)).abs.intervalIntegrable _ _)
              intervalIntegrable_const fun u _ => hbd0 _
          _ = (H : ℝ) * M0 := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      calc |E (H : ℝ)| * |∫ u in (0 : ℝ)..(H : ℝ), SInf (u * (H : ℝ) / X)|
          ≤ D * ((H : ℝ) * M0) := mul_le_mul (hE (H : ℝ) ⟨Nat.cast_nonneg H, le_rfl⟩) hi (abs_nonneg _) hD
        _ ≤ D * ((√bStarInf * √X) * M0) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hH_eq_le hM0) hD
        _ = √bStarInf * M0 * √X * D := by ring
    have hb2 : |∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ), E v * (u / X * SInf1 (u * v / X))| ≤
        bStarInf * √bStarInf * M1 / 2 * √X * D := by
      have hi_le : ∀ u ∈ Icc (0 : ℝ) (H : ℝ),
          |∫ v in (0 : ℝ)..(H : ℝ), E v * (u / X * SInf1 (u * v / X))| ≤ D * (H : ℝ) * M1 * (u / X) := fun u hu => by
        calc _ ≤ ∫ v in (0 : ℝ)..(H : ℝ), |E v * (u / X * SInf1 (u * v / X))| :=
                intervalIntegral.abs_integral_le_integral_abs (Nat.cast_nonneg H)
          _ ≤ ∫ _v in (0 : ℝ)..(H : ℝ), D * (u / X * M1) :=
                intervalIntegral.integral_mono_on (Nat.cast_nonneg H)
                  ((hEF_int (continuous_const.mul (hc1.comp ((continuous_const.mul continuous_id).div_const X)))).norm)
                  intervalIntegrable_const fun v hv => by
                    rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hu.1 hX0.le)]
                    exact mul_le_mul (hE v hv) (mul_le_mul_of_nonneg_left (hbd1 _) (div_nonneg hu.1 hX0.le))
                      (mul_nonneg (div_nonneg hu.1 hX0.le) (abs_nonneg _)) hD
          _ = D * (H : ℝ) * M1 * (u / X) := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
      have hint_u : IntervalIntegrable (fun u : ℝ => ∫ v in (0 : ℝ)..(H : ℝ), E v * (u / X * SInf1 (u * v / X))) volume 0 (H : ℝ) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg H)]
        simp_rw [intervalIntegral.integral_of_le (Nat.cast_nonneg H)]
        exact (hEG_int (G := fun p => p.1 / X * SInf1 (p.1 * p.2 / X))
          ((continuous_fst.div_const X).mul (hc1.comp ((continuous_fst.mul continuous_snd).div_const X)))).integral_prod_left
      calc _ ≤ ∫ u in (0 : ℝ)..(H : ℝ), |∫ v in (0 : ℝ)..(H : ℝ), E v * (u / X * SInf1 (u * v / X))| :=
              intervalIntegral.abs_integral_le_integral_abs (Nat.cast_nonneg H)
        _ ≤ ∫ u in (0 : ℝ)..(H : ℝ), D * (H : ℝ) * M1 * (u / X) :=
              intervalIntegral.integral_mono_on (Nat.cast_nonneg H) hint_u.norm
                ((continuous_const.mul (continuous_id.div_const X)).intervalIntegrable _ _) hi_le
        _ = D * (H : ℝ) * M1 * ((H : ℝ) ^ 2 / (2 * X)) := by
              rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div, integral_id]; ring
        _ = D * M1 / 2 * ((H : ℝ) ^ 3 / X) := by ring
        _ ≤ D * M1 / 2 * (bStarInf * √bStarInf * √X) :=
              mul_le_mul_of_nonneg_left hH3_le (by positivity)
        _ = bStarInf * √bStarInf * M1 / 2 * √X * D := by ring
    exact (abs_sub _ _).trans (by linarith)
  have hEE_err : |E (H : ℝ) ^ 2 * SInf ((H : ℝ) * (H : ℝ) / X) -
      2 * E (H : ℝ) * (∫ u in (0 : ℝ)..(H : ℝ), E u * ((H : ℝ) / X * SInf1 (u * (H : ℝ) / X))) +
      ∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ),
        E u * E v * (1 / X * SInf1 (u * v / X) + u * v / X ^ 2 * SInf2 (u * v / X))| ≤
      (M0 + 3 * bStarInf * M1 + bStarInf ^ 2 * M2 / 4) * D ^ 2 := by
    have hE_H : |E (H : ℝ)| ≤ D := hE (H : ℝ) ⟨Nat.cast_nonneg H, le_rfl⟩
    have hb1 : |E (H : ℝ) ^ 2 * SInf ((H : ℝ) * (H : ℝ) / X)| ≤ M0 * D ^ 2 := by
      rw [abs_mul, abs_pow]
      have := mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hE_H 2) (hbd0 ((H : ℝ) * (H : ℝ) / X)) (abs_nonneg _) (sq_nonneg D)
      linarith
    have hb2 : |2 * E (H : ℝ) * (∫ u in (0 : ℝ)..(H : ℝ), E u * ((H : ℝ) / X * SInf1 (u * (H : ℝ) / X)))| ≤
        2 * bStarInf * M1 * D ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hi : |∫ u in (0 : ℝ)..(H : ℝ), E u * ((H : ℝ) / X * SInf1 (u * (H : ℝ) / X))| ≤ D * (H : ℝ) ^ 2 / X * M1 := by
        calc _ ≤ ∫ u in (0 : ℝ)..(H : ℝ), |E u * ((H : ℝ) / X * SInf1 (u * (H : ℝ) / X))| :=
                intervalIntegral.abs_integral_le_integral_abs (Nat.cast_nonneg H)
          _ ≤ ∫ _u in (0 : ℝ)..(H : ℝ), D * ((H : ℝ) / X * M1) :=
                intervalIntegral.integral_mono_on (Nat.cast_nonneg H)
                  ((hEF_int (continuous_const.mul (hc1.comp ((continuous_id.mul continuous_const).div_const X)))).norm)
                  intervalIntegrable_const fun u hu => by
                    rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg H) hX0.le)]
                    exact mul_le_mul (hE u hu)
                      (mul_le_mul_of_nonneg_left (hbd1 _) (div_nonneg (Nat.cast_nonneg H) hX0.le))
                      (by positivity) hD
          _ = D * (H : ℝ) ^ 2 / X * M1 := by rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]; ring
      have hH2X : (H : ℝ) ^ 2 / X ≤ bStarInf := (div_le_iff₀ hX0).mpr hH2_le
      calc 2 * |E (H : ℝ)| * |∫ u in (0 : ℝ)..(H : ℝ), E u * ((H : ℝ) / X * SInf1 (u * (H : ℝ) / X))|
          ≤ 2 * D * (D * ((H : ℝ) ^ 2 / X) * M1) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hE_H (by norm_num)) (by convert hi using 1; ring) (abs_nonneg _) (by positivity)
        _ ≤ 2 * D * (D * bStarInf * M1) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hH2X hD) hM1) (by positivity)
        _ = 2 * bStarInf * M1 * D ^ 2 := by ring
    have hb3 : |∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ),
        E u * E v * (1 / X * SInf1 (u * v / X) + u * v / X ^ 2 * SInf2 (u * v / X))| ≤
        (bStarInf * M1 + bStarInf ^ 2 * M2 / 4) * D ^ 2 := by
      have hi_v : ∀ u ∈ Icc (0 : ℝ) (H : ℝ),
          |∫ v in (0 : ℝ)..(H : ℝ), E u * E v * (1 / X * SInf1 (u * v / X) + u * v / X ^ 2 * SInf2 (u * v / X))| ≤
          D ^ 2 * ((H : ℝ) / X * M1 + u * ((H : ℝ) ^ 2 / (2 * X ^ 2)) * M2) := fun u hu => by
        have hint_v0 : IntervalIntegrable
            (fun v : ℝ => E v * (1 / X * SInf1 (u * v / X) + u * v / X ^ 2 * SInf2 (u * v / X))) volume 0 (H : ℝ) :=
          hEF_int (F := fun v => 1 / X * SInf1 (u * v / X) + u * v / X ^ 2 * SInf2 (u * v / X))
            ((continuous_const.mul (hc1.comp ((continuous_const.mul continuous_id).div_const X))).add
              (((continuous_const.mul continuous_id).div_const (X ^ 2)).mul
                (hc2.comp ((continuous_const.mul continuous_id).div_const X))))
        have hint_v : IntervalIntegrable
            (fun v : ℝ => |E u * E v * (1 / X * SInf1 (u * v / X) + u * v / X ^ 2 * SInf2 (u * v / X))|) volume 0 (H : ℝ) :=
          (hint_v0.const_mul (E u)).congr (fun v _ => by ring) |>.norm
        have hi_rhs_a : IntervalIntegrable (fun _v : ℝ => 1 / X * M1) volume 0 (H : ℝ) := intervalIntegrable_const
        have hi_rhs_b : IntervalIntegrable (fun v : ℝ => u * v / X ^ 2 * M2) volume 0 (H : ℝ) :=
          (((continuous_const.mul continuous_id).div_const (X ^ 2)).mul continuous_const).intervalIntegrable _ _
        calc _ ≤ ∫ v in (0 : ℝ)..(H : ℝ), |E u * E v * (1 / X * SInf1 (u * v / X) + u * v / X ^ 2 * SInf2 (u * v / X))| :=
                intervalIntegral.abs_integral_le_integral_abs (Nat.cast_nonneg H)
          _ ≤ ∫ v in (0 : ℝ)..(H : ℝ), D ^ 2 * (1 / X * M1 + u * v / X ^ 2 * M2) :=
                intervalIntegral.integral_mono_on (Nat.cast_nonneg H) hint_v
                  ((continuous_const.mul (continuous_const.add (((continuous_const.mul continuous_id).div_const (X ^ 2)).mul continuous_const))).intervalIntegrable _ _)
                  fun v hv => by
                    rw [abs_mul, abs_mul]
                    have hEE : |E u| * |E v| ≤ D ^ 2 := by
                      rw [sq]; exact mul_le_mul (hE u hu) (hE v hv) (abs_nonneg _) hD
                    have hG : |1 / X * SInf1 (u * v / X) + u * v / X ^ 2 * SInf2 (u * v / X)| ≤
                        1 / X * M1 + u * v / X ^ 2 * M2 := by
                      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
                      · rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / X)]
                        exact mul_le_mul_of_nonneg_left (hbd1 _) (by positivity)
                      · rw [abs_mul, abs_of_nonneg (div_nonneg (mul_nonneg hu.1 hv.1) (sq_nonneg X))]
                        exact mul_le_mul_of_nonneg_left (hbd2 _) (div_nonneg (mul_nonneg hu.1 hv.1) (sq_nonneg X))
                    exact mul_le_mul hEE hG (abs_nonneg _) (sq_nonneg D)
          _ = D ^ 2 * ((H : ℝ) / X * M1 + u * ((H : ℝ) ^ 2 / (2 * X ^ 2)) * M2) := by
                rw [intervalIntegral.integral_const_mul,
                  intervalIntegral.integral_add hi_rhs_a hi_rhs_b,
                  intervalIntegral.integral_const, smul_eq_mul, sub_zero,
                  show (fun v : ℝ => u * v / X ^ 2 * M2) = fun v => (u * M2 / X ^ 2) * v by ext v; ring,
                  intervalIntegral.integral_const_mul, integral_id]
                ring
      have hint_u : IntervalIntegrable (fun u : ℝ => ∫ v in (0 : ℝ)..(H : ℝ),
          E u * E v * (1 / X * SInf1 (u * v / X) + u * v / X ^ 2 * SInf2 (u * v / X))) volume 0 (H : ℝ) := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg H)]
        simp_rw [intervalIntegral.integral_of_le (Nat.cast_nonneg H)]
        exact (hEEG_int (G := fun p => 1 / X * SInf1 (p.1 * p.2 / X) + p.1 * p.2 / X ^ 2 * SInf2 (p.1 * p.2 / X))
          ((continuous_const.mul (hc1.comp ((continuous_fst.mul continuous_snd).div_const X))).add
            (((continuous_fst.mul continuous_snd).div_const (X ^ 2)).mul
              (hc2.comp ((continuous_fst.mul continuous_snd).div_const X))))).integral_prod_left
      have hH2X : (H : ℝ) ^ 2 / X ≤ bStarInf := (div_le_iff₀ hX0).mpr hH2_le
      have hH4X : (H : ℝ) ^ 4 / X ^ 2 ≤ bStarInf ^ 2 := by
        rw [show (H : ℝ) ^ 4 / X ^ 2 = ((H : ℝ) ^ 2 / X) ^ 2 by ring]
        exact pow_le_pow_left₀ (by positivity) hH2X 2
      have hi_u_a : IntervalIntegrable (fun _u : ℝ => (H : ℝ) / X * M1) volume 0 (H : ℝ) := intervalIntegrable_const
      have hi_u_b : IntervalIntegrable (fun u : ℝ => u * ((H : ℝ) ^ 2 / (2 * X ^ 2)) * M2) volume 0 (H : ℝ) :=
        ((continuous_id.mul continuous_const).mul continuous_const).intervalIntegrable _ _
      calc _ ≤ ∫ u in (0 : ℝ)..(H : ℝ), |∫ v in (0 : ℝ)..(H : ℝ),
                E u * E v * (1 / X * SInf1 (u * v / X) + u * v / X ^ 2 * SInf2 (u * v / X))| :=
              intervalIntegral.abs_integral_le_integral_abs (Nat.cast_nonneg H)
        _ ≤ ∫ u in (0 : ℝ)..(H : ℝ), D ^ 2 * ((H : ℝ) / X * M1 + u * ((H : ℝ) ^ 2 / (2 * X ^ 2)) * M2) :=
              intervalIntegral.integral_mono_on (Nat.cast_nonneg H) hint_u.norm
                ((continuous_const.mul (continuous_const.add ((continuous_id.mul continuous_const).mul continuous_const))).intervalIntegrable _ _)
                hi_v
        _ = D ^ 2 * (((H : ℝ) ^ 2 / X) * M1 + ((H : ℝ) ^ 4 / X ^ 2) * (M2 / 4)) := by
              rw [intervalIntegral.integral_const_mul,
                intervalIntegral.integral_add hi_u_a hi_u_b,
                intervalIntegral.integral_const, smul_eq_mul, sub_zero,
                show (fun u : ℝ => u * ((H : ℝ) ^ 2 / (2 * X ^ 2)) * M2) =
                  fun u => ((H : ℝ) ^ 2 * M2 / (2 * X ^ 2)) * u by ext u; ring,
                intervalIntegral.integral_const_mul, integral_id]
              ring
        _ ≤ D ^ 2 * (bStarInf * M1 + bStarInf ^ 2 * (M2 / 4)) :=
              mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_right hH2X hM1)
                (mul_le_mul_of_nonneg_right hH4X (by positivity))) (sq_nonneg D)
        _ = (bStarInf * M1 + bStarInf ^ 2 * M2 / 4) * D ^ 2 := by ring
    calc _ ≤ |E (H : ℝ) ^ 2 * SInf ((H : ℝ) * (H : ℝ) / X)| +
            |2 * E (H : ℝ) * (∫ u in (0 : ℝ)..(H : ℝ), E u * ((H : ℝ) / X * SInf1 (u * (H : ℝ) / X)))| +
            |∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ),
              E u * E v * (1 / X * SInf1 (u * v / X) + u * v / X ^ 2 * SInf2 (u * v / X))| :=
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
      _ ≤ (M0 + 3 * bStarInf * M1 + bStarInf ^ 2 * M2 / 4) * D ^ 2 := by linarith
  rw [hV_eq]
  have hrewrite :
      c ^ 2 * (∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ), SInf (u * v / X)) +
      2 * c * (E (H : ℝ) * (∫ u in (0 : ℝ)..(H : ℝ), SInf (u * (H : ℝ) / X)) -
        ∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ), E v * (u / X * SInf1 (u * v / X))) +
      (E (H : ℝ) ^ 2 * SInf ((H : ℝ) * (H : ℝ) / X) -
        2 * E (H : ℝ) * (∫ u in (0 : ℝ)..(H : ℝ), E u * ((H : ℝ) / X * SInf1 (u * (H : ℝ) / X))) +
        ∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ),
          E u * E v * (1 / X * SInf1 (u * v / X) + u * v / X ^ 2 * SInf2 (u * v / X))) -
      c ^ 2 * hankelLimit * X =
      c ^ 2 * ((∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ), SInf (u * v / X)) - hankelLimit * X) +
      2 * c * (E (H : ℝ) * (∫ u in (0 : ℝ)..(H : ℝ), SInf (u * (H : ℝ) / X)) -
        ∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ), E v * (u / X * SInf1 (u * v / X))) +
      (E (H : ℝ) ^ 2 * SInf ((H : ℝ) * (H : ℝ) / X) -
        2 * E (H : ℝ) * (∫ u in (0 : ℝ)..(H : ℝ), E u * ((H : ℝ) / X * SInf1 (u * (H : ℝ) / X))) +
        ∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ),
          E u * E v * (1 / X * SInf1 (u * v / X) + u * v / X ^ 2 * SInf2 (u * v / X))) := by ring
  rw [hrewrite]
  have hCS1 : 2 * √bStarInf * M0 ≤ CS := by
    have : 0 ≤ 2 * (√bStarInf * M0 + bStarInf * √bStarInf * M1 / 2) := by positivity
    have : 0 ≤ M0 + 3 * bStarInf * M1 + bStarInf ^ 2 * M2 / 4 := by positivity
    exact (by linarith : _ ≤ _).trans (le_max_right _ _)
  have hCS2 : 2 * (√bStarInf * M0 + bStarInf * √bStarInf * M1 / 2) ≤ CS := by
    have : 0 ≤ 2 * √bStarInf * M0 := by positivity
    have : 0 ≤ M0 + 3 * bStarInf * M1 + bStarInf ^ 2 * M2 / 4 := by positivity
    exact (by linarith : _ ≤ _).trans (le_max_right _ _)
  have hCS3 : M0 + 3 * bStarInf * M1 + bStarInf ^ 2 * M2 / 4 ≤ CS := by
    have : 0 ≤ 2 * √bStarInf * M0 := by positivity
    have : 0 ≤ 2 * (√bStarInf * M0 + bStarInf * √bStarInf * M1 / 2) := by positivity
    exact (by linarith : _ ≤ _).trans (le_max_right _ _)
  have ht1 : |c ^ 2 * ((∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ), SInf (u * v / X)) - hankelLimit * X)| ≤
      2 * √bStarInf * M0 * (c ^ 2 * √X) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg c)]
    calc c ^ 2 * |(∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ), SInf (u * v / X)) - hankelLimit * X|
        ≤ c ^ 2 * (2 * √bStarInf * M0 * √X) := mul_le_mul_of_nonneg_left hmain_err (sq_nonneg c)
      _ = 2 * √bStarInf * M0 * (c ^ 2 * √X) := by ring
  have ht2 : |2 * c * (E (H : ℝ) * (∫ u in (0 : ℝ)..(H : ℝ), SInf (u * (H : ℝ) / X)) -
      ∫ u in (0 : ℝ)..(H : ℝ), ∫ v in (0 : ℝ)..(H : ℝ), E v * (u / X * SInf1 (u * v / X)))| ≤
      2 * (√bStarInf * M0 + bStarInf * √bStarInf * M1 / 2) * (|c| * √X * D) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := mul_le_mul_of_nonneg_left hmixed_err (by positivity : 0 ≤ 2 * |c|)
    linarith
  have hnn1 : 0 ≤ c ^ 2 * √X := by positivity
  have hnn2 : 0 ≤ |c| * √X * D := by positivity
  have hnn3 : 0 ≤ D ^ 2 := sq_nonneg D
  calc _ ≤ _ + _ + _ := (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ 2 * √bStarInf * M0 * (c ^ 2 * √X) +
        2 * (√bStarInf * M0 + bStarInf * √bStarInf * M1 / 2) * (|c| * √X * D) +
        (M0 + 3 * bStarInf * M1 + bStarInf ^ 2 * M2 / 4) * D ^ 2 := by linarith
    _ ≤ CS * (c ^ 2 * √X + |c| * √X * D + D ^ 2) := by nlinarith

/-- **Revision 9, Item 4 — Quantitative Hankel Theorem for `λ_P`:**
`V_P(X) = c_P² · (γ - ell/2) · X + O_S(c_P B_P X^{3/4} + B_P² X^{1/2} + c_P² X^{1/2})`. -/
theorem hankel_VP_asymptotic :
    ∃ KS : ℝ, 0 < KS ∧ ∀ (P : Finset ℕ), (∀ p ∈ P, Nat.Prime p) →
      ∀ X : ℝ, 1 ≤ X →
        |VQuad (fun n => (lambdaP P n : ℝ)) X - (cP P) ^ 2 * hankelLimit * X| ≤
          KS * (cP P * BP P * X ^ (3 / 4 : ℝ) + (BP P) ^ 2 * X ^ (1 / 2 : ℝ) + (cP P) ^ 2 * X ^ (1 / 2 : ℝ)) := by
  obtain ⟨CS, hCS, hgen⟩ := general_hankel_double_summation
  set b4 : ℝ := bStarInf ^ (1 / 4 : ℝ)
  have hb4_pos : 0 < b4 := Real.rpow_pos_of_pos bStarInf_pos _
  have hb2_pos : 0 < √bStarInf := Real.sqrt_pos.mpr bStarInf_pos
  set KS : ℝ := CS * max 1 (max (3 * b4) (9 * √bStarInf))
  refine ⟨KS, mul_pos hCS (lt_of_lt_of_le zero_lt_one (le_max_left _ _)), fun P hP X hX => ?_⟩
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX
  set H : ℕ := ⌊√(bStarInf * X)⌋₊
  set D : ℝ := 3 * BP P * b4 * X ^ (1 / 4 : ℝ)
  have hBP0 : 0 ≤ BP P := (BP_pos hP).le
  have hcP0 : 0 ≤ cP P := (cP_pos hP).le
  have hD0 : 0 ≤ D := by positivity
  have hE : ∀ u : ℝ, 0 ≤ u → u ≤ (H : ℝ) →
      |(∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (lambdaP P n : ℝ)) - cP P * u| ≤ D := fun u hu huH => by
    refine (lambdaP_sum_bound hP hu).trans ?_
    have hsq_u : √u ≤ b4 * X ^ (1 / 4 : ℝ) := by
      have hu_le : u ≤ √(bStarInf * X) := huH.trans (Nat.floor_le (Real.sqrt_nonneg _))
      calc √u ≤ √(√(bStarInf * X)) := Real.sqrt_le_sqrt hu_le
        _ = (bStarInf * X) ^ (1 / 4 : ℝ) := by
            rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul (mul_pos bStarInf_pos hX0).le]; norm_num
        _ = b4 * X ^ (1 / 4 : ℝ) := Real.mul_rpow bStarInf_pos.le hX0.le
    calc 3 * BP P * √u ≤ 3 * BP P * (b4 * X ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left hsq_u (by positivity)
      _ = D := by dsimp [D]; ring
  have hbd := hgen (fun n => (lambdaP P n : ℝ)) (cP P) D X hD0 hX hE
  refine hbd.trans ?_
  have hsqX : √X = X ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow X
  have hX34 : √X * X ^ (1 / 4 : ℝ) = X ^ (3 / 4 : ℝ) := by
    rw [hsqX, ← Real.rpow_add hX0]; norm_num
  have hX12 : (X ^ (1 / 4 : ℝ)) ^ 2 = X ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le]; norm_num
  rw [abs_of_nonneg hcP0]
  have hterm1 : cP P * √X * D = (3 * b4) * (cP P * BP P * X ^ (3 / 4 : ℝ)) := by
    dsimp [D]; rw [← hX34]; ring
  have hterm2 : D ^ 2 = (9 * √bStarInf) * ((BP P) ^ 2 * X ^ (1 / 2 : ℝ)) := by
    dsimp [D]
    have hb42 : b4 ^ 2 = √bStarInf := by
      dsimp [b4]; rw [← Real.rpow_natCast, ← Real.rpow_mul bStarInf_pos.le, Real.sqrt_eq_rpow]; norm_num
    calc (3 * BP P * b4 * X ^ (1 / 4 : ℝ)) ^ 2
        = 9 * b4 ^ 2 * ((BP P) ^ 2 * (X ^ (1 / 4 : ℝ)) ^ 2) := by ring
      _ = (9 * √bStarInf) * ((BP P) ^ 2 * X ^ (1 / 2 : ℝ)) := by rw [hb42, hX12]
  rw [hterm1, hterm2, hsqX]
  have hm1 : (1 : ℝ) ≤ max 1 (max (3 * b4) (9 * √bStarInf)) := le_max_left _ _
  have hm2 : 3 * b4 ≤ max 1 (max (3 * b4) (9 * √bStarInf)) := (le_max_left _ _).trans (le_max_right _ _)
  have hm3 : 9 * √bStarInf ≤ max 1 (max (3 * b4) (9 * √bStarInf)) := (le_max_right _ _).trans (le_max_right _ _)
  have hpos1 : 0 ≤ cP P * BP P * X ^ (3 / 4 : ℝ) := by positivity
  have hpos2 : 0 ≤ (BP P) ^ 2 * X ^ (1 / 2 : ℝ) := by positivity
  have hpos3 : 0 ≤ (cP P) ^ 2 * X ^ (1 / 2 : ℝ) := by positivity
  dsimp [KS]; rw [mul_assoc CS]
  refine mul_le_mul_of_nonneg_left ?_ hCS.le
  nlinarith

/-- **Revision 9, Item 5 — Dynamic Countermodel Lower Bound:**
With `P(X) = {p prime : p ≤ ⌊log log X⌋₊}`, `λ_{P(X)}(n) → μ(n)` pointwise, yet
`V_{P(X)}(X) ≥ c₀ · X / (log X)^{2 log 3}` for all sufficiently large `X`! -/
theorem hankel_VP_dyn_lower_bound :
    ∃ c₀ : ℝ, 0 < c₀ ∧ ∃ X₀ : ℝ, Real.exp 1 ≤ X₀ ∧
      ∀ X : ℝ, X₀ ≤ X →
        c₀ * X / (Real.log X) ^ (2 * Real.log 3) ≤ VQuad (fun n => (lambdaP (P_dyn X) n : ℝ)) X := by
  obtain ⟨KS, hKS, hasy⟩ := hankel_VP_asymptotic
  set c_main : ℝ := (6 / Real.pi ^ 2) ^ 2 * hankelLimit
  have hc_main : 0 < c_main := mul_pos (by positivity) hankelLimit_pos
  -- Choose exponent so (log X)^(A + 2 log 3) = o(X^(1/4))
  set A : ℝ := 2 * Real.log 6 + 2 * Real.log 3
  set A_lim : ℝ := A + 2 * Real.log 3
  have hA : 0 < A := by
    have : 0 < Real.log 6 := Real.log_pos (by norm_num)
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    linarith
  have hA_lim : 0 < A_lim := by
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    dsimp [A_lim]; linarith
  have hlim : Tendsto (fun X : ℝ => (Real.log X) ^ A_lim / X ^ (1 / 4 : ℝ)) atTop (nhds 0) := by
    have h1 := isLittleO_log_rpow_atTop (r := (1 / (4 * A_lim) : ℝ)) (by positivity)
    have h2 : Tendsto (fun X : ℝ => Real.log X / X ^ (1 / (4 * A_lim) : ℝ)) atTop (nhds 0) := h1.tendsto_div_nhds_zero
    have h3 : Tendsto (fun X : ℝ => (Real.log X / X ^ (1 / (4 * A_lim) : ℝ)) ^ A_lim) atTop (nhds ((0 : ℝ) ^ A_lim)) :=
      h2.rpow_const (Or.inr hA_lim.le)
    rw [Real.zero_rpow hA_lim.ne'] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with X hX
    have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hX
    have hlogX : 0 ≤ Real.log X := Real.log_nonneg ((Real.one_le_exp zero_le_one).trans hX)
    rw [Real.div_rpow hlogX (Real.rpow_nonneg hX0.le _), ← Real.rpow_mul hX0.le,
      show 1 / (4 * A_lim) * A_lim = 1 / 4 by field_simp [hA_lim.ne']]
  have hε_pos : 0 < c_main / (6 * KS) := by positivity
  obtain ⟨X1, hX1⟩ := (Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds hε_pos)))
  set X₀ : ℝ := max (Real.exp 1) X1
  refine ⟨c_main / 2, by positivity, X₀, le_max_left _ _, fun X hX => ?_⟩
  have hXe : Real.exp 1 ≤ X := (le_max_left _ _).trans hX
  have hX1_le : X1 ≤ X := (le_max_right _ _).trans hX
  have hX_ge1 : 1 ≤ X := (Real.one_le_exp zero_le_one).trans hXe
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX_ge1
  have hlogX : 1 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos 1) hXe; rwa [Real.log_exp] at this
  have hlog_pos : 0 < Real.log X := by linarith
  have hP := P_dyn_prime X
  have hc_lb := cP_dyn_lower hXe
  have hB_ub := BP_dyn_upper hXe
  have hc_ub : cP (P_dyn X) ≤ 1 := cP_le_one hP
  have hmain_lb : c_main * X / (Real.log X) ^ (2 * Real.log 3) ≤
      (cP (P_dyn X)) ^ 2 * hankelLimit * X := by
    have hsq := pow_le_pow_left₀ (by positivity) hc_lb 2
    rw [mul_pow, ← Real.rpow_natCast ((Real.log X) ^ (-Real.log 3)) 2,
      ← Real.rpow_mul hlog_pos.le,
      show -Real.log 3 * (2 : ℕ) = -(2 * Real.log 3) by push_cast; ring,
      Real.rpow_neg hlog_pos.le] at hsq
    calc c_main * X / (Real.log X) ^ (2 * Real.log 3)
        = (6 / Real.pi ^ 2) ^ 2 * ((Real.log X) ^ (2 * Real.log 3))⁻¹ * (hankelLimit * X) := by
          dsimp [c_main]; ring
      _ ≤ (cP (P_dyn X)) ^ 2 * (hankelLimit * X) :=
          mul_le_mul_of_nonneg_right hsq (mul_nonneg hankelLimit_pos.le hX0.le)
      _ = (cP (P_dyn X)) ^ 2 * hankelLimit * X := by ring
  have hratio_small : (Real.log X) ^ A_lim / X ^ (1 / 4 : ℝ) < c_main / (6 * KS) := hX1 X hX1_le
  have hX34_le : (Real.log X) ^ (Real.log 6) * X ^ (3 / 4 : ℝ) ≤
      (Real.log X) ^ A * X ^ (3 / 4 : ℝ) :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hlogX (by
      have : 0 < Real.log 6 := Real.log_pos (by norm_num)
      have : 0 < Real.log 3 := Real.log_pos (by norm_num)
      dsimp [A]; linarith)) (Real.rpow_nonneg hX0.le _)
  have hX12_le1 : ((Real.log X) ^ (Real.log 6)) ^ 2 * X ^ (1 / 2 : ℝ) ≤
      (Real.log X) ^ A * X ^ (3 / 4 : ℝ) := by
    have hpow6 : ((Real.log X) ^ (Real.log 6)) ^ 2 = (Real.log X) ^ (2 * Real.log 6) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]; congr 1; push_cast; ring
    rw [hpow6]
    exact mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le hlogX (by
        have : 0 < Real.log 3 := Real.log_pos (by norm_num); dsimp [A]; linarith))
      (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
      (Real.rpow_nonneg hX0.le _) (Real.rpow_nonneg hlog_pos.le _)
  have hX12_le2 : X ^ (1 / 2 : ℝ) ≤ (Real.log X) ^ A * X ^ (3 / 4 : ℝ) := by
    have h1 : (1 : ℝ) ≤ (Real.log X) ^ A := Real.one_le_rpow hlogX hA.le
    calc X ^ (1 / 2 : ℝ) = 1 * X ^ (1 / 2 : ℝ) := (one_mul _).symm
      _ ≤ (Real.log X) ^ A * X ^ (3 / 4 : ℝ) :=
          mul_le_mul h1 (Real.rpow_le_rpow_of_exponent_le hX_ge1 (by norm_num))
            (Real.rpow_nonneg hX0.le _) (Real.rpow_nonneg hlog_pos.le _)
  have hdom : (Real.log X) ^ A * X ^ (3 / 4 : ℝ) ≤
      c_main / (6 * KS) * X / (Real.log X) ^ (2 * Real.log 3) := by
    have hlt := (div_lt_iff₀ (Real.rpow_pos_of_pos hX0 (1 / 4 : ℝ))).mp hratio_small
    rw [le_div_iff₀ (Real.rpow_pos_of_pos hlog_pos (2 * Real.log 3))]
    have hXsplit : X ^ (3 / 4 : ℝ) * X ^ (1 / 4 : ℝ) = X := by
      rw [← Real.rpow_add hX0]; norm_num
    have hLsplit : (Real.log X) ^ A * (Real.log X) ^ (2 * Real.log 3) = (Real.log X) ^ A_lim := by
      rw [← Real.rpow_add hlog_pos]
    calc (Real.log X) ^ A * X ^ (3 / 4 : ℝ) * (Real.log X) ^ (2 * Real.log 3)
        = (Real.log X) ^ A_lim * X ^ (3 / 4 : ℝ) := by rw [← hLsplit]; ring
      _ ≤ (c_main / (6 * KS) * X ^ (1 / 4 : ℝ)) * X ^ (3 / 4 : ℝ) :=
          mul_le_mul_of_nonneg_right hlt.le (Real.rpow_nonneg hX0.le _)
      _ = c_main / (6 * KS) * X := by rw [mul_assoc, mul_comm (X ^ (1 / 4 : ℝ)), hXsplit]
  have herr := hasy (P_dyn X) hP X hX_ge1
  have hsum_err : KS * (cP (P_dyn X) * BP (P_dyn X) * X ^ (3 / 4 : ℝ) +
      (BP (P_dyn X)) ^ 2 * X ^ (1 / 2 : ℝ) + (cP (P_dyn X)) ^ 2 * X ^ (1 / 2 : ℝ)) ≤
      (c_main / 2) * X / (Real.log X) ^ (2 * Real.log 3) := by
    have hB0 : 0 ≤ BP (P_dyn X) := (BP_pos hP).le
    have hc0 : 0 ≤ cP (P_dyn X) := (cP_pos hP).le
    have ht1 : cP (P_dyn X) * BP (P_dyn X) * X ^ (3 / 4 : ℝ) ≤ (Real.log X) ^ A * X ^ (3 / 4 : ℝ) := by
      calc _ ≤ 1 * (Real.log X) ^ (Real.log 6) * X ^ (3 / 4 : ℝ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul hc_ub hB_ub hB0 zero_le_one) (Real.rpow_nonneg hX0.le _)
        _ = (Real.log X) ^ (Real.log 6) * X ^ (3 / 4 : ℝ) := by ring
        _ ≤ _ := hX34_le
    have ht2 : (BP (P_dyn X)) ^ 2 * X ^ (1 / 2 : ℝ) ≤ (Real.log X) ^ A * X ^ (3 / 4 : ℝ) :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hB0 hB_ub 2) (Real.rpow_nonneg hX0.le _)).trans hX12_le1
    have ht3 : (cP (P_dyn X)) ^ 2 * X ^ (1 / 2 : ℝ) ≤ (Real.log X) ^ A * X ^ (3 / 4 : ℝ) := by
      have : (cP (P_dyn X)) ^ 2 ≤ 1 := by nlinarith
      calc _ ≤ 1 * X ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right this (Real.rpow_nonneg hX0.le _)
        _ = X ^ (1 / 2 : ℝ) := one_mul _
        _ ≤ _ := hX12_le2
    calc KS * _ ≤ KS * (3 * ((Real.log X) ^ A * X ^ (3 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (by linarith) hKS.le
      _ ≤ KS * (3 * (c_main / (6 * KS) * X / (Real.log X) ^ (2 * Real.log 3))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdom (by norm_num)) hKS.le
      _ = (c_main / 2) * X / (Real.log X) ^ (2 * Real.log 3) := by field_simp [hKS.ne']; ring
  have hhalf : c_main * X / (Real.log X) ^ (2 * Real.log 3) -
      (c_main / 2) * X / (Real.log X) ^ (2 * Real.log 3) =
      (c_main / 2) * X / (Real.log X) ^ (2 * Real.log 3) := by ring
  linarith [(abs_le.mp herr).1]

/-- **No-Go Corollary for the Dynamic Countermodel:**
For every `0 < ε < 1/2` and every `C : ℝ`, there exists `X ≥ 1` with `V_{P(X)}(X) > C · X^{1/2 + ε}`. -/
theorem hankel_VP_dyn_not_sqrt_plus_eps {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) (C : ℝ) :
    ∃ X : ℝ, 1 ≤ X ∧ C * X ^ (1 / 2 + ε) < VQuad (fun n => (lambdaP (P_dyn X) n : ℝ)) X := by
  obtain ⟨c₀, hc₀, X₀, hX₀, hlb⟩ := hankel_VP_dyn_lower_bound
  set α : ℝ := 1 / 2 - ε
  have hα : 0 < α := by dsimp [α]; linarith
  set B : ℝ := 2 * Real.log 3
  have hB : 0 < B := by have := Real.log_pos (by norm_num : (1 : ℝ) < 3); dsimp [B]; linarith
  have hlim : Tendsto (fun X : ℝ => (Real.log X) ^ B / X ^ α) atTop (nhds 0) := by
    have h1 := isLittleO_log_rpow_atTop (r := α / B) (by positivity)
    have h3 : Tendsto (fun X : ℝ => (Real.log X / X ^ (α / B)) ^ B) atTop (nhds ((0 : ℝ) ^ B)) :=
      h1.tendsto_div_nhds_zero.rpow_const (Or.inr hB.le)
    rw [Real.zero_rpow hB.ne'] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop (Real.exp 1)] with X hX
    have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hX
    have hlogX : 0 ≤ Real.log X := Real.log_nonneg ((Real.one_le_exp zero_le_one).trans hX)
    rw [Real.div_rpow hlogX (Real.rpow_nonneg hX0.le _), ← Real.rpow_mul hX0.le,
      show α / B * B = α by field_simp [hB.ne']]
  set M : ℝ := max C 0 + 1
  have hM : 0 < M := by positivity
  obtain ⟨X1, hX1⟩ := Filter.eventually_atTop.mp (hlim.eventually (gt_mem_nhds (div_pos hc₀ hM)))
  set X : ℝ := max X₀ X1
  have hXe : Real.exp 1 ≤ X := hX₀.trans (le_max_left _ _)
  have hX_ge1 : 1 ≤ X := (Real.one_le_exp zero_le_one).trans hXe
  have hX0 : 0 < X := lt_of_lt_of_le zero_lt_one hX_ge1
  have hlog_pos : 0 < Real.log X := by
    have := Real.log_le_log (Real.exp_pos 1) hXe; rw [Real.log_exp] at this; linarith
  refine ⟨X, hX_ge1, ?_⟩
  have h1 := hlb X (le_max_left _ _)
  have h2 : (Real.log X) ^ B / X ^ α < c₀ / M := hX1 X (le_max_right _ _)
  have h3 : C * X ^ (1 / 2 + ε) < c₀ * X / (Real.log X) ^ B := by
    have hmul : M * (Real.log X) ^ B < c₀ * X ^ α := by
      have := (div_lt_div_iff₀ (Real.rpow_pos_of_pos hX0 α) hM).mp h2
      linarith
    have hCM : C < M := lt_of_le_of_lt (le_max_left C 0) (lt_add_one _)
    have hXsplit : X ^ (1 / 2 + ε) * X ^ α = X := by
      rw [← Real.rpow_add hX0, show (1 / 2 + ε) + α = 1 by dsimp [α]; ring, Real.rpow_one]
    calc C * X ^ (1 / 2 + ε)
        < M * X ^ (1 / 2 + ε) := mul_lt_mul_of_pos_right hCM (Real.rpow_pos_of_pos hX0 _)
      _ = (M * (Real.log X) ^ B * X ^ (1 / 2 + ε)) / (Real.log X) ^ B := by
          field_simp [(Real.rpow_pos_of_pos hlog_pos B).ne']
      _ < (c₀ * X ^ α * X ^ (1 / 2 + ε)) / (Real.log X) ^ B :=
          div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hmul (Real.rpow_pos_of_pos hX0 _))
            (Real.rpow_pos_of_pos hlog_pos B)
      _ = c₀ * X / (Real.log X) ^ B := by rw [mul_assoc, mul_comm (X ^ α), hXsplit]
  exact lt_of_lt_of_le h3 h1

/-- **Revision 9, Section 8 — Pure Fluctuation Reduction for the True Möbius Function:**
Because the mean density of `μ` is `c = 0`, `|V_μ(X)| ≤ C_S · (sup_{u ≤ H} |M(u)|)²` unconditionally
(without assuming any Mertens power bound!). -/
theorem hankel_Vmu_le_mertens_sq :
    ∃ CS : ℝ, 0 < CS ∧ ∀ (X D : ℝ), 0 ≤ D → 1 ≤ X →
      (∀ u : ℝ, 0 ≤ u → u ≤ (⌊√(bStarInf * X)⌋₊ : ℝ) →
        |∑ n ∈ Finset.Icc 1 ⌊u⌋₊, (ArithmeticFunction.moebius n : ℝ)| ≤ D) →
      |VQuad (fun n => (ArithmeticFunction.moebius n : ℝ)) X| ≤ CS * D ^ 2 := by
  obtain ⟨CS, hCS, hgen⟩ := general_hankel_double_summation
  exact ⟨CS, hCS, fun X D hD hX hM => by
    have := hgen (fun n => (ArithmeticFunction.moebius n : ℝ)) 0 D X hD hX
      (fun u hu huH => by simpa using hM u hu huH)
    simpa using this⟩

end GreenV9.HankelCounter
