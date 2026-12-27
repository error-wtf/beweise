import Mathlib

/-!
# Revision 11 — B10: Quantitative Prime-Torus Tensor Geometry (Mathlib-only)

Formalizes the core quantitative moment, orthogonality, directed-vanishing,
Markov-concentration, derivative-Lipschitz, and exceptional-phase counterexample
theorems of the PTATG prime-torus program (`GreenV11.B10`):

1. **Circle & finite prime-torus orthogonality (`circleAvg_exp_int`,
   `torusAvg_primeChar_orthogonality`):** exact Haar integration over
   `∏_{p ∈ P} S¹`, giving `δ_{n,m}` on `P`-smooth positive integers via unique
   factorization.
2. **Exact quadratic tensor energy (`exact_quadratic_tensor_energy`, B10.1):**
   `∫ |F_X(z)|² dz = ∑ (μ(n)² / n²) W(n/X)²`.
3. **Squarefree density identity & explicit error (`squarefree_indicator_eq_sum`,
   `squarefree_count_error_bound`):** `μ(n)² = ∑_{d² ∣ n} μ(d)` and
   `|Q(x) - x ∑_{d ≤ √x} μ(d)/d²| ≤ √x`.
4. **Directed vanishing (`directed_vanishing_pow`, B10.3; `re_im_sq_split`):**
   `∫ F_X(z)^j dz = 0` for `j ≥ 1` on `P`-smooth support `n ≥ 2`, plus
   `(Re z)² = (‖z‖² + Re(z²))/2` and `(Im z)² = (‖z‖² - Re(z²))/2`.
5. **Higher tensor moments (`higher_moment_eq_sum_conv_sq`, B10.4;
   `cauchy_schwarz_conv_bound`; `higher_moment_energy_bound`, B10.5 core):**
   `∫ |F_X|^{2k} dz = ∑_m |A_{X,k}(m)|² ≤ D_max * (∑_n |c_n|²)^k`.
6. **Quantitative Markov concentration (`markov_concentration_exponent`, B10.6):**
   choosing `k = ⌈A / ε⌉₊`, `δ = k ε` yields `X^{k - 2kε} X^{-k + δ} ≤ X^{-A}`
   for all `X ≥ 1`.
7. **Uniform scale-derivative bound (`deriv_FX_uniform_bound`):** exact `n`
   cancellation in `∂_X F_X(z)` giving `‖∂_X F_X(z)‖ ≤ card * M / X²`.
8. **Exceptional-phase counterexample (`counterexample_mu_char_star`,
   `counterexample_W_hat_i_ne_zero`, `counterexample_onesided_rotation`, B10.8):**
   shows `z_p* = -p^{iτ}` eliminates Möbius cancellation (`μ(n) χ_{z*}(n) = μ(n)² n^{iτ}`),
   `Ŵ(i) ≠ 0` for `a = log(5/4)/4`, and `Re(X_k^i c) = -r < 0` along
   `X_k = exp(π - θ + 2π k)`.

**Scope:** Zero `sorry`, zero extra axioms, zero dependence on `GreenV5..V10`,
`RH_A11`, or `grh-lean`. The pointwise bound at the arithmetic origin `z = 1`
(i.e. `(PT)`) remains strictly **OPEN**; this module does NOT claim a
standalone proof of `RiemannHypothesis`.
-/

namespace GreenV11.B10

open scoped BigOperators
open Complex Real Finset

/-! ### 1. Normalized Circle & Finite Prime-Torus Integration -/

/-- Normalized integral `(2π)⁻¹ ∫_0^{2π} f(θ) dθ`. -/
noncomputable def circleAvg (f : ℝ → ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ

/-- Iterated normalized Haar average over a finite list of prime coordinates. -/
noncomputable def torusAvg : List ℕ → ((ℕ → ℝ) → ℂ) → ℂ
  | [], f => f (fun _ => 0)
  | p :: ps, f =>
      circleAvg (fun θ => torusAvg ps (fun g => f (Function.update g p θ)))

/-- Multiplicative phase character `χ_θ(n) = ∏_{p ∈ P} exp(i v_p(n) θ_p)`. -/
noncomputable def primeChar (ps : List ℕ) (θ : ℕ → ℝ) (n : ℕ) : ℂ :=
  ∏ p ∈ ps.toFinset, Complex.exp (Complex.I * ((n.factorization p : ℤ) : ℂ) * (θ p : ℂ))

private theorem circleAvg_const (c : ℂ) : circleAvg (fun _ => c) = c := by
  have hpi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  rw [circleAvg, intervalIntegral.integral_const, sub_zero, Complex.real_smul,
      ← mul_assoc, inv_mul_cancel₀ hpi, one_mul]

private theorem circleAvg_const_mul (c : ℂ) (f : ℝ → ℂ) :
    circleAvg (fun θ => c * f θ) = c * circleAvg f := by
  simp only [circleAvg, intervalIntegral.integral_const_mul]
  ring

private theorem circleAvg_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, IntervalIntegrable (f i) MeasureTheory.volume 0 (2 * Real.pi)) :
    circleAvg (fun θ => ∑ i ∈ s, f i θ) = ∑ i ∈ s, circleAvg (f i) := by
  simp only [circleAvg, intervalIntegral.integral_finsetSum hf, Finset.mul_sum]

/-- Exact orthogonality of integer Fourier modes on the normalized circle. -/
theorem circleAvg_exp_int (k : ℤ) :
    circleAvg (fun θ => Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) =
      if k = 0 then 1 else 0 := by
  split_ifs with hk
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero]
    exact circleAvg_const 1
  · have hIk : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (k : ℂ) * (x : ℂ)) / (Complex.I * (k : ℂ)))
          (Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ))) θ := by
      intro θ _
      have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 θ := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun x : ℝ => Complex.I * (k : ℂ) * (x : ℂ)) (Complex.I * (k : ℂ)) θ := by
        simpa using h1.const_mul (Complex.I * (k : ℂ))
      have h3 := (Complex.hasDerivAt_exp _).comp θ h2
      simpa [mul_div_cancel_right₀ _ hIk] using h3.div_const (Complex.I * (k : ℂ))
    have hint : IntervalIntegrable (fun θ : ℝ => Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous _).intervalIntegrable _ _
    have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    have hexp_top : Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have : Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    simp only [circleAvg, hI, hexp_top, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      sub_self, mul_zero]

private theorem torusAvg_const_mul (ps : List ℕ) (c : ℂ) (f : (ℕ → ℝ) → ℂ) :
    torusAvg ps (fun θ => c * f θ) = c * torusAvg ps f := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
      simp only [torusAvg, ih, circleAvg_const_mul]

private theorem torusAvg_mode_prod (ps : List ℕ) (hnd : ps.Nodup) (a : ℕ → ℤ) :
    torusAvg ps (fun θ => ∏ p ∈ ps.toFinset, Complex.exp (Complex.I * (a p : ℂ) * (θ p : ℂ))) =
      if ∀ p ∈ ps, a p = 0 then 1 else 0 := by
  induction ps with
  | nil => simp [torusAvg]
  | cons p ps ih =>
      have hp_not : p ∉ ps := (List.nodup_cons.mp hnd).1
      have hnd' : ps.Nodup := (List.nodup_cons.mp hnd).2
      simp only [torusAvg]
      have hstep : ∀ x : ℝ,
          torusAvg ps (fun g =>
            ∏ q ∈ (p :: ps).toFinset,
              Complex.exp (Complex.I * (a q : ℂ) * (Function.update g p x q : ℂ))) =
          Complex.exp (Complex.I * (a p : ℂ) * (x : ℂ)) *
            (if ∀ q ∈ ps, a q = 0 then 1 else 0) := by
        intro x
        have hfun : (fun g : ℕ → ℝ =>
            ∏ q ∈ (p :: ps).toFinset,
              Complex.exp (Complex.I * (a q : ℂ) * (Function.update g p x q : ℂ))) =
          (fun g => Complex.exp (Complex.I * (a p : ℂ) * (x : ℂ)) *
            ∏ q ∈ ps.toFinset, Complex.exp (Complex.I * (a q : ℂ) * (g q : ℂ))) := by
          ext g
          rw [List.toFinset_cons, Finset.prod_insert (by simpa using hp_not),
              Function.update_self]
          congr 1
          refine Finset.prod_congr rfl fun q hq => ?_
          have hqp : q ≠ p := fun h => hp_not (by simpa [h] using hq)
          simp [Function.update_of_ne hqp]
        rw [hfun, torusAvg_const_mul, ih hnd']
      simp_rw [hstep]
      have hpull : circleAvg (fun x =>
          Complex.exp (Complex.I * (a p : ℂ) * (x : ℂ)) *
            (if ∀ q ∈ ps, a q = 0 then 1 else 0)) =
          (if ∀ q ∈ ps, a q = 0 then 1 else 0) *
            circleAvg (fun x => Complex.exp (Complex.I * (a p : ℂ) * (x : ℂ))) := by
        simpa [mul_comm] using
          circleAvg_const_mul (if ∀ q ∈ ps, a q = 0 then (1 : ℂ) else 0)
            (fun x => Complex.exp (Complex.I * (a p : ℂ) * (x : ℂ)))
      rw [hpull, circleAvg_exp_int]
      by_cases h1 : a p = 0 <;> by_cases h2 : ∀ q ∈ ps, a q = 0 <;> simp [h1, h2]

private theorem torusAvg_linear_comb {ι : Type*} (ps : List ℕ) (hnd : ps.Nodup)
    (s : Finset ι) (c : ι → ℂ) (a : ι → ℕ → ℤ) :
    torusAvg ps (fun θ => ∑ i ∈ s, c i *
        ∏ p ∈ ps.toFinset, Complex.exp (Complex.I * (a i p : ℂ) * (θ p : ℂ))) =
      ∑ i ∈ s, c i * (if ∀ p ∈ ps, a i p = 0 then 1 else 0) := by
  induction ps generalizing c with
  | nil =>
      simp [torusAvg]
  | cons p ps ih =>
      have hp_not : p ∉ ps := (List.nodup_cons.mp hnd).1
      have hnd' : ps.Nodup := (List.nodup_cons.mp hnd).2
      simp only [torusAvg]
      have hstep : ∀ x : ℝ,
          torusAvg ps (fun g => ∑ i ∈ s, c i *
            ∏ q ∈ (p :: ps).toFinset,
              Complex.exp (Complex.I * (a i q : ℂ) * (Function.update g p x q : ℂ))) =
          ∑ i ∈ s, (c i * (if ∀ q ∈ ps, a i q = 0 then 1 else 0)) *
            Complex.exp (Complex.I * (a i p : ℂ) * (x : ℂ)) := by
        intro x
        have hfun : (fun g : ℕ → ℝ => ∑ i ∈ s, c i *
            ∏ q ∈ (p :: ps).toFinset,
              Complex.exp (Complex.I * (a i q : ℂ) * (Function.update g p x q : ℂ))) =
          (fun g => ∑ i ∈ s, (c i * Complex.exp (Complex.I * (a i p : ℂ) * (x : ℂ))) *
            ∏ q ∈ ps.toFinset, Complex.exp (Complex.I * (a i q : ℂ) * (g q : ℂ))) := by
          ext g
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [List.toFinset_cons, Finset.prod_insert (by simpa using hp_not),
              Function.update_self, ← mul_assoc]
          congr 1
          refine Finset.prod_congr rfl fun q hq => ?_
          have hqp : q ≠ p := fun h => hp_not (by simpa [h] using hq)
          simp [Function.update_of_ne hqp]
        rw [hfun, ih hnd' (fun i => c i * Complex.exp (Complex.I * (a i p : ℂ) * (x : ℂ)))]
        refine Finset.sum_congr rfl fun i _ => by ring
      simp_rw [hstep]
      rw [circleAvg_sum s _ (fun i _ => (by fun_prop : Continuous _).intervalIntegrable _ _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [circleAvg_const_mul, circleAvg_exp_int]
      by_cases h1 : a i p = 0 <;> by_cases h2 : ∀ q ∈ ps, a i q = 0 <;> simp [h1, h2]

private theorem primeChar_mul (ps : List ℕ) (θ : ℕ → ℝ) {n m : ℕ}
    (hn : n ≠ 0) (hm : m ≠ 0) :
    primeChar ps θ n * primeChar ps θ m = primeChar ps θ (n * m) := by
  simp only [primeChar, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← Complex.exp_add, Nat.factorization_mul hn hm, Finsupp.add_apply]
  congr 1; push_cast; ring

private theorem primeChar_star (ps : List ℕ) (θ : ℕ → ℝ) (n : ℕ) :
    star (primeChar ps θ n) =
      ∏ p ∈ ps.toFinset, Complex.exp (Complex.I * (-(n.factorization p : ℤ) : ℂ) * (θ p : ℂ)) := by
  simp only [primeChar, star_prod, Complex.star_def, ← Complex.exp_conj]
  refine Finset.prod_congr rfl fun p _ => ?_
  congr 1
  simp [Complex.conj_I, Complex.conj_ofReal]

private theorem primeChar_mul_star (ps : List ℕ) (θ : ℕ → ℝ) (n m : ℕ) :
    primeChar ps θ n * star (primeChar ps θ m) =
      ∏ p ∈ ps.toFinset,
        Complex.exp (Complex.I * (((n.factorization p : ℤ) - (m.factorization p : ℤ)) : ℂ) * (θ p : ℂ)) := by
  rw [primeChar_star, primeChar, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← Complex.exp_add]
  congr 1; push_cast; ring

private theorem smoothness_eq_iff {ps : List ℕ} {n m : ℕ}
    (hn0 : n ≠ 0) (hm0 : m ≠ 0)
    (hn : ∀ p ∈ n.primeFactors, p ∈ ps) (hm : ∀ p ∈ m.primeFactors, p ∈ ps) :
    (∀ p ∈ ps, (n.factorization p : ℤ) - (m.factorization p : ℤ) = 0) ↔ n = m := by
  constructor
  · intro h
    refine Nat.eq_of_factorization_eq hn0 hm0 fun p => ?_
    by_cases hp : p ∈ ps
    · have := h p hp; omega
    · have hnp : n.factorization p = 0 := by
        by_contra hne
        have hmem : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr hne
        rw [Nat.support_factorization] at hmem
        exact hp (hn p hmem)
      have hmp : m.factorization p = 0 := by
        by_contra hne
        have hmem : p ∈ m.factorization.support := Finsupp.mem_support_iff.mpr hne
        rw [Nat.support_factorization] at hmem
        exact hp (hm p hmem)
      rw [hnp, hmp]
  · rintro rfl _ _; simp

/-- Exact Haar orthogonality of prime-torus characters on `P`-smooth positive integers. -/
theorem torusAvg_primeChar_orthogonality (ps : List ℕ) (hnd : ps.Nodup) {n m : ℕ}
    (hn0 : n ≠ 0) (hm0 : m ≠ 0)
    (hn : ∀ p ∈ n.primeFactors, p ∈ ps) (hm : ∀ p ∈ m.primeFactors, p ∈ ps) :
    torusAvg ps (fun θ => primeChar ps θ n * star (primeChar ps θ m)) =
      if n = m then 1 else 0 := by
  have hfun : (fun θ => primeChar ps θ n * star (primeChar ps θ m)) =
      (fun θ => ∏ p ∈ ps.toFinset,
        Complex.exp (Complex.I * (((n.factorization p : ℤ) - (m.factorization p : ℤ) : ℤ) : ℂ) * (θ p : ℂ))) := by
    ext θ; rw [primeChar_mul_star]
    refine Finset.prod_congr rfl fun p _ => by congr 1; push_cast; ring
  rw [hfun, torusAvg_mode_prod ps hnd (fun p => (n.factorization p : ℤ) - (m.factorization p : ℤ))]
  simp only [smoothness_eq_iff hn0 hm0 hn hm]

private theorem torusAvg_quadratic_energy_gen {ps : List ℕ} (hnd : ps.Nodup)
    (S : Finset ℕ) (c : ℕ → ℂ)
    (hS0 : ∀ n ∈ S, n ≠ 0) (hSs : ∀ n ∈ S, ∀ p ∈ n.primeFactors, p ∈ ps) :
    torusAvg ps (fun θ => (‖∑ n ∈ S, c n * primeChar ps θ n‖ ^ 2 : ℂ)) =
      ∑ n ∈ S, (‖c n‖ ^ 2 : ℂ) := by
  have hexpand : (fun θ : ℕ → ℝ => (‖∑ n ∈ S, c n * primeChar ps θ n‖ ^ 2 : ℂ)) =
      (fun θ => ∑ nm ∈ S ×ˢ S, (c nm.1 * star (c nm.2)) *
        ∏ p ∈ ps.toFinset,
          Complex.exp (Complex.I * (((nm.1.factorization p : ℤ) - (nm.2.factorization p : ℤ) : ℤ) : ℂ) * (θ p : ℂ))) := by
    ext θ
    rw [show (‖∑ n ∈ S, c n * primeChar ps θ n‖ ^ 2 : ℂ) =
          (∑ n ∈ S, c n * primeChar ps θ n) * star (∑ n ∈ S, c n * primeChar ps θ n) by
        rw [Complex.star_def, Complex.mul_conj']]
    rw [star_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, star_mul']
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun m _ => ?_
    have hpm : primeChar ps θ n * star (primeChar ps θ m) =
        ∏ p ∈ ps.toFinset,
          Complex.exp (Complex.I * (((n.factorization p : ℤ) - (m.factorization p : ℤ) : ℤ) : ℂ) * (θ p : ℂ)) := by
      rw [primeChar_mul_star]
      refine Finset.prod_congr rfl fun p _ => by congr 1; push_cast; ring
    rw [← hpm]; ring
  rw [hexpand, torusAvg_linear_comb ps hnd (S ×ˢ S) (fun nm => c nm.1 * star (c nm.2))
        (fun nm p => (nm.1.factorization p : ℤ) - (nm.2.factorization p : ℤ)),
      Finset.sum_product]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hrow : ∑ m ∈ S, c n * star (c m) *
      (if ∀ p ∈ ps, (n.factorization p : ℤ) - (m.factorization p : ℤ) = 0 then (1 : ℂ) else 0) =
      c n * star (c n) := by
    rw [Finset.sum_eq_single_of_mem n hn]
    · simp
    · intro m hm hmn
      have hne : ¬ (∀ p ∈ ps, (n.factorization p : ℤ) - (m.factorization p : ℤ) = 0) := by
        rw [smoothness_eq_iff (hS0 n hn) (hS0 m hm) (hSs n hn) (hSs m hm)]
        exact hmn.symm
      simp [hne]
  rw [hrow, Complex.star_def, Complex.mul_conj']

/-! ### 2. Exact Quadratic Tensor Energy (B10.1) -/

/-- Exact quadratic prime-torus energy identity `(B10.1)`:
`∫_{T_P} |F_X(z)|² dz = ∑_{n ∈ S} (μ(n)² / n²) W(n / X)²`. -/
theorem exact_quadratic_tensor_energy (ps : List ℕ) (hnd : ps.Nodup)
    (S : Finset ℕ) (W : ℝ → ℝ) (X : ℝ)
    (hS0 : ∀ n ∈ S, n ≠ 0) (hSs : ∀ n ∈ S, ∀ p ∈ n.primeFactors, p ∈ ps) :
    torusAvg ps (fun θ =>
      (‖∑ n ∈ S, ((ArithmeticFunction.moebius n : ℂ) / (n : ℂ)) * (W (n / X) : ℂ) *
          primeChar ps θ n‖ ^ 2 : ℂ)) =
      ∑ n ∈ S, ((((ArithmeticFunction.moebius n : ℝ) ^ 2 / (n : ℝ) ^ 2) * (W (n / X)) ^ 2 : ℝ) : ℂ) := by
  rw [torusAvg_quadratic_energy_gen hnd S _ hS0 hSs]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hnorm : ‖((ArithmeticFunction.moebius n : ℂ) / (n : ℂ)) * (W (n / X) : ℂ)‖ ^ 2 =
      ((ArithmeticFunction.moebius n : ℝ) ^ 2 / (n : ℝ) ^ 2) * (W (n / X)) ^ 2 := by
    rw [norm_mul, norm_div, Complex.norm_intCast, Complex.norm_natCast, Complex.norm_real]
    simp only [Real.norm_eq_abs, mul_pow, div_pow, sq_abs]
  rw [← Complex.ofReal_pow]
  exact congrArg (fun r : ℝ => (r : ℂ)) hnorm

/-! ### 3. Squarefree Indicator & Density Error Bound -/

/-- Exact arithmetic identity `μ(n)² = ∑_{d² ∣ n} μ(d)` for every `n ≥ 1`. -/
theorem squarefree_indicator_eq_sum {n : ℕ} (hn : 1 ≤ n) :
    (ArithmeticFunction.moebius n) ^ 2 =
      ∑ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n), ArithmeticFunction.moebius d := by
  have hn0 : n ≠ 0 := by omega
  let m : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2)
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hm_fac : ∀ p : ℕ, m.factorization p = n.factorization p / 2 := by
    intro p
    have hfac : m.factorization = ∑ q ∈ n.primeFactors, (q ^ (n.factorization q / 2)).factorization := by
      rw [Nat.factorization_prod]
      intro q hq; exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero
    rw [hfac, Finsupp.finsetSum_apply]
    by_cases hp : p ∈ n.primeFactors
    · rw [Finset.sum_eq_single_of_mem p hp]
      · simp [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors hp).factorization_self]
      · intro q hq hqp
        have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
        rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
            hq_prime.factorization, Finsupp.single_eq_of_ne hqp.symm]
        simp
    · have h0 : n.factorization p = 0 := by
        by_contra hne
        have hmem : p ∈ n.factorization.support := Finsupp.mem_support_iff.mpr hne
        rw [Nat.support_factorization] at hmem
        exact hp hmem
      rw [h0]; simp only [Nat.zero_div]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hqp : q ≠ p := fun h => hp (by simpa [h] using hq)
      have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
          hq_prime.factorization, Finsupp.single_eq_of_ne hqp.symm]
      simp
  have hdvd_iff : ∀ d : ℕ, d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n) ↔ d ∈ m.divisors := by
    intro d
    simp only [Finset.mem_filter, Nat.mem_divisors, ne_eq, hn0, hm0, not_false_eq_true, and_true]
    constructor
    · rintro ⟨_, hd2⟩
      have hd0 : d ≠ 0 := by intro h; simp [h] at hd2; exact hn0 hd2
      rw [← Nat.factorization_le_iff_dvd hd0 hm0]
      intro p
      have h2 := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd0) hn0).mpr hd2 p
      simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h2
      rw [hm_fac p]; omega
    · intro hdm
      have hd0 : d ≠ 0 := by intro h; simp [h] at hdm; exact hm0 hdm
      have hd2 : d ^ 2 ∣ n := by
        rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd0) hn0]
        intro p
        have hle := (Nat.factorization_le_iff_dvd hd0 hm0).mpr hdm p
        rw [hm_fac p] at hle
        simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        omega
      exact ⟨dvd_trans (dvd_pow_self d (by norm_num)) hd2, hd2⟩
  have hfilt : n.divisors.filter (fun d => d ^ 2 ∣ n) = m.divisors := by
    ext d; exact hdvd_iff d
  rw [hfilt]
  have hzeta : (∑ d ∈ m.divisors, ArithmeticFunction.moebius d) =
      ((ArithmeticFunction.moebius * (↑ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m) := by
    rw [ArithmeticFunction.mul_apply]
    have hsum : ∑ x ∈ m.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * ((ArithmeticFunction.zeta x.2 : ℕ) : ℤ) =
        ∑ d ∈ m.divisors, ArithmeticFunction.moebius d * ((ArithmeticFunction.zeta (m / d) : ℕ) : ℤ) :=
      Nat.sum_divisorsAntidiagonal (f := fun a b =>
        ArithmeticFunction.moebius a * ((ArithmeticFunction.zeta b : ℕ) : ℤ))
    have heq_rhs : (∑ x ∈ m.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * ((↑ArithmeticFunction.zeta : ArithmeticFunction ℤ) x.2)) =
        ∑ d ∈ m.divisors, ArithmeticFunction.moebius d * ((ArithmeticFunction.zeta (m / d) : ℕ) : ℤ) := by
      simpa [ArithmeticFunction.natCoe_apply] using hsum
    rw [heq_rhs]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdiv0 : m / d ≠ 0 :=
      (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_divisors hd))
        (Nat.pos_of_mem_divisors hd)).ne'
    simp [ArithmeticFunction.zeta_apply, hdiv0]
  rw [hzeta, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  have hsqf_iff : Squarefree n ↔ m = 1 := by
    rw [Nat.squarefree_iff_factorization_le_one hn0]
    constructor
    · intro hle
      refine Finset.prod_eq_one fun p _ => ?_
      have := hle p
      have hdiv0 : n.factorization p / 2 = 0 := by omega
      simp [hdiv0]
    · intro hm1 p
      have hmp := hm_fac p
      rw [hm1, Nat.factorization_one, Finsupp.zero_apply] at hmp
      omega
  by_cases hsq : Squarefree n
  · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, hsqf_iff.mp hsq]
    simp [← pow_mul, mul_comm]
  · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
    have hm_ne : m ≠ 1 := fun h => hsq (hsqf_iff.mpr h)
    simp [hm_ne]

/-- Explicit truncation error bound for the squarefree count `Q(x) = ∑_{d ≤ √x} μ(d) ⌊x/d²⌋`:
`|Q(x) - x ∑_{d ≤ √x} μ(d)/d²| ≤ √x`. -/
theorem squarefree_count_error_bound {x : ℝ} (hx : 0 ≤ x) :
    let M := Nat.sqrt ⌊x⌋₊
    |∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) * (⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) -
      x * ∑ d ∈ Finset.Icc 1 M, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2| ≤ √x := by
  intro M
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc |∑ d ∈ Finset.Icc 1 M,
          ((ArithmeticFunction.moebius d : ℝ) * (⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) -
            x * ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2))|
      ≤ ∑ d ∈ Finset.Icc 1 M,
          |(ArithmeticFunction.moebius d : ℝ) * (⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) -
            x * ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _d ∈ Finset.Icc 1 M, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d _ => ?_
          have hrew : (ArithmeticFunction.moebius d : ℝ) * (⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) -
              x * ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) =
              (ArithmeticFunction.moebius d : ℝ) * ((⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) - x / (d : ℝ) ^ 2) := by
            ring
          rw [hrew, abs_mul]
          have hμ : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          have hq_nn : 0 ≤ x / (d : ℝ) ^ 2 := div_nonneg hx (sq_nonneg _)
          have hf_le : (⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) ≤ x / (d : ℝ) ^ 2 := Nat.floor_le hq_nn
          have hf_gt : x / (d : ℝ) ^ 2 - 1 ≤ (⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) := by
            linarith [Nat.lt_floor_add_one (x / (d : ℝ) ^ 2)]
          have herr : |(⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) - x / (d : ℝ) ^ 2| ≤ 1 :=
            abs_le.mpr ⟨by linarith, by linarith⟩
          exact (mul_le_of_le_one_left (abs_nonneg _) hμ).trans herr
    _ = (M : ℝ) := by simp [Nat.card_Icc]
    _ ≤ √x := by
          have hsq : (M : ℝ) ^ 2 ≤ x := by
            have h1 : M * M ≤ ⌊x⌋₊ := Nat.sqrt_le ⌊x⌋₊
            have h2 : (M : ℝ) ^ 2 ≤ (⌊x⌋₊ : ℝ) := by
              rw [sq]; exact_mod_cast h1
            exact h2.trans (Nat.floor_le hx)
          exact Real.le_sqrt_of_sq_le hsq

/-! ### 4. Directed Vanishing (B10.3) & Real/Imaginary Energy Split -/

private theorem primeChar_fin_prod (ps : List ℕ) (θ : ℕ → ℝ) {k : ℕ} (f : Fin k → ℕ)
    (hf : ∀ i, f i ≠ 0) :
    ∏ i : Fin k, primeChar ps θ (f i) = primeChar ps θ (∏ i : Fin k, f i) := by
  have hprod : ∀ (s : Finset (Fin k)),
      ∏ i ∈ s, primeChar ps θ (f i) = primeChar ps θ (∏ i ∈ s, f i) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp [primeChar]
    | cons a s ha ih =>
        rw [Finset.prod_cons, Finset.prod_cons, ih]
        have hs0 : ∏ i ∈ s, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hf i
        exact primeChar_mul ps θ (hf a) hs0
  exact hprod Finset.univ

private theorem pow_sum_eq_piFinset {R : Type*} [CommSemiring R] {k : ℕ} (S : Finset ℕ) (g : ℕ → R) :
    (∑ n ∈ S, g n) ^ k = ∑ f ∈ Fintype.piFinset (fun _ : Fin k => S), ∏ i : Fin k, g (f i) := by
  have h1 : (∑ n ∈ S, g n) ^ k = ∏ _i : Fin k, ∑ n ∈ S, g n := by simp
  rw [h1, Finset.prod_sum]
  refine Finset.sum_bij (fun p hp i => p i (Finset.mem_univ i)) ?_ ?_ ?_ ?_
  · intro p hp
    exact Fintype.mem_piFinset.mpr fun i => Finset.mem_pi.mp hp i (Finset.mem_univ i)
  · intro p₁ hp₁ p₂ hp₂ h
    funext i hi
    exact congrFun h i
  · intro f hf
    refine ⟨fun i _ => f i, Finset.mem_pi.mpr fun i _ => Fintype.mem_piFinset.mp hf i, rfl⟩
  · intro p _
    exact Finset.prod_attach Finset.univ (fun i => g (p i (Finset.mem_univ i)))

/-- Directed vanishing `(B10.3)`: for any `j ≥ 1` and support `S ⊆ {n ≥ 2}` of
`ps`-smooth integers, `∫_{T_P} F(z)^j dz = 0`. -/
theorem directed_vanishing_pow (ps : List ℕ) (hnd : ps.Nodup)
    (S : Finset ℕ) (c : ℕ → ℂ) {j : ℕ} (hj : 1 ≤ j)
    (hS2 : ∀ n ∈ S, 2 ≤ n) (hSs : ∀ n ∈ S, ∀ p ∈ n.primeFactors, p ∈ ps) :
    torusAvg ps (fun θ => (∑ n ∈ S, c n * primeChar ps θ n) ^ j) = 0 := by
  let piS : Finset (Fin j → ℕ) := Fintype.piFinset fun _ : Fin j => S
  have hexpand : (fun θ : ℕ → ℝ => (∑ n ∈ S, c n * primeChar ps θ n) ^ j) =
      (fun θ => ∑ f ∈ piS, (∏ i : Fin j, c (f i)) *
        ∏ p ∈ ps.toFinset,
          Complex.exp (Complex.I * (((∏ i : Fin j, f i).factorization p : ℤ) : ℂ) * (θ p : ℂ))) := by
    ext θ
    rw [pow_sum_eq_piFinset S (fun n => c n * primeChar ps θ n)]
    refine Finset.sum_congr rfl fun f hf => ?_
    have hf0 : ∀ i, f i ≠ 0 := fun i => by
      have := hS2 (f i) (Fintype.mem_piFinset.mp hf i); omega
    rw [Finset.prod_mul_distrib, primeChar_fin_prod ps θ f hf0]; rfl
  rw [hexpand, torusAvg_linear_comb ps hnd piS (fun f => ∏ i, c (f i))
        (fun f p => ((∏ i, f i).factorization p : ℤ))]
  refine Finset.sum_eq_zero fun f hf => ?_
  have hf0 : ∀ i, f i ≠ 0 := fun i => by
    have := hS2 (f i) (Fintype.mem_piFinset.mp hf i); omega
  have hprod0 : ∏ i : Fin j, f i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hf0 i
  have hgt1 : 1 < ∏ i : Fin j, f i := by
    have hge2 : (2 : ℕ) ^ j ≤ ∏ i : Fin j, f i := by
      have := Finset.prod_le_prod (s := (Finset.univ : Finset (Fin j)))
        (f := fun _ => (2 : ℕ)) (g := f)
        (fun i _ => hS2 (f i) (Fintype.mem_piFinset.mp hf i))
      simpa using this
    exact lt_of_lt_of_le (one_lt_pow₀ (by norm_num) (by omega)) hge2
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd (by omega : ∏ i : Fin j, f i ≠ 1)
  obtain ⟨i, _, hi_dvd⟩ := (Prime.dvd_finsetProd_iff hp_prime.prime f).mp hp_dvd
  have hp_mem : p ∈ ps := hSs (f i) (Fintype.mem_piFinset.mp hf i) p
    (Nat.mem_primeFactors.mpr ⟨hp_prime, hi_dvd, hf0 i⟩)
  have hpos : 0 < (∏ i : Fin j, f i).factorization p :=
    Nat.Prime.factorization_pos_of_dvd hp_prime hprod0 hp_dvd
  have hnot_zero : ¬ ∀ q ∈ ps, ((∏ i : Fin j, f i).factorization q : ℤ) = 0 := by
    intro h; have := h p hp_mem; omega
  rw [ite_eq_right_of_eq_false _ _ (eq_false hnot_zero), mul_zero]

/-- Exact complex identity relating `(Re z)²`, `(Im z)²`, `‖z‖²`, and `Re(z²)`. -/
theorem re_im_sq_split (z : ℂ) :
    z.re ^ 2 = (‖z‖ ^ 2 + (z ^ 2).re) / 2 ∧
    z.im ^ 2 = (‖z‖ ^ 2 - (z ^ 2).re) / 2 := by
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hre2 : (z ^ 2).re = z.re ^ 2 - z.im ^ 2 := by
    rw [sq, Complex.mul_re]; ring
  constructor <;> linarith

/-! ### 5. Higher Tensor Moments (B10.4 & B10.5 Core) -/

/-- `k`-fold Dirichlet convolution coefficient on a finite support `S`. -/
def convCoeff (S : Finset ℕ) (k : ℕ) (c : ℕ → ℂ) (m : ℕ) : ℂ :=
  ∑ f ∈ (Fintype.piFinset fun _ : Fin k => S).filter (fun f => ∏ i, f i = m), ∏ i, c (f i)

/-- Support of `k`-fold products from `S`. -/
def prodSupport (S : Finset ℕ) (k : ℕ) : Finset ℕ :=
  (Fintype.piFinset fun _ : Fin k => S).image (fun f => ∏ i, f i)

/-- Higher tensor moment identity `(B10.4)`:
`∫_{T_P} |F(z)|^{2k} dz = ∑_{m ∈ prodSupport S k} |A_k(m)|²`. -/
theorem higher_moment_eq_sum_conv_sq (ps : List ℕ) (hnd : ps.Nodup)
    (S : Finset ℕ) (c : ℕ → ℂ) (k : ℕ)
    (hS0 : ∀ n ∈ S, n ≠ 0) (hSs : ∀ n ∈ S, ∀ p ∈ n.primeFactors, p ∈ ps) :
    torusAvg ps (fun θ => (‖∑ n ∈ S, c n * primeChar ps θ n‖ ^ (2 * k) : ℂ)) =
      ∑ m ∈ prodSupport S k, (‖convCoeff S k c m‖ ^ 2 : ℂ) := by
  have hFk : ∀ θ : ℕ → ℝ,
      (∑ n ∈ S, c n * primeChar ps θ n) ^ k =
        ∑ m ∈ prodSupport S k, convCoeff S k c m * primeChar ps θ m := by
    intro θ
    rw [pow_sum_eq_piFinset S (fun n => c n * primeChar ps θ n)]
    have hsplit : ∑ f ∈ Fintype.piFinset (fun _ : Fin k => S),
        ∏ i : Fin k, (c (f i) * primeChar ps θ (f i)) =
        ∑ m ∈ prodSupport S k,
          ∑ f ∈ (Fintype.piFinset fun _ : Fin k => S).filter (fun f => ∏ i, f i = m),
            ∏ i : Fin k, (c (f i) * primeChar ps θ (f i)) :=
      (Finset.sum_fiberwise_of_maps_to (g := fun f : Fin k → ℕ => ∏ i, f i)
        (fun f hf => Finset.mem_image_of_mem _ hf) _).symm
    rw [hsplit]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [convCoeff, Finset.sum_mul]
    refine Finset.sum_congr rfl fun f hf => ?_
    have hfS := (Finset.mem_filter.mp hf).1
    have hfm := (Finset.mem_filter.mp hf).2
    have hf0 : ∀ i, f i ≠ 0 := fun i => hS0 (f i) (Fintype.mem_piFinset.mp hfS i)
    rw [Finset.prod_mul_distrib, primeChar_fin_prod ps θ f hf0, hfm]
  have hnorm_eq : (fun θ : ℕ → ℝ => (‖∑ n ∈ S, c n * primeChar ps θ n‖ ^ (2 * k) : ℂ)) =
      (fun θ => (‖∑ m ∈ prodSupport S k, convCoeff S k c m * primeChar ps θ m‖ ^ 2 : ℂ)) := by
    ext θ
    have hr : ‖∑ n ∈ S, c n * primeChar ps θ n‖ ^ (2 * k) =
        ‖∑ m ∈ prodSupport S k, convCoeff S k c m * primeChar ps θ m‖ ^ 2 := by
      rw [← hFk θ, norm_pow, ← pow_mul, mul_comm k 2]
    exact_mod_cast hr
  rw [hnorm_eq]
  refine torusAvg_quadratic_energy_gen hnd (prodSupport S k) (convCoeff S k c) ?_ ?_
  · intro m hm
    rcases Finset.mem_image.mp hm with ⟨f, hf, rfl⟩
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hS0 (f i) (Fintype.mem_piFinset.mp hf i)
  · intro m hm p hp
    rcases Finset.mem_image.mp hm with ⟨f, hf, rfl⟩
    have hf0 : ∀ i, f i ≠ 0 := fun i => hS0 (f i) (Fintype.mem_piFinset.mp hf i)
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨i, _, hi_dvd⟩ := (Prime.dvd_finsetProd_iff hp_prime.prime f).mp hp_dvd
    exact hSs (f i) (Fintype.mem_piFinset.mp hf i) p
      (Nat.mem_primeFactors.mpr ⟨hp_prime, hi_dvd, hf0 i⟩)

/-- Cauchy–Schwarz bound on the `k`-fold convolution coefficient `|A_k(m)|²`. -/
theorem cauchy_schwarz_conv_bound (S : Finset ℕ) (k : ℕ) (c : ℕ → ℂ) (m : ℕ) :
    let fiber := (Fintype.piFinset fun _ : Fin k => S).filter (fun f => ∏ i, f i = m)
    ‖convCoeff S k c m‖ ^ 2 ≤ (fiber.card : ℝ) * ∑ f ∈ fiber, ‖∏ i, c (f i)‖ ^ 2 := by
  intro fiber
  calc ‖convCoeff S k c m‖ ^ 2
      ≤ (∑ f ∈ fiber, ‖∏ i, c (f i)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le fiber _) 2
    _ ≤ (fiber.card : ℝ) * ∑ f ∈ fiber, ‖∏ i, c (f i)‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq

/-- Core higher-moment energy bound `(B10.5)`:
`∑_m |A_k(m)|² ≤ D_max * (∑_{n ∈ S} |c_n|²)^k` whenever every fiber has size `≤ D_max`. -/
theorem higher_moment_energy_bound (S : Finset ℕ) (k : ℕ) (c : ℕ → ℂ) (D_max : ℕ)
    (hD : ∀ m ∈ prodSupport S k,
      ((Fintype.piFinset fun _ : Fin k => S).filter (fun f => ∏ i, f i = m)).card ≤ D_max) :
    ∑ m ∈ prodSupport S k, ‖convCoeff S k c m‖ ^ 2 ≤
      (D_max : ℝ) * (∑ n ∈ S, ‖c n‖ ^ 2) ^ k := by
  have hfib : ∑ m ∈ prodSupport S k,
      ∑ f ∈ (Fintype.piFinset fun _ : Fin k => S).filter (fun f => ∏ i, f i = m),
        ‖∏ i, c (f i)‖ ^ 2 =
      ∑ f ∈ Fintype.piFinset (fun _ : Fin k => S), ∏ i : Fin k, ‖c (f i)‖ ^ 2 := by
    calc ∑ m ∈ prodSupport S k,
            ∑ f ∈ (Fintype.piFinset fun _ : Fin k => S).filter (fun f => ∏ i, f i = m),
              ‖∏ i, c (f i)‖ ^ 2
        = ∑ f ∈ Fintype.piFinset (fun _ : Fin k => S), ‖∏ i, c (f i)‖ ^ 2 :=
            Finset.sum_fiberwise_of_maps_to (g := fun f : Fin k → ℕ => ∏ i, f i)
              (fun f hf => Finset.mem_image_of_mem _ hf) _
      _ = ∑ f ∈ Fintype.piFinset (fun _ : Fin k => S), ∏ i : Fin k, ‖c (f i)‖ ^ 2 :=
            Finset.sum_congr rfl fun f _ => by rw [norm_prod, Finset.prod_pow]
  have hprod : ∑ f ∈ Fintype.piFinset (fun _ : Fin k => S), ∏ i : Fin k, ‖c (f i)‖ ^ 2 =
      (∑ n ∈ S, ‖c n‖ ^ 2) ^ k :=
    (pow_sum_eq_piFinset S (fun n => ‖c n‖ ^ 2)).symm
  calc ∑ m ∈ prodSupport S k, ‖convCoeff S k c m‖ ^ 2
      ≤ ∑ m ∈ prodSupport S k,
          (D_max : ℝ) * ∑ f ∈ (Fintype.piFinset fun _ : Fin k => S).filter (fun f => ∏ i, f i = m),
            ‖∏ i, c (f i)‖ ^ 2 := by
          refine Finset.sum_le_sum fun m hm => ?_
          exact (cauchy_schwarz_conv_bound S k c m).trans
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hD m hm)
              (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    _ = (D_max : ℝ) * ∑ m ∈ prodSupport S k,
          ∑ f ∈ (Fintype.piFinset fun _ : Fin k => S).filter (fun f => ∏ i, f i = m),
            ‖∏ i, c (f i)‖ ^ 2 := by rw [Finset.mul_sum]
    _ = (D_max : ℝ) * (∑ n ∈ S, ‖c n‖ ^ 2) ^ k := by rw [hfib, hprod]

/-! ### 6. Markov Concentration Exponent (B10.6) -/

/-- Exact exponent choice for `(B10.6)`: for any `ε > 0`, `A > 0`, choosing
`k = ⌈A / ε⌉₊` and `δ = k * ε` yields `X^{k - 2kε} * X^{-k + δ} ≤ X^{-A}` for `X ≥ 1`. -/
theorem markov_concentration_exponent {ε A X : ℝ} (hε : 0 < ε) (hA : 0 < A) (hX : 1 ≤ X) :
    let k := Nat.ceil (A / ε)
    let δ := (k : ℝ) * ε
    1 ≤ k ∧
    (k : ℝ) - 2 * (k : ℝ) * ε + (-(k : ℝ) + δ) ≤ -A ∧
    X ^ ((k : ℝ) - 2 * (k : ℝ) * ε) * X ^ (-(k : ℝ) + δ) ≤ X ^ (-A) := by
  intro k δ
  have hk_ge : A / ε ≤ (k : ℝ) := Nat.le_ceil _
  have hk_pos : 0 < (k : ℝ) := lt_of_lt_of_le (div_pos hA hε) hk_ge
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by intro h; simp [h] at hk_pos)
  have hkε : A ≤ (k : ℝ) * ε := (div_le_iff₀ hε).mp hk_ge
  have hexp : (k : ℝ) - 2 * (k : ℝ) * ε + (-(k : ℝ) + δ) ≤ -A := by
    dsimp only [δ]; linarith
  refine ⟨hk1, hexp, ?_⟩
  rw [← Real.rpow_add (by linarith : 0 < X)]
  exact Real.rpow_le_rpow_of_exponent_le hX hexp

/-! ### 7. Uniform Scale-Derivative Bound (§8) -/

/-- Exact `n`-cancellation in `∂_X F_X(z)` gives the uniform torus bound
`‖∑_n (μ(n)/n) (-(n/X²)) W'(n/X) χ_z(n)‖ ≤ card(S) * M / X²` (hence `O_W(X⁻¹)`). -/
theorem deriv_FX_uniform_bound (ps : List ℕ) (S : Finset ℕ) (W' : ℝ → ℝ)
    {X M : ℝ} (hX : 0 < X) (hS0 : ∀ n ∈ S, n ≠ 0)
    (hM : ∀ n ∈ S, |W' (n / X)| ≤ M) (θ : ℕ → ℝ) :
    ‖∑ n ∈ S, ((ArithmeticFunction.moebius n : ℂ) / (n : ℂ)) *
        (-((n : ℂ) / (X : ℂ) ^ 2)) * (W' (n / X) : ℂ) * primeChar ps θ n‖ ≤
      (S.card : ℝ) * M / X ^ 2 := by
  have hterm : ∀ n ∈ S,
      ‖((ArithmeticFunction.moebius n : ℂ) / (n : ℂ)) *
        (-((n : ℂ) / (X : ℂ) ^ 2)) * (W' (n / X) : ℂ) * primeChar ps θ n‖ ≤ M / X ^ 2 := by
    intro n hn
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (hS0 n hn)
    have hsimp : ((ArithmeticFunction.moebius n : ℂ) / (n : ℂ)) *
        (-((n : ℂ) / (X : ℂ) ^ 2)) * (W' (n / X) : ℂ) * primeChar ps θ n =
        -((ArithmeticFunction.moebius n : ℂ) * (W' (n / X) : ℂ) * primeChar ps θ n) / (X : ℂ) ^ 2 := by
      field_simp [hnC]
    have hchar_norm : ‖primeChar ps θ n‖ = 1 := by
      simp only [primeChar, norm_prod]
      refine Finset.prod_eq_one fun p _ => ?_
      rw [show Complex.I * ((n.factorization p : ℤ) : ℂ) * (θ p : ℂ) =
          ((((n.factorization p : ℤ) : ℝ) * θ p : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
    rw [hsimp, norm_div, norm_neg, norm_mul, norm_mul, hchar_norm, mul_one,
        norm_pow, Complex.norm_real, Complex.norm_real, Complex.norm_intCast,
        Real.norm_eq_abs, Real.norm_of_nonneg hX.le]
    have hμ : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg X)
    exact (mul_le_of_le_one_left (abs_nonneg _) hμ).trans (hM n hn)
  calc ‖∑ n ∈ S, ((ArithmeticFunction.moebius n : ℂ) / (n : ℂ)) *
          (-((n : ℂ) / (X : ℂ) ^ 2)) * (W' (n / X) : ℂ) * primeChar ps θ n‖
      ≤ ∑ n ∈ S, ‖((ArithmeticFunction.moebius n : ℂ) / (n : ℂ)) *
          (-((n : ℂ) / (X : ℂ) ^ 2)) * (W' (n / X) : ℂ) * primeChar ps θ n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ S, (M / X ^ 2) := Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * M / X ^ 2 := by simp [mul_div_assoc]

/-! ### 8. Exceptional-Phase Counterexample (B10.8) -/

/-- At `z_p* = -p^{iτ}`, `μ(n) χ_{z*}(n) = μ(n)² n^{iτ}` for all `n ≥ 1`, completely
removing the Möbius sign cancellation. -/
theorem counterexample_mu_char_star {n : ℕ} (hn : 1 ≤ n) (τ : ℝ) :
    (ArithmeticFunction.moebius n : ℂ) *
      ∏ p ∈ n.primeFactors, (-(p : ℂ) ^ (Complex.I * (τ : ℂ))) =
      (ArithmeticFunction.moebius n : ℂ) ^ 2 * (n : ℂ) ^ (Complex.I * (τ : ℂ)) := by
  by_cases hsq : Squarefree n
  · have hμ : (ArithmeticFunction.moebius n : ℂ) = (-1 : ℂ) ^ n.primeFactors.card := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      have hcard : ArithmeticFunction.cardFactors n = n.primeFactors.card := by
        rw [ArithmeticFunction.cardFactors_apply]
        have hnd : n.primeFactorsList.Nodup :=
          (Nat.squarefree_iff_nodup_primeFactorsList (by omega : n ≠ 0)).mp hsq
        have hto : n.primeFactorsList.toFinset = n.primeFactors := by
          ext q; simp [Nat.mem_primeFactors]
        rw [← List.toFinset_card_of_nodup hnd, hto]
      rw [hcard]; push_cast; rfl
    have hprod_cpow : ∀ (s : Finset ℕ), (∀ p ∈ s, (0 : ℝ) < (p : ℝ)) →
        ∏ p ∈ s, (p : ℂ) ^ (Complex.I * (τ : ℂ)) = (∏ p ∈ s, (p : ℂ)) ^ (Complex.I * (τ : ℂ)) := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty => simp
      | cons p t hp ih =>
          rw [Finset.prod_cons, Finset.prod_cons,
              ih (fun q hq => hs q (Finset.mem_cons_of_mem hq))]
          have hp_pos : (0 : ℝ) < p := hs p (Finset.mem_cons_self _ _)
          have ht_pos : (0 : ℝ) < ∏ q ∈ t, (q : ℝ) :=
            Finset.prod_pos fun q hq => hs q (Finset.mem_cons_of_mem hq)
          rw [show (∏ q ∈ t, (q : ℂ)) = ((∏ q ∈ t, (q : ℝ) : ℝ) : ℂ) by push_cast; rfl,
              show (p : ℂ) = ((p : ℝ) : ℂ) by push_cast; rfl,
              ← Complex.ofReal_mul,
              Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hp_pos ht_pos).ne'),
              Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp_pos.ne'),
              Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
              ← Complex.exp_add, ← Complex.ofReal_log (mul_pos hp_pos ht_pos).le,
              ← Complex.ofReal_log hp_pos.le, ← Complex.ofReal_log ht_pos.le,
              Real.log_mul hp_pos.ne' ht_pos.ne']
          congr 1; push_cast; ring
    have hprod_eq : ∏ p ∈ n.primeFactors, (-(p : ℂ) ^ (Complex.I * (τ : ℂ))) =
        (-1 : ℂ) ^ n.primeFactors.card * (∏ p ∈ n.primeFactors, (p : ℂ)) ^ (Complex.I * (τ : ℂ)) := by
      have h1 : ∏ p ∈ n.primeFactors, (-(p : ℂ) ^ (Complex.I * (τ : ℂ))) =
          ∏ p ∈ n.primeFactors, ((-1 : ℂ) * (p : ℂ) ^ (Complex.I * (τ : ℂ))) :=
        Finset.prod_congr rfl fun _ _ => by ring
      rw [h1, Finset.prod_mul_distrib, Finset.prod_const]
      congr 1
      exact hprod_cpow n.primeFactors fun p hp =>
        by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
    have hprod_nC : ∏ p ∈ n.primeFactors, (p : ℂ) = (n : ℂ) := by
      calc ∏ p ∈ n.primeFactors, (p : ℂ)
          = ((∏ p ∈ n.primeFactors, p : ℕ) : ℂ) := by push_cast; rfl
        _ = (n : ℂ) := congrArg (fun k : ℕ => (k : ℂ)) (Nat.prod_primeFactors_of_squarefree hsq)
    rw [hprod_eq, hprod_nC, ← hμ]; ring
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]

/-- For the explicit B9/B10 window `a = log(5/4)/4`, `Ŵ(i) = -i ((e^{ia} - 1)/i)^4 ≠ 0`. -/
theorem counterexample_W_hat_i_ne_zero :
    let a := Real.log (5 / 4 : ℝ) / 4;
    (-Complex.I) * ((Complex.exp (Complex.I * (a : ℂ)) - 1) / Complex.I) ^ 4 ≠ 0 := by
  intro a
  have ha_pos : 0 < a := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have ha_lt_pi : a < Real.pi := by
    have hlog : Real.log (5 / 4 : ℝ) ≤ 1 / 4 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
      linarith
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    dsimp only [a]; linarith
  have hexp_ne : Complex.exp (Complex.I * (a : ℂ)) - 1 ≠ 0 := by
    intro h
    have heq : Complex.exp (Complex.I * (a : ℂ)) = 1 := sub_eq_zero.mp h
    have hre : (Complex.exp (Complex.I * (a : ℂ))).re = Real.cos a := by
      rw [mul_comm, Complex.exp_ofReal_mul_I_re]
    rw [heq, Complex.one_re] at hre
    have hlt := Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨ha_pos.le, ha_lt_pi.le⟩ ha_pos
    rw [Real.cos_zero] at hlt
    linarith
  exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (pow_ne_zero 4 (div_ne_zero hexp_ne Complex.I_ne_zero))

/-- Along `X_k = exp(π - θ + 2π k)`, any nonzero `c = r e^{iθ}` (`r > 0`) rotates to
`Re(X_k^i c) = -r < 0`, falsifying even the one-sided lower bound at `z_p* = -p^i`. -/
theorem counterexample_onesided_rotation {r : ℝ} (hr : 0 < r) (θ : ℝ) (k : ℤ) :
    let X_k := Real.exp (Real.pi - θ + 2 * Real.pi * (k : ℝ))
    let c := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
    ((X_k : ℂ) ^ Complex.I * c).re = -r ∧ ((X_k : ℂ) ^ Complex.I * c).re < 0 := by
  intro X_k c
  have hXk_pos : 0 < X_k := Real.exp_pos _
  have hprod : (X_k : ℂ) ^ Complex.I * c = -(r : ℂ) := by
    dsimp only [c]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hXk_pos.ne'),
        ← Complex.ofReal_log hXk_pos.le, Real.log_exp]
    rw [mul_left_comm, ← Complex.exp_add]
    have harg : (((Real.pi - θ + 2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I +
        Complex.I * (θ : ℂ)) = (Real.pi : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I]
    ring
  rw [hprod]
  simp [hr]

end GreenV11.B10
