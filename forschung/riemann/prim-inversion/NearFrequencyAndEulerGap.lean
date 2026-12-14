import Mathlib
import TorusMoebiusMellin
import DirectedCorrelationAndTorus

/-!
Phase III (RH) — Near-Frequency Spacing, Windowed Quotient-Correlation Split,
and Exact Euler-Product vs. Truncated Torus Polynomial Tail (§7, §9):

1. Exact near-frequency spacing bounds (§9):
   - `log_diff_bounds`: `(n - m : ℝ) / n ≤ Real.log n - Real.log m ≤ (n - m : ℝ) / m` for `0 < m ≤ n`
   - `near_freq_step_bounds`: `1 / (n + 1 : ℝ) ≤ Real.log (n + 1) - Real.log n ≤ 1 / n` for `1 ≤ n`.
2. Triangle-inequality bound & windowed quotient-correlation decomposition (§6, §9):
   - `fourier_B_abs_le_normSq`: `‖∫ t, khat t * exp(-I * t * log X) * M_H(t)^2‖ ≤ ∫ t, ‖khat t‖ * ‖M_H(t)‖^2`
   - `windowed_normSq_decomp`: `(1/(2π)) ∫ t, what t * ‖M_H(t)‖^2 = diag + offDiag`
     where `diag = ∑_{1 ≤ a ≤ H} (μ(a)^2 / a) * w 0` and `offDiag = ∑_{a ≠ b} (μ(a)μ(b)/√(ab)) * w(log(a/b))`.
3. Exact Euler-product vs. truncated `P_H(θ)` remainder (§7):
   - `eulerProd_eq_sum_divisors`: `∏_{p ∈ S} (1 - z_p / √p) = ∑_{n ∈ (∏_{p ∈ S} p).divisors} (μ(n)/√n) * ∏_{p ∈ n.primeFactors} z_p`
   - `eulerProd_sub_evalTorus_eq_smooth_tail`: `eulerProd(primes ≤ H) - evalTorus H θ` equals the exact
     `H`-smooth squarefree tail `n > H`.
-/

noncomputable section
namespace RH.NearFrequencyAndEulerGap

open Complex MeasureTheory Filter Set
open scoped BigOperators
open RH.TorusMoebiusMellin
open RH.DirectedCorrelationAndTorus

/-! ### 1. Exact Near-Frequency Spacing Bounds (§9) -/

/-- For `0 < m ≤ n`, `(n - m) / n ≤ log n - log m ≤ (n - m) / m`. -/
theorem log_diff_bounds {m n : ℝ} (hm : 0 < m) (hmn : m ≤ n) :
    (n - m) / n ≤ Real.log n - Real.log m ∧ Real.log n - Real.log m ≤ (n - m) / m := by
  have hn : 0 < n := lt_of_lt_of_le hm hmn
  have h1 : Real.log n - Real.log m = Real.log (n / m) := (Real.log_div hn.ne' hm.ne').symm
  have h2 : Real.log m - Real.log n = Real.log (m / n) := (Real.log_div hm.ne' hn.ne').symm
  have hup : Real.log (n / m) ≤ n / m - 1 := Real.log_le_sub_one_of_pos (div_pos hn hm)
  have hdn : Real.log (m / n) ≤ m / n - 1 := Real.log_le_sub_one_of_pos (div_pos hm hn)
  constructor
  · have hstep : 1 - m / n ≤ Real.log n - Real.log m := by linarith
    have hrew : (n - m) / n = 1 - m / n := by field_simp [hn.ne']
    linarith
  · have hrew : (n - m) / m = n / m - 1 := by field_simp [hm.ne']
    linarith

/-- Adjacent integer log-frequency spacing: `1 / (n + 1) ≤ log(n + 1) - log n ≤ 1 / n` for `1 ≤ n`. -/
theorem near_freq_step_bounds {n : ℕ} (hn : 1 ≤ n) :
    1 / ((n : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ∧
      Real.log ((n : ℝ) + 1) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h := log_diff_bounds hn_pos (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
  simpa [show ((n : ℝ) + 1) - (n : ℝ) = 1 by ring] using h

/-! ### 2. Triangle-Inequality Loss & Windowed Quotient-Correlation Split (§6, §9) -/

/-- Exact triangle-inequality upper bound on the Fourier integral of `M_H(t)^2`,
quantifying the loss incurred when discarding the oscillation `exp(-I * t * log X)` and the phase of `M_H(t)^2`. -/
theorem fourier_B_abs_le_normSq (H : ℕ) {X : ℝ} (_hX : 0 < X) {khat : ℝ → ℂ}
    (_hkhat : Integrable khat) :
    ‖∫ t : ℝ, khat t * Complex.exp (-Complex.I * t * Real.log X) * M_poly H t ^ 2‖ ≤
      ∫ t : ℝ, ‖khat t‖ * ‖M_poly H t‖ ^ 2 := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  have hexp : ‖Complex.exp (-Complex.I * (t : ℂ) * (Real.log X : ℂ))‖ = 1 := by
    have harg : -Complex.I * (t : ℂ) * (Real.log X : ℂ) = ((-(t * Real.log X) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, norm_mul, hexp, mul_one, norm_pow]

/-- Exact diagonal + off-diagonal decomposition of a windowed `‖M_H(t)‖^2` integral:
`(1/(2π)) ∫ t, what t * ‖M_H(t)‖^2 = diag + offDiag` with `w(v) = (1/(2π)) ∫ t, what t * exp(i t v)`. -/
theorem windowed_normSq_decomp (H : ℕ) {w what : ℝ → ℂ} (hwhat : Integrable what)
    (hinv : ∀ v : ℝ, w v = (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, what t * Complex.exp (Complex.I * t * v)) :
    (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, what t * ((‖M_poly H t‖ ^ 2 : ℝ) : ℂ) =
      (∑ a ∈ Finset.Icc 1 H, (((ArithmeticFunction.moebius a : ℝ) ^ 2 / (a : ℝ) : ℝ) : ℂ) * w 0) +
      ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ (Finset.Icc 1 H).filter (fun b => a ≠ b),
        (((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ)) /
          ((Real.sqrt a : ℂ) * (Real.sqrt b : ℂ))) * w (Real.log a - Real.log b) := by
  have hpoint : ∀ t : ℝ,
      what t * ((‖M_poly H t‖ ^ 2 : ℝ) : ℂ) =
        ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
          (((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ)) /
            ((Real.sqrt a : ℂ) * (Real.sqrt b : ℂ))) *
            (what t * Complex.exp (Complex.I * t * (Real.log a - Real.log b))) := by
    intro t
    rw [← M_poly_mul_neg_eq_normSq, M_poly_mul_neg_eq_quotient_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp_rw [hpoint]
  have hint : ∀ a ∈ Finset.Icc 1 H, ∀ b ∈ Finset.Icc 1 H,
      Integrable (fun t : ℝ =>
        (((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ)) /
          ((Real.sqrt a : ℂ) * (Real.sqrt b : ℂ))) *
          (what t * Complex.exp (Complex.I * t * (Real.log a - Real.log b)))) := by
    intro a _ b _
    have hnorm : ∀ t : ℝ,
        ‖(((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ)) /
          ((Real.sqrt a : ℂ) * (Real.sqrt b : ℂ))) *
          (what t * Complex.exp (Complex.I * t * (Real.log a - Real.log b)))‖ =
        ‖(((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ)) /
          ((Real.sqrt a : ℂ) * (Real.sqrt b : ℂ)))‖ * ‖what t‖ := by
      intro t
      rw [norm_mul, norm_mul]
      have hexp : ‖Complex.exp (Complex.I * (t : ℂ) * ((Real.log a : ℂ) - (Real.log b : ℂ)))‖ = 1 := by
        have harg : Complex.I * (t : ℂ) * ((Real.log a : ℂ) - (Real.log b : ℂ)) =
            (((t * (Real.log a - Real.log b) : ℝ) : ℂ) * Complex.I) := by push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, mul_one]
    refine Integrable.mono' (hwhat.norm.const_mul
        ‖(((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ)) /
          ((Real.sqrt a : ℂ) * (Real.sqrt b : ℂ)))‖) ?_ ?_
    · have hmeas : AEStronglyMeasurable (fun t : ℝ =>
          Complex.exp (Complex.I * (t : ℂ) * ((Real.log a : ℂ) - (Real.log b : ℂ)))) :=
        (by fun_prop : Continuous fun t : ℝ =>
          Complex.exp (Complex.I * (t : ℂ) * ((Real.log a : ℂ) - (Real.log b : ℂ)))).aestronglyMeasurable
      exact ((hwhat.aestronglyMeasurable.mul hmeas).const_mul _)
    · filter_upwards with t
      rw [hnorm t]
  rw [integral_finsetSum _ (fun a ha => integrable_finsetSum _ (fun b hb => hint a ha b hb))]
  rw [Finset.mul_sum]
  have hsplit : ∀ a ∈ Finset.Icc 1 H,
      (1 / (2 * Real.pi : ℂ)) *
        (∫ t : ℝ, ∑ b ∈ Finset.Icc 1 H,
          (((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ)) /
            ((Real.sqrt a : ℂ) * (Real.sqrt b : ℂ))) *
            (what t * Complex.exp (Complex.I * t * (Real.log a - Real.log b)))) =
      (((ArithmeticFunction.moebius a : ℝ) ^ 2 / (a : ℝ) : ℝ) : ℂ) * w 0 +
        ∑ b ∈ (Finset.Icc 1 H).filter (fun b => a ≠ b),
          (((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ)) /
            ((Real.sqrt a : ℂ) * (Real.sqrt b : ℂ))) * w (Real.log a - Real.log b) := by
    intro a ha
    rw [integral_finsetSum _ (fun b hb => hint a ha b hb), Finset.mul_sum]
    have hterm : ∀ b ∈ Finset.Icc 1 H,
        (1 / (2 * Real.pi : ℂ)) *
          ∫ t : ℝ,
            (((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ)) /
              ((Real.sqrt a : ℂ) * (Real.sqrt b : ℂ))) *
              (what t * Complex.exp (Complex.I * t * (Real.log a - Real.log b))) =
        (((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ)) /
          ((Real.sqrt a : ℂ) * (Real.sqrt b : ℂ))) * w (Real.log a - Real.log b) := by
      intro b _
      rw [integral_const_mul, hinv (Real.log a - Real.log b)]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 H) (fun b => a = b)]
    have hdiag : (∑ b ∈ (Finset.Icc 1 H).filter (fun b => a = b),
        (((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ)) /
          ((Real.sqrt a : ℂ) * (Real.sqrt b : ℂ))) * w (Real.log a - Real.log b)) =
        (((ArithmeticFunction.moebius a : ℝ) ^ 2 / (a : ℝ) : ℝ) : ℂ) * w 0 := by
      have hf : (Finset.Icc 1 H).filter (fun b => a = b) = {a} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨_, rfl⟩; rfl
        · rintro rfl; exact ⟨ha, rfl⟩
      rw [hf, Finset.sum_singleton, sub_self]
      rw [Finset.mem_Icc] at ha
      have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha.1
      have hsq : (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) = (a : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha_pos.le]
        norm_cast
      push_cast
      rw [hsq]
      ring
    rw [hdiag, add_comm]
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]

/-! ### 3. Exact Euler-Product vs. Truncated Torus Polynomial Tail (§7) -/

/-- Finite Euler product `∏_{p ∈ S} (1 - z_p / √p)`. -/
def eulerProd (S : Finset ℕ) (z : ℕ → ℂ) : ℂ :=
  ∏ p ∈ S, (1 - z p / (Real.sqrt p : ℂ))

/-- Exact expansion of `eulerProd S z` over squarefree `S`-smooth divisors `∏_{p ∈ S} p`. -/
theorem eulerProd_eq_sum_divisors (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) (z : ℕ → ℂ) :
    eulerProd S z =
      ∑ n ∈ (∏ p ∈ S, p).divisors,
        ((ArithmeticFunction.moebius n : ℂ) / (Real.sqrt n : ℂ)) *
          ∏ p ∈ n.primeFactors, z p := by
  induction S using Finset.induction_on with
  | empty =>
    simp [eulerProd]
  | @insert p S hpS ih =>
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p S)
    have hS' : ∀ q ∈ S, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have ih' := ih hS'
    let P := ∏ q ∈ S, q
    have hP_pos : 0 < P := Finset.prod_pos fun q hq => (hS' q hq).pos
    have hcop : Nat.Coprime p P := by
      refine hp.coprime_iff_not_dvd.mpr fun hdvd => ?_
      obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hdvd
      change p ∣ q at hpq
      rw [Nat.prime_dvd_prime_iff_eq hp (hS' q hq)] at hpq
      subst hpq
      exact hpS hq
    have hprod_eq : ∏ q ∈ insert p S, q = p * P := Finset.prod_insert hpS
    have heuler : eulerProd (insert p S) z = (1 - z p / (Real.sqrt p : ℂ)) * eulerProd S z := by
      unfold eulerProd
      exact Finset.prod_insert hpS
    have hdisj : Disjoint P.divisors (P.divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro d hd1 hd2
      rw [Finset.mem_image] at hd2
      obtain ⟨e, _, rfl⟩ := hd2
      have hdP : p * e ∣ P := Nat.dvd_of_mem_divisors hd1
      exact hp.not_dvd_one (hcop.symm ▸ Nat.dvd_gcd ((dvd_mul_right p e).trans hdP) (dvd_refl p))
    have hdiv_eq : (p * P).divisors = P.divisors ∪ P.divisors.image (p * ·) := by
      ext n
      simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image, ne_eq, mul_eq_zero,
        not_or]
      constructor
      · rintro ⟨hn, _, hPnz⟩
        by_cases hpn : p ∣ n
        · right
          obtain ⟨d, rfl⟩ := hpn
          exact ⟨d, ⟨(Nat.mul_dvd_mul_iff_left hp.pos).mp hn, hPnz⟩, rfl⟩
        · left
          exact ⟨(hp.coprime_iff_not_dvd.mpr hpn).symm.dvd_of_dvd_mul_left hn, hPnz⟩
      · rintro (⟨hnP, hPnz⟩ | ⟨d, ⟨hdP, hPnz⟩, rfl⟩)
        · exact ⟨hnP.trans (dvd_mul_left P p), hp.ne_zero, hPnz⟩
        · exact ⟨Nat.mul_dvd_mul_left p hdP, hp.ne_zero, hPnz⟩
    rw [hprod_eq, hdiv_eq, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ hab => mul_left_cancel₀ hp.ne_zero hab)]
    have hp_sum : ∑ d ∈ P.divisors,
        ((ArithmeticFunction.moebius (p * d) : ℂ) / (Real.sqrt (p * d : ℕ) : ℂ)) *
          ∏ q ∈ (p * d).primeFactors, z q =
        -(z p / (Real.sqrt p : ℂ)) *
          ∑ d ∈ P.divisors,
            ((ArithmeticFunction.moebius d : ℂ) / (Real.sqrt d : ℂ)) * ∏ q ∈ d.primeFactors, z q := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdP : d ∣ P := Nat.dvd_of_mem_divisors hd
      have hcop_pd : Nat.Coprime p d := hcop.coprime_dvd_right hdP
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hmu : ArithmeticFunction.moebius (p * d) = -ArithmeticFunction.moebius d := by
        rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_pd,
          ArithmeticFunction.moebius_apply_prime hp]
        ring
      have hpf : (p * d).primeFactors = insert p d.primeFactors := by
        rw [Nat.primeFactors_mul hp.ne_zero hd_pos.ne', hp.primeFactors]
        simp
      have hp_not : p ∉ d.primeFactors := fun h =>
        hp.not_dvd_one (hcop_pd.symm ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors h) (dvd_refl p))
      have hsqrt : (Real.sqrt (p * d : ℕ) : ℂ) = (Real.sqrt p : ℂ) * (Real.sqrt d : ℂ) := by
        push_cast
        rw [Real.sqrt_mul (Nat.cast_nonneg p)]
        push_cast; rfl
      rw [hmu, hpf, Finset.prod_insert hp_not, hsqrt]
      push_cast
      ring
    rw [heuler, ih', hp_sum]
    ring

private lemma squarefree_finset_prod (S : Finset ℕ) (hS : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hpT ihT =>
    have hT : ∀ q ∈ T, Nat.Prime q := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hp : Nat.Prime p := hS p (Finset.mem_insert_self p T)
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := by
      refine hp.coprime_iff_not_dvd.mpr fun hdvd => ?_
      obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hdvd
      change p ∣ q at hpq
      rw [Nat.prime_dvd_prime_iff_eq hp (hT q hq)] at hpq
      subst hpq
      exact hpT hq
    rw [Finset.prod_insert hpT]
    exact (Nat.squarefree_mul hcop).mpr ⟨hp.squarefree, ihT hT⟩

/-- Exact difference between the finite Euler product over primes `p ≤ H` and `evalTorus H θ`:
it is exclusively the `H`-smooth squarefree tail `n > H` dividing `∏_{p ≤ H} p`. -/
theorem eulerProd_sub_evalTorus_eq_smooth_tail (H : ℕ) (θ : ℕ → ℝ) :
    eulerProd ((Finset.Icc 1 H).filter Nat.Prime) (fun p => Complex.exp (Complex.I * (θ p : ℂ))) -
        evalTorus H θ =
      ∑ n ∈ ((∏ p ∈ (Finset.Icc 1 H).filter Nat.Prime, p).divisors).filter (fun n => H < n),
        ((ArithmeticFunction.moebius n : ℂ) / (Real.sqrt n : ℂ)) *
          ∏ p ∈ n.primeFactors, Complex.exp (Complex.I * (θ p : ℂ)) := by
  let S := (Finset.Icc 1 H).filter Nat.Prime
  let P := ∏ p ∈ S, p
  have hS : ∀ p ∈ S, Nat.Prime p := fun p hp => (Finset.mem_filter.mp hp).2
  have hP_pos : 0 < P := Finset.prod_pos fun p hp => (hS p hp).pos
  have heuler := eulerProd_eq_sum_divisors S hS (fun p => Complex.exp (Complex.I * (θ p : ℂ)))
  have hP_sq : Squarefree P := squarefree_finset_prod S hS
  have hle_eq : evalTorus H θ =
      ∑ n ∈ P.divisors.filter (fun n => ¬ H < n),
        ((ArithmeticFunction.moebius n : ℂ) / (Real.sqrt n : ℂ)) *
          ∏ p ∈ n.primeFactors, Complex.exp (Complex.I * (θ p : ℂ)) := by
    have hterm_sq : ∀ n : ℕ, Squarefree n →
        ∏ p ∈ n.primeFactors, Complex.exp (Complex.I * (n.factorization p : ℂ) * (θ p : ℂ)) =
          ∏ p ∈ n.primeFactors, Complex.exp (Complex.I * (θ p : ℂ)) := by
      intro n hsq
      refine Finset.prod_congr rfl fun p hp => ?_
      have hfac : n.factorization p = 1 := by
        have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
        have hpd : p ∣ n := Nat.dvd_of_mem_primeFactors hp
        have hn_nz : n ≠ 0 := hsq.ne_zero
        have hpos : 0 < n.factorization p := hp_prime.factorization_pos_of_dvd hn_nz hpd
        have hle1 : n.factorization p ≤ 1 := by
          by_contra hgt
          push Not at hgt
          exact hp_prime.not_isUnit (hsq p (by simpa [sq] using (hp_prime.pow_dvd_iff_le_factorization hn_nz).mpr hgt))
        omega
      rw [hfac, Nat.cast_one, mul_one]
    have hleft : evalTorus H θ =
        ∑ n ∈ (Finset.Icc 1 H).filter Squarefree,
          ((ArithmeticFunction.moebius n : ℂ) / (Real.sqrt n : ℂ)) *
            ∏ p ∈ n.primeFactors, Complex.exp (Complex.I * (θ p : ℂ)) := by
      unfold evalTorus
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 H) Squarefree]
      have hzero : ∑ n ∈ (Finset.Icc 1 H).filter (fun n => ¬ Squarefree n),
          ((ArithmeticFunction.moebius n : ℂ) / (Real.sqrt n : ℂ)) *
            ∏ p ∈ n.primeFactors, Complex.exp (Complex.I * (n.factorization p : ℂ) * (θ p : ℂ)) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hnsq : ¬ Squarefree n := (Finset.mem_filter.mp hn).2
        simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [hterm_sq n (Finset.mem_filter.mp hn).2]
    rw [hleft]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hn1, hnH⟩, hsq⟩
      have hdvd : n ∣ P := by
        rw [← Nat.prod_primeFactors_of_squarefree hsq]
        refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
        have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
        have hp_le : p ≤ n := Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_prime.pos, hp_le.trans hnH⟩, hp_prime⟩
      exact ⟨⟨hdvd, hP_pos.ne'⟩, by omega⟩
    · rintro ⟨⟨hdvd, _⟩, hnle⟩
      have hn_pos : 0 < n := Nat.pos_of_dvd_of_pos hdvd hP_pos
      have hsq : Squarefree n := hP_sq.squarefree_of_dvd hdvd
      exact ⟨⟨hn_pos, by omega⟩, hsq⟩
  rw [heuler, hle_eq, ← Finset.sum_filter_add_sum_filter_not P.divisors (fun n => H < n)]
  ring

end RH.NearFrequencyAndEulerGap

#print axioms RH.NearFrequencyAndEulerGap.log_diff_bounds
#print axioms RH.NearFrequencyAndEulerGap.near_freq_step_bounds
#print axioms RH.NearFrequencyAndEulerGap.fourier_B_abs_le_normSq
#print axioms RH.NearFrequencyAndEulerGap.windowed_normSq_decomp
#print axioms RH.NearFrequencyAndEulerGap.eulerProd_eq_sum_divisors
#print axioms RH.NearFrequencyAndEulerGap.eulerProd_sub_evalTorus_eq_smooth_tail


