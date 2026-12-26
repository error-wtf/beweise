import Mathlib

/-!
# MultiplicativeCountermodel — Revision 9: Multiplicative `μ`-Mimicking Countermodels `λ_P` and `λ_{P(X)}`

Formalizes Items 3 and 5 of **Revision 9 (Exact Hankel Main Term & Multiplicative Countermodel)**:

1. **`lambdaP P n := μ(n)² · (-1)^{#{p ∈ P : p ∣ n}}`** (with `lambdaP P 0 = 0`):
   - `lambdaP_isMultiplicative` (for any finite set `P` of primes)
   - `lambdaP_eq_zero_of_not_squarefree`, `lambdaP_mem_neg_one_zero_one`
   - `lambdaP_prime_mem` (`p ∈ P → λ_P(p) = -1 = μ(p)`)
   - `lambdaP_prime_not_mem` (`p` prime, `p ∉ P → λ_P(p) = 1`)
   - `lambdaP_eq_moebius_of_primeFactors_subset` (exact agreement with `μ` on all numbers supported in `P`)
2. **Dirichlet convolution factorization `lambdaP P = muSq * hP P`:**
   - `hP P` is multiplicative with `hP P (p^k) = 2(-1)^k` (`p ∈ P, k ≥ 1`) and `0` (`p ∉ P, k ≥ 1`).
   - `lambdaP_eq_muSq_mul_hP : lambdaP P = muSq * hP P`.
3. **Explicit elementary squarefree & `λ_P` summatory asymptotics (no Tauberian theorem!):**
   - `moebius_div_sq_tsum : ∑' n : ℕ, (μ n : ℝ) / n² = 6 / π²`.
   - `sqfree_sum_bound : |∑_{1 ≤ n ≤ x} μ(n)² - (6/π²) x| ≤ 3 √x` for all `x ≥ 0`.
   - `tsum_hP_div_eq : ∑' d, hP P d / d = ∏_{p ∈ P} (p - 1) / (p + 1)`.
   - `tsum_abs_hP_div_sqrt_eq : ∑' d, |hP P d| / √d = ∏_{p ∈ P} (1 + 2 / (√p - 1))`.
   - `lambdaP_sum_bound : |∑_{1 ≤ n ≤ x} λ_P(n) - cP P · x| ≤ 3 · BP P · √x` for all `x ≥ 0`.
4. **Dynamic countermodel `P_dyn X := {p prime : p ≤ ⌊log log X⌋₊}`:**
   - `lambdaP_dyn_eq_moebius_of_ge` (pointwise convergence `λ_{P(X)}(n) → μ(n)` for every fixed `n`).
   - `cP_dyn_lower : (6 / π²) · (log X)^{-log 3} ≤ cP (P_dyn X)` for `X ≥ exp 1`.
   - `BP_dyn_upper : BP (P_dyn X) ≤ (log X)^{log 6}` for `X ≥ exp 1`.

Zero `sorry`, standard axioms only.
-/

set_option autoImplicit false
open scoped BigOperators ArithmeticFunction Nat
open Finset Real

namespace GreenV9.MultCounter

/-! ### 1. Definitions: `muSq`, `lambdaP`, `hP` -/

/-- The squarefree indicator `μ(n)²` as an arithmetic function. -/
def muSq : ArithmeticFunction ℤ where
  toFun n := (ArithmeticFunction.moebius n) ^ 2
  map_zero' := by simp

/-- Multiplicative `μ`-mimicking countermodel `λ_P(n) = μ(n)² (-1)^{#{p ∈ P : p ∣ n}}`. -/
def lambdaP (P : Finset ℕ) : ArithmeticFunction ℤ where
  toFun n :=
    if n = 0 then 0
    else (ArithmeticFunction.moebius n) ^ 2 * (-1 : ℤ) ^ (P.filter (fun p => p ∣ n)).card
  map_zero' := by simp

/-- Multiplicative Dirichlet correction `h_P` with `h_P(p^k) = 2(-1)^k` (`p ∈ P, k ≥ 1`) and `0` (`p ∉ P`). -/
def hP (P : Finset ℕ) : ArithmeticFunction ℤ where
  toFun n :=
    if n = 0 then 0
    else if ∀ p ∈ n.primeFactors, p ∈ P then
      ∏ p ∈ n.primeFactors, (2 * (-1 : ℤ) ^ (n.factorization p))
    else 0
  map_zero' := by simp

@[simp] theorem muSq_apply (n : ℕ) : muSq n = (ArithmeticFunction.moebius n) ^ 2 := rfl

theorem muSq_eq_zero_or_one (n : ℕ) : muSq n = 0 ∨ muSq n = 1 := by
  unfold muSq; simp only [ArithmeticFunction.coe_mk]
  by_cases h : Squarefree n
  · right; simp [ArithmeticFunction.moebius_apply_of_squarefree h, ← pow_mul]
  · left; simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree h]

theorem muSq_eq_one_iff {n : ℕ} : muSq n = 1 ↔ Squarefree n := by
  constructor
  · intro h; by_contra hns
    simp [muSq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns] at h
  · intro h; simp [muSq, ArithmeticFunction.moebius_apply_of_squarefree h, ← pow_mul]

theorem muSq_eq_zero_iff {n : ℕ} : muSq n = 0 ↔ ¬ Squarefree n := by
  constructor
  · intro h hs; rw [muSq_eq_one_iff.mpr hs] at h; norm_num at h
  · intro hns; simp [muSq, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]

theorem muSq_isMultiplicative : muSq.IsMultiplicative := by
  refine ⟨by simp [muSq], ?_⟩
  intro m n hmn
  simp only [muSq_apply]
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn, mul_pow]

theorem lambdaP_apply_ne_zero (P : Finset ℕ) {n : ℕ} (hn : n ≠ 0) :
    lambdaP P n = muSq n * (-1 : ℤ) ^ (P.filter (fun p => p ∣ n)).card := by
  simp [lambdaP, muSq, hn]

theorem lambdaP_isMultiplicative {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) :
    (lambdaP P).IsMultiplicative := by
  refine ⟨?_, ?_⟩
  · simp only [lambdaP, ArithmeticFunction.coe_mk, one_ne_zero, ite_false]
    have hfilt : P.filter (fun p => p ∣ 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp hd; exact (hP p hp).not_dvd_one hd
    rw [hfilt]; simp
  intro m n hmn
  by_cases hm : m = 0
  · subst hm; simp
  by_cases hn : n = 0
  · subst hn; simp
  have hmul : m * n ≠ 0 := mul_ne_zero hm hn
  rw [lambdaP_apply_ne_zero P hmul, lambdaP_apply_ne_zero P hm, lambdaP_apply_ne_zero P hn,
    muSq_isMultiplicative.map_mul_of_coprime hmn]
  have hdisj : Disjoint (P.filter (fun p => p ∣ m)) (P.filter (fun p => p ∣ n)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have hprime := hP p (Finset.mem_filter.mp hp1).1
    have h1 : p ∣ m := (Finset.mem_filter.mp hp1).2
    have h2 : p ∣ n := (Finset.mem_filter.mp hp2).2
    exact hprime.not_dvd_one (hmn.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
  have hunion : P.filter (fun p => p ∣ m * n) =
      P.filter (fun p => p ∣ m) ∪ P.filter (fun p => p ∣ n) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hpP, hdiv⟩
      rcases (hP p hpP).dvd_mul.mp hdiv with h1 | h2
      · exact Or.inl ⟨hpP, h1⟩
      · exact Or.inr ⟨hpP, h2⟩
    · rintro (⟨hpP, h1⟩ | ⟨hpP, h2⟩)
      · exact ⟨hpP, dvd_mul_of_dvd_left h1 n⟩
      · exact ⟨hpP, dvd_mul_of_dvd_right h2 m⟩
  rw [hunion, Finset.card_union_of_disjoint hdisj, pow_add]
  ring

theorem lambdaP_eq_zero_of_not_squarefree (P : Finset ℕ) {n : ℕ} (hns : ¬ Squarefree n) :
    lambdaP P n = 0 := by
  by_cases h0 : n = 0
  · simp [h0]
  · rw [lambdaP_apply_ne_zero P h0, muSq_eq_zero_iff.mpr hns, zero_mul]

theorem lambdaP_mem_neg_one_zero_one (P : Finset ℕ) (n : ℕ) :
    lambdaP P n = -1 ∨ lambdaP P n = 0 ∨ lambdaP P n = 1 := by
  by_cases h0 : n = 0
  · simp [h0]
  · rw [lambdaP_apply_ne_zero P h0]
    rcases muSq_eq_zero_or_one n with hm | hm
    · right; left; simp [hm]
    · rw [hm, one_mul]
      rcases neg_one_pow_eq_or ℤ (P.filter (fun p => p ∣ n)).card with h1 | h2
      · right; right; exact h1
      · left; exact h2

theorem lambdaP_abs_le_one (P : Finset ℕ) (n : ℕ) : |(lambdaP P n : ℝ)| ≤ 1 := by
  rcases lambdaP_mem_neg_one_zero_one P n with h | h | h <;> simp [h]

theorem lambdaP_prime_mem {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) {p : ℕ} (hp : p ∈ P) :
    lambdaP P p = -1 := by
  have hpr := hP p hp
  rw [lambdaP_apply_ne_zero P hpr.ne_zero, muSq_eq_one_iff.mpr hpr.squarefree, one_mul]
  have hfilt : P.filter (fun q => q ∣ p) = {p} := by
    ext q; simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hqP, hdiv⟩
      exact (Nat.prime_dvd_prime_iff_eq (hP q hqP) hpr).mp hdiv
    · rintro rfl; exact ⟨hp, dvd_rfl⟩
  simp [hfilt]

theorem lambdaP_prime_not_mem {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {p : ℕ} (hpr : Nat.Prime p) (hp : p ∉ P) :
    lambdaP P p = 1 := by
  rw [lambdaP_apply_ne_zero P hpr.ne_zero, muSq_eq_one_iff.mpr hpr.squarefree, one_mul]
  have hfilt : P.filter (fun q => q ∣ p) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro q hqP hdiv
    exact hp ((Nat.prime_dvd_prime_iff_eq (hP q hqP) hpr).mp hdiv ▸ hqP)
  simp [hfilt]

theorem lambdaP_eq_moebius_of_primeFactors_subset {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    {n : ℕ} (hsub : n.primeFactors ⊆ P) :
    lambdaP P n = ArithmeticFunction.moebius n := by
  by_cases hs : Squarefree n
  · have hn0 : n ≠ 0 := hs.ne_zero
    rw [lambdaP_apply_ne_zero P hn0, muSq_eq_one_iff.mpr hs, one_mul]
    have hfilt : P.filter (fun p => p ∣ n) = n.primeFactors := by
      ext p; simp only [Finset.mem_filter, Nat.mem_primeFactors]
      constructor
      · rintro ⟨hpP, hdiv⟩; exact ⟨hP p hpP, hdiv, hn0⟩
      · rintro ⟨hp, hdiv, _⟩; exact ⟨hsub (Nat.mem_primeFactors.mpr ⟨hp, hdiv, hn0⟩), hdiv⟩
    rw [hfilt, ArithmeticFunction.moebius_apply_of_squarefree hs]
    congr 1
    rw [ArithmeticFunction.cardFactors_apply, ← List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList hn0).mp hs),
      show n.primeFactors = n.primeFactorsList.toFinset from by
        ext p; simp [Nat.mem_primeFactors]]
  · rw [lambdaP_eq_zero_of_not_squarefree P hs, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hs]

theorem hP_isMultiplicative (P : Finset ℕ) : (hP P).IsMultiplicative := by
  refine ⟨by simp [hP], ?_⟩
  intro m n hmn
  by_cases hm : m = 0
  · subst hm; simp
  by_cases hn : n = 0
  · subst hn; simp
  have hmul : m * n ≠ 0 := mul_ne_zero hm hn
  change (if m * n = 0 then (0 : ℤ)
      else if ∀ p ∈ (m * n).primeFactors, p ∈ P then
        ∏ p ∈ (m * n).primeFactors, (2 * (-1 : ℤ) ^ ((m * n).factorization p)) else 0) =
    (if m = 0 then 0
      else if ∀ p ∈ m.primeFactors, p ∈ P then
        ∏ p ∈ m.primeFactors, (2 * (-1 : ℤ) ^ (m.factorization p)) else 0) *
    (if n = 0 then 0
      else if ∀ p ∈ n.primeFactors, p ∈ P then
        ∏ p ∈ n.primeFactors, (2 * (-1 : ℤ) ^ (n.factorization p)) else 0)
  rw [ite_eq_right hmul, ite_eq_right hm, ite_eq_right hn, Nat.primeFactors_mul hm hn]
  have hdisj : Disjoint m.primeFactors n.primeFactors := hmn.disjoint_primeFactors
  by_cases hcond : ∀ p ∈ m.primeFactors ∪ n.primeFactors, p ∈ P
  · have hcm : ∀ p ∈ m.primeFactors, p ∈ P := fun p hp => hcond p (Finset.mem_union_left _ hp)
    have hcn : ∀ p ∈ n.primeFactors, p ∈ P := fun p hp => hcond p (Finset.mem_union_right _ hp)
    rw [ite_eq_left hcond, ite_eq_left hcm, ite_eq_left hcn, Finset.prod_union hdisj]
    congr 1
    · refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.factorization_mul hm hn, Finsupp.add_apply]
      have h0 : n.factorization p = 0 := by
        rw [Nat.factorization_eq_zero_iff]; right; left
        intro hdiv
        have hmem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, hdiv, hn⟩
        exact Finset.disjoint_left.mp hdisj hp hmem
      simp [h0]
    · refine Finset.prod_congr rfl fun p hp => ?_
      rw [Nat.factorization_mul hm hn, Finsupp.add_apply]
      have h0 : m.factorization p = 0 := by
        rw [Nat.factorization_eq_zero_iff]; right; left
        intro hdiv
        have hmem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hp).1, hdiv, hm⟩
        exact Finset.disjoint_left.mp hdisj hmem hp
      simp [h0]
  · rw [ite_eq_right hcond]
    by_cases hcm : ∀ p ∈ m.primeFactors, p ∈ P
    · have hcn : ¬ ∀ p ∈ n.primeFactors, p ∈ P := fun h => hcond fun p hp => by
        rcases Finset.mem_union.mp hp with h1 | h2
        · exact hcm p h1
        · exact h p h2
      rw [ite_eq_left hcm, ite_eq_right hcn, mul_zero]
    · rw [ite_eq_right hcm, zero_mul]

theorem hP_prime_pow_mem {P : Finset ℕ} {p k : ℕ} (hpr : Nat.Prime p) (hp : p ∈ P) (hk : 1 ≤ k) :
    hP P (p ^ k) = 2 * (-1 : ℤ) ^ k := by
  have hk0 : k ≠ 0 := by omega
  simp only [hP, ArithmeticFunction.coe_mk, pow_ne_zero k hpr.ne_zero, ite_false,
    Nat.primeFactors_prime_pow hk0 hpr, Finset.mem_singleton, forall_eq, hp, ite_true,
    Finset.prod_singleton, hpr.factorization_pow, Finsupp.single_eq_same]

theorem hP_prime_pow_not_mem {P : Finset ℕ} {p k : ℕ} (hpr : Nat.Prime p) (hp : p ∉ P) (hk : 1 ≤ k) :
    hP P (p ^ k) = 0 := by
  have hk0 : k ≠ 0 := by omega
  simp only [hP, ArithmeticFunction.coe_mk, pow_ne_zero k hpr.ne_zero, ite_false,
    Nat.primeFactors_prime_pow hk0 hpr, Finset.mem_singleton, forall_eq, hp, ite_false]

/-- Exact Dirichlet convolution factorization `λ_P = μ² * h_P`. -/
theorem lambdaP_eq_muSq_mul_hP {P : Finset ℕ} (hP_prime : ∀ p ∈ P, Nat.Prime p) :
    lambdaP P = muSq * hP P := by
  have hm1 : (lambdaP P).IsMultiplicative := lambdaP_isMultiplicative hP_prime
  have hm2 : (muSq * hP P).IsMultiplicative := muSq_isMultiplicative.mul (hP_isMultiplicative P)
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers (lambdaP P) hm1 (muSq * hP P) hm2).mpr ?_
  intro p k hpr
  by_cases hk : k = 0
  · subst hk; simp [hm1.map_one, hm2.map_one]
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun a b => muSq a * hP P b)]
  rw [Nat.divisors_prime_pow hpr, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  have hterm : ∀ j ∈ Finset.range (k + 1),
      muSq (p ^ j) * hP P (p ^ k / p ^ j) =
        if j = 0 then hP P (p ^ k)
        else if j = 1 then hP P (p ^ (k - 1))
        else 0 := by
    intro j hj
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdiv : p ^ k / p ^ j = p ^ (k - j) := by
      rw [← Nat.pow_div hjle hpr.pos]
    rw [hdiv]
    by_cases hj0 : j = 0
    · subst hj0; simp [muSq_isMultiplicative.map_one]
    · by_cases hj1 : j = 1
      · subst hj1; simp [muSq_eq_one_iff.mpr hpr.squarefree]
      · simp only [hj0, hj1, ite_false]
        have hns : ¬ Squarefree (p ^ j) := by
          intro hsf
          have : p * p ∣ p ^ j := by
            rw [← sq]; exact Nat.pow_dvd_pow p (by omega : 2 ≤ j)
          exact hpr.not_isUnit (hsf p this)
        simp [muSq_eq_zero_iff.mpr hns]
  rw [Finset.sum_congr rfl hterm]
  have hsum : ∑ j ∈ Finset.range (k + 1),
      (if j = 0 then hP P (p ^ k) else if j = 1 then hP P (p ^ (k - 1)) else 0) =
      hP P (p ^ k) + hP P (p ^ (k - 1)) := by
    have hk_eq : k + 1 = (k - 1) + 2 := by omega
    rw [hk_eq, Finset.sum_range_succ', Finset.sum_range_succ']
    simp [add_comm]
  rw [hsum]
  by_cases hp : p ∈ P
  · by_cases hk1eq : k = 1
    · subst hk1eq
      rw [hP_prime_pow_mem hpr hp le_rfl, pow_one, lambdaP_prime_mem hP_prime hp, Nat.sub_self, pow_zero,
        (hP_isMultiplicative P).map_one]
      norm_num
    · have hk2 : 2 ≤ k := by omega
      have hns : ¬ Squarefree (p ^ k) := fun hsf =>
        hpr.not_isUnit (hsf p (by rw [← sq]; exact Nat.pow_dvd_pow p hk2))
      rw [lambdaP_eq_zero_of_not_squarefree P hns, hP_prime_pow_mem hpr hp hk1,
        hP_prime_pow_mem hpr hp (by omega : 1 ≤ k - 1)]
      have hpow : (-1 : ℤ) ^ k = -((-1 : ℤ) ^ (k - 1)) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        ring
      rw [hpow]; ring
  · by_cases hk1eq : k = 1
    · subst hk1eq
      rw [hP_prime_pow_not_mem hpr hp le_rfl, pow_one, lambdaP_prime_not_mem hP_prime hpr hp,
        Nat.sub_self, pow_zero, (hP_isMultiplicative P).map_one]
      norm_num
    · have hk2 : 2 ≤ k := by omega
      have hns : ¬ Squarefree (p ^ k) := fun hsf =>
        hpr.not_isUnit (hsf p (by rw [← sq]; exact Nat.pow_dvd_pow p hk2))
      rw [lambdaP_eq_zero_of_not_squarefree P hns, hP_prime_pow_not_mem hpr hp hk1,
        hP_prime_pow_not_mem hpr hp (by omega : 1 ≤ k - 1)]
      norm_num

/-! ### 2. Elementary Squarefree Counting `∑_{n ≤ x} μ(n)² = (6 / π²) x + O(3 √x)` -/

/-- Exact identity `μ(n)² = ∑_{d : d² ∣ n} μ(d)` for every `n ≥ 1`. -/
theorem muSq_eq_sum_moebius_sq_dvd {n : ℕ} (hn : n ≠ 0) :
    muSq n = ∑ d ∈ Finset.Icc 1 n, if d ^ 2 ∣ n then ArithmeticFunction.moebius d else 0 := by
  -- Extract the largest k ≥ 1 with k^2 ∣ n
  have hS_ne : (Finset.Icc 1 n |>.filter (fun k => k ^ 2 ∣ n)).Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_iff_ne_zero.mpr hn⟩, by simp⟩⟩
  let k : ℕ := ((Finset.Icc 1 n).filter (fun k => k ^ 2 ∣ n)).max' hS_ne
  have hk_mem := Finset.max'_mem _ hS_ne
  have hk_dvd : k ^ 2 ∣ n := (Finset.mem_filter.mp hk_mem).2
  have hk_pos : 0 < k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk_mem).1).1
  have hiff : ∀ d : ℕ, d ^ 2 ∣ n ↔ d ∣ k := by
    intro d
    constructor
    · intro hd2
      have hd_pos : 0 < d := by
        by_contra h0; push Not at h0
        have : d = 0 := by omega
        subst this; simp [hn] at hd2
      have hgcd_mem : ∀ p : ℕ, Nat.Prime p → d.factorization p ≤ k.factorization p := by
        intro p hpr
        have hn_fac : 2 * d.factorization p ≤ n.factorization p := by
          have := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd_pos.ne') hn).mpr hd2 p
          simpa [Nat.factorization_pow] using this
        have hkm : 2 * k.factorization p ≤ n.factorization p := by
          have := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hk_pos.ne') hn).mpr hk_dvd p
          simpa [Nat.factorization_pow] using this
        by_contra hlt; push Not at hlt
        set l := Nat.lcm d k
        have hl_pos : 0 < l := Nat.pos_of_ne_zero (Nat.lcm_ne_zero hd_pos.ne' hk_pos.ne')
        have hl2_dvd : l ^ 2 ∣ n := by
          rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hl_pos.ne') hn]
          intro q
          rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, Nat.factorization_lcm hd_pos.ne' hk_pos.ne']
          simp only [Finsupp.sup_apply]
          by_cases hq : Nat.Prime q
          · have h1 := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hd_pos.ne') hn).mpr hd2 q
            have h2 := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hk_pos.ne') hn).mpr hk_dvd q
            simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul] at h1 h2
            omega
          · simp [Nat.factorization_eq_zero_of_not_prime _ hq]
        have hl_le_n : l ≤ n := by
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hl2_dvd
          calc l ≤ l ^ 2 := Nat.le_self_pow (by norm_num) l
            _ ≤ n := this
        have hl_le_k : l ≤ k :=
          Finset.le_max' _ l (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl_pos, hl_le_n⟩, hl2_dvd⟩)
        have hfac_le := (Nat.factorization_le_iff_dvd hl_pos.ne' hk_pos.ne').mpr (by
          have hkl : k ∣ l := Nat.dvd_lcm_right d k
          have heq : l = k := le_antisymm hl_le_k (Nat.le_of_dvd hl_pos hkl)
          rw [heq]) p
        rw [Nat.factorization_lcm hd_pos.ne' hk_pos.ne', Finsupp.sup_apply] at hfac_le
        omega
      have hfac_le_all : d.factorization ≤ k.factorization := by
        intro p
        by_cases hp : Nat.Prime p
        · exact hgcd_mem p hp
        · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
      exact (Nat.factorization_le_iff_dvd hd_pos.ne' hk_pos.ne').mp hfac_le_all
    · intro hdk
      exact dvd_trans (pow_dvd_pow_of_dvd hdk 2) hk_dvd
  have hsum_eq : (∑ d ∈ Finset.Icc 1 n, if d ^ 2 ∣ n then ArithmeticFunction.moebius d else 0) =
      ∑ d ∈ k.divisors, ArithmeticFunction.moebius d := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, hd2⟩; exact ⟨(hiff d).mp hd2, hk_pos.ne'⟩
    · rintro ⟨hdk, _⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdk hk_pos
      have hd_le_n : d ≤ n := (Nat.le_of_dvd hk_pos hdk).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hn)
        (dvd_trans (by simp [sq]) hk_dvd))
      exact ⟨⟨hd_pos, hd_le_n⟩, (hiff d).mpr hdk⟩
  rw [hsum_eq]
  have hmu_zeta : (∑ d ∈ k.divisors, ArithmeticFunction.moebius d) =
      ((ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) k) := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun a b =>
      ArithmeticFunction.moebius a * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) b)]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hq : k / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hk_pos (Nat.mem_divisors.mp hd).1)
      (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hk_pos)).ne'
    simp [ArithmeticFunction.zeta_apply, hq]
  rw [hmu_zeta, ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
  by_cases hk1 : k = 1
  · simp only [hk1, ite_true]
    rw [muSq_eq_one_iff]
    intro p hp2
    by_contra hpu
    have hpr : ∃ q : ℕ, Nat.Prime q ∧ q ∣ p := Nat.exists_prime_and_dvd fun h1 => hpu (h1 ▸ isUnit_one)
    obtain ⟨q, hq, hqp⟩ := hpr
    have hq2 : q ^ 2 ∣ n := dvd_trans (by rw [sq]; exact mul_dvd_mul hqp hqp) hp2
    have hqk : q ∣ k := (hiff q).mp hq2
    rw [hk1] at hqk
    exact hq.not_dvd_one hqk
  · simp only [hk1, ite_false]
    rw [muSq_eq_zero_iff]
    intro hsf
    have := hsf k (by simpa [sq] using hk_dvd)
    exact hk1 (Nat.isUnit_iff.mp this)

/-- Exact series `∑' n : ℕ, μ(n) / n² = 6 / π²` proved from `hasSum_zeta_two` and `μ * 1 = δ₁`. -/
theorem moebius_div_sq_tsum :
    ∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ 2 = 6 / Real.pi ^ 2 := by
  have hz2 : HasSum (fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2) (Real.pi ^ 2 / 6) := hasSum_zeta_two
  have hpi : Real.pi ^ 2 / 6 ≠ 0 := by positivity
  have hmu_sum : Summable (fun n : ℕ => (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ 2) := by
    refine hz2.summable.of_norm_bounded fun n => ?_
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (n : ℝ))]
    have h1 : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n)
    exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
  have hpair_sum : Summable (fun p : ℕ × ℕ =>
      ((ArithmeticFunction.moebius p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) := by
    refine (hz2.summable.mul_of_nonneg hz2.summable
      (fun _ => by positivity) (fun _ => by positivity)).of_norm_bounded fun p => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg (sq_nonneg (p.1 : ℝ)),
      abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / (p.2 : ℝ) ^ 2)]
    have h1 : |(ArithmeticFunction.moebius p.1 : ℝ)| ≤ 1 := by
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := p.1)
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h1 (sq_nonneg _)) (by positivity)
  have hprod : (∑' n : ℕ, (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) ^ 2) * (Real.pi ^ 2 / 6) = 1 := by
    rw [← hz2.tsum_eq]
    have hfib : (∑' p : ℕ × ℕ,
        ((ArithmeticFunction.moebius p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) =
        ∑' n : ℕ, if n = 1 then (1 : ℝ) else 0 := by
      rw [← (hpair_sum.hasSum.tsum_fiberwise (fun p : ℕ × ℕ => p.1 * p.2)).tsum_eq]
      refine tsum_congr fun n => ?_
      by_cases hn0 : n = 0
      · subst hn0
        simp only [Nat.zero_ne_one, ite_false]
        refine (tsum_congr fun ⟨⟨d, m⟩, hdm⟩ => ?_).trans tsum_zero
        rcases mul_eq_zero.mp hdm with rfl | rfl <;> simp
      · have hset : (fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {n} = (n.divisorsAntidiagonal : Set (ℕ × ℕ)) := by
          ext ⟨d, m⟩; simp [Nat.mem_divisorsAntidiagonal, hn0]
        rw [tsum_subtype ((fun p : ℕ × ℕ => p.1 * p.2) ⁻¹' {n})
          (fun p => ((ArithmeticFunction.moebius p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)), hset]
        have hfin : ∑' p : ℕ × ℕ,
            Set.indicator (n.divisorsAntidiagonal : Set (ℕ × ℕ))
              (fun p => ((ArithmeticFunction.moebius p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) p =
            ∑ p ∈ n.divisorsAntidiagonal,
              ((ArithmeticFunction.moebius p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) := by
          rw [tsum_eq_sum (s := n.divisorsAntidiagonal)]
          · exact Finset.sum_congr rfl fun p hp => by simp [Set.indicator_of_mem hp]
          · intro p hp; simp [Set.indicator_of_notMem hp]
        rw [hfin]
        have hsimp : ∑ p ∈ n.divisorsAntidiagonal,
              ((ArithmeticFunction.moebius p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) =
            ((∑ p ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius p.1 : ℤ) : ℤ) : ℝ) / (n : ℝ) ^ 2 := by
          rw [Int.cast_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun ⟨d, m⟩ hdm => ?_
          have hmul_dm : (d : ℝ) * (m : ℝ) = (n : ℝ) := by
            exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hdm).1
          rw [← hmul_dm, mul_pow]; field_simp
        rw [hsimp]
        have hmz : ∑ p ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius p.1 =
            if n = 1 then (1 : ℤ) else 0 := by
          have := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.moebius_mul_coe_zeta
          rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at this
          convert this using 2 with ⟨d, m⟩ hdm
          have hm0 : m ≠ 0 := (Nat.pos_of_ne_zero (fun h0 => by
            have := (Nat.mem_divisorsAntidiagonal.mp hdm).1; simp [h0] at this; exact hn0 this.symm)).ne'
          simp [ArithmeticFunction.zeta_apply, hm0]
        rw [hmz]; by_cases hn1 : n = 1 <;> simp [hn1]
    have ht : (∑' n : ℕ, if n = 1 then (1 : ℝ) else 0) = 1 := by
      simp [tsum_ite_eq]
    calc (∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) *
            (∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ 2)
        = ∑' p : ℕ × ℕ, ((ArithmeticFunction.moebius p.1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) := by
          rw [← tsum_mul_tsum_of_summable_norm hmu_sum.norm hz2.summable.norm]
      _ = ∑' n : ℕ, if n = 1 then (1 : ℝ) else 0 := hfib
      _ = 1 := ht
  field_simp [hpi] at hprod ⊢; linarith

/-- Elementary telescoping tail bound `∑_{d > K} 1 / d² ≤ 2 / √x` for `K = ⌊√x⌋₊`, `x ≥ 1`. -/
theorem tail_inv_sq_le {x : ℝ} (hx : 1 ≤ x) :
    ∑' m : ℕ, (1 : ℝ) / (((⌊√x⌋₊ + 1 + m : ℕ) : ℝ) ^ 2) ≤ 2 / √x := by
  set K : ℕ := ⌊√x⌋₊
  have hK1 : 1 ≤ K := (Nat.one_le_floor_iff √x).mpr (by rw [Real.one_le_sqrt]; exact hx)
  have hKpos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
  have hterm : ∀ m : ℕ,
      (1 : ℝ) / (((K + 1 + m : ℕ) : ℝ) ^ 2) ≤
        (1 : ℝ) / ((K + m : ℕ) : ℝ) - (1 : ℝ) / ((K + m + 1 : ℕ) : ℝ) := by
    intro m
    have hm1 : (0 : ℝ) < ((K + m : ℕ) : ℝ) := by positivity
    have hm2 : (0 : ℝ) < ((K + m + 1 : ℕ) : ℝ) := by positivity
    rw [show K + 1 + m = K + m + 1 by omega]
    have hdiff : (1 : ℝ) / ((K + m : ℕ) : ℝ) - (1 : ℝ) / ((K + m + 1 : ℕ) : ℝ) =
        1 / (((K + m : ℕ) : ℝ) * ((K + m + 1 : ℕ) : ℝ)) := by
      field_simp [hm1.ne', hm2.ne']; push_cast; ring
    rw [hdiff]
    refine div_le_div_of_nonneg_left zero_le_one (mul_pos hm1 hm2) ?_
    rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ (K + m))) hm2.le
  have ht_has : HasSum (fun m : ℕ =>
      (1 : ℝ) / ((K + m : ℕ) : ℝ) - (1 : ℝ) / ((K + m + 1 : ℕ) : ℝ)) (1 / (K : ℝ)) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg (fun m => by
      have : (0 : ℝ) < ((K + m : ℕ) : ℝ) := by positivity
      have hle : ((K + m : ℕ) : ℝ) ≤ ((K + m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      linarith [div_le_div_of_nonneg_left zero_le_one this hle])]
    have htel : ∀ N : ℕ,
        ∑ m ∈ Finset.range N, ((1 : ℝ) / ((K + m : ℕ) : ℝ) - (1 : ℝ) / ((K + m + 1 : ℕ) : ℝ)) =
          1 / (K : ℝ) - 1 / ((K + N : ℕ) : ℝ) := by
      intro N; induction N with
      | zero => simp
      | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    simp_rw [htel]
    have h0 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / ((K + N : ℕ) : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp ((Filter.tendsto_add_atTop_nat K).congr fun N => by omega))
    simpa using tendsto_const_nhds.sub h0
  have hs_lhs : Summable (fun m : ℕ => (1 : ℝ) / (((K + 1 + m : ℕ) : ℝ) ^ 2)) :=
    ht_has.summable.of_nonneg_of_le (fun _ => by positivity) hterm
  have hle_K : ∑' m : ℕ, (1 : ℝ) / (((K + 1 + m : ℕ) : ℝ) ^ 2) ≤ 1 / (K : ℝ) := by
    calc _ ≤ ∑' m : ℕ, ((1 : ℝ) / ((K + m : ℕ) : ℝ) - (1 : ℝ) / ((K + m + 1 : ℕ) : ℝ)) :=
          hs_lhs.tsum_le_tsum hterm ht_has.summable
      _ = 1 / (K : ℝ) := ht_has.tsum_eq
  have hK_ge : √x / 2 ≤ (K : ℝ) := by
    have hlt : √x < (K : ℝ) + 1 := Nat.lt_floor_add_one √x
    have h1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    linarith
  have hsqx : 0 < √x := Real.sqrt_pos.mpr (by linarith)
  calc _ ≤ 1 / (K : ℝ) := hle_K
    _ ≤ 1 / (√x / 2) := div_le_div_of_nonneg_left zero_le_one (by linarith) hK_ge
    _ = 2 / √x := by field_simp [hsqx.ne']

/-- **Elementary squarefree counting bound with explicit constant `3`:**
`|∑_{1 ≤ n ≤ x} μ(n)² - (6 / π²) x| ≤ 3 √x` for every `x ≥ 0`. -/
theorem sqfree_sum_bound {x : ℝ} (hx : 0 ≤ x) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (muSq n : ℝ) - (6 / Real.pi ^ 2) * x| ≤ 3 * √x := by
  have h6pi_pos : 0 < 6 / Real.pi ^ 2 := by positivity
  have h6pi_le : 6 / Real.pi ^ 2 ≤ 1 := by
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    rw [div_le_one (by positivity)]; nlinarith
  by_cases hx1 : x < 1
  · have hfl : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx1
    rw [hfl, show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty, zero_sub, abs_neg,
      abs_of_nonneg (mul_nonneg h6pi_pos.le hx)]
    have hsq : x ≤ √x := by
      have := Real.sqrt_le_sqrt (show x ^ 2 ≤ x by nlinarith)
      rwa [Real.sqrt_sq hx] at this
    nlinarith
  push Not at hx1
  set N : ℕ := ⌊x⌋₊
  set K : ℕ := ⌊√x⌋₊
  have hK_le_N : K ≤ N := Nat.floor_mono (by
    have := Real.sqrt_le_sqrt (show x ≤ x ^ 2 by nlinarith)
    rwa [Real.sqrt_sq hx] at this)
  -- Swap sums: ∑_{n=1}^N μ(n)² = ∑_{d=1}^K μ(d) * ⌊x / d²⌋₊
  have hswap : ∑ n ∈ Finset.Icc 1 N, (muSq n : ℝ) =
      ∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) * (⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) := by
    have h1 : ∑ n ∈ Finset.Icc 1 N, (muSq n : ℝ) =
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 K,
          if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      rw [show (muSq n : ℝ) = ((muSq n : ℤ) : ℝ) from rfl, muSq_eq_sum_moebius_sq_dvd (by omega), Int.cast_sum]
      symm
      rw [show (∑ d ∈ Finset.Icc 1 n, (if d ^ 2 ∣ n then ArithmeticFunction.moebius d else 0 : ℤ) : ℝ) =
          ∑ d ∈ Finset.Icc 1 n, if d ^ 2 ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 from by
        refine Finset.sum_congr rfl fun d _ => by split_ifs <;> simp]
      have hfilt : (Finset.Icc 1 K).filter (fun d => d ^ 2 ∣ n) =
          (Finset.Icc 1 n).filter (fun d => d ^ 2 ∣ n) := by
        ext d; simp only [Finset.mem_filter, Finset.mem_Icc]; constructor
        · rintro ⟨⟨hd1, _⟩, hd2⟩
          refine ⟨⟨hd1, ?_⟩, hd2⟩
          calc d ≤ d ^ 2 := Nat.le_self_pow (by norm_num) d
            _ ≤ n := Nat.le_of_dvd (by omega) hd2
        · rintro ⟨⟨hd1, _⟩, hd2⟩
          refine ⟨⟨hd1, ?_⟩, hd2⟩
          have hd2_le_x : (d : ℝ) ^ 2 ≤ x := by
            have hle_n : (d : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hd2
            exact hle_n.trans ((by exact_mod_cast hnN : (n : ℝ) ≤ (N : ℝ)).trans (Nat.floor_le hx))
          exact Nat.le_floor (by rw [← Real.sqrt_sq (Nat.cast_nonneg d)]; exact Real.sqrt_le_sqrt hd2_le_x)
      rw [← Finset.sum_filter, ← Finset.sum_filter, hfilt]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hcard : ((Finset.Icc 1 N).filter (fun n => d ^ 2 ∣ n)).card = ⌊x / (d : ℝ) ^ 2⌋₊ := by
      have hd2_pos : 0 < d ^ 2 := pow_pos (by omega) 2
      have hbij : ((Finset.Icc 1 N).filter (fun n => d ^ 2 ∣ n)) =
          (Finset.Icc 1 (N / d ^ 2)).image (fun m => d ^ 2 * m) := by
        ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]; constructor
        · rintro ⟨⟨hn1, hnN⟩, ⟨m, rfl⟩⟩
          refine ⟨m, ⟨?_, (Nat.le_div_iff_mul_le hd2_pos).mpr (by linarith)⟩, rfl⟩
          by_contra h0; push Not at h0
          have hm0 : m = 0 := Nat.eq_zero_of_le_zero (Nat.lt_one_iff.mp h0).le
          subst hm0; simp at hn1
        · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
          exact ⟨⟨Nat.mul_pos hd2_pos hm1,
            (Nat.le_div_iff_mul_le hd2_pos).mp hmN |> fun h => by linarith⟩, dvd_mul_right _ _⟩
      rw [hbij, Finset.card_image_of_injective _ (mul_right_injective₀ hd2_pos.ne'), Nat.card_Icc]
      have hdiv_eq : N / d ^ 2 = ⌊x / (d : ℝ) ^ 2⌋₊ := by
        apply le_antisymm
        · exact Nat.le_floor ((le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) ^ 2)).mpr
            ((by exact_mod_cast (Nat.div_mul_le_self N (d ^ 2)) : ((N / d ^ 2 : ℕ) : ℝ) * (d : ℝ) ^ 2 ≤ (N : ℝ)).trans
              (Nat.floor_le hx)))
        · refine (Nat.le_div_iff_mul_le hd2_pos).mpr (Nat.le_floor ?_)
          have h := (le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) ^ 2)).mp
            (Nat.floor_le (div_nonneg hx (sq_nonneg (d : ℝ))))
          exact_mod_cast h
      omega
    exact_mod_cast hcard
  rw [hswap, ← moebius_div_sq_tsum]
  have hmu_sum : Summable (fun d : ℕ => (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) :=
    hasSum_zeta_two.summable.of_norm_bounded fun d => by
      rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (d : ℝ))]
      exact div_le_div_of_nonneg_right (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)) (sq_nonneg _)
  have hsplit_tsum : ∑' d : ℕ, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 =
      (∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) +
      (∑' m : ℕ, (ArithmeticFunction.moebius (K + 1 + m) : ℝ) / ((K + 1 + m : ℕ) : ℝ) ^ 2) := by
    have h1 := hmu_sum.sum_add_tsum_nat_add (K + 1)
    rw [← h1]; congr 1
    · rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < K + 1)]; simp
      have : Finset.Ico 1 (K + 1) = Finset.Icc 1 K := by ext d; simp
      rw [this]
    · exact tsum_congr fun m => by rw [show m + (K + 1) = K + 1 + m by omega]
  rw [hsplit_tsum, add_mul]
  have hrew : (∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) * (⌊x / (d : ℝ) ^ 2⌋₊ : ℝ)) -
      ((∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2) * x +
       (∑' m : ℕ, (ArithmeticFunction.moebius (K + 1 + m) : ℝ) / ((K + 1 + m : ℕ) : ℝ) ^ 2) * x) =
      (∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) * ((⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) - x / (d : ℝ) ^ 2)) -
      (∑' m : ℕ, (ArithmeticFunction.moebius (K + 1 + m) : ℝ) / ((K + 1 + m : ℕ) : ℝ) ^ 2) * x := by
    rw [Finset.sum_mul]
    have : ∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) * (⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) -
        ∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) ^ 2 * x =
        ∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) * ((⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) - x / (d : ℝ) ^ 2) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d _ => by ring
    linarith
  rw [hrew]
  have hb1 : |∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) *
      ((⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) - x / (d : ℝ) ^ 2)| ≤ √x := by
    calc _ ≤ ∑ d ∈ Finset.Icc 1 K, |(ArithmeticFunction.moebius d : ℝ) *
            ((⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) - x / (d : ℝ) ^ 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _d ∈ Finset.Icc 1 K, (1 : ℝ) := Finset.sum_le_sum fun d _ => by
          rw [abs_mul]
          have h1 : |(ArithmeticFunction.moebius d : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          have h2 : |(⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) - x / (d : ℝ) ^ 2| ≤ 1 := by
            have hfl_le : (⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) ≤ x / (d : ℝ) ^ 2 :=
              Nat.floor_le (div_nonneg hx (sq_nonneg _))
            have hfl_gt : x / (d : ℝ) ^ 2 < (⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
            rw [abs_le]; constructor <;> linarith
          nlinarith [abs_nonneg (ArithmeticFunction.moebius d : ℝ), abs_nonneg ((⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) - x / (d : ℝ) ^ 2)]
      _ = (K : ℝ) := by simp [Nat.card_Icc]
      _ ≤ √x := Nat.floor_le (Real.sqrt_nonneg x)
  have hb2 : |(∑' m : ℕ, (ArithmeticFunction.moebius (K + 1 + m) : ℝ) / ((K + 1 + m : ℕ) : ℝ) ^ 2) * x| ≤ 2 * √x := by
    have htail_s : Summable (fun m : ℕ => (1 : ℝ) / (((K + 1 + m : ℕ) : ℝ) ^ 2)) :=
      (hasSum_zeta_two.summable.comp_injective (add_right_injective (K + 1))).congr fun _ => rfl
    have hmu_tail : Summable (fun m : ℕ =>
        ‖(ArithmeticFunction.moebius (K + 1 + m) : ℝ) / ((K + 1 + m : ℕ) : ℝ) ^ 2‖) :=
      htail_s.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
        rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ((K + 1 + m : ℕ) : ℝ))]
        exact div_le_div_of_nonneg_right (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := K + 1 + m)) (sq_nonneg _)
    rw [abs_mul, abs_of_nonneg hx]
    have hsq : |∑' m : ℕ, (ArithmeticFunction.moebius (K + 1 + m) : ℝ) / ((K + 1 + m : ℕ) : ℝ) ^ 2| ≤ 2 / √x := by
      calc _ ≤ ∑' m : ℕ, ‖(ArithmeticFunction.moebius (K + 1 + m) : ℝ) / ((K + 1 + m : ℕ) : ℝ) ^ 2‖ :=
            norm_tsum_le_tsum_norm hmu_tail
        _ ≤ ∑' m : ℕ, (1 : ℝ) / (((K + 1 + m : ℕ) : ℝ) ^ 2) :=
            hmu_tail.tsum_le_tsum (fun m => by
              rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ((K + 1 + m : ℕ) : ℝ))]
              exact div_le_div_of_nonneg_right (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := K + 1 + m)) (sq_nonneg _)) htail_s
        _ ≤ 2 / √x := tail_inv_sq_le hx1
    have hsqx : 0 < √x := Real.sqrt_pos.mpr (by linarith)
    calc _ ≤ (2 / √x) * x := mul_le_mul_of_nonneg_right hsq hx
      _ = 2 * √x := by field_simp [hsqx.ne']; rw [Real.sq_sqrt hx]
  calc _ ≤ |∑ d ∈ Finset.Icc 1 K, (ArithmeticFunction.moebius d : ℝ) *
            ((⌊x / (d : ℝ) ^ 2⌋₊ : ℝ) - x / (d : ℝ) ^ 2)| +
          |(∑' m : ℕ, (ArithmeticFunction.moebius (K + 1 + m) : ℝ) / ((K + 1 + m : ℕ) : ℝ) ^ 2) * x| := abs_sub _ _
    _ ≤ √x + 2 * √x := add_le_add hb1 hb2
    _ = 3 * √x := by ring

/-! ### 3. Explicit Density `c_P`, Error Constant `B_P`, and `∑_{n ≤ x} λ_P(n) = c_P x + O(3 B_P √x)` -/

/-- Exact mean density `c_P = (6 / π²) ∏_{p ∈ P} (p - 1) / (p + 1)`. -/
noncomputable def cP (P : Finset ℕ) : ℝ :=
  (6 / Real.pi ^ 2) * ∏ p ∈ P, ((p : ℝ) - 1) / ((p : ℝ) + 1)

/-- Explicit error factor `B_P = ∏_{p ∈ P} (1 + 2 / (√p - 1))`. -/
noncomputable def BP (P : Finset ℕ) : ℝ :=
  ∏ p ∈ P, (1 + 2 / (√(p : ℝ) - 1))

theorem cP_pos {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) : 0 < cP P := by
  unfold cP
  refine mul_pos (by positivity) (Finset.prod_pos fun p hp => ?_)
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
  exact div_pos (by linarith) (by linarith)

private theorem prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

private theorem prod_le_one_real {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  calc ∏ i ∈ s, f i ≤ ∏ _i ∈ s, (1 : ℝ) := prod_le_prod_real s hf h1
    _ = 1 := by simp

private theorem sqrt_pow_nat {a : ℝ} (ha : 0 ≤ a) (n : ℕ) : √(a ^ n) = (√a) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg ha n), ih, pow_succ]

theorem cP_le_one {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) : cP P ≤ 1 := by
  unfold cP
  have h1 : 6 / Real.pi ^ 2 ≤ 1 := by
    have := Real.pi_gt_three; rw [div_le_one (by positivity)]; nlinarith
  have h2 : ∏ p ∈ P, ((p : ℝ) - 1) / ((p : ℝ) + 1) ≤ 1 :=
    prod_le_one_real P
      (fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
        exact div_nonneg (by linarith) (by linarith))
      (fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
        rw [div_le_one (by linarith)]; linarith)
  have hnn : 0 ≤ ∏ p ∈ P, ((p : ℝ) - 1) / ((p : ℝ) + 1) :=
    Finset.prod_nonneg fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
      exact div_nonneg (by linarith) (by linarith)
  nlinarith

theorem BP_pos {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p) : 0 < BP P := by
  unfold BP
  refine Finset.prod_pos fun p hp => ?_
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p hp).two_le
  have hsq : (1 : ℝ) < √(p : ℝ) := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  positivity

/-- Euler-product evaluation of any multiplicative function supported on `P`-smooth numbers. -/
theorem tsum_mul_on_primes {P : Finset ℕ} (hP : ∀ p ∈ P, Nat.Prime p)
    (g : ℕ → ℝ) (hg1 : g 1 = 1) (hg0 : g 0 = 0)
    (hsupp : ∀ d : ℕ, d ≠ 0 → (¬ ∀ p ∈ d.primeFactors, p ∈ P) → g d = 0)
    (hmul : ∀ a b : ℕ, Nat.Coprime a b → g (a * b) = g a * g b)
    (habs : ∀ p ∈ P, Summable (fun k : ℕ => |g (p ^ k)|)) :
    Summable (fun d : ℕ => |g d|) ∧ ∑' d : ℕ, g d = ∏ p ∈ P, ∑' k : ℕ, g (p ^ k) := by
  induction P using Finset.induction_on generalizing g with
  | empty =>
    have honly : ∀ d : ℕ, g d = if d = 1 then 1 else 0 := fun d => by
      by_cases d0 : d = 0
      · simp [d0, hg0]
      · by_cases d1 : d = 1
        · simp [d1, hg1]
        · simp only [d1, ite_false]
          refine hsupp d d0 ?_
          obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd d1
          intro h; exact Finset.notMem_empty p (h p (Nat.mem_primeFactors.mpr ⟨hp, hpd, d0⟩))
    have hs : Summable (fun d : ℕ => |g d|) :=
      (hasSum_ite_eq 1 (1 : ℝ)).summable.congr fun d => by rw [honly d]; split_ifs <;> simp
    refine ⟨hs, ?_⟩
    simp [honly, tsum_ite_eq]
  | @insert p S hpS ih =>
    have hpr : Nat.Prime p := hP p (Finset.mem_insert_self p S)
    have hS : ∀ q ∈ S, Nat.Prime q := fun q hq => hP q (Finset.mem_insert_of_mem hq)
    let gS : ℕ → ℝ := fun d => if p ∣ d then 0 else g d
    have hgS_supp : ∀ d : ℕ, d ≠ 0 → (¬ ∀ q ∈ d.primeFactors, q ∈ S) → gS d = 0 := fun d d0 hns => by
      dsimp [gS]; split_ifs with hpd
      · rfl
      · refine hsupp d d0 fun hall => hns fun q hq => ?_
        rcases Finset.mem_insert.mp (hall q hq) with rfl | hqS
        · exact absurd (Nat.mem_primeFactors.mp hq).2.1 hpd
        · exact hqS
    have hgS_mul : ∀ a b : ℕ, Nat.Coprime a b → gS (a * b) = gS a * gS b := fun a b hab => by
      dsimp [gS]
      by_cases ha : p ∣ a
      · have : p ∣ a * b := dvd_mul_of_dvd_left ha b; simp [ha, this]
      · by_cases hb : p ∣ b
        · have : p ∣ a * b := dvd_mul_of_dvd_right hb a; simp [hb, this]
        · have : ¬ p ∣ a * b := fun h => by rcases hpr.dvd_mul.mp h with h1 | h2; exact ha h1; exact hb h2
          simp [ha, hb, this, hmul a b hab]
    have ⟨hS_abs, hS_eq⟩ := ih hS gS (by simp [gS, hpr.not_dvd_one, hg1]) (by simp [gS])
      hgS_supp hgS_mul (fun q hq => (habs q (Finset.mem_insert_of_mem hq)).congr fun k => by
        dsimp [gS]
        have hnd : ¬ p ∣ q ^ k := fun h =>
          hpS ((Nat.prime_dvd_prime_iff_eq hpr (hS q hq)).mp (hpr.dvd_of_dvd_pow h) ▸ hq)
        simp [hnd])
    have hp_abs : Summable (fun k : ℕ => |g (p ^ k)|) := habs p (Finset.mem_insert_self p S)
    -- Biject nonzero (insert p S)-smooth numbers with ℕ × {d : ¬ p ∣ d}
    have hpair_abs : Summable (fun x : ℕ × ℕ => |g (p ^ x.1)| * |gS x.2|) :=
      @Summable.mul_of_nonneg ℕ ℕ (fun k => |g (p ^ k)|) (fun m => |gS m|)
        hp_abs hS_abs (fun _ => abs_nonneg _) (fun _ => abs_nonneg _)
    have hbij : ∀ d : ℕ, d ≠ 0 →
        ∃! x : ℕ × ℕ, ¬ p ∣ x.2 ∧ x.2 ≠ 0 ∧ p ^ x.1 * x.2 = d := by
      intro d hd
      let k := d.factorization p
      let m := d / p ^ k
      have hk_dvd : p ^ k ∣ d := Nat.ordProj_dvd d p
      have hmul_km : p ^ k * m = d := Nat.mul_div_cancel' hk_dvd
      have hm_nd : ¬ p ∣ m := Nat.not_dvd_ordCompl hpr hd
      have hm_ne : m ≠ 0 := fun h0 => by
        have := hmul_km; simp [h0] at this; exact hd this.symm
      refine ⟨(k, m), ⟨hm_nd, hm_ne, hmul_km⟩, ?_⟩
      rintro ⟨k', m'⟩ ⟨hm'_nd, hm'_ne, hEq⟩
      have hfac_k : d.factorization p = k' := by
        rw [← hEq, Nat.factorization_mul (pow_ne_zero k' hpr.ne_zero) hm'_ne,
          Finsupp.add_apply, hpr.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hm'_nd, add_zero]
      have hk_eq : k' = k := hfac_k.symm
      subst hk_eq
      have hm_eq : m' = m := by
        exact mul_left_cancel₀ (pow_ne_zero k hpr.ne_zero) (hEq.trans hmul_km.symm)
      exact Prod.ext rfl hm_eq
    let decomp : ℕ → ℕ × ℕ := fun d => (d.factorization p, d / p ^ (d.factorization p))
    have hdecomp_inj : Function.Injective (fun d : {d : ℕ // d ≠ 0} => decomp d.1) := by
      rintro ⟨d1, _⟩ ⟨d2, _⟩ hEq
      dsimp only at hEq
      have h1 : p ^ (decomp d1).1 * (decomp d1).2 = d1 := Nat.mul_div_cancel' (Nat.ordProj_dvd d1 p)
      have h2 : p ^ (decomp d2).1 * (decomp d2).2 = d2 := Nat.mul_div_cancel' (Nat.ordProj_dvd d2 p)
      exact Subtype.ext (h1.symm.trans (by rw [hEq]; exact h2))
    have hnorm_eq : ∀ d : {d : ℕ // d ≠ 0}, |g d.1| = |g (p ^ (decomp d.1).1)| * |gS (decomp d.1).2| := fun ⟨d, hd⟩ => by
      have hm_nd : ¬ p ∣ (decomp d).2 := Nat.not_dvd_ordCompl hpr hd
      have hmul_eq : p ^ (decomp d).1 * (decomp d).2 = d := Nat.mul_div_cancel' (Nat.ordProj_dvd d p)
      have hgd : g d = g (p ^ (decomp d).1) * gS (decomp d).2 := by
        conv_lhs => rw [← hmul_eq]
        rw [hmul (p ^ (decomp d).1) (decomp d).2 ((hpr.coprime_iff_not_dvd.mpr hm_nd).pow_left _)]
        simp [gS, hm_nd]
      rw [hgd, abs_mul]
    have hs_sub : Summable (fun d : {d : ℕ // d ≠ 0} => |g d.1|) := by
      have hcomp : Summable (fun d : {d : ℕ // d ≠ 0} => |g (p ^ (decomp d.1).1)| * |gS (decomp d.1).2|) :=
        hpair_abs.comp_injective hdecomp_inj
      exact hcomp.congr fun d => (hnorm_eq d).symm
    have hs_all : Summable (fun d : ℕ => |g d|) := by
      have hind : Summable (Set.indicator {d : ℕ | d ≠ 0} (fun d : ℕ => |g d|)) :=
        (summable_subtype_iff_indicator (f := fun d : ℕ => |g d|) (s := {d : ℕ | d ≠ 0})).mp hs_sub
      exact hind.congr fun d => by
        by_cases hd0 : d = 0
        · subst hd0; simp [hg0]
        · simp [Set.indicator_of_mem (show d ∈ {d : ℕ | d ≠ 0} from hd0)]
    refine ⟨hs_all, ?_⟩
    have hprod_eq : ∏ q ∈ S, ∑' k : ℕ, g (q ^ k) = ∏ q ∈ S, ∑' k : ℕ, gS (q ^ k) :=
      Finset.prod_congr rfl fun q hq => tsum_congr fun k => by
        have hnd : ¬ p ∣ q ^ k := fun h =>
          hpS ((Nat.prime_dvd_prime_iff_eq hpr (hS q hq)).mp (hpr.dvd_of_dvd_pow h) ▸ hq)
        simp [gS, hnd]
    rw [Finset.prod_insert hpS, hprod_eq, ← hS_eq]
    have hpair_eq : (∑' x : ℕ × ℕ, g (p ^ x.1) * gS x.2) =
        (∑' k : ℕ, g (p ^ k)) * ∑' m : ℕ, gS m :=
      (tsum_mul_tsum_of_summable_norm (f := fun k : ℕ => g (p ^ k)) (g := gS)
        (by simpa [Real.norm_eq_abs] using hp_abs)
        (by simpa [Real.norm_eq_abs] using hS_abs)).symm
    rw [← hpair_eq]
    refine tsum_eq_tsum_of_ne_zero_bij (fun x : {x : ℕ × ℕ // g (p ^ x.1) * gS x.2 ≠ 0} =>
      p ^ x.1.1 * x.1.2) ?_ ?_ ?_
    · rintro ⟨⟨k1, m1⟩, h1⟩ ⟨⟨k2, m2⟩, h2⟩ heq
      have hm1_nd : ¬ p ∣ m1 := fun h => h1 (by simp [gS, h])
      have hm2_nd : ¬ p ∣ m2 := fun h => h2 (by simp [gS, h])
      have hm1_ne : m1 ≠ 0 := fun h => h1 (by simp [gS, h])
      have hm2_ne : m2 ≠ 0 := fun h => h2 (by simp [gS, h])
      have hd_ne : p ^ k1 * m1 ≠ 0 := mul_ne_zero (pow_ne_zero k1 hpr.ne_zero) hm1_ne
      obtain ⟨_, _, huniq⟩ := hbij (p ^ k1 * m1) hd_ne
      have u1 := huniq (k1, m1) ⟨hm1_nd, hm1_ne, rfl⟩
      have u2 := huniq (k2, m2) ⟨hm2_nd, hm2_ne, heq.symm⟩
      exact Subtype.ext (u1.trans u2.symm)
    · intro d hd
      have hd0 : d ≠ 0 := fun h0 => hd (by simp [h0, hg0])
      have hm_nd : ¬ p ∣ (decomp d).2 := Nat.not_dvd_ordCompl hpr hd0
      have hmul_eq : p ^ (decomp d).1 * (decomp d).2 = d := Nat.mul_div_cancel' (Nat.ordProj_dvd d p)
      have hgd : g (p ^ (decomp d).1) * gS (decomp d).2 = g d := by
        symm
        conv_lhs => rw [← hmul_eq]
        rw [hmul (p ^ (decomp d).1) (decomp d).2 ((hpr.coprime_iff_not_dvd.mpr hm_nd).pow_left _)]
        simp [gS, hm_nd]
      exact ⟨⟨decomp d, Function.mem_support.mpr (by rw [hgd]; exact hd)⟩, hmul_eq⟩
    · rintro ⟨⟨k, m⟩, hne⟩
      have hm_nd : ¬ p ∣ m := fun h => hne (by simp [gS, h])
      have := hmul (p ^ k) m ((hpr.coprime_iff_not_dvd.mpr hm_nd).pow_left k)
      simp [gS, hm_nd, this]

/-- Exact series `∑' d, h_P(d) / d = ∏_{p ∈ P} (p - 1) / (p + 1)` and `∑' d, |h_P(d)| / √d = B_P`. -/
theorem hP_series_eval {P : Finset ℕ} (hP_prime : ∀ p ∈ P, Nat.Prime p) :
    Summable (fun d : ℕ => |(hP P d : ℝ)| / √(d : ℝ)) ∧
    ∑' d : ℕ, |(hP P d : ℝ)| / √(d : ℝ) = BP P ∧
    Summable (fun d : ℕ => (hP P d : ℝ) / (d : ℝ)) ∧
    ∑' d : ℕ, (hP P d : ℝ) / (d : ℝ) = ∏ p ∈ P, ((p : ℝ) - 1) / ((p : ℝ) + 1) := by
  have hgeom_abs : ∀ p ∈ P,
      HasSum (fun k : ℕ => |(hP P (p ^ k) : ℝ)| / √((p ^ k : ℕ) : ℝ)) (1 + 2 / (√(p : ℝ) - 1)) := by
    intro p hp
    have hpr := hP_prime p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    set r : ℝ := 1 / √(p : ℝ)
    have hsq : 1 < √(p : ℝ) := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
    have hr0 : 0 ≤ r := by positivity
    have hr1 : r < 1 := by dsimp [r]; rw [div_lt_one (by linarith)]; exact hsq
    have htail : HasSum (fun k : ℕ => 2 * r ^ (k + 1)) (2 * (r / (1 - r))) := by
      have hg := (hasSum_geometric_of_lt_one hr0 hr1).mul_left (2 * r)
      have h1 : HasSum (fun k : ℕ => 2 * r ^ (k + 1)) (2 * r * (1 - r)⁻¹) :=
        hg.congr_fun fun k => by rw [pow_succ]; ring
      rwa [show 2 * r * (1 - r)⁻¹ = 2 * (r / (1 - r)) by ring] at h1
    have h0 : HasSum (fun k : ℕ => |(hP P (p ^ k) : ℝ)| / √((p ^ k : ℕ) : ℝ)) (1 + 2 * (r / (1 - r))) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, pow_zero, (hP_isMultiplicative P).map_one, Int.cast_one,
        abs_one, Nat.cast_one, Real.sqrt_one, div_one, add_sub_cancel_left]
      refine htail.congr_fun fun k => ?_
      rw [hP_prime_pow_mem hpr hp (Nat.succ_pos k), Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, Int.cast_ofNat, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_pow, abs_neg, abs_one, one_pow, mul_one, Nat.cast_pow, sqrt_pow_nat (Nat.cast_nonneg p)]
      dsimp [r]; rw [one_div_pow, mul_one_div]
    rwa [show 2 * (r / (1 - r)) = 2 / (√(p : ℝ) - 1) by dsimp [r]; field_simp [(by linarith : √(p : ℝ) ≠ 0), (by linarith : √(p : ℝ) - 1 ≠ 0)]] at h0
  have hgeom_div : ∀ p ∈ P,
      HasSum (fun k : ℕ => (hP P (p ^ k) : ℝ) / ((p ^ k : ℕ) : ℝ)) (((p : ℝ) - 1) / ((p : ℝ) + 1)) := by
    intro p hp
    have hpr := hP_prime p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    set r : ℝ := -1 / (p : ℝ)
    have hnr : ‖r‖ < 1 := by
      rw [Real.norm_eq_abs, show r = -1 / (p : ℝ) from rfl, abs_div, abs_neg, abs_one,
        abs_of_pos (by linarith : (0 : ℝ) < (p : ℝ)), div_lt_one (by linarith)]; linarith
    have htail : HasSum (fun k : ℕ => 2 * r ^ (k + 1)) (2 * (r / (1 - r))) := by
      have hg := (hasSum_geometric_of_norm_lt_one hnr).mul_left (2 * r)
      have h1 : HasSum (fun k : ℕ => 2 * r ^ (k + 1)) (2 * r * (1 - r)⁻¹) :=
        hg.congr_fun fun k => by rw [pow_succ]; ring
      rwa [show 2 * r * (1 - r)⁻¹ = 2 * (r / (1 - r)) by ring] at h1
    have h0 : HasSum (fun k : ℕ => (hP P (p ^ k) : ℝ) / ((p ^ k : ℕ) : ℝ)) (1 + 2 * (r / (1 - r))) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, pow_zero, (hP_isMultiplicative P).map_one, Int.cast_one,
        Nat.cast_one, div_one, add_sub_cancel_left]
      refine htail.congr_fun fun k => ?_
      rw [hP_prime_pow_mem hpr hp (Nat.succ_pos k), Int.cast_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, Int.cast_ofNat, Nat.cast_pow]
      dsimp [r]; rw [div_pow, mul_div_assoc]
    rwa [show 1 + 2 * (r / (1 - r)) = ((p : ℝ) - 1) / ((p : ℝ) + 1) by
      dsimp [r]; field_simp [(by linarith : (p : ℝ) ≠ 0), (by linarith : (p : ℝ) + 1 ≠ 0)]; ring] at h0
  let gA : ℕ → ℝ := fun d => |(hP P d : ℝ)| / √(d : ℝ)
  let gD : ℕ → ℝ := fun d => (hP P d : ℝ) / (d : ℝ)
  have ⟨hsA, heqA⟩ := tsum_mul_on_primes hP_prime gA
    (by simp [gA, (hP_isMultiplicative P).map_one]) (by simp [gA])
    (fun d d0 hns => by
      dsimp [gA]
      have h0 : hP P d = 0 := by
        change (if d = 0 then (0 : ℤ) else if ∀ p ∈ d.primeFactors, p ∈ P then _ else 0) = 0
        rw [ite_eq_right d0, ite_eq_right hns]
      simp [h0])
    (fun a b hab => by
      dsimp [gA]
      rw [(hP_isMultiplicative P).map_mul_of_coprime hab, Int.cast_mul, abs_mul, Nat.cast_mul,
        Real.sqrt_mul (Nat.cast_nonneg a)]; ring)
    (fun p hp => (hgeom_abs p hp).summable.congr fun k => by
      dsimp [gA]; rw [abs_div, abs_abs, abs_of_nonneg (Real.sqrt_nonneg _)])
  have ⟨hsD, heqD⟩ := tsum_mul_on_primes hP_prime gD
    (by simp [gD, (hP_isMultiplicative P).map_one]) (by simp [gD])
    (fun d d0 hns => by
      dsimp [gD]
      have h0 : hP P d = 0 := by
        change (if d = 0 then (0 : ℤ) else if ∀ p ∈ d.primeFactors, p ∈ P then _ else 0) = 0
        rw [ite_eq_right d0, ite_eq_right hns]
      simp [h0])
    (fun a b hab => by
      dsimp [gD]
      rw [(hP_isMultiplicative P).map_mul_of_coprime hab, Int.cast_mul, Nat.cast_mul]; ring)
    (fun p hp => (hgeom_abs p hp).summable.of_nonneg_of_le (fun _ => abs_nonneg _) fun k => by
      dsimp [gD]; rw [abs_div, show |((p ^ k : ℕ) : ℝ)| = ((p ^ k : ℕ) : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
      have hsq_le : √((p ^ k : ℕ) : ℝ) ≤ ((p ^ k : ℕ) : ℝ) := by
        have h1 : (1 : ℝ) ≤ ((p ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow k p (hP_prime p hp).pos
        have := Real.sqrt_le_sqrt (show ((p ^ k : ℕ) : ℝ) ≤ ((p ^ k : ℕ) : ℝ) ^ 2 by nlinarith)
        rwa [Real.sqrt_sq (by linarith)] at this
      exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.mpr (by exact_mod_cast pow_pos (hP_prime p hp).pos k)) hsq_le)
  refine ⟨hsA.congr fun d => by dsimp [gA]; rw [abs_div, abs_abs, abs_of_nonneg (Real.sqrt_nonneg _)], ?_,
    hsD.of_abs, ?_⟩
  · rw [heqA]; unfold BP
    exact Finset.prod_congr rfl fun p hp => (hgeom_abs p hp).tsum_eq
  · rw [heqD]
    exact Finset.prod_congr rfl fun p hp => (hgeom_div p hp).tsum_eq

/-- **Revision 9, Item 3 — Explicit elementary summatory bound for `λ_P`:**
`|∑_{1 ≤ n ≤ x} λ_P(n) - c_P x| ≤ 3 B_P √x` for ALL `x ≥ 0` and ALL finite prime sets `P`. -/
theorem lambdaP_sum_bound {P : Finset ℕ} (hP_prime : ∀ p ∈ P, Nat.Prime p) {x : ℝ} (hx : 0 ≤ x) :
    |∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (lambdaP P n : ℝ) - cP P * x| ≤ 3 * BP P * √x := by
  have ⟨hsA, heqA, hsD, heqD⟩ := hP_series_eval hP_prime
  set N : ℕ := ⌊x⌋₊
  have hconv : ∑ n ∈ Finset.Icc 1 N, (lambdaP P n : ℝ) =
      ∑ d ∈ Finset.Icc 1 N, (hP P d : ℝ) * ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (muSq m : ℝ) := by
    have h1 : ∑ n ∈ Finset.Icc 1 N, (lambdaP P n : ℝ) =
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N,
          if d ∣ n then (hP P d : ℝ) * (muSq (n / d) : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hnN : n ≤ N := (Finset.mem_Icc.mp hn).2
      rw [show (lambdaP P n : ℝ) = ((lambdaP P n : ℤ) : ℝ) from rfl,
        lambdaP_eq_muSq_mul_hP hP_prime, mul_comm, ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (f := fun d m => hP P d * muSq m), Int.cast_sum]
      symm; rw [← Finset.sum_filter]
      have hfilt : (Finset.Icc 1 N).filter (fun d => d ∣ n) = n.divisors := by
        ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
        constructor
        · rintro ⟨_, hd⟩; exact ⟨hd, by omega⟩
        · rintro ⟨hd, _⟩; exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hnN⟩, hd⟩
      rw [hfilt]; exact Finset.sum_congr rfl fun d _ => by push_cast; rfl
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    rw [← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    have hbij : (Finset.Icc 1 N).filter (fun n => d ∣ n) =
        (Finset.Icc 1 ⌊x / (d : ℝ)⌋₊).image (fun m => d * m) := by
      have hdiv_eq : N / d = ⌊x / (d : ℝ)⌋₊ := by
        apply le_antisymm
        · exact Nat.le_floor ((le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ))).mpr
            ((by exact_mod_cast Nat.div_mul_le_self N d : ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ)).trans (Nat.floor_le hx)))
        · refine (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (Nat.le_floor ?_)
          exact_mod_cast (le_div_iff₀ (by positivity : (0 : ℝ) < (d : ℝ))).mp
            (Nat.floor_le (div_nonneg hx (Nat.cast_nonneg d)))
      rw [← hdiv_eq]
      ext n; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]; constructor
      · rintro ⟨⟨hn1, hnN⟩, ⟨m, rfl⟩⟩
        refine ⟨m, ⟨?_, (Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr (by linarith)⟩, rfl⟩
        by_contra h0; push Not at h0
        have hm0 : m = 0 := Nat.eq_zero_of_le_zero (Nat.lt_one_iff.mp h0).le
        subst hm0; simp at hn1
      · rintro ⟨m, ⟨hm1, hmN⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos (by omega) hm1, (Nat.le_div_iff_mul_le (by omega : 0 < d)).mp hmN |> fun h => by linarith⟩,
          dvd_mul_right d m⟩
    rw [hbij, Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ (by omega : d ≠ 0) h)]
    exact Finset.sum_congr rfl fun m _ => by rw [Nat.mul_div_cancel_left m (by omega : 0 < d)]
  have hsplit : cP P * x =
      (∑ d ∈ Finset.Icc 1 N, (hP P d : ℝ) * ((6 / Real.pi ^ 2) * (x / (d : ℝ)))) +
      ((6 / Real.pi ^ 2) * x * ∑' m : ℕ, (hP P (N + 1 + m) : ℝ) / ((N + 1 + m : ℕ) : ℝ)) := by
    unfold cP; rw [← heqD]
    have h1 := hsD.sum_add_tsum_nat_add (N + 1)
    rw [← h1, mul_add, add_mul]
    congr 1
    · rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < N + 1)]; simp
      have : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by ext d; simp
      rw [this, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun d _ => by ring
    · rw [show (6 / Real.pi ^ 2) * (∑' m : ℕ, (hP P (m + (N + 1)) : ℝ) / ((m + (N + 1) : ℕ) : ℝ)) * x =
          (6 / Real.pi ^ 2) * x * ∑' m : ℕ, (hP P (m + (N + 1)) : ℝ) / ((m + (N + 1) : ℕ) : ℝ) by ring]
      congr 1; exact tsum_congr fun m => by rw [show m + (N + 1) = N + 1 + m by omega]
  rw [hconv, hsplit]
  have hrew : (∑ d ∈ Finset.Icc 1 N, (hP P d : ℝ) * ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (muSq m : ℝ)) -
      ((∑ d ∈ Finset.Icc 1 N, (hP P d : ℝ) * ((6 / Real.pi ^ 2) * (x / (d : ℝ)))) +
       ((6 / Real.pi ^ 2) * x * ∑' m : ℕ, (hP P (N + 1 + m) : ℝ) / ((N + 1 + m : ℕ) : ℝ))) =
      (∑ d ∈ Finset.Icc 1 N, (hP P d : ℝ) *
        (∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (muSq m : ℝ) - (6 / Real.pi ^ 2) * (x / (d : ℝ)))) -
      ((6 / Real.pi ^ 2) * x * ∑' m : ℕ, (hP P (N + 1 + m) : ℝ) / ((N + 1 + m : ℕ) : ℝ)) := by
    have : ∑ d ∈ Finset.Icc 1 N, (hP P d : ℝ) * ∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (muSq m : ℝ) -
        ∑ d ∈ Finset.Icc 1 N, (hP P d : ℝ) * ((6 / Real.pi ^ 2) * (x / (d : ℝ))) =
        ∑ d ∈ Finset.Icc 1 N, (hP P d : ℝ) *
          (∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (muSq m : ℝ) - (6 / Real.pi ^ 2) * (x / (d : ℝ))) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d _ => by ring
    linarith
  rw [hrew]
  have hA_split := hsA.sum_add_tsum_nat_add (N + 1)
  have hb1 : |∑ d ∈ Finset.Icc 1 N, (hP P d : ℝ) *
      (∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (muSq m : ℝ) - (6 / Real.pi ^ 2) * (x / (d : ℝ)))| ≤
      3 * √x * ∑ d ∈ Finset.Icc 1 N, |(hP P d : ℝ)| / √(d : ℝ) := by
    calc _ ≤ ∑ d ∈ Finset.Icc 1 N, |(hP P d : ℝ)| *
            |∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (muSq m : ℝ) - (6 / Real.pi ^ 2) * (x / (d : ℝ))| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun d _ => by rw [abs_mul]
      _ ≤ ∑ d ∈ Finset.Icc 1 N, |(hP P d : ℝ)| * (3 * √(x / (d : ℝ))) :=
          Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_left
            (sqfree_sum_bound (div_nonneg hx (Nat.cast_nonneg d))) (abs_nonneg _)
      _ = 3 * √x * ∑ d ∈ Finset.Icc 1 N, |(hP P d : ℝ)| / √(d : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
          rw [Real.sqrt_div hx]; ring
  have hb2 : |(6 / Real.pi ^ 2) * x * ∑' m : ℕ, (hP P (N + 1 + m) : ℝ) / ((N + 1 + m : ℕ) : ℝ)| ≤
      3 * √x * ∑' m : ℕ, |(hP P (N + 1 + m) : ℝ)| / √((N + 1 + m : ℕ) : ℝ) := by
    have h6pi_le : 6 / Real.pi ^ 2 ≤ 3 := by
      have := Real.pi_gt_three; rw [div_le_iff₀ (by positivity)]; nlinarith
    have htail_s : Summable (fun m : ℕ => |(hP P (N + 1 + m) : ℝ)| / √((N + 1 + m : ℕ) : ℝ)) :=
      (hsA.comp_injective (add_right_injective (N + 1))).congr fun _ => rfl
    have htail_n : Summable (fun m : ℕ => ‖(hP P (N + 1 + m) : ℝ) / ((N + 1 + m : ℕ) : ℝ)‖) :=
      htail_s.of_nonneg_of_le (fun _ => norm_nonneg _) fun m => by
        rw [Real.norm_eq_abs, abs_div,
          show |((N + 1 + m : ℕ) : ℝ)| = ((N + 1 + m : ℕ) : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]
        have h1 : (1 : ℝ) ≤ ((N + 1 + m : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + 1 + m)
        have hsq : √((N + 1 + m : ℕ) : ℝ) ≤ ((N + 1 + m : ℕ) : ℝ) := by
          have := Real.sqrt_le_sqrt (show ((N + 1 + m : ℕ) : ℝ) ≤ ((N + 1 + m : ℕ) : ℝ) ^ 2 by nlinarith)
          rwa [Real.sqrt_sq (by linarith)] at this
        exact div_le_div_of_nonneg_left (abs_nonneg _) (Real.sqrt_pos.mpr (by linarith)) hsq
    rw [abs_mul, abs_of_nonneg (mul_nonneg (by positivity) hx)]
    have hbd_in : x * |∑' m : ℕ, (hP P (N + 1 + m) : ℝ) / ((N + 1 + m : ℕ) : ℝ)| ≤
        √x * ∑' m : ℕ, |(hP P (N + 1 + m) : ℝ)| / √((N + 1 + m : ℕ) : ℝ) := by
      calc x * |∑' m : ℕ, (hP P (N + 1 + m) : ℝ) / ((N + 1 + m : ℕ) : ℝ)|
          ≤ x * ∑' m : ℕ, |(hP P (N + 1 + m) : ℝ)| / ((N + 1 + m : ℕ) : ℝ) := by
            refine mul_le_mul_of_nonneg_left ?_ hx
            refine (norm_tsum_le_tsum_norm htail_n).trans ?_
            exact le_of_eq (tsum_congr fun m => by
              rw [Real.norm_eq_abs, abs_div,
                show |((N + 1 + m : ℕ) : ℝ)| = ((N + 1 + m : ℕ) : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)])
        _ = ∑' m : ℕ, x * (|(hP P (N + 1 + m) : ℝ)| / ((N + 1 + m : ℕ) : ℝ)) := (tsum_mul_left).symm
        _ ≤ ∑' m : ℕ, √x * (|(hP P (N + 1 + m) : ℝ)| / √((N + 1 + m : ℕ) : ℝ)) := by
            refine (htail_n.congr fun m => by
              rw [Real.norm_eq_abs, abs_div,
                show |((N + 1 + m : ℕ) : ℝ)| = ((N + 1 + m : ℕ) : ℝ) from abs_of_nonneg (Nat.cast_nonneg _)]).mul_left x
              |>.tsum_le_tsum (fun m => ?_) (htail_s.mul_left √x)
            have hd_gt : x < ((N + 1 + m : ℕ) : ℝ) := by
              have h1 : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
              have h2 : (N : ℝ) + 1 ≤ ((N + 1 + m : ℕ) : ℝ) := by exact_mod_cast (by omega : N + 1 ≤ N + 1 + m)
              linarith
            have hd_pos : 0 < ((N + 1 + m : ℕ) : ℝ) := by linarith
            have hsq_lt : √x ≤ √((N + 1 + m : ℕ) : ℝ) := Real.sqrt_le_sqrt hd_gt.le
            have hratio : x / ((N + 1 + m : ℕ) : ℝ) ≤ √x / √((N + 1 + m : ℕ) : ℝ) := by
              rw [div_le_div_iff₀ hd_pos (Real.sqrt_pos.mpr hd_pos)]
              calc x * √((N + 1 + m : ℕ) : ℝ)
                  = √x * (√x * √((N + 1 + m : ℕ) : ℝ)) := by rw [← mul_assoc, Real.mul_self_sqrt hx]
                _ ≤ √x * (√((N + 1 + m : ℕ) : ℝ) * √((N + 1 + m : ℕ) : ℝ)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsq_lt (Real.sqrt_nonneg _)) (Real.sqrt_nonneg x)
                _ = √x * ((N + 1 + m : ℕ) : ℝ) := by rw [Real.mul_self_sqrt hd_pos.le]
            calc x * (|(hP P (N + 1 + m) : ℝ)| / ((N + 1 + m : ℕ) : ℝ))
                = |(hP P (N + 1 + m) : ℝ)| * (x / ((N + 1 + m : ℕ) : ℝ)) := by ring
              _ ≤ |(hP P (N + 1 + m) : ℝ)| * (√x / √((N + 1 + m : ℕ) : ℝ)) :=
                  mul_le_mul_of_nonneg_left hratio (abs_nonneg _)
              _ = √x * (|(hP P (N + 1 + m) : ℝ)| / √((N + 1 + m : ℕ) : ℝ)) := by ring
        _ = √x * ∑' m : ℕ, |(hP P (N + 1 + m) : ℝ)| / √((N + 1 + m : ℕ) : ℝ) := tsum_mul_left
    calc (6 / Real.pi ^ 2) * x * |∑' m : ℕ, (hP P (N + 1 + m) : ℝ) / ((N + 1 + m : ℕ) : ℝ)|
        = (6 / Real.pi ^ 2) * (x * |∑' m : ℕ, (hP P (N + 1 + m) : ℝ) / ((N + 1 + m : ℕ) : ℝ)|) := by ring
      _ ≤ 3 * (√x * ∑' m : ℕ, |(hP P (N + 1 + m) : ℝ)| / √((N + 1 + m : ℕ) : ℝ)) :=
          mul_le_mul h6pi_le hbd_in (mul_nonneg hx (abs_nonneg _)) (by norm_num)
      _ = 3 * √x * ∑' m : ℕ, |(hP P (N + 1 + m) : ℝ)| / √((N + 1 + m : ℕ) : ℝ) := by ring
  have hcomb : (∑ d ∈ Finset.Icc 1 N, |(hP P d : ℝ)| / √(d : ℝ)) +
      (∑' m : ℕ, |(hP P (N + 1 + m) : ℝ)| / √((N + 1 + m : ℕ) : ℝ)) = BP P := by
    rw [← heqA, ← hA_split]; congr 1
    · rw [Finset.sum_range_eq_add_Ico _ (by omega : 0 < N + 1)]; simp
      have : Finset.Ico 1 (N + 1) = Finset.Icc 1 N := by ext d; simp
      rw [this]
    · exact tsum_congr fun m => by rw [show m + (N + 1) = N + 1 + m by omega]
  calc _ ≤ |∑ d ∈ Finset.Icc 1 N, (hP P d : ℝ) *
            (∑ m ∈ Finset.Icc 1 ⌊x / (d : ℝ)⌋₊, (muSq m : ℝ) - (6 / Real.pi ^ 2) * (x / (d : ℝ)))| +
          |(6 / Real.pi ^ 2) * x * ∑' m : ℕ, (hP P (N + 1 + m) : ℝ) / ((N + 1 + m : ℕ) : ℝ)| := abs_sub _ _
    _ ≤ 3 * √x * ((∑ d ∈ Finset.Icc 1 N, |(hP P d : ℝ)| / √(d : ℝ)) +
          (∑' m : ℕ, |(hP P (N + 1 + m) : ℝ)| / √((N + 1 + m : ℕ) : ℝ))) := by linarith
    _ = 3 * BP P * √x := by rw [hcomb]; ring

/-! ### 4. Dynamic Countermodel `P(X) = {p prime : p ≤ ⌊log log X⌋₊}` -/

/-- Growing finite set of small primes `P(X) = {p prime : p ≤ ⌊log log X⌋₊}`. -/
noncomputable def P_dyn (X : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊Real.log (Real.log X)⌋₊).filter Nat.Prime

theorem P_dyn_prime (X : ℝ) : ∀ p ∈ P_dyn X, Nat.Prime p :=
  fun _ hp => (Finset.mem_filter.mp hp).2

/-- Pointwise convergence: for every fixed `n`, `λ_{P(X)}(n) = μ(n)` for all `X ≥ exp (exp n)`. -/
theorem lambdaP_dyn_eq_moebius_of_ge (n : ℕ) {X : ℝ} (hX : Real.exp (Real.exp (n : ℝ)) ≤ X) :
    lambdaP (P_dyn X) n = ArithmeticFunction.moebius n := by
  refine lambdaP_eq_moebius_of_primeFactors_subset (P_dyn_prime X) ?_
  intro p hp
  have hpr := (Nat.mem_primeFactors.mp hp).1
  have hpn : p ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp).2.2)
    (Nat.mem_primeFactors.mp hp).2.1
  have hll : (n : ℝ) ≤ Real.log (Real.log X) := by
    have h1 : Real.exp (n : ℝ) ≤ Real.log X := by
      have := Real.log_le_log (Real.exp_pos _) hX; rwa [Real.log_exp] at this
    have := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at this
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.pos, hpn.trans (Nat.le_floor hll)⟩, hpr⟩

theorem cP_dyn_lower {X : ℝ} (hX : Real.exp 1 ≤ X) :
    (6 / Real.pi ^ 2) * (Real.log X) ^ (-Real.log 3) ≤ cP (P_dyn X) := by
  have hlogX : 1 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos 1) hX; rwa [Real.log_exp] at this
  have hloglog : 0 ≤ Real.log (Real.log X) := Real.log_nonneg hlogX
  unfold cP
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hprod_lb : (1 / 3 : ℝ) ^ (P_dyn X).card ≤ ∏ p ∈ P_dyn X, ((p : ℝ) - 1) / ((p : ℝ) + 1) := by
    calc (1 / 3 : ℝ) ^ (P_dyn X).card
        = ∏ _p ∈ P_dyn X, (1 / 3 : ℝ) := by simp
      _ ≤ ∏ p ∈ P_dyn X, ((p : ℝ) - 1) / ((p : ℝ) + 1) :=
          prod_le_prod_real (P_dyn X) (fun _ _ => by norm_num) fun p hp => by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (P_dyn_prime X p hp).two_le
            rw [div_le_div_iff₀ (by norm_num) (by linarith)]; linarith
  have hcard_le : ((P_dyn X).card : ℝ) ≤ Real.log (Real.log X) := by
    have hc : (P_dyn X).card ≤ ⌊Real.log (Real.log X)⌋₊ :=
      (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc])
    exact (by exact_mod_cast hc : ((P_dyn X).card : ℝ) ≤ (⌊Real.log (Real.log X)⌋₊ : ℝ)).trans (Nat.floor_le hloglog)
  have hpow_lb : (Real.log X) ^ (-Real.log 3) ≤ (1 / 3 : ℝ) ^ (P_dyn X).card := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < Real.log X),
      show (1 / 3 : ℝ) ^ (P_dyn X).card = Real.exp (-((P_dyn X).card : ℝ) * Real.log 3) by
        rw [show (1 / 3 : ℝ) = Real.exp (-Real.log 3) by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num,
          ← Real.exp_nat_mul]; congr 1; ring]
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    nlinarith
  exact hpow_lb.trans hprod_lb

theorem BP_dyn_upper {X : ℝ} (hX : Real.exp 1 ≤ X) :
    BP (P_dyn X) ≤ (Real.log X) ^ (Real.log 6) := by
  have hlogX : 1 ≤ Real.log X := by
    have := Real.log_le_log (Real.exp_pos 1) hX; rwa [Real.log_exp] at this
  have hloglog : 0 ≤ Real.log (Real.log X) := Real.log_nonneg hlogX
  unfold BP
  have hprod_ub : ∏ p ∈ P_dyn X, (1 + 2 / (√(p : ℝ) - 1)) ≤ (6 : ℝ) ^ (P_dyn X).card := by
    calc ∏ p ∈ P_dyn X, (1 + 2 / (√(p : ℝ) - 1))
        ≤ ∏ _p ∈ P_dyn X, (6 : ℝ) :=
          prod_le_prod_real (P_dyn X) (fun p hp => by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (P_dyn_prime X p hp).two_le
            have hsq : 1 < √(p : ℝ) := by
              rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
            positivity) fun p hp => by
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (P_dyn_prime X p hp).two_le
            have hsq2 : √(2 : ℝ) ≤ √(p : ℝ) := Real.sqrt_le_sqrt hp2
            have hsq2_gt : (7 / 5 : ℝ) ≤ √(2 : ℝ) := by
              rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
            have : 2 / (√(p : ℝ) - 1) ≤ 5 := by
              rw [div_le_iff₀ (by linarith)]; linarith
            linarith
      _ = (6 : ℝ) ^ (P_dyn X).card := by simp
  have hcard_le : ((P_dyn X).card : ℝ) ≤ Real.log (Real.log X) := by
    have hc : (P_dyn X).card ≤ ⌊Real.log (Real.log X)⌋₊ :=
      (Finset.card_filter_le _ _).trans (by simp [Nat.card_Icc])
    exact (by exact_mod_cast hc : ((P_dyn X).card : ℝ) ≤ (⌊Real.log (Real.log X)⌋₊ : ℝ)).trans (Nat.floor_le hloglog)
  have hpow_ub : (6 : ℝ) ^ (P_dyn X).card ≤ (Real.log X) ^ (Real.log 6) := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < Real.log X),
      show (6 : ℝ) ^ (P_dyn X).card = Real.exp (((P_dyn X).card : ℝ) * Real.log 6) by
        rw [show (6 : ℝ) = Real.exp (Real.log 6) by rw [Real.exp_log (by norm_num)],
          ← Real.exp_nat_mul]; congr 1; rw [Real.log_exp]]
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ Real.log 6 := Real.log_nonneg (by norm_num)
    nlinarith
  exact hprod_ub.trans hpow_ub

end GreenV9.MultCounter
