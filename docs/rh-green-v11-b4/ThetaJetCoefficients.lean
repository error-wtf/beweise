import Mathlib

/-!
# ThetaJetCoefficients — Revision 11 (B4): Exact `p`-adic Theta-Coefficient & Jet Sequence

Formalizes §§3–6 of **Revision 11 — B4** over any characteristic-0 field `K` equipped with an
ultrametric additive valuation `v : AddValuation K (WithTop ℚ)` normalized by `v(p) = 1` and
`v(q) = 0` for primes `q ≠ p` (strictly odd prime `p > 2` for strict monotonicity!):

1. **Valuation arithmetic & Legendre sequence `a_k = -k + s_p(k) / (p - 1)`:**
   - `val_natCast_eq_padicValNat`: `n ≠ 0 → v (n : K) = (padicValNat p n : ℚ)`.
   - `val_sum_eq_of_unique_min`: strict ultrametric dominance (`v(t k) < v(t r)` for `r ≠ k`
     implies `v(∑ t r) = v(t k)`).
   - `expCoeffVal p k := -(k : ℚ) + (s_p(k) : ℚ) / ((p : ℚ) - 1)`.
   - `val_kappa_pow_div_factorial`: for `v κ = -1 + 1/(p-1)`, `v(κ^k / k!) = expCoeffVal p k`.
   - `expCoeffVal_step` & `expCoeffVal_strictAnti`: for **`2 < p`**, `a_{k+1} < a_k` strictly!
   - `not_strictAnti_expCoeffVal_two`: exact counterexample for `p = 2` (`a_1 = a_0 = 0`).
2. **Formal exponential & integral unit factorization:**
   - `expSeries f := mk (fun n => ∑ r ≤ n, (r!)⁻¹ * coeff n (f^r))`.
   - `constantCoeff_expSeries`, `expSeries_add` (for `f(0) = g(0) = 0`).
   - `expSeries_integral_of_kappa_pi`: `expSeries ((κ * π) • R)` is integral with constant coeff `1`
     whenever `R` is integral with `R(0) = 0`, `v κ = -1 + 1/(p-1)`, `v π = 1`.
   - `order_unit_mul_one_const`: if `V` is integral with `ord_X V = j`, `v([X^j] V) = 0` and `E` is
     integral with `E(0) = 1`, then `U = V * E` is integral with `ord_X U = j` and `v([X^j] U) = 0`.
3. **Exact infinite Theta-coefficient & Jet valuation theorems:**
   - `theta_coeff_val_eq`: for `2 < p`, `U` integral with `ord_X U = j` and unit leading coeff,
     `H` integral with `ord_X H = p + 1` and unit leading coeff, and **every** `k : ℕ`:
     `v([X^{j + k(p+1)}] (U * expSeries (κ • H))) = -k + s_p(k) / (p - 1)`.
   - `theta_full_factor_coeff_val_eq`: full factored form `Θ = V * expSeries (κ • (H + π • R))`.
   - `theta_jet_val_eq` & `theta_jet_val_eq_zero`:
     `v(J_{j + k(p+1)}) = (j + 2k + s_p(k) - s_p(j + k(p+1))) / (p - 1)` (and `j = 0` corollary).
   - `theta_unscaled_jet_val_eq`: for `Θ = rescale ϖ θ` with `v ϖ = w`,
     `J_n(Θ) = ϖ^n * J_n(θ)` and `v(J_n(θ)) = v(J_n(Θ)) - n * w`.

*Honest scope note:* The unit hypothesis `v([X^j] V) = 0` is stated **explicitly**. In the
reference `FormalParameter.lean:139`, only integrality of `V` is guaranteed before normalizing
`Θ(0) = 1` (as done in `DepthPairs.lean:132-133` for `j = 0`). Multidimensional Frobenius pairings,
`HeightLe (6 B₀ - dirCost)`, and standalone `RiemannHypothesis` remain strictly **OPEN**.

Zero `sorry`, zero extra axioms, zero external RH imports.
-/

set_option autoImplicit false
open scoped BigOperators Classical
open Finset PowerSeries

namespace GreenV11.B4.ThetaJets

/-! ### 1. Helpers: Legendre Formula & Valuation Arithmetic -/

private theorem digits_sum_le_self (p n : ℕ) (hp : 1 < p) : (Nat.digits p n).sum ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h0 : n = 0
    · subst h0; simp
    · rw [Nat.digits_def' hp (Nat.pos_of_ne_zero h0), List.sum_cons]
      have hdiv_lt : n / p < n := Nat.div_lt_self (Nat.pos_of_ne_zero h0) hp
      have hih := ih (n / p) hdiv_lt
      have hmod : p * (n / p) + n % p = n := Nat.div_add_mod n p
      have hmul_le : n / p ≤ p * (n / p) := Nat.le_mul_of_pos_left _ (by omega)
      omega

private theorem legendre_factorial_eq_nat {p : ℕ} [Fact p.Prime] (n : ℕ) :
    (p - 1) * padicValNat p n.factorial = n - (Nat.digits p n).sum := by
  have hp : p.Prime := Fact.out
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hlt : n < p
    · have hfac : padicValNat p n.factorial = 0 :=
        padicValNat.eq_zero_of_not_dvd (mt hp.dvd_factorial.mp (not_le_of_gt hlt))
      rw [hfac, mul_zero]
      by_cases h0 : n = 0
      · subst h0; simp
      · rw [Nat.digits_of_lt p n h0 hlt]; simp
    · have hge : p ≤ n := Nat.le_of_not_lt hlt
      have hn_pos : 0 < n := Nat.lt_of_lt_of_le hp.pos hge
      have hdiv_lt : n / p < n := Nat.div_lt_self hn_pos hp.one_lt
      have hstep_val : padicValNat p n.factorial = n / p + padicValNat p (n / p).factorial := by
        have h1 : padicValNat p n.factorial =
            ∑ i ∈ Finset.Ico 1 (Nat.log p n + 1), n / p ^ i :=
          padicValNat_factorial (p := p) (n := n) (b := Nat.log p n + 1) (Nat.lt_succ_self _)
        have h2 : padicValNat p (n / p).factorial =
            ∑ i ∈ Finset.Ico 1 (Nat.log p (n / p) + 1), (n / p) / p ^ i :=
          padicValNat_factorial (p := p) (n := n / p) (b := Nat.log p (n / p) + 1) (Nat.lt_succ_self _)
        have hlog : Nat.log p n = Nat.log p (n / p) + 1 := Nat.log_of_one_lt_of_le hp.one_lt hge
        rw [h1, h2, hlog]
        set k := Nat.log p (n / p) + 1
        have hsplit : Finset.Ico 1 (k + 1) = insert 1 (Finset.Ico 2 (k + 1)) := by
          ext i; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by rw [Finset.mem_Ico]; omega), pow_one]
        congr 1
        refine Finset.sum_nbij (· - 1) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_Ico] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ heq
          rw [Finset.mem_coe, Finset.mem_Ico] at hi₁ hi₂; dsimp only at heq; omega
        · intro j hj
          rw [Finset.mem_coe, Finset.mem_Ico] at hj
          refine ⟨j + 1, ?_, by dsimp only; omega⟩
          rw [Finset.mem_coe, Finset.mem_Ico]; omega
        · intro i hi
          rw [Finset.mem_Ico] at hi
          have hi_eq : i = (i - 1) + 1 := by omega
          conv_lhs => rw [hi_eq, pow_succ', ← Nat.div_div_eq_div_mul]
      have hstep_dig : (Nat.digits p n).sum = n % p + (Nat.digits p (n / p)).sum := by
        rw [Nat.digits_def' hp.one_lt hn_pos, List.sum_cons]
      have hih := ih (n / p) hdiv_lt
      have hsum_le : (Nat.digits p (n / p)).sum ≤ n / p := digits_sum_le_self p (n / p) hp.one_lt
      have hdiv_mod : p * (n / p) + n % p = n := Nat.div_add_mod n p
      have hmul_le : n / p ≤ p * (n / p) := Nat.le_mul_of_pos_left _ hp.pos
      have hsub_le : n % p + (Nat.digits p (n / p)).sum ≤ n := by omega
      rw [hstep_val, hstep_dig, mul_add, hih]
      zify [hp.pos, hsum_le, hsub_le] at hdiv_mod ⊢
      linarith

private theorem val_pow_coe {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    {x : K} {w : ℚ} (hx : v x = (w : WithTop ℚ)) (n : ℕ) :
    v (x ^ n) = (((n : ℚ) * w : ℚ) : WithTop ℚ) := by
  induction n with
  | zero => simp [v.map_one]
  | succ m ih =>
    rw [pow_succ, v.map_mul, ih, hx, ← WithTop.coe_add]
    congr 1; push_cast; ring

/-- For an additive `p`-adic valuation `v` on `K` with `v(p) = 1` and `v(q) = 0` for primes `q ≠ p`,
every nonzero natural number satisfies `v(n) = v_p(n)`. -/
theorem val_natCast_eq_padicValNat {K : Type*} [Field K] {p : ℕ} [Fact p.Prime]
    (v : AddValuation K (WithTop ℚ)) (hvp : v (p : K) = ((1 : ℚ) : WithTop ℚ))
    (hvq : ∀ q : ℕ, q.Prime → q ≠ p → v (q : K) = 0) {n : ℕ} (hn : n ≠ 0) :
    v (n : K) = ((padicValNat p n : ℚ) : WithTop ℚ) := by
  have hp : p.Prime := Fact.out
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h1 : n = 1
    · subst h1
      rw [Nat.cast_one, v.map_one, show padicValNat p 1 = 0 by simp]
      rfl
    · obtain ⟨q, hq, hdvd⟩ := Nat.exists_prime_and_dvd h1
      obtain ⟨m, rfl⟩ := hdvd
      have hm0 : m ≠ 0 := by rintro rfl; simp at hn
      have hmlt : m < q * m := by
        have := Nat.mul_lt_mul_of_pos_right hq.one_lt (Nat.pos_of_ne_zero hm0)
        linarith
      rw [Nat.cast_mul, v.map_mul, padicValNat.mul hq.ne_zero hm0, Nat.cast_add,
          WithTop.coe_add, ih m hmlt hm0]
      congr 1
      by_cases hqp : q = p
      · subst hqp
        rw [hvp, padicValNat.self hp.one_lt]
        rfl
      · rw [hvq q hq hqp,
            padicValNat.eq_zero_of_not_dvd (fun h => hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp h).symm)]
        rfl

/-- Ultrametric lower bound for finite sums. -/
theorem val_sum_ge_of_forall_ge {K ι : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    (s : Finset ι) (f : ι → K) (B : WithTop ℚ) (h : ∀ r ∈ s, B ≤ v (f r)) :
    B ≤ v (∑ r ∈ s, f r) := by
  induction s using Finset.induction_on with
  | empty => simp [v.map_zero]
  | @insert a t hat ih =>
    rw [Finset.sum_insert hat]
    refine le_trans (le_min (h a (Finset.mem_insert_self a t))
      (ih (fun r hr => h r (Finset.mem_insert_of_mem hr)))) ?_
    exact v.map_add_le_max' (f a) (∑ r ∈ t, f r)

/-- **Strict ultrametric dominance:** a uniquely lowest-valued summand determines the valuation of
the entire finite sum (no cancellation possible). -/
theorem val_sum_eq_of_unique_min {K ι : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    (s : Finset ι) (f : ι → K) {k : ι} (hk : k ∈ s)
    (hlt : ∀ r ∈ s, r ≠ k → v (f k) < v (f r)) :
    v (∑ r ∈ s, f r) = v (f k) := by
  rw [← Finset.add_sum_erase s f hk]
  by_cases htop : v (f k) = ⊤
  · have hemp : s.erase k = ∅ := Finset.eq_empty_of_forall_notMem fun r hr => by
      have h1 := hlt r (Finset.mem_erase.mp hr).2 (Finset.mem_erase.mp hr).1
      rw [htop] at h1
      exact not_lt_of_ge le_top h1
    rw [hemp, Finset.sum_empty, add_zero]
  · cases hval : v (f k) with
    | top => exact absurd hval htop
    | coe a =>
      have hlt_sum : v (f k) < v (∑ r ∈ s.erase k, f r) := by
        by_cases hemp : (s.erase k).Nonempty
        · obtain ⟨m, hm, hmin⟩ := Finset.exists_min_image (s.erase k) (fun r => v (f r)) hemp
          have hmk : m ≠ k := (Finset.mem_erase.mp hm).1
          have hms : m ∈ s := (Finset.mem_erase.mp hm).2
          have hlt_m : v (f k) < v (f m) := hlt m hms hmk
          exact lt_of_lt_of_le hlt_m (val_sum_ge_of_forall_ge v (s.erase k) f (v (f m)) hmin)
        · rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty, v.map_zero, hval]
          exact WithTop.coe_lt_top a
      exact ((AddValuation.map_add_of_distinct_val v (ne_of_lt hlt_sum)).trans
        (min_eq_left hlt_sum.le)).trans hval

/-! ### 2. Exponential Coefficient Valuation Sequence `a_k = -k + s_p(k) / (p - 1)` -/

/-- Exact rational valuation `a_k = -k + s_p(k) / (p - 1)` of `κ^k / k!`. -/
def expCoeffVal (p k : ℕ) : ℚ :=
  -(k : ℚ) + ((Nat.digits p k).sum : ℚ) / ((p : ℚ) - 1)

/-- `v_p(κ^k / k!) = -k + s_p(k) / (p - 1)` when `v_p(κ) = -1 + 1 / (p - 1)`. -/
theorem val_kappa_pow_div_factorial {K : Type*} [Field K] [CharZero K] {p : ℕ} [Fact p.Prime]
    (v : AddValuation K (WithTop ℚ)) (hvp : v (p : K) = ((1 : ℚ) : WithTop ℚ))
    (hvq : ∀ q : ℕ, q.Prime → q ≠ p → v (q : K) = 0)
    {κ : K} (hκ : v κ = ((-1 + 1 / ((p : ℚ) - 1) : ℚ) : WithTop ℚ)) (k : ℕ) :
    v (κ ^ k / (k.factorial : K)) = (expCoeffVal p k : WithTop ℚ) := by
  have hp : p.Prime := Fact.out
  have hp1 : (p : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
    linarith
  have hfac_ne : (k.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hfac_v : v (k.factorial : K) = ((padicValNat p k.factorial : ℚ) : WithTop ℚ) :=
    val_natCast_eq_padicValNat v hvp hvq (Nat.factorial_ne_zero k)
  have hinv_v : v (k.factorial : K)⁻¹ = ((-(padicValNat p k.factorial : ℚ) : ℚ) : WithTop ℚ) := by
    have hmul : v (k.factorial : K) + v (k.factorial : K)⁻¹ = 0 := by
      rw [← v.map_mul, mul_inv_cancel₀ hfac_ne, v.map_one]
    rw [hfac_v] at hmul
    cases hv : v (k.factorial : K)⁻¹ with
    | top => rw [hv] at hmul; simp at hmul
    | coe q =>
      rw [hv, ← WithTop.coe_add] at hmul
      have hq : (padicValNat p k.factorial : ℚ) + q = 0 := WithTop.coe_inj.mp hmul
      exact congrArg (fun x : ℚ => (x : WithTop ℚ)) (by linarith)
  rw [div_eq_mul_inv, v.map_mul, val_pow_coe v hκ k, hinv_v, ← WithTop.coe_add]
  congr 1
  have hleg := legendre_factorial_eq_nat (p := p) k
  have hsum_le : (Nat.digits p k).sum ≤ k := digits_sum_le_self p k hp.one_lt
  have hQ : ((p : ℚ) - 1) * (padicValNat p k.factorial : ℚ) =
      (k : ℚ) - ((Nat.digits p k).sum : ℚ) := by
    have hcast := congrArg (Nat.cast : ℕ → ℚ) hleg
    rw [Nat.cast_mul, Nat.cast_sub hp.pos, Nat.cast_sub hsum_le] at hcast
    simpa using hcast
  unfold expCoeffVal
  field_simp [hp1]
  linarith

/-- Exact step difference `a_{k+1} - a_k = -1 + 1/(p-1) - v_p(k+1)`. -/
theorem expCoeffVal_step {p : ℕ} [Fact p.Prime] (k : ℕ) :
    expCoeffVal p (k + 1) - expCoeffVal p k =
      -1 + 1 / ((p : ℚ) - 1) - (padicValNat p (k + 1) : ℚ) := by
  have hp : p.Prime := Fact.out
  have hp1 : (p : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
    linarith
  have hfac : padicValNat p (k + 1).factorial =
      padicValNat p (k + 1) + padicValNat p k.factorial := by
    rw [Nat.factorial_succ, padicValNat.mul (Nat.succ_ne_zero k) (Nat.factorial_ne_zero k)]
  have hleg1 := legendre_factorial_eq_nat (p := p) (k + 1)
  have hleg0 := legendre_factorial_eq_nat (p := p) k
  have hQ1 : ((p : ℚ) - 1) * (padicValNat p (k + 1).factorial : ℚ) =
      ((k + 1 : ℕ) : ℚ) - ((Nat.digits p (k + 1)).sum : ℚ) := by
    have hcast := congrArg (Nat.cast : ℕ → ℚ) hleg1
    rw [Nat.cast_mul, Nat.cast_sub hp.pos, Nat.cast_sub (digits_sum_le_self p (k + 1) hp.one_lt)] at hcast
    simpa using hcast
  have hQ0 : ((p : ℚ) - 1) * (padicValNat p k.factorial : ℚ) =
      (k : ℚ) - ((Nat.digits p k).sum : ℚ) := by
    have hcast := congrArg (Nat.cast : ℕ → ℚ) hleg0
    rw [Nat.cast_mul, Nat.cast_sub hp.pos, Nat.cast_sub (digits_sum_le_self p k hp.one_lt)] at hcast
    simpa using hcast
  have hfacQ : (padicValNat p (k + 1).factorial : ℚ) =
      (padicValNat p (k + 1) : ℚ) + (padicValNat p k.factorial : ℚ) := by exact_mod_cast hfac
  have hrel : ((Nat.digits p (k + 1)).sum : ℚ) - ((Nat.digits p k).sum : ℚ) =
      1 - ((p : ℚ) - 1) * (padicValNat p (k + 1) : ℚ) := by
    rw [Nat.cast_add, Nat.cast_one] at hQ1
    rw [hfacQ] at hQ1
    linarith
  unfold expCoeffVal
  rw [Nat.cast_add, Nat.cast_one]
  field_simp [hp1]
  linarith

/-- **Strict monotonicity for odd primes `p > 2`:** `a_{k+1} < a_k` for all `k`. -/
theorem expCoeffVal_strictAnti {p : ℕ} [Fact p.Prime] (hp_odd : 2 < p) :
    StrictAnti (expCoeffVal p) := by
  refine strictAnti_nat_of_succ_lt fun k => ?_
  have hstep := expCoeffVal_step (p := p) k
  have hfrac : 1 / ((p : ℚ) - 1) < 1 := by
    have hp3 : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_odd
    rw [div_lt_one (by linarith)]
    linarith
  have hv_nn : (0 : ℚ) ≤ (padicValNat p (k + 1) : ℚ) := Nat.cast_nonneg _
  linarith

/-- Sharpness check: strict monotonicity fails at `p = 2` (`a_1 = a_0 = 0`). -/
theorem not_strictAnti_expCoeffVal_two : expCoeffVal 2 1 = expCoeffVal 2 0 := by
  unfold expCoeffVal
  norm_num

/-! ### 3. Formal Exponential Series & Integral Unit Factorization -/

/-- Algebraic formal exponential `exp(f) = ∑_{r ≥ 0} f^r / r!` (well-defined whenever `f(0) = 0`,
since `coeff n (f^r) = 0` for `r > n`). -/
noncomputable def expSeries {K : Type*} [Field K] (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => ∑ r ∈ Finset.range (n + 1), (r.factorial : K)⁻¹ * coeff n (f ^ r)

theorem coeff_expSeries {K : Type*} [Field K] (f : PowerSeries K) (n : ℕ) :
    coeff n (expSeries f) = ∑ r ∈ Finset.range (n + 1), (r.factorial : K)⁻¹ * coeff n (f ^ r) := by
  simp [expSeries]

private theorem coeff_pow_eq_zero_of_lt {K : Type*} [Field K] {f : PowerSeries K} {d : ℕ}
    (hf : ∀ i < d, coeff i f = 0) {r n : ℕ} (hn : n < r * d) :
    coeff n (f ^ r) = 0 := by
  have hdvd : (X : PowerSeries K) ^ d ∣ f := PowerSeries.X_pow_dvd_iff.mpr hf
  have hdvd_r : (X : PowerSeries K) ^ (r * d) ∣ f ^ r := by
    rw [mul_comm, pow_mul]; exact pow_dvd_pow_of_dvd hdvd r
  exact PowerSeries.X_pow_dvd_iff.mp hdvd_r n hn

theorem constantCoeff_expSeries {K : Type*} [Field K] (f : PowerSeries K) :
    constantCoeff (expSeries f) = 1 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_expSeries]
  simp

theorem coeff_expSeries_eq_sum_of_ge {K : Type*} [Field K] {f : PowerSeries K}
    (hf0 : constantCoeff f = 0) {n M : ℕ} (hnM : n ≤ M) :
    coeff n (expSeries f) = ∑ r ∈ Finset.range (M + 1), (r.factorial : K)⁻¹ * coeff n (f ^ r) := by
  rw [coeff_expSeries]
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hnot => ?_
  rw [Finset.mem_range, not_lt] at hnot
  have h0 : coeff n (f ^ r) = 0 := coeff_pow_eq_zero_of_lt (f := f) (d := 1)
    (fun i hi => by rw [Nat.lt_one_iff.mp hi, coeff_zero_eq_constantCoeff]; exact hf0)
    (by omega)
  simp [h0]

/-- Multiplicativity `exp(f + g) = exp(f) * exp(g)` for formal series with `f(0) = g(0) = 0`. -/
theorem expSeries_add {K : Type*} [Field K] [CharZero K] {f g : PowerSeries K}
    (hf0 : constantCoeff f = 0) (hg0 : constantCoeff g = 0) :
    expSeries (f + g) = expSeries f * expSeries g := by
  ext n
  rw [coeff_expSeries, PowerSeries.coeff_mul]
  have hLHS : ∑ r ∈ Finset.range (n + 1), (r.factorial : K)⁻¹ * coeff n ((f + g) ^ r) =
      ∑ r ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (r + 1),
        (a.factorial : K)⁻¹ * ((r - a).factorial : K)⁻¹ * coeff n (f ^ a * g ^ (r - a)) := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [add_pow, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    have har : a ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hch : (r.choose a : K) = (r.factorial : K) / ((a.factorial : K) * ((r - a).factorial : K)) := by
      have hnat : r.choose a * (a.factorial * (r - a).factorial) = r.factorial := by
        rw [← mul_assoc]; exact Nat.choose_mul_factorial_mul_factorial har
      have ha_ne : (a.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
      have hra_ne : ((r - a).factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (r - a)
      rw [eq_div_iff (mul_ne_zero ha_ne hra_ne)]
      exact_mod_cast hnat
    have hfac_ne : (r.factorial : K) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero r
    have hmul_eq : f ^ a * g ^ (r - a) * (r.choose a : PowerSeries K) =
        PowerSeries.C (r.choose a : K) * (f ^ a * g ^ (r - a)) := by
      rw [mul_comm, ← map_natCast PowerSeries.C]
    rw [hmul_eq, coeff_C_mul, hch]
    field_simp [hfac_ne]
  rw [hLHS]
  let T : Finset (ℕ × ℕ) := (Finset.range (n + 1)).biUnion fun r =>
    (Finset.range (r + 1)).image fun a => (a, r - a)
  have hT_mem : ∀ x : ℕ × ℕ, x ∈ T ↔ x.1 + x.2 ≤ n := fun x => by
    simp only [T, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨r, hr, a, ha, heq⟩
      have hx1 : x.1 = a := (congrArg Prod.fst heq).symm
      have hx2 : x.2 = r - a := (congrArg Prod.snd heq).symm
      omega
    · intro hle
      exact ⟨x.1 + x.2, by omega, x.1, by omega, Prod.ext rfl (by dsimp; omega)⟩
  have hLHS_T : ∑ r ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (r + 1),
        (a.factorial : K)⁻¹ * ((r - a).factorial : K)⁻¹ * coeff n (f ^ a * g ^ (r - a)) =
      ∑ x ∈ T, (x.1.factorial : K)⁻¹ * (x.2.factorial : K)⁻¹ * coeff n (f ^ x.1 * g ^ x.2) := by
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_image]
      intro a₁ _ a₂ _ heq; exact congrArg Prod.fst heq
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x h1 h2
      simp only [Finset.mem_image, Finset.mem_range] at h1 h2
      obtain ⟨a₁, ha₁, hx1⟩ := h1
      obtain ⟨a₂, ha₂, hx2⟩ := h2
      have h1s := congrArg (fun p : ℕ × ℕ => p.1 + p.2) hx1
      have h2s := congrArg (fun p : ℕ × ℕ => p.1 + p.2) hx2
      dsimp at h1s h2s
      omega
  rw [hLHS_T]
  have hRHS_eq : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        coeff x.1 (expSeries f) * coeff x.2 (expSeries g) =
      ∑ x ∈ T, (x.1.factorial : K)⁻¹ * (x.2.factorial : K)⁻¹ * coeff n (f ^ x.1 * g ^ x.2) := by
    have hcoeff_prod : ∀ x ∈ T,
        coeff n (f ^ x.1 * g ^ x.2) =
        ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, coeff y.1 (f ^ x.1) * coeff y.2 (g ^ x.2) :=
      fun _ _ => PowerSeries.coeff_mul n _ _
    calc ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
            coeff x.1 (expSeries f) * coeff x.2 (expSeries g)
        = ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n,
            ∑ x ∈ T, (x.1.factorial : K)⁻¹ * (x.2.factorial : K)⁻¹ *
              (coeff y.1 (f ^ x.1) * coeff y.2 (g ^ x.2)) := by
          refine Finset.sum_congr rfl fun y hy => ?_
          have hy_sum : y.1 + y.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hy
          rw [coeff_expSeries, coeff_expSeries, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [← Finset.sum_product']
          refine (Finset.sum_subset (s₁ := Finset.range (y.1 + 1) ×ˢ Finset.range (y.2 + 1)) (s₂ := T)
            ?_ ?_).trans ?_
          · intro x hx
            rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx
            exact (hT_mem x).mpr (by omega)
          · intro x _ hnot
            rw [Finset.mem_product, Finset.mem_range, Finset.mem_range, not_and_or, not_lt, not_lt] at hnot
            rcases hnot with h1 | h2
            · have hz := coeff_pow_eq_zero_of_lt (f := f) (d := 1)
                (fun i hi => by rw [Nat.lt_one_iff.mp hi, coeff_zero_eq_constantCoeff]; exact hf0)
                (r := x.1) (n := y.1) (by omega)
              simp [hz]
            · have hz := coeff_pow_eq_zero_of_lt (f := g) (d := 1)
                (fun i hi => by rw [Nat.lt_one_iff.mp hi, coeff_zero_eq_constantCoeff]; exact hg0)
                (r := x.2) (n := y.2) (by omega)
              simp [hz]
          · refine Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x ∈ T, ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n,
            (x.1.factorial : K)⁻¹ * (x.2.factorial : K)⁻¹ *
              (coeff y.1 (f ^ x.1) * coeff y.2 (g ^ x.2)) := Finset.sum_comm
      _ = ∑ x ∈ T, (x.1.factorial : K)⁻¹ * (x.2.factorial : K)⁻¹ * coeff n (f ^ x.1 * g ^ x.2) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [← Finset.mul_sum, ← hcoeff_prod x hx]
  exact hRHS_eq.symm

/-- Definition of integrality of a formal power series: all coefficients satisfy `0 ≤ v(coeff n f)`. -/
def IsIntegralPS {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ)) (f : PowerSeries K) : Prop :=
  ∀ n : ℕ, (0 : WithTop ℚ) ≤ v (coeff n f)

theorem isIntegralPS_mul {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    {f g : PowerSeries K} (hf : IsIntegralPS v f) (hg : IsIntegralPS v g) :
    IsIntegralPS v (f * g) := fun n => by
  rw [PowerSeries.coeff_mul]
  refine val_sum_ge_of_forall_ge v _ _ 0 fun x _ => ?_
  rw [v.map_mul]
  exact add_nonneg (hf x.1) (hg x.2)

theorem isIntegralPS_pow {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    {f : PowerSeries K} (hf : IsIntegralPS v f) (r : ℕ) : IsIntegralPS v (f ^ r) := by
  induction r with
  | zero =>
    intro n; rw [pow_zero, coeff_one]
    split_ifs
    · rw [v.map_one]
    · rw [v.map_zero]; exact le_top
  | succ r ih => rw [pow_succ]; exact isIntegralPS_mul v ih hf

/-- Integrality of `exp(κ π R(X))` when `R` is integral, `v(κ) = -1 + 1/(p-1)`, and `v(π) = 1`. -/
theorem expSeries_integral_of_kappa_pi {K : Type*} [Field K] [CharZero K] {p : ℕ} [Fact p.Prime]
    (v : AddValuation K (WithTop ℚ)) (hvp : v (p : K) = ((1 : ℚ) : WithTop ℚ))
    (hvq : ∀ q : ℕ, q.Prime → q ≠ p → v (q : K) = 0)
    {κ π_el : K} (hκ : v κ = ((-1 + 1 / ((p : ℚ) - 1) : ℚ) : WithTop ℚ))
    (hπ : v π_el = ((1 : ℚ) : WithTop ℚ))
    {R : PowerSeries K} (hR : IsIntegralPS v R) :
    IsIntegralPS v (expSeries ((κ * π_el) • R)) := fun n => by
  have hp : p.Prime := Fact.out
  rw [coeff_expSeries]
  refine val_sum_ge_of_forall_ge v _ _ 0 fun r _ => ?_
  rw [smul_pow, coeff_smul, smul_eq_mul, ← mul_assoc, mul_pow,
      show (r.factorial : K)⁻¹ * (κ ^ r * π_el ^ r) = (κ ^ r / (r.factorial : K)) * π_el ^ r by ring,
      v.map_mul, v.map_mul, val_kappa_pow_div_factorial v hvp hvq hκ r, val_pow_coe v hπ r,
      ← WithTop.coe_add]
  have hval_nn : (0 : WithTop ℚ) ≤ ((expCoeffVal p r + (r : ℚ) * 1 : ℚ) : WithTop ℚ) := by
    have : (0 : ℚ) ≤ expCoeffVal p r + (r : ℚ) * 1 := by
      unfold expCoeffVal
      have hsub : 0 ≤ ((Nat.digits p r).sum : ℚ) / ((p : ℚ) - 1) :=
        div_nonneg (Nat.cast_nonneg _) (by
          have : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
          linarith)
      linarith
    exact_mod_cast this
  exact add_nonneg hval_nn (isIntegralPS_pow v hR r n)

/-- Multiplying an integral series `V` with `ord_X V = j` and unit leading coefficient by an
integral series `E` with `E(0) = 1` preserves integrality, order `j`, and the exact leading
coefficient `[X^j](V * E) = [X^j] V`. -/
theorem order_unit_mul_one_const {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))
    {V E : PowerSeries K} {j : ℕ}
    (hV_int : IsIntegralPS v V) (hV_lt : ∀ i < j, coeff i V = 0) (hV_unit : v (coeff j V) = 0)
    (hE_int : IsIntegralPS v E) (hE0 : constantCoeff E = 1) :
    IsIntegralPS v (V * E) ∧ (∀ i < j, coeff i (V * E) = 0) ∧
      coeff j (V * E) = coeff j V ∧ v (coeff j (V * E)) = 0 := by
  have heq : coeff j (V * E) = coeff j V := by
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (j, 0)]
    · rw [coeff_zero_eq_constantCoeff, hE0, mul_one]
    · intro x hx hne
      have hsum : x.1 + x.2 = j := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hlt : x.1 < j := by
        by_contra hge
        have hx1 : x.1 = j := by omega
        have hx2 : x.2 = 0 := by omega
        exact hne (Prod.ext hx1 hx2)
      rw [hV_lt x.1 hlt, zero_mul]
    · intro h
      exact absurd ((Finset.HasAntidiagonal.mem_antidiagonal (a := (j, 0))).mpr (by omega)) h
  refine ⟨isIntegralPS_mul v hV_int hE_int, ?_, heq, by rw [heq, hV_unit]⟩
  intro i hi
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  have hsum : x.1 + x.2 = i := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  rw [hV_lt x.1 (by omega), zero_mul]

/-! ### 4. Exact Infinite Theta-Coefficient & Jet Valuation Theorems -/

private theorem coeff_mul_pow_leading {K : Type*} [Field K] {U H : PowerSeries K} {j d : ℕ}
    (hU : ∀ i < j, coeff i U = 0) (hH : ∀ i < d, coeff i H = 0) (r : ℕ) :
    coeff (j + r * d) (U * H ^ r) = coeff j U * (coeff d H) ^ r := by
  have hpow_lead : ∀ m : ℕ, coeff (m * d) (H ^ m) = (coeff d H) ^ m := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, pow_succ, PowerSeries.coeff_mul, Finset.sum_eq_single (m * d, d)]
      · rw [ih]
      · intro x hx hne
        have hsum : x.1 + x.2 = (m + 1) * d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
        by_cases h1 : x.1 < m * d
        · rw [coeff_pow_eq_zero_of_lt hH h1, zero_mul]
        · have h2 : x.2 < d := by
            by_contra hge
            have hx1 : x.1 = m * d := by nlinarith
            have hx2 : x.2 = d := by nlinarith
            exact hne (Prod.ext hx1 hx2)
          rw [hH x.2 h2, mul_zero]
      · intro h
        exact absurd ((Finset.HasAntidiagonal.mem_antidiagonal (a := (m * d, d))).mpr (by ring)) h
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (j, r * d)]
  · rw [hpow_lead r]
  · intro x hx hne
    have hsum : x.1 + x.2 = j + r * d := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
    by_cases h1 : x.1 < j
    · rw [hU x.1 h1, zero_mul]
    · have h2 : x.2 < r * d := by
        by_contra hge
        have hx1 : x.1 = j := by omega
        have hx2 : x.2 = r * d := by omega
        exact hne (Prod.ext hx1 hx2)
      rw [coeff_pow_eq_zero_of_lt hH h2, mul_zero]
  · intro h
    exact absurd ((Finset.HasAntidiagonal.mem_antidiagonal (a := (j, r * d))).mpr rfl) h

/-- **Revision 11 B4 Main Coefficient Theorem (§5):**
For an odd prime `p > 2`, `v_p(κ) = -1 + 1/(p-1)`, integral `U` with `ord_X U = j` and unit leading
coefficient `v_p([X^j] U) = 0`, and integral `H` with `ord_X H = p + 1` and unit leading coefficient
`v_p([X^{p+1}] H) = 0`, we have for **every** `k : ℕ`:
`v_p([X^{j + k(p+1)}] (U * exp(κ H))) = -k + s_p(k) / (p - 1)`. -/
theorem theta_coeff_val_eq {K : Type*} [Field K] [CharZero K] {p : ℕ} [Fact p.Prime]
    (hp_odd : 2 < p) (v : AddValuation K (WithTop ℚ)) (hvp : v (p : K) = ((1 : ℚ) : WithTop ℚ))
    (hvq : ∀ q : ℕ, q.Prime → q ≠ p → v (q : K) = 0)
    {κ : K} (hκ : v κ = ((-1 + 1 / ((p : ℚ) - 1) : ℚ) : WithTop ℚ))
    {U H : PowerSeries K} {j : ℕ}
    (hU_int : IsIntegralPS v U) (hU_lt : ∀ i < j, coeff i U = 0) (hU_unit : v (coeff j U) = 0)
    (hH_int : IsIntegralPS v H) (hH_lt : ∀ i < p + 1, coeff i H = 0)
    (hH_unit : v (coeff (p + 1) H) = 0) (k : ℕ) :
    v (coeff (j + k * (p + 1)) (U * expSeries (κ • H))) = (expCoeffVal p k : WithTop ℚ) := by
  set n := j + k * (p + 1)
  have hH0 : constantCoeff H = 0 := by
    rw [← coeff_zero_eq_constantCoeff]; exact hH_lt 0 (by omega)
  have hκH0 : constantCoeff (κ • H) = 0 := by simp [hH0]
  have hexpand : coeff n (U * expSeries (κ • H)) =
      ∑ r ∈ Finset.range (k + 1), (κ ^ r / (r.factorial : K)) * coeff n (U * H ^ r) := by
    rw [PowerSeries.coeff_mul]
    have hsub_term : ∀ x ∈ Finset.HasAntidiagonal.antidiagonal n,
        coeff x.1 U * coeff x.2 (expSeries (κ • H)) =
        ∑ r ∈ Finset.range (k + 1),
          (κ ^ r / (r.factorial : K)) * (coeff x.1 U * coeff x.2 (H ^ r)) := fun x hx => by
      have hsum : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      by_cases h1 : x.1 < j
      · simp [hU_lt x.1 h1]
      · have hx2_le : x.2 ≤ k * (p + 1) := by omega
        have hr_max : coeff x.2 (expSeries (κ • H)) =
            ∑ r ∈ Finset.range (k + 1), (r.factorial : K)⁻¹ * coeff x.2 ((κ • H) ^ r) := by
          rw [coeff_expSeries_eq_sum_of_ge hκH0 (M := max x.2 k) (le_max_left _ _)]
          symm
          refine Finset.sum_subset (Finset.range_mono (by omega)) fun r _ hnot => ?_
          rw [Finset.mem_range, not_lt] at hnot
          have hκH_lt : ∀ i < p + 1, coeff i (κ • H) = 0 := fun i hi => by
            simp [hH_lt i hi]
          have hlt_pow : x.2 < r * (p + 1) := by nlinarith
          simp [coeff_pow_eq_zero_of_lt hκH_lt hlt_pow]
        rw [hr_max, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [smul_pow, coeff_smul, smul_eq_mul]
        ring
    calc ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
            coeff x.1 U * coeff x.2 (expSeries (κ • H))
        = ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, ∑ r ∈ Finset.range (k + 1),
            (κ ^ r / (r.factorial : K)) * (coeff x.1 U * coeff x.2 (H ^ r)) :=
          Finset.sum_congr rfl hsub_term
      _ = ∑ r ∈ Finset.range (k + 1), ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n,
            (κ ^ r / (r.factorial : K)) * (coeff x.1 U * coeff x.2 (H ^ r)) :=
          Finset.sum_comm
      _ = ∑ r ∈ Finset.range (k + 1),
            (κ ^ r / (r.factorial : K)) * coeff n (U * H ^ r) := by
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.mul_sum, PowerSeries.coeff_mul]
  rw [hexpand]
  let term : ℕ → K := fun r => (κ ^ r / (r.factorial : K)) * coeff n (U * H ^ r)
  have hlead_val : v (term k) = (expCoeffVal p k : WithTop ℚ) := by
    dsimp only [term]
    rw [v.map_mul, val_kappa_pow_div_factorial v hvp hvq hκ k,
        coeff_mul_pow_leading hU_lt hH_lt k, v.map_mul, hU_unit, val_pow_coe v hH_unit k]
    simp
  rw [← hlead_val]
  refine val_sum_eq_of_unique_min v (Finset.range (k + 1)) term
    (Finset.mem_range.mpr (Nat.lt_succ_self k)) ?_
  intro r hr hne
  have hr_lt : r < k := by
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    omega
  rw [hlead_val]
  dsimp only [term]
  rw [v.map_mul, val_kappa_pow_div_factorial v hvp hvq hκ r]
  have hstrict : (expCoeffVal p k : WithTop ℚ) < (expCoeffVal p r : WithTop ℚ) :=
    WithTop.coe_lt_coe.mpr (expCoeffVal_strictAnti hp_odd hr_lt)
  have hUH_nn : (0 : WithTop ℚ) ≤ v (coeff n (U * H ^ r)) :=
    isIntegralPS_mul v hU_int (isIntegralPS_pow v hH_int r) n
  exact lt_of_lt_of_le hstrict (le_add_of_nonneg_right hUH_nn)

/-- Full factored Theta-coefficient theorem:
`Θ = V * exp(κ * (H + π * R))` with `V` integral, `ord_X V = j`, unit leading coeff `v([X^j] V) = 0`,
`R` integral with `R(0) = 0`, `v(π) = 1`, `H` integral with `ord_X H = p + 1`, unit leading coeff. -/
theorem theta_full_factor_coeff_val_eq {K : Type*} [Field K] [CharZero K] {p : ℕ} [Fact p.Prime]
    (hp_odd : 2 < p) (v : AddValuation K (WithTop ℚ)) (hvp : v (p : K) = ((1 : ℚ) : WithTop ℚ))
    (hvq : ∀ q : ℕ, q.Prime → q ≠ p → v (q : K) = 0)
    {κ π_el : K} (hκ : v κ = ((-1 + 1 / ((p : ℚ) - 1) : ℚ) : WithTop ℚ))
    (hπ : v π_el = ((1 : ℚ) : WithTop ℚ))
    {V H R : PowerSeries K} {j : ℕ}
    (hV_int : IsIntegralPS v V) (hV_lt : ∀ i < j, coeff i V = 0) (hV_unit : v (coeff j V) = 0)
    (hH_int : IsIntegralPS v H) (hH_lt : ∀ i < p + 1, coeff i H = 0)
    (hH_unit : v (coeff (p + 1) H) = 0)
    (hR_int : IsIntegralPS v R) (hR0 : constantCoeff R = 0) (k : ℕ) :
    v (coeff (j + k * (p + 1)) (V * expSeries (κ • (H + π_el • R)))) =
      (expCoeffVal p k : WithTop ℚ) := by
  have hH0 : constantCoeff H = 0 := by rw [← coeff_zero_eq_constantCoeff]; exact hH_lt 0 (by omega)
  have hsplit : κ • (H + π_el • R) = (κ * π_el) • R + κ • H := by
    rw [smul_add, smul_smul, add_comm]
  rw [hsplit, expSeries_add (by simp [hR0]) (by simp [hH0]), ← mul_assoc]
  have hE_int := expSeries_integral_of_kappa_pi v hvp hvq hκ hπ hR_int
  have hE0 := constantCoeff_expSeries ((κ * π_el) • R)
  obtain ⟨hU_int, hU_lt, _, hU_unit⟩ := order_unit_mul_one_const v hV_int hV_lt hV_unit hE_int hE0
  exact theta_coeff_val_eq hp_odd v hvp hvq hκ hU_int hU_lt hU_unit hH_int hH_lt hH_unit k

/-- **Exact Jet Valuation Identity (§6):**
For `J_n = n! * [X^n](U * exp(κ H))` at `n = j + k * (p + 1)`:
`v_p(J_n) = (j + 2k + s_p(k) - s_p(n)) / (p - 1)`. -/
theorem theta_jet_val_eq {K : Type*} [Field K] [CharZero K] {p : ℕ} [Fact p.Prime]
    (hp_odd : 2 < p) (v : AddValuation K (WithTop ℚ)) (hvp : v (p : K) = ((1 : ℚ) : WithTop ℚ))
    (hvq : ∀ q : ℕ, q.Prime → q ≠ p → v (q : K) = 0)
    {κ : K} (hκ : v κ = ((-1 + 1 / ((p : ℚ) - 1) : ℚ) : WithTop ℚ))
    {U H : PowerSeries K} {j : ℕ}
    (hU_int : IsIntegralPS v U) (hU_lt : ∀ i < j, coeff i U = 0) (hU_unit : v (coeff j U) = 0)
    (hH_int : IsIntegralPS v H) (hH_lt : ∀ i < p + 1, coeff i H = 0)
    (hH_unit : v (coeff (p + 1) H) = 0) (k : ℕ) :
    let n := j + k * (p + 1)
    v ((n.factorial : K) * coeff n (U * expSeries (κ • H))) =
      ((((j : ℚ) + 2 * (k : ℚ) + ((Nat.digits p k).sum : ℚ) - ((Nat.digits p n).sum : ℚ)) /
        ((p : ℚ) - 1) : ℚ) : WithTop ℚ) := by
  have hp : p.Prime := Fact.out
  have hp1 : (p : ℚ) - 1 ≠ 0 := by
    have : (3 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp_odd
    linarith
  intro n
  rw [v.map_mul, val_natCast_eq_padicValNat v hvp hvq (Nat.factorial_ne_zero n),
      theta_coeff_val_eq hp_odd v hvp hvq hκ hU_int hU_lt hU_unit hH_int hH_lt hH_unit k,
      ← WithTop.coe_add]
  congr 1
  have hleg := legendre_factorial_eq_nat (p := p) n
  have hQ : ((p : ℚ) - 1) * (padicValNat p n.factorial : ℚ) =
      (n : ℚ) - ((Nat.digits p n).sum : ℚ) := by
    have hcast := congrArg (Nat.cast : ℕ → ℚ) hleg
    rw [Nat.cast_mul, Nat.cast_sub hp.pos, Nat.cast_sub (digits_sum_le_self p n hp.one_lt)] at hcast
    simpa using hcast
  have hnQ : (n : ℚ) = (j : ℚ) + (k : ℚ) * ((p : ℚ) + 1) := by dsimp only [n]; push_cast; ring
  unfold expCoeffVal
  field_simp [hp1]
  linarith

/-- Corollary at `j = 0`: `v_p(J_{k(p+1)}) = (2k + s_p(k) - s_p(k(p+1))) / (p - 1)`. -/
theorem theta_jet_val_eq_zero {K : Type*} [Field K] [CharZero K] {p : ℕ} [Fact p.Prime]
    (hp_odd : 2 < p) (v : AddValuation K (WithTop ℚ)) (hvp : v (p : K) = ((1 : ℚ) : WithTop ℚ))
    (hvq : ∀ q : ℕ, q.Prime → q ≠ p → v (q : K) = 0)
    {κ : K} (hκ : v κ = ((-1 + 1 / ((p : ℚ) - 1) : ℚ) : WithTop ℚ))
    {U H : PowerSeries K}
    (hU_int : IsIntegralPS v U) (hU_unit : v (constantCoeff U) = 0)
    (hH_int : IsIntegralPS v H) (hH_lt : ∀ i < p + 1, coeff i H = 0)
    (hH_unit : v (coeff (p + 1) H) = 0) (k : ℕ) :
    let n := k * (p + 1)
    v ((n.factorial : K) * coeff n (U * expSeries (κ • H))) =
      (((2 * (k : ℚ) + ((Nat.digits p k).sum : ℚ) - ((Nat.digits p n).sum : ℚ)) /
        ((p : ℚ) - 1) : ℚ) : WithTop ℚ) := by
  have hU_0 : v (coeff 0 U) = 0 := by rwa [coeff_zero_eq_constantCoeff]
  simpa using theta_jet_val_eq hp_odd v hvp hvq hκ hU_int (fun _ h => absurd h (Nat.not_lt_zero _))
    hU_0 hH_int hH_lt hH_unit k

/-- **Rescaling identity for the unscaled Theta jet (§6):**
If `Θ(X) = θ(ϖ X)` with `v(ϖ) = w`, then `J_n(Θ) = ϖ^n * J_n(θ)` and
`v(J_n(θ)) = v(J_n(Θ)) - n * w`. -/
theorem theta_unscaled_jet_val_eq {K : Type*} [Field K]
    (v : AddValuation K (WithTop ℚ)) {θ : PowerSeries K} {ϖ : K} {w : ℚ}
    (hϖ : v ϖ = (w : WithTop ℚ)) (n : ℕ) :
    (n.factorial : K) * coeff n (PowerSeries.rescale ϖ θ) =
      ϖ ^ n * ((n.factorial : K) * coeff n θ) ∧
    (∀ q : ℚ, v ((n.factorial : K) * coeff n (PowerSeries.rescale ϖ θ)) = (q : WithTop ℚ) →
      v ((n.factorial : K) * coeff n θ) = ((q - (n : ℚ) * w : ℚ) : WithTop ℚ)) := by
  have hjet : (n.factorial : K) * coeff n (PowerSeries.rescale ϖ θ) =
      ϖ ^ n * ((n.factorial : K) * coeff n θ) := by
    rw [PowerSeries.coeff_rescale]
    ring
  refine ⟨hjet, fun q hq => ?_⟩
  rw [hjet, v.map_mul, val_pow_coe v hϖ n] at hq
  cases hval : v ((n.factorial : K) * coeff n θ) with
  | top => rw [hval] at hq; simp at hq
  | coe r =>
    rw [hval, ← WithTop.coe_add] at hq
    have hr := WithTop.coe_inj.mp hq
    exact congrArg (fun x : ℚ => (x : WithTop ℚ)) (by linarith)

end GreenV11.B4.ThetaJets
