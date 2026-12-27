import Mathlib

/-!
# FrobPackingLargePrime — Revision 11 (B5): `IsFrobPacking` & Large-Prime Divisibility Bound

Formalizes Part V (§§10–13) of **Revision 11 — B5**, matching the large-prime branch of
`Data.exists_isFrobPacking` (`grh-compact/src/New/Curve/DepthPairs.lean:14-60`):

1. **`IsFrobPacking`** (exact combinatorial structure):
   - Active places use odd Frobenius exponents `i σ`.
   - Collision-freedom: no active `t` hits `pr (i σ) σ` with odd `j < i σ`.
   - Capacity: `p ^ (i t) * y t + ∑_{σ : pr (i σ) σ = t} y σ ≤ n t`.
2. **Error factor `A_c(n) = ∏_{j=1}^c ((n - c) + j)` and `depthLossInt c n = A_c(n)^2`:**
   - `depthLossRoot_eq_prod`: `(n - c + 1).ascFactorial c = ∏ j ∈ Icc 1 c, ((n - c) + j)`.
   - `factorial_dvd_depthLossRoot`: `c! ∣ A_c(n)`.
   - `padicValNat_factorial_eq_div_add`: Legendre recursion `v_p(m!) = m / p + v_p((m / p)!)`.
   - `padicValNat_factorial_le_div_add_depthLoss`: for `ℓ = (n - c) / p ≤ c`,
     `v_p(n!) ≤ ℓ + v_p(A_c(n)^2)`.
3. **Explicit deterministic large-prime packing (`i σ = 1`, `y σ = min ((n σ - c) / p) (n (π σ))`):**
   - `largePrime_isFrobPacking`: proves capacity `p * y t + y (π⁻¹ t) ≤ n t` and collision-freedom
     for any bijection `π : Φ ≃ Φ` and `(n σ - c) / p ≤ c`.
   - `largePrime_val_sub_y_le`: `(v_p(n σ !) : ℝ) - (y σ : ℝ) ≤ (w σ / p - w (π σ))_+ + v_p(A_c(n σ)^2)`
     under `n σ - c ≤ w σ` and `w (π σ) ≤ n (π σ)`.
   - `largePrime_sum_le_inertBudget`: summing over `σ : Φ`, bounds `∑ (v_p(n σ !) - y σ)` by
     `∑_σ ∑'_{j≥0} (w σ / p^{2j+1} - w (π^{2j+1} σ))_+ + ∑_σ v_p(A_c(n σ)^2)`.

Zero `sorry`, zero extra axioms, zero external RH imports.
-/

set_option autoImplicit false
open scoped BigOperators Classical
open Finset

namespace GreenV11.B5.Packing

/-- Exact combinatorial analogue of `IsFrobPacking` (`DepthPairs.lean:14-16`), parameterized by
partner maps `pr : ℕ → Φ → Φ` (representing `σ ↦ (-p^j) σ`). -/
def IsFrobPacking {Φ : Type*} [Fintype Φ] (p : ℕ) (pr : ℕ → Φ → Φ)
    (n i y : Φ → ℕ) : Prop :=
  (∀ σ, y σ ≠ 0 → Odd (i σ)) ∧
  (∀ σ t, ∀ j < i σ, y σ ≠ 0 → y t ≠ 0 → Odd j → pr j t ≠ pr (i σ) σ) ∧
  (∀ t, p ^ i t * y t + ∑ σ ∈ Finset.univ.filter (fun σ => pr (i σ) σ = t), y σ ≤ n t)

/-- `A_c(n) = (n - c + 1).ascFactorial c = ∏_{j=1}^c ((n - c) + j)`. -/
def depthLossRoot (c n : ℕ) : ℕ :=
  (n - c + 1).ascFactorial c

/-- `depthLossInt c n = A_c(n)^2`, matching `Data.depthLossInt` (`DepthPairs.lean:29`). -/
def depthLossInt (c n : ℕ) : ℕ :=
  depthLossRoot c n ^ 2

theorem depthLossRoot_eq_prod (c n : ℕ) :
    depthLossRoot c n = ∏ j ∈ Finset.Icc 1 c, ((n - c) + j) := by
  unfold depthLossRoot
  generalize n - c = m
  induction c with
  | zero => simp
  | succ k ih =>
    rw [Nat.ascFactorial_succ, ih, Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1)]
    ring

theorem depthLossRoot_pos (c n : ℕ) : 0 < depthLossRoot c n := by
  unfold depthLossRoot
  exact Nat.ascFactorial_pos (n - c) c

theorem factorial_dvd_depthLossRoot (c n : ℕ) : c.factorial ∣ depthLossRoot c n := by
  refine ⟨((n - c) + c).choose c, ?_⟩
  unfold depthLossRoot
  apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (n - c))
  rw [Nat.factorial_mul_ascFactorial]
  have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left c (n - c))
  rw [Nat.add_sub_cancel] at hch
  linarith

theorem factorial_dvd_mul_depthLossRoot (c n : ℕ) :
    n.factorial ∣ (n - c).factorial * depthLossRoot c n := by
  by_cases hle : c ≤ n
  · have hmul : (n - c).factorial * depthLossRoot c n = n.factorial := by
      unfold depthLossRoot
      rw [Nat.factorial_mul_ascFactorial, Nat.sub_add_cancel hle]
    rw [hmul]
  · have hsub : n - c = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_le hle)
    rw [hsub, Nat.factorial_zero, one_mul]
    have h1 : n.factorial ∣ c.factorial := Nat.factorial_dvd_factorial (by omega)
    exact dvd_trans h1 (factorial_dvd_depthLossRoot c n)

/-- Exact Legendre recursion: `v_p(m!) = m / p + v_p((m / p)!)`. -/
theorem padicValNat_factorial_eq_div_add {p : ℕ} [Fact p.Prime] (m : ℕ) :
    padicValNat p m.factorial = m / p + padicValNat p (m / p).factorial := by
  have hp : p.Prime := Fact.out
  by_cases hlt : m < p
  · have hdiv : m / p = 0 := Nat.div_eq_of_lt hlt
    have hf : padicValNat p m.factorial = 0 :=
      padicValNat.eq_zero_of_not_dvd (mt hp.dvd_factorial.mp (not_le_of_gt hlt))
    rw [hf, hdiv, Nat.factorial_zero]
    simp
  · have hge : p ≤ m := Nat.le_of_not_lt hlt
    have h1 : padicValNat p m.factorial =
        ∑ i ∈ Finset.Ico 1 (Nat.log p m + 1), m / p ^ i :=
      padicValNat_factorial (p := p) (n := m) (b := Nat.log p m + 1) (Nat.lt_succ_self _)
    have h2 : padicValNat p (m / p).factorial =
        ∑ i ∈ Finset.Ico 1 (Nat.log p (m / p) + 1), (m / p) / p ^ i :=
      padicValNat_factorial (p := p) (n := m / p) (b := Nat.log p (m / p) + 1) (Nat.lt_succ_self _)
    have hlog : Nat.log p m = Nat.log p (m / p) + 1 := Nat.log_of_one_lt_of_le hp.one_lt hge
    rw [h1, h2, hlog]
    set k := Nat.log p (m / p) + 1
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

/-- Exact factorial loss bound (§12): if `(n - c) / p ≤ c`, then
`v_p(n!) ≤ (n - c) / p + v_p(A_c(n)^2)`. -/
theorem padicValNat_factorial_le_div_add_depthLoss {p : ℕ} [Fact p.Prime] {c n : ℕ}
    (hℓ : (n - c) / p ≤ c) :
    padicValNat p n.factorial ≤ (n - c) / p + padicValNat p (depthLossInt c n) := by
  have hle_dvd : ∀ {a b : ℕ}, b ≠ 0 → a ∣ b → padicValNat p a ≤ padicValNat p b := by
    intro a b hb hdvd
    obtain ⟨q, rfl⟩ := hdvd
    rw [padicValNat.mul (left_ne_zero_of_mul hb) (right_ne_zero_of_mul hb)]
    exact Nat.le_add_right _ _
  have hA_ne : depthLossRoot c n ≠ 0 := (depthLossRoot_pos c n).ne'
  have h1 : padicValNat p n.factorial ≤ padicValNat p (n - c).factorial + padicValNat p (depthLossRoot c n) := by
    have hd := factorial_dvd_mul_depthLossRoot c n
    have hmul_ne : (n - c).factorial * depthLossRoot c n ≠ 0 :=
      mul_ne_zero (Nat.factorial_ne_zero _) hA_ne
    calc padicValNat p n.factorial
        ≤ padicValNat p ((n - c).factorial * depthLossRoot c n) := hle_dvd hmul_ne hd
      _ = padicValNat p (n - c).factorial + padicValNat p (depthLossRoot c n) :=
          padicValNat.mul (Nat.factorial_ne_zero _) hA_ne
  have h2 : padicValNat p ((n - c) / p).factorial ≤ padicValNat p (depthLossRoot c n) :=
    hle_dvd hA_ne (dvd_trans (Nat.factorial_dvd_factorial hℓ) (factorial_dvd_depthLossRoot c n))
  have h3 : padicValNat p (depthLossInt c n) = 2 * padicValNat p (depthLossRoot c n) := by
    unfold depthLossInt
    rw [sq, padicValNat.mul hA_ne hA_ne, two_mul]
  rw [h3, padicValNat_factorial_eq_div_add (n - c)] at *
  omega

/-- Deterministic large-prime pairing multiplicity `y_σ = min(⌊(n_σ - c)/p⌋, n_{π(σ)})`. -/
def largePrimeY {Φ : Type*} (p c : ℕ) (π_eq : Φ ≃ Φ) (n : Φ → ℕ) (σ : Φ) : ℕ :=
  min ((n σ - c) / p) (n (π_eq σ))

/-- **Large-prime `IsFrobPacking` theorem (§§10–11):**
With `i σ = 1` and `y σ = min ((n σ - c) / p) (n (π_eq σ))`, if `(n σ - c) / p ≤ c` for all `σ`,
then `IsFrobPacking p (fun _ => π_eq) n (fun _ => 1) (largePrimeY p c π_eq n)` holds. -/
theorem largePrime_isFrobPacking {Φ : Type*} [Fintype Φ] (p c : ℕ) (π_eq : Φ ≃ Φ)
    (n : Φ → ℕ) (hℓ : ∀ σ, (n σ - c) / p ≤ c) :
    IsFrobPacking p (fun _ => π_eq) n (fun _ => 1) (largePrimeY p c π_eq n) := by
  refine ⟨fun _ _ => odd_one, fun _ _ j hj _ _ hodd => by rcases hodd with ⟨k, rfl⟩; dsimp only at hj; omega, fun t => ?_⟩
  have hflt : Finset.univ.filter (fun σ : Φ => π_eq σ = t) = {π_eq.symm t} := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h; rw [← h, Equiv.symm_apply_apply]
    · intro h; rw [h, Equiv.apply_symm_apply]
  rw [hflt, Finset.sum_singleton, pow_one]
  have hout : p * largePrimeY p c π_eq n t ≤ n t - c := by
    calc p * largePrimeY p c π_eq n t
        ≤ p * ((n t - c) / p) := Nat.mul_le_mul_left p (min_le_left _ _)
      _ ≤ n t - c := Nat.mul_div_le (n t - c) p
  have hin : largePrimeY p c π_eq n (π_eq.symm t) ≤ min c (n t) := by
    unfold largePrimeY
    rw [Equiv.apply_symm_apply]
    exact min_le_min (hℓ (π_eq.symm t)) le_rfl
  omega

/-- Per-place large-prime valuation bound (§13):
`v_p(n_σ!) - y_σ ≤ (w_σ / p - w_{π(σ)})_+ + v_p(A_c(n_σ)^2)`. -/
theorem largePrime_val_sub_y_le {Φ : Type*} {p c : ℕ} [Fact p.Prime] (π_eq : Φ ≃ Φ)
    {n : Φ → ℕ} {w : Φ → ℝ} (σ : Φ)
    (hℓ : (n σ - c) / p ≤ c)
    (hupper : ((n σ - c : ℕ) : ℝ) ≤ w σ)
    (hlower : w (π_eq σ) ≤ (n (π_eq σ) : ℝ)) :
    (padicValNat p (n σ).factorial : ℝ) - (largePrimeY p c π_eq n σ : ℝ) ≤
      max (w σ / (p : ℝ) - w (π_eq σ)) 0 + (padicValNat p (depthLossInt c (n σ)) : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have h1 : (padicValNat p (n σ).factorial : ℝ) ≤
      (((n σ - c) / p : ℕ) : ℝ) + (padicValNat p (depthLossInt c (n σ)) : ℝ) := by
    exact_mod_cast padicValNat_factorial_le_div_add_depthLoss (p := p) hℓ
  have hsub_le : (((n σ - c) / p : ℕ) : ℝ) - (largePrimeY p c π_eq n σ : ℝ) ≤
      max ((((n σ - c) / p : ℕ) : ℝ) - (n (π_eq σ) : ℝ)) 0 := by
    unfold largePrimeY
    by_cases hmin : (n σ - c) / p ≤ n (π_eq σ)
    · rw [min_eq_left hmin, sub_self]; exact le_max_right _ _
    · rw [min_eq_right (le_of_not_ge hmin)]; exact le_max_left _ _
  have hdiv_le : (((n σ - c) / p : ℕ) : ℝ) ≤ w σ / (p : ℝ) := by
    calc (((n σ - c) / p : ℕ) : ℝ)
        ≤ ((n σ - c : ℕ) : ℝ) / (p : ℝ) := Nat.cast_div_le
      _ ≤ w σ / (p : ℝ) := div_le_div_of_nonneg_right hupper hp_pos.le
  have hmax_le : max ((((n σ - c) / p : ℕ) : ℝ) - (n (π_eq σ) : ℝ)) 0 ≤
      max (w σ / (p : ℝ) - w (π_eq σ)) 0 :=
    max_le_max (by linarith) le_rfl
  linarith

/-- Global large-prime sum bound over all places `σ : Φ` (§13):
`∑_σ (v_p(n_σ!) - y_σ) ≤ ∑_σ (∑'_{j≥0} (w_σ / p^{2j+1} - w_{π^{2j+1}(σ)})_+) + ∑_σ v_p(A_c(n_σ)^2)`. -/
theorem largePrime_sum_le_inertBudget {Φ : Type*} [Fintype Φ] {p c : ℕ} [Fact p.Prime]
    (π_eq : Φ ≃ Φ) {n : Φ → ℕ} {w : Φ → ℝ} (hw : ∀ σ, 0 < w σ)
    (hℓ : ∀ σ, (n σ - c) / p ≤ c)
    (hupper : ∀ σ, ((n σ - c : ℕ) : ℝ) ≤ w σ)
    (hlower : ∀ σ, w (π_eq σ) ≤ (n (π_eq σ) : ℝ)) :
    ∑ σ : Φ, ((padicValNat p (n σ).factorial : ℝ) - (largePrimeY p c π_eq n σ : ℝ)) ≤
      (∑ σ : Φ, ∑' j : ℕ, max (w σ / (p : ℝ) ^ (2 * j + 1) - w ((π_eq ^ (2 * j + 1)) σ)) 0) +
      ∑ σ : Φ, (padicValNat p (depthLossInt c (n σ)) : ℝ) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun σ _ => ?_
  have hloc := largePrime_val_sub_y_le (p := p) π_eq σ (hℓ σ) (hupper σ) (hlower σ)
  have hsumm : Summable fun j : ℕ =>
      max (w σ / (p : ℝ) ^ (2 * j + 1) - w ((π_eq ^ (2 * j + 1)) σ)) 0 := by
    have : Nonempty Φ := ⟨σ⟩
    obtain ⟨τ₀, _, hmin⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
    let N : ℕ := ⌈w σ / w τ₀⌉₊ + 1
    refine summable_of_ne_finset_zero (s := Finset.range N) fun j hj => ?_
    rw [Finset.mem_range, not_lt] at hj
    have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
    have hpow_ge : (N : ℝ) ≤ ((p ^ (2 * j + 1) : ℕ) : ℝ) := by
      have : 2 * j + 1 < p ^ (2 * j + 1) := Nat.lt_pow_self hp1
      exact_mod_cast (by omega : N ≤ p ^ (2 * j + 1))
    have hgt : w σ / w τ₀ < ((p ^ (2 * j + 1) : ℕ) : ℝ) := by
      have hc' : w σ / w τ₀ ≤ (⌈w σ / w τ₀⌉₊ : ℝ) := Nat.le_ceil _
      dsimp only [N] at hpow_ge
      rw [Nat.cast_add, Nat.cast_one] at hpow_ge
      linarith
    have hm_pos : 0 < w τ₀ := hw τ₀
    have hpe_pos : (0 : ℝ) < ((p ^ (2 * j + 1) : ℕ) : ℝ) := lt_trans (div_pos (hw σ) hm_pos) hgt
    have h1 : w σ / ((p ^ (2 * j + 1) : ℕ) : ℝ) < w τ₀ :=
      (div_lt_iff₀ hpe_pos).mpr ((div_lt_iff₀ hm_pos).mp hgt |>.trans_eq (mul_comm _ _))
    rw [Nat.cast_pow] at h1
    have hlt : w σ / (p : ℝ) ^ (2 * j + 1) < w ((π_eq ^ (2 * j + 1)) σ) :=
      lt_of_lt_of_le h1 (hmin _ (Finset.mem_univ _))
    exact max_eq_right (by linarith)
  have hle_tsum : max (w σ / (p : ℝ) - w (π_eq σ)) 0 ≤
      ∑' j : ℕ, max (w σ / (p : ℝ) ^ (2 * j + 1) - w ((π_eq ^ (2 * j + 1)) σ)) 0 := by
    have hterm0 : max (w σ / (p : ℝ) ^ (2 * 0 + 1) - w ((π_eq ^ (2 * 0 + 1)) σ)) 0 =
        max (w σ / (p : ℝ) - w (π_eq σ)) 0 := by simp
    rw [← hterm0]
    exact hsumm.le_tsum 0 (fun _ _ => le_max_right _ _)
  linarith

end GreenV11.B5.Packing
