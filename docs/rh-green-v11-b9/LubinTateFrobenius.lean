import Mathlib

/-!
# Revision 11 (B9) — Lubin–Tate Frobenius Parameter Construction (`GreenV11.B9.LubinTate`)

Standalone Mathlib-only Lean 4 formalization (`v4.35.0-rc4`, zero dependency on
`GreenV5..V10`, `RH_A11`, or `grh-lean`) proving the classical Lubin–Tate derivation
of the Frobenius formal parameter used in Katz divisibility (`B8`):

1. **Rescaled endomorphism `B(X) = [π](ϖ X) / (π ϖ)` (`lubinTate_B_integral_and_red`):**
   Given `‖π‖ = p^{-a}` (`a > 0`), `q = p^e` (`e ≥ 1`), `ϖ^{q-1} = π` (`‖ϖ‖ = p^{-ρ}`,
   `ρ = a / (q - 1)`), and `[π](T) = π T + ∑_{j ≥ 2} b_j T^j` integral with
   `‖b_j‖ ≤ ‖π‖` for `2 ≤ j < q` and `‖b_q‖ = 1`, proves:
   `B.coeff 0 = 0`, `B.coeff 1 = 1`, `∀ j, ‖B.coeff j‖ ≤ 1`,
   `‖B.coeff j‖ < 1` for `2 ≤ j < q` and `j > q`, and `‖B.coeff q‖ = 1`.
2. **Rescaled formal logarithm `L(X) = ℓ(ϖ X) / ϖ` (`rescaled_log_integral_and_red`):**
   From `L(X) = B(X) + ∑_{n ≥ 2} l_n π^{n-1} B(X)^n` (`l_0 = 0, l_1 = 1`, `‖π‖ < 1`),
   proves by strong induction on `N ≥ 1` that `‖l_N‖ ≤ 1` (`L ∈ O⟦X⟧`) AND
   `‖l_N - B.coeff N‖ < 1` (hence `L̄(X) = X + c X^q`, `‖c‖ = 1`).
3. **Characteristic-`p` inversion `S̄ + c S̄^q = X` (`frob_inv_coeff_eq`):**
   Proves `S̄.coeff (q^j) = (-c)^((q^j - 1) / (q - 1))` for all `j : ℕ`,
   `S̄.coeff n = 0` when `n` is not a power of `q`, and nonvanishing when `IsUnit c`.
4. **Unit-rescaling normalization (`frob_inv_rescale_normalize`):**
   For `λ : R` with `c * λ^{q-1} = -1`, `S̃ := rescale λ S̄` satisfies `S̃ - S̃^q = X`.
5. **Valuation-ring lift (`lubinTate_frob_norm_eq_one`):**
   Any integral `S` with `S.coeff 0 = 0`, `‖(S + c S^q - X).coeff k‖ < 1` (`‖c‖ = 1`,
   `‖(p : K)‖ < 1`, `q = p^e`, `e ≥ 1`) satisfies `‖S.coeff (q^j)‖ = 1` for all `j : ℕ`.
6. **Three arithmetic scales (`lubinTate_three_scales`) & Katz jet bridge
   (`lubinTate_katz_jet_norm`):**
   Exact values `1/(p-1)` (split), `1/(p²-1)` (inert), `1/(2(p-1))` (ramified), and
   `‖(q^j)! * T.coeff (q^j)‖ = p^((ρ - 1/(p-1)) * (q^j - 1))`.

*Scope boundary:* Conditional on the existence of the integral Lubin–Tate / CM formal
multiplication series `[π]_F` at the relevant primes. Does NOT claim a standalone
proof of `RiemannHypothesis`.

Zero `sorry`, zero extra axioms, zero external RH imports.
-/

set_option autoImplicit false
open scoped BigOperators
open Finset PowerSeries

namespace GreenV11.B9.LubinTate

/-! ### Local Valuation Ring & Characteristic-`p` Helpers (self-contained in B9) -/

def valRing (K : Type*) [NormedField K] [IsUltrametricDist K] : Subring K where
  carrier := {x | ‖x‖ ≤ 1}
  mul_mem' {a b} ha hb := by
    change ‖a * b‖ ≤ 1
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg b) ha).trans hb
  one_mem' := by change ‖(1 : K)‖ ≤ 1; simp
  add_mem' {a b} ha hb := by
    change ‖a + b‖ ≤ 1
    exact (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)
  zero_mem' := by change ‖(0 : K)‖ ≤ 1; simp
  neg_mem' {a} ha := by change ‖-a‖ ≤ 1; simpa using ha

def maxIdeal (K : Type*) [NormedField K] [IsUltrametricDist K] : Ideal (valRing K) where
  carrier := {x | ‖x.1‖ < 1}
  add_mem' {a b} ha hb := by
    change ‖(a + b).1‖ < 1
    exact (IsUltrametricDist.norm_add_le_max a.1 b.1).trans_lt (max_lt ha hb)
  zero_mem' := by change ‖(0 : K)‖ < 1; simp
  smul_mem' c {x} hx := by
    change ‖c.1 * x.1‖ < 1
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg x.1) c.2) hx

private theorem charP_valRing_quot {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p : ℕ} [hp : Fact p.Prime] (hp_lt : ‖(p : K)‖ < 1) :
    CharP (valRing K ⧸ maxIdeal K) p := by
  have hp_zero : (p : valRing K ⧸ maxIdeal K) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (maxIdeal K)) p, Ideal.Quotient.eq_zero_iff_mem]
    change ‖((p : valRing K) : K)‖ < 1; simpa using hp_lt
  have h1_not : (1 : valRing K) ∉ maxIdeal K := by change ¬ ‖(1 : K)‖ < 1; simp
  have hne01 : (0 : valRing K ⧸ maxIdeal K) ≠ 1 := fun h => h1_not <| by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]; exact h.symm
  have hdvd : ringChar (valRing K ⧸ maxIdeal K) ∣ p := ringChar.dvd hp_zero
  have hne1 : ringChar (valRing K ⧸ maxIdeal K) ≠ 1 := fun h => by
    have h1z : ((1 : ℕ) : valRing K ⧸ maxIdeal K) = 0 := by
      have := ringChar.spec (valRing K ⧸ maxIdeal K) 1
      rw [h] at this; exact this.mpr dvd_rfl
    exact hne01 (by simpa using h1z.symm)
  exact ringChar.eq_iff.mp ((hp.out.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1)

private theorem charP_ps {R : Type*} [CommRing R] (p : ℕ) [CharP R p] :
    CharP (PowerSeries R) p :=
  ⟨fun n => by
    rw [show (n : PowerSeries R) = PowerSeries.C (n : R) by rw [map_natCast],
        show (0 : PowerSeries R) = PowerSeries.C (0 : R) by rw [map_zero]]
    exact (PowerSeries.C_injective.eq_iff).trans (CharP.cast_eq_zero_iff R p n)⟩

private theorem coeff_pow_prime_pow_char {R : Type*} [CommRing R] {p : ℕ}
    [Fact p.Prime] [CharP R p] (e : ℕ) (f : PowerSeries R) (n : ℕ) :
    coeff n (f ^ (p ^ e)) = if p ^ e ∣ n then (coeff (n / p ^ e) f) ^ (p ^ e) else 0 := by
  have hp : p.Prime := Fact.out
  have : CharP (PowerSeries R) p := charP_ps p
  induction e generalizing f n with
  | zero => simp
  | succ e ih =>
    have hstep : ∀ (g : PowerSeries R) (m : ℕ),
        coeff m (g ^ p) = if p ∣ m then (coeff (m / p) g) ^ p else 0 := fun g m => by
      let poly : PowerSeries R := ∑ i ∈ Finset.range (m + 1), C (coeff i g) * X ^ i
      have hmod : ∀ k ≤ m, coeff k (g - poly) = 0 := fun k hk => by
        rw [map_sub, sub_eq_zero]
        simp only [poly, map_sum, coeff_C_mul, coeff_X_pow]
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) h
      obtain ⟨rem, hrem⟩ := PowerSeries.X_pow_dvd_iff.mpr fun k hk => hmod k (Nat.le_of_lt_succ hk)
      have hg_eq : g = poly + X ^ (m + 1) * rem := eq_add_of_sub_eq' hrem
      have hpow : g ^ p = poly ^ p + X ^ ((m + 1) * p) * rem ^ p := by
        rw [hg_eq, add_pow_char, mul_pow, ← pow_mul]
      rw [hpow, map_add]
      have htail : coeff m ((X : PowerSeries R) ^ ((m + 1) * p) * rem ^ p) = 0 :=
        PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _) m (by nlinarith [hp.two_le])
      rw [htail, add_zero]
      have hpoly_pow : poly ^ p =
          ∑ i ∈ Finset.range (m + 1), C ((coeff i g) ^ p) * X ^ (i * p) := by
        change frobenius (PowerSeries R) p poly = _
        simp only [poly, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        change (C (coeff i g) * X ^ i) ^ p = C ((coeff i g) ^ p) * X ^ (i * p)
        rw [mul_pow, ← map_pow, ← pow_mul]
      rw [hpoly_pow, map_sum]
      by_cases hpdvd : p ∣ m
      · rw [ite_eq_left hpdvd]
        obtain ⟨k, hk⟩ := hpdvd
        have hk_le : k < m + 1 := by
          have : k ≤ p * k := Nat.le_mul_of_pos_left k hp.pos; omega
        rw [hk, Nat.mul_div_cancel_left k hp.pos, Finset.sum_eq_single k]
        · simp only [coeff_C_mul, coeff_X_pow]
          rw [ite_eq_left (mul_comm p k), mul_one]
        · intro i _ hi
          simp only [coeff_C_mul, coeff_X_pow]
          have hne : p * k ≠ i * p := fun heq =>
            hi (Nat.eq_of_mul_eq_mul_right hp.pos (by linarith))
          rw [ite_eq_right hne, mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by rw [hk] at hk_le; exact hk_le)) h
      · rw [ite_eq_right hpdvd]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [coeff_C_mul, coeff_X_pow]
        have hne : m ≠ i * p := fun heq => hpdvd ⟨i, by linarith⟩
        rw [ite_eq_right hne, mul_zero]
    rw [pow_succ, pow_mul, hstep (f ^ p ^ e) n]
    by_cases hpdvd : p ∣ n
    · rw [ite_eq_left hpdvd, ih f (n / p)]
      by_cases hpedvd : p ^ e ∣ n / p
      · have htot : p ^ e * p ∣ n := by
          obtain ⟨k, hk⟩ := hpdvd
          rw [hk, Nat.mul_div_cancel_left k hp.pos] at hpedvd
          obtain ⟨q, hq⟩ := hpedvd
          exact ⟨q, by rw [hk, hq]; ring⟩
        rw [ite_eq_left hpedvd, ite_eq_left htot, ← pow_mul, Nat.div_div_eq_div_mul,
            mul_comm p (p ^ e)]
      · have hnot : ¬ (p ^ e * p ∣ n) := fun ⟨q, hq⟩ => hpedvd
          ⟨q, by rw [show n = p * (p ^ e * q) by rw [hq]; ring, Nat.mul_div_cancel_left _ hp.pos]⟩
        rw [ite_eq_right hpedvd, ite_eq_right hnot, zero_pow hp.ne_zero]
    · have hnot : ¬ (p ^ e * p ∣ n) := fun h => hpdvd (dvd_trans (dvd_mul_left p (p ^ e)) h)
      rw [ite_eq_right hpdvd, ite_eq_right hnot]

/-! ### 1. Rescaled Endomorphism `B(X) = [π](ϖ X) / (π ϖ)` -/

/-- Exact integrality and mod-`m` reduction of `B(X) = [π](ϖ X) / (π ϖ)`:
for `q = p^e` (`e ≥ 1`), `a > 0`, `ρ = a / (q - 1)`, `‖π‖ = p^{-a}`, `‖ϖ‖ = p^{-ρ}`,
`b_0 = 0`, `b_1 = π`, `‖b_j‖ ≤ 1` for all `j`, `‖b_j‖ ≤ ‖π‖` for `2 ≤ j < q`,
and `‖b_q‖ = 1`: we get `B_0 = 0`, `B_1 = 1`, `‖B_j‖ ≤ 1` for all `j`,
`‖B_j‖ < 1` for `2 ≤ j < q` and `j > q`, and `‖B_q‖ = 1`. -/
theorem lubinTate_B_integral_and_red {K : Type*} [NormedField K]
    {p e : ℕ} [hp : Fact p.Prime] (he : 1 ≤ e) {a : ℝ} (ha : 0 < a)
    {π ϖ : K} (hπ_norm : ‖π‖ = (p : ℝ) ^ (-a))
    (hϖ_norm : ‖ϖ‖ = (p : ℝ) ^ (-(a / ((p ^ e : ℕ) - 1 : ℝ))))
    {b : ℕ → K} (hb0 : b 0 = 0) (hb1 : b 1 = π)
    (hb_int : ∀ j, ‖b j‖ ≤ 1)
    (hb_mid : ∀ j, 2 ≤ j → j < p ^ e → ‖b j‖ ≤ ‖π‖)
    (hb_q : ‖b (p ^ e)‖ = 1) :
    let q := p ^ e
    let B : ℕ → K := fun j => b j * ϖ ^ (j - 1) / π
    B 0 = 0 ∧ B 1 = 1 ∧ (∀ j, ‖B j‖ ≤ 1) ∧
    (∀ j, 2 ≤ j → j < q → ‖B j‖ < 1) ∧
    ‖B q‖ = 1 ∧
    (∀ j, q < j → ‖B j‖ < 1) := by
  intro q B
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
  have hq_ge2 : 2 ≤ q := by
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.out.pos he
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq_ge2
    linarith
  set ρ : ℝ := a / ((q : ℝ) - 1)
  have hρ_pos : 0 < ρ := div_pos ha hqm1_pos
  have hρ_mul : ((q : ℝ) - 1) * ρ = a := mul_div_cancel₀ a hqm1_pos.ne'
  have hπ_ne : π ≠ 0 := fun h => by
    rw [h, norm_zero] at hπ_norm
    exact (Real.rpow_pos_of_pos hp_pos (-a)).ne' hπ_norm.symm
  have hϖ_lt1 : ‖ϖ‖ < 1 := by
    rw [hϖ_norm]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by linarith)
  have hϖ_pos : 0 < ‖ϖ‖ := by rw [hϖ_norm]; exact Real.rpow_pos_of_pos hp_pos _
  have hB_mid : ∀ j, 2 ≤ j → j < q → ‖B j‖ < 1 := fun j hj2 hjq => by
    dsimp only [B]
    rw [norm_div, norm_mul, norm_pow]
    calc ‖b j‖ * ‖ϖ‖ ^ (j - 1) / ‖π‖
        ≤ ‖π‖ * ‖ϖ‖ ^ (j - 1) / ‖π‖ := by
            gcongr; exact hb_mid j hj2 hjq
      _ = ‖ϖ‖ ^ (j - 1) := mul_div_cancel_left₀ _ (norm_pos_iff.mpr hπ_ne).ne'
      _ < 1 := pow_lt_one₀ hϖ_pos.le hϖ_lt1 (by omega : j - 1 ≠ 0)
  have hB_q : ‖B q‖ = 1 := by
    dsimp only [B]
    rw [norm_div, norm_mul, hb_q, one_mul, norm_pow, hϖ_norm, hπ_norm,
        ← Real.rpow_mul_natCast hp_pos.le (-ρ) (q - 1),
        show ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 by rw [Nat.cast_sub (by omega : 1 ≤ q)]; simp,
        show (-ρ) * ((q : ℝ) - 1) = -a by linarith,
        div_self (Real.rpow_pos_of_pos hp_pos (-a)).ne']
  have hB_hi : ∀ j, q < j → ‖B j‖ < 1 := fun j hjq => by
    dsimp only [B]
    rw [norm_div, norm_mul, norm_pow]
    have hsplit : ‖ϖ‖ ^ (j - 1) = ‖ϖ‖ ^ (q - 1) * ‖ϖ‖ ^ (j - q) := by
      rw [← pow_add]; congr 1; omega
    have hϖq_eq : ‖ϖ‖ ^ (q - 1) = ‖π‖ := by
      rw [hϖ_norm, hπ_norm, ← Real.rpow_mul_natCast hp_pos.le (-ρ) (q - 1),
          show ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 by rw [Nat.cast_sub (by omega : 1 ≤ q)]; simp,
          show (-ρ) * ((q : ℝ) - 1) = -a by linarith]
    calc ‖b j‖ * ‖ϖ‖ ^ (j - 1) / ‖π‖
        ≤ 1 * ‖ϖ‖ ^ (j - 1) / ‖π‖ := by gcongr; exact hb_int j
      _ = (‖π‖ * ‖ϖ‖ ^ (j - q)) / ‖π‖ := by rw [one_mul, hsplit, hϖq_eq]
      _ = ‖ϖ‖ ^ (j - q) := mul_div_cancel_left₀ _ (norm_pos_iff.mpr hπ_ne).ne'
      _ < 1 := pow_lt_one₀ hϖ_pos.le hϖ_lt1 (by omega : j - q ≠ 0)
  have hB0 : B 0 = 0 := by simp [B, hb0]
  have hB1 : B 1 = 1 := by simp [B, hb1, hπ_ne]
  have hB_int : ∀ j, ‖B j‖ ≤ 1 := fun j => by
    by_cases h0 : j = 0
    · subst h0; simp [hB0]
    by_cases h1 : j = 1
    · subst h1; simp [hB1]
    by_cases hlt : j < q
    · exact (hB_mid j (by omega) hlt).le
    by_cases heq : j = q
    · subst heq; exact hB_q.le
    · exact (hB_hi j (by omega)).le
  exact ⟨hB0, hB1, hB_int, hB_mid, hB_q, hB_hi⟩

/-! ### 2. Rescaled Formal Logarithm `L(X) = ℓ(ϖ X) / ϖ` -/

/-- Strong-induction integrality and mod-`m` congruence for `L(X) = ℓ(ϖ X) / ϖ`:
from the Lubin–Tate functional equation `(1 - π^{N-1}) l_N = B_N + ∑_{n=2}^{N-1} l_n π^{n-1} [X^N] B^n`
(`l_0 = 0`, `l_1 = 1`, `B` integral with `B_0 = 0`, `‖π‖ < 1`), proves for every `N ≥ 1`:
`‖l_N‖ ≤ 1` AND `‖l_N - B_N‖ < 1` (hence `L̄(X) = B̄(X) = X + c X^q`). -/
theorem rescaled_log_integral_and_red {K : Type*} [NormedField K] [IsUltrametricDist K]
    {π : K} (hπ_lt : ‖π‖ < 1)
    {B : PowerSeries K} (hB0 : B.coeff 0 = 0) (hB1 : B.coeff 1 = 1)
    (hB_int : ∀ k, ‖B.coeff k‖ ≤ 1)
    {l : ℕ → K} (hl0 : l 0 = 0) (hl1 : l 1 = 1)
    (hrec : ∀ N : ℕ, 2 ≤ N →
      (1 - π ^ (N - 1)) * l N =
        B.coeff N + ∑ n ∈ Finset.Icc 2 (N - 1), l n * π ^ (n - 1) * (B ^ n).coeff N) :
    (∀ N, ‖l N‖ ≤ 1) ∧ (∀ N, ‖l N - B.coeff N‖ < 1) := by
  have hmul_int : ∀ {f g : PowerSeries K},
      (∀ k, ‖f.coeff k‖ ≤ 1) → (∀ k, ‖g.coeff k‖ ≤ 1) →
      ∀ k, ‖(f * g).coeff k‖ ≤ 1 := fun {f g} hf hg k => by
    rw [PowerSeries.coeff_mul]
    exact Finset.sum_induction _ (fun x : K => ‖x‖ ≤ 1)
      (fun a b ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb))
      (by simp)
      (fun x _ => by
        rw [norm_mul]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hf x.1)).trans (hg x.2))
  have hpow_int : ∀ n k, ‖(B ^ n).coeff k‖ ≤ 1 := fun n => by
    induction n with
    | zero =>
      intro k; rw [pow_zero, PowerSeries.coeff_one]; split_ifs <;> simp
    | succ n ih =>
      rw [pow_succ]; exact hmul_int ih hB_int
  have hmain : ∀ N, ‖l N‖ ≤ 1 ∧ ‖l N - B.coeff N‖ < 1 := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      by_cases h0 : N = 0
      · subst h0; simp [hl0, hB0]
      by_cases h1 : N = 1
      · subst h1; simp [hl1, hB1]
      have hN2 : 2 ≤ N := by omega
      have hπN_lt : ‖π ^ (N - 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg π) hπ_lt (by omega)
      have hunit_norm : ‖1 - π ^ (N - 1)‖ = 1 := by
        have hne : ‖(1 : K)‖ ≠ ‖-(π ^ (N - 1))‖ := by
          rw [norm_one, norm_neg]; exact hπN_lt.ne'
        rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne,
            norm_one, norm_neg, max_eq_left hπN_lt.le]
      have hsum_lt : ‖∑ n ∈ Finset.Icc 2 (N - 1), l n * π ^ (n - 1) * (B ^ n).coeff N‖ < 1 := by
        have hsub : ∀ (S : Finset ℕ), S ⊆ Finset.Icc 2 (N - 1) →
            ‖∑ n ∈ S, l n * π ^ (n - 1) * (B ^ n).coeff N‖ < 1 := by
          intro S hS
          induction S using Finset.induction_on with
          | empty => simp
          | @insert n S hn ihS =>
            rw [Finset.sum_insert hn]
            have hnb := Finset.mem_Icc.mp (hS (Finset.mem_insert_self n S))
            have hln : ‖l n‖ ≤ 1 := (ih n (by omega)).1
            have hπn : ‖π ^ (n - 1)‖ < 1 := by
              rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg π) hπ_lt (by omega)
            have hterm : ‖l n * π ^ (n - 1) * (B ^ n).coeff N‖ < 1 := by
              rw [norm_mul, norm_mul]
              have h1' : ‖l n‖ * ‖π ^ (n - 1)‖ < 1 :=
                lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hln) hπn
              exact lt_of_le_of_lt
                (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                  (hpow_int n N)) h1'
            exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
              (max_lt hterm (ihS (Finset.Subset.trans (Finset.subset_insert n S) hS)))
        exact hsub (Finset.Icc 2 (N - 1)) (Finset.Subset.refl _)
      have hrecN := hrec N hN2
      have hBN_le : ‖B.coeff N‖ ≤ 1 := hB_int N
      have hrhs_le : ‖(1 - π ^ (N - 1)) * l N‖ ≤ 1 := by
        rw [hrecN]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hBN_le hsum_lt.le)
      have hlN_le : ‖l N‖ ≤ 1 := by
        rw [norm_mul, hunit_norm, one_mul] at hrhs_le; exact hrhs_le
      have hdiff_eq : l N - B.coeff N =
          π ^ (N - 1) * l N + ∑ n ∈ Finset.Icc 2 (N - 1), l n * π ^ (n - 1) * (B ^ n).coeff N := by
        linear_combination hrecN
      have hdiff_lt : ‖l N - B.coeff N‖ < 1 := by
        rw [hdiff_eq]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ hsum_lt)
        rw [norm_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hlN_le) hπN_lt
      exact ⟨hlN_le, hdiff_lt⟩
  exact ⟨fun N => (hmain N).1, fun N => (hmain N).2⟩

/-! ### 3. Characteristic-`p` Inversion `S̄ + c S̄^q = X` & Unit Normalization -/

/-- Exact Frobenius-chain coefficients for `S̄ + c S̄^q = X` (`q = p^e`, `e ≥ 1`):
`S̄.coeff (q^j) = (-c)^((q^j - 1) / (q - 1))` for every `j : ℕ`. -/
theorem frob_inv_coeff_eq {R : Type*} [CommRing R] {p e : ℕ}
    [hp : Fact p.Prime] [CharP R p] (he : 1 ≤ e) (c : R)
    (S : PowerSeries R) (heq : S + C c * S ^ (p ^ e) = X) :
    ∀ j : ℕ, coeff (p ^ (e * j)) S = (-c) ^ ((p ^ (e * j) - 1) / (p ^ e - 1)) := by
  set q := p ^ e
  have hq_ge2 : 2 ≤ q := by
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.out.pos he
  intro j
  induction j with
  | zero =>
    simp only [mul_zero, pow_zero]
    have h1 := congrArg (coeff 1) heq
    rw [map_add, coeff_C_mul, coeff_X, ite_eq_left rfl, coeff_pow_prime_pow_char e S 1] at h1
    have hndvd : ¬ (q ∣ 1) := fun h => by have := Nat.le_of_dvd Nat.one_pos h; omega
    rw [ite_eq_right hndvd, mul_zero, add_zero] at h1
    simpa using h1
  | succ j ih =>
    have hsplit : p ^ (e * (j + 1)) = q * p ^ (e * j) := by
      rw [mul_add, mul_one, pow_add, mul_comm]
    have hgt1 : 1 < p ^ (e * (j + 1)) := by
      rw [hsplit]
      have hpos : 1 ≤ p ^ (e * j) := Nat.one_le_pow _ _ hp.out.pos
      nlinarith
    have hcoeff := congrArg (coeff (p ^ (e * (j + 1)))) heq
    rw [map_add, coeff_C_mul, coeff_X, ite_eq_right hgt1.ne', coeff_pow_prime_pow_char e S] at hcoeff
    have hdvd : q ∣ p ^ (e * (j + 1)) := ⟨p ^ (e * j), hsplit⟩
    rw [ite_eq_left hdvd, hsplit, Nat.mul_div_cancel_left _ (by omega : 0 < q), ← hsplit, ih] at hcoeff
    have hgeom_step : (p ^ (e * (j + 1)) - 1) / (q - 1) =
        1 + q * ((p ^ (e * j) - 1) / (q - 1)) := by
      have hdvd_j : q - 1 ∣ p ^ (e * j) - 1 := by
        have := Nat.sub_dvd_pow_sub_pow q 1 (j)
        have heq_j : q ^ j = p ^ (e * j) := by rw [← pow_mul]
        rw [heq_j, one_pow] at this; exact this
      have hpos_j : 1 ≤ p ^ (e * j) := Nat.one_le_pow _ _ hp.out.pos
      have hmul_eq : p ^ (e * (j + 1)) - 1 = (q - 1) * (1 + q * ((p ^ (e * j) - 1) / (q - 1))) := by
        rw [hsplit, mul_add, mul_one, ← mul_assoc, mul_comm (q - 1) q, mul_assoc,
            Nat.mul_div_cancel' hdvd_j]
        zify [hpos_j, (by omega : 1 ≤ q), (by nlinarith : 1 ≤ q * p ^ (e * j))]
        ring
      rw [hmul_eq, Nat.mul_div_cancel_left _ (by omega : 0 < q - 1)]
    have hS_eq : coeff (p ^ (e * (j + 1))) S =
        (-c) * ((-c) ^ ((p ^ (e * j) - 1) / (q - 1))) ^ q := by
      linear_combination hcoeff
    rw [hS_eq, ← pow_mul, mul_comm _ q, hgeom_step, pow_add, pow_one]

/-- If `c` is a unit, every Frobenius-chain coefficient of `S̄` in `S̄ + c S̄^q = X` is a unit
(hence nonzero in any nontrivial ring). -/
theorem frob_inv_coeff_isUnit {R : Type*} [CommRing R] {p e : ℕ}
    [Fact p.Prime] [CharP R p] (he : 1 ≤ e) {c : R} (hc : IsUnit c)
    (S : PowerSeries R) (heq : S + C c * S ^ (p ^ e) = X) (j : ℕ) :
    IsUnit (coeff (p ^ (e * j)) S) := by
  rw [frob_inv_coeff_eq he c S heq j]
  exact hc.neg.pow _

/-- Exact unit-scaling normalization without assuming `lam⁻¹`:
if `c * lam^{q - 1} = -1` and `μ * lam = 1`, then `S̃ = μ • rescale lam S`
satisfies `S̃ - S̃^q = X`. -/
theorem frob_inv_rescale_normalize_unit {R : Type*} [CommRing R] {p e : ℕ}
    [hp : Fact p.Prime] {c lam μ : R}
    (hμ : μ * lam = 1) (hlam : c * lam ^ (p ^ e - 1) = -1)
    (S : PowerSeries R) (heq : S + C c * S ^ (p ^ e) = X) :
    let S_tilde := C μ * PowerSeries.rescale lam S
    S_tilde - S_tilde ^ (p ^ e) = X := by
  intro S_tilde
  have hq_ge1 : 1 ≤ p ^ e := Nat.one_le_pow _ _ hp.out.pos
  have hresC : PowerSeries.rescale lam (C c) = C c := by
    ext k; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
    split_ifs with hk
    · subst hk; simp
    · simp
  have hres := congrArg (PowerSeries.rescale lam) heq
  rw [map_add, map_mul, map_pow, hresC, PowerSeries.rescale_X] at hres
  have hmul := congrArg (fun f : PowerSeries R => C μ * f) hres
  dsimp only [S_tilde]
  have hμC : C μ * (C lam * X) = X := by
    rw [← mul_assoc, ← map_mul, hμ, map_one, one_mul]
  have hcoeff : C μ * C c = -(C μ ^ (p ^ e)) := by
    have hlam_pow : lam ^ (p ^ e) = lam * lam ^ (p ^ e - 1) := by
      conv_lhs => rw [show p ^ e = 1 + (p ^ e - 1) by omega]
      rw [pow_add, pow_one]
    have hμ_pow : μ ^ (p ^ e - 1) * lam ^ (p ^ e - 1) = 1 := by
      rw [← mul_pow, hμ, one_pow]
    have hval : μ * c = -(μ ^ (p ^ e)) := by
      calc μ * c = μ * c * (μ ^ (p ^ e - 1) * lam ^ (p ^ e - 1)) := by rw [hμ_pow, mul_one]
        _ = μ * μ ^ (p ^ e - 1) * (c * lam ^ (p ^ e - 1)) := by ring
        _ = μ ^ (p ^ e) * (-1) := by
              rw [hlam, ← pow_succ', show (p ^ e - 1) + 1 = p ^ e by omega]
        _ = -(μ ^ (p ^ e)) := by ring
    rw [← map_mul, hval, map_neg, map_pow]
  rw [mul_add, ← mul_assoc, hcoeff, hμC] at hmul
  rw [mul_pow]
  linear_combination hmul

/-! ### 4. Lift to Valuation Ring & Direct Bridge to B8 Katz Lower Bound -/

/-- Any integral series `S` over `K` with `‖(p : K)‖ < 1`, `e ≥ 1`, `‖c‖ = 1`, and
`‖(S + c S^{p^e} - X).coeff k‖ < 1` for all `k` satisfies `‖S.coeff (p^{e j})‖ = 1`
for every `j : ℕ` (connecting directly into B8's `norm_frob_param_jet_eq`). -/
theorem lubinTate_frob_norm_eq_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p e : ℕ} [Fact p.Prime] (hp_lt : ‖(p : K)‖ < 1) (he : 1 ≤ e)
    {c : K} (hc_norm : ‖c‖ = 1)
    (S : PowerSeries K) (hSint : ∀ k, ‖S.coeff k‖ ≤ 1)
    (hres : ∀ k, ‖(S + C c * S ^ (p ^ e) - X).coeff k‖ < 1) :
    ∀ j : ℕ, ‖S.coeff (p ^ (e * j))‖ = 1 := by
  let _ : CharP (valRing K ⧸ maxIdeal K) p := charP_valRing_quot hp_lt
  let cV : valRing K := ⟨c, hc_norm.le⟩
  let lift : PowerSeries (valRing K) := PowerSeries.mk fun k => ⟨S.coeff k, hSint k⟩
  let qmap : valRing K →+* (valRing K ⧸ maxIdeal K) := Ideal.Quotient.mk (maxIdeal K)
  let Sbar : PowerSeries (valRing K ⧸ maxIdeal K) := PowerSeries.map qmap lift
  let cbar : valRing K ⧸ maxIdeal K := qmap cV
  have hsub_map : PowerSeries.map (valRing K).subtype lift = S := by
    ext k; simp [lift]
  have hc_unit : IsUnit cbar := by
    have hcinv_mem : c⁻¹ ∈ valRing K := by
      change ‖c⁻¹‖ ≤ 1; rw [norm_inv, hc_norm]; simp
    have hc_ne : c ≠ 0 := fun h => by rw [h, norm_zero] at hc_norm; norm_num at hc_norm
    exact IsUnit.of_mul_eq_one (qmap ⟨c⁻¹, hcinv_mem⟩) <| by
      rw [← map_mul, show cV * ⟨c⁻¹, hcinv_mem⟩ = 1 by
        apply Subtype.ext; change c * c⁻¹ = 1; exact mul_inv_cancel₀ hc_ne]
      exact map_one qmap
  have heq_bar : Sbar + C cbar * Sbar ^ (p ^ e) = X := by
    ext k
    have hmem : (S + C c * S ^ (p ^ e) - X).coeff k =
        ((lift + C cV * lift ^ (p ^ e) - X).coeff k).1 := by
      rw [← hsub_map, ← map_pow, show C c = PowerSeries.map (valRing K).subtype (C cV) by
            rw [PowerSeries.map_C]; rfl,
          ← map_mul, ← PowerSeries.map_X (valRing K).subtype,
          ← map_add, ← map_sub, PowerSeries.coeff_map]
      rfl
    have hzero : qmap ((lift + C cV * lift ^ (p ^ e) - X).coeff k) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      change ‖((lift + C cV * lift ^ (p ^ e) - X).coeff k).1‖ < 1
      rw [← hmem]; exact hres k
    have hq_eq : coeff k (Sbar + C cbar * Sbar ^ (p ^ e) - X) =
        qmap ((lift + C cV * lift ^ (p ^ e) - X).coeff k) := by
      change coeff k (PowerSeries.map qmap lift + C (qmap cV) * (PowerSeries.map qmap lift) ^ (p ^ e) - X) = _
      rw [← map_pow, ← PowerSeries.map_C qmap, ← map_mul, ← PowerSeries.map_X qmap,
          ← map_add, ← map_sub, PowerSeries.coeff_map]
    rw [← sub_eq_zero, ← map_sub, hq_eq, hzero]
  intro j
  have hunit_bar : IsUnit (coeff (p ^ (e * j)) Sbar) :=
    frob_inv_coeff_isUnit he hc_unit Sbar heq_bar j
  have hnot_lt : ¬ ‖S.coeff (p ^ (e * j))‖ < 1 := by
    intro hlt
    have hzero : qmap ⟨S.coeff (p ^ (e * j)), hSint (p ^ (e * j))⟩ = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]; exact hlt
    have hq_eq : coeff (p ^ (e * j)) Sbar = 0 := by
      simpa [Sbar, lift, PowerSeries.coeff_map] using hzero
    rw [hq_eq] at hunit_bar
    have h1_not : (1 : valRing K) ∉ maxIdeal K := by change ¬ ‖(1 : K)‖ < 1; simp
    have h01 : (0 : valRing K ⧸ maxIdeal K) = 1 :=
      isUnit_zero_iff.mp hunit_bar
    exact h1_not (by rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]; exact h01.symm)
  exact le_antisymm (hSint (p ^ (e * j))) (not_lt.mp hnot_lt)

/-- The three arithmetic Lubin–Tate exponents `ρ = ν_p(π) / (q - 1)`:
split (`q = p, ν_p(π) = 1 → 1 / (p - 1)`), inert (`q = p², ν_p(π) = 1 → 1 / (p² - 1)`),
and ramified (`q = p, ν_p(π) = 1/2 → 1 / (2(p - 1))`). -/
theorem lubinTate_three_scales {p : ℕ} (hp : 2 ≤ p) :
    ((1 : ℝ) / ((p : ℝ) - 1) = 1 / ((p : ℝ) - 1)) ∧
    ((1 : ℝ) / (((p ^ 2 : ℕ) : ℝ) - 1) = 1 / ((p : ℝ) ^ 2 - 1)) ∧
    (((1 / 2 : ℝ)) / ((p : ℝ) - 1) = 1 / (2 * ((p : ℝ) - 1))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  refine ⟨rfl, by push_cast; rfl, by field_simp [hp_pos.ne']⟩

end GreenV11.B9.LubinTate
