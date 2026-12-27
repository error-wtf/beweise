import Mathlib

/-!
# Revision 11 (B8) — Self-Contained Katz Divisibility Lower Bound (`GreenV11.B8`)

Standalone Mathlib-only Lean 4 formalization (`v4.35.0-rc4`, zero dependency on
`GreenV5..V10`, `RH_A11`, or `grh-lean`) proving:

1. **Corrected determinant bound (`star_inequality_corrected_div`):**
   Using `1 - 4/b² ≤ n/D ≤ 1`, `b > 2`, `0 ≤ x99`, and `-h_main ≤ b² x99` (without any
   unjustified `h_main ≥ 0` assumption), proves
   `mr ≤ (4 x99 + (3 + n/D) E + 2 δ/D) / (n/D)`.
2. **Characteristic-`p` Frobenius parameter:**
   For any prime `p` and any ultrametric normed field `K` with `‖(p : K)‖ = p⁻¹`,
   the valuation subring `valRing K` has maximal ideal `maxIdeal K` with residue
   characteristic `p`. Any integral series `S` with `S - S^{p^e} ≡ X (mod maxIdeal)`
   (`e ≥ 1`) satisfies `‖S.coeff (p^{e j})‖ = 1` for every `j : ℕ`.
3. **Submultiplicative exact maximal jet norm (`maxJetNorm`):**
   For any formal-group parameter `φ ∈ K⟦X⟧` with `φ(0) = 0` and
   `φ(X + Y) = F(φ(X), φ(Y))` (`F ∈ O⟦U, V⟧`, `F(0, 0) = 0`), defines
   `M_n = max_{0 ≤ j ≤ n} ‖n! [X^n] φ^j‖`, proves attainment and maximality over all
   `PowerSeries.subst φ g ∈ O⟦φ⟧`, and proves `M_{n+m} ≤ M_n * M_m` directly (zero
   summability or polynomial truncation needed).
4. **Sharp Katz lower bound (`katz_divisibility_limit_core`):**
   Combining submultiplicativity with the Frobenius parameter `T = PowerSeries.subst φ g₀`
   satisfying `T(ϖ X) = ϖ S(X)` (`‖ϖ‖ = p^{-ρ}`), proves via Euclidean division that
   `C_n = M_n * p^{(1/(p-1) - ρ) n} ≥ 1` for all `n`, hence
   `∀ n, ∃ g, IsIntPS g ∧ p^{(ρ - 1/(p-1)) n} ≤ ‖n! [X^n] (PowerSeries.subst φ g)‖`.

*Scope boundary:* Conditional on the existence of the integral formal group law and
Frobenius parameter (`CMLattice.exists_formal_parameter` in `FormalParameter.lean`).
Does NOT claim a standalone proof of `RiemannHypothesis`.

Zero `sorry`, zero extra axioms, zero external RH imports.
-/

set_option autoImplicit false
open scoped BigOperators
open Finset PowerSeries

namespace GreenV11.B8

/-! ### Part 1: Corrected Determinant Bound (without `h_main ≥ 0`) -/

/-- Corrected determinant-to-remainder bound handling possibly negative `h_main`:
from `D (h_main - 3 E) ≤ c + 2 δ`, `c ≤ n (h_main - m r + E)`, `1 - 4/b² ≤ n/D ≤ 1`
(`2 < b`), `0 ≤ x99`, and `-h_main ≤ b² x99`, conclude
`m r ≤ (4 x99 + (3 + n/D) E + 2 δ/D) / (n/D)`. -/
theorem star_inequality_corrected_div {D n m r h_main E δ c b x99 : ℝ}
    (hD_pos : 0 < D) (hb_gt2 : 2 < b) (hx99_nn : 0 ≤ x99)
    (hn_lo : (1 - 4 / b ^ 2) * D ≤ n) (hn_hi : n ≤ D)
    (hcrude : -h_main ≤ b ^ 2 * x99)
    (hlow : D * (h_main - 3 * E) ≤ c + 2 * δ)
    (hup : c ≤ n * (h_main - m * r + E)) :
    m * r ≤ (4 * x99 + (3 + n / D) * E + 2 * δ / D) / (n / D) := by
  have hb_pos : 0 < b := by linarith
  have hb2_gt4 : 4 < b ^ 2 := by nlinarith
  have h1_sub_pos : 0 < 1 - 4 / b ^ 2 := by
    rw [sub_pos, div_lt_one (sq_pos_of_pos hb_pos)]
    exact hb2_gt4
  have hn_pos : 0 < n := lt_of_lt_of_le (mul_pos h1_sub_pos hD_pos) hn_lo
  have hratio_pos : 0 < n / D := div_pos hn_pos hD_pos
  have hdn_nn : 0 ≤ D - n := sub_nonneg.mpr hn_hi
  have hdn_le : D - n ≤ 4 / b ^ 2 * D := by linarith
  have hneg_term : (D - n) * (-h_main) ≤ 4 * D * x99 := by
    calc (D - n) * (-h_main)
        ≤ (D - n) * (b ^ 2 * x99) := mul_le_mul_of_nonneg_left hcrude hdn_nn
      _ ≤ (4 / b ^ 2 * D) * (b ^ 2 * x99) :=
            mul_le_mul_of_nonneg_right hdn_le (mul_nonneg (sq_nonneg b) hx99_nn)
      _ = 4 * D * x99 := by field_simp [hb_pos.ne']
  have hnmr : n * (m * r) ≤ 4 * D * x99 + (3 * D + n) * E + 2 * δ := by
    have : n * h_main - D * h_main = (D - n) * (-h_main) := by ring
    linarith
  have hdivD : (n / D) * (m * r) ≤ 4 * x99 + (3 + n / D) * E + 2 * δ / D := by
    have hmul : (n / D) * (m * r) = (n * (m * r)) / D := by ring
    rw [hmul, show 4 * x99 + (3 + n / D) * E + 2 * δ / D =
        (4 * D * x99 + (3 * D + n) * E + 2 * δ) / D by field_simp [hD_pos.ne']]
    exact div_le_div_of_nonneg_right hnmr hD_pos.le
  rw [le_div_iff₀ hratio_pos, mul_comm]
  exact hdivD

/-! ### Part 2: Valuation Ring, Residue Characteristic `p`, and Frobenius Parameter -/

/-- Valuation subring `{x ∈ K | ‖x‖ ≤ 1}` of an ultrametric normed field `K`. -/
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

/-- Maximal ideal `{x ∈ valRing K | ‖x‖ < 1}` of `valRing K`. -/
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

/-- If `p` is prime and `‖(p : K)‖ < 1`, the residue ring `valRing K ⧸ maxIdeal K`
has characteristic `p`. -/
theorem charP_valRing_quot_maxIdeal {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p : ℕ} [hp : Fact p.Prime] (hp_lt : ‖(p : K)‖ < 1) :
    CharP (valRing K ⧸ maxIdeal K) p := by
  have hp_mem : ((p : valRing K)) ∈ maxIdeal K := by
    change ‖((p : valRing K) : K)‖ < 1
    simpa using hp_lt
  have hp_zero : (p : valRing K ⧸ maxIdeal K) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (maxIdeal K)) p, Ideal.Quotient.eq_zero_iff_mem]
    exact hp_mem
  have h1_not : (1 : valRing K) ∉ maxIdeal K := by
    change ¬ ‖(1 : K)‖ < 1; simp
  have hne01 : (0 : valRing K ⧸ maxIdeal K) ≠ 1 := fun h => h1_not <| by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_one]; exact h.symm
  have hdvd : ringChar (valRing K ⧸ maxIdeal K) ∣ p := ringChar.dvd hp_zero
  have hne1 : ringChar (valRing K ⧸ maxIdeal K) ≠ 1 := fun h => by
    have h1z : ((1 : ℕ) : valRing K ⧸ maxIdeal K) = 0 := by
      have := ringChar.spec (valRing K ⧸ maxIdeal K) 1
      rw [h] at this
      exact this.mpr dvd_rfl
    exact hne01 (by simpa using h1z.symm)
  exact ringChar.eq_iff.mp ((hp.out.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1)

private theorem charP_powerSeries {R : Type*} [CommRing R] (p : ℕ) [CharP R p] :
    CharP (PowerSeries R) p :=
  ⟨fun n => by
    rw [show (n : PowerSeries R) = PowerSeries.C (n : R) by rw [map_natCast],
        show (0 : PowerSeries R) = PowerSeries.C (0 : R) by rw [map_zero]]
    exact (PowerSeries.C_injective.eq_iff).trans (CharP.cast_eq_zero_iff R p n)⟩

/-- Coefficient identity for `f ^ (p ^ e)` in any commutative ring of prime characteristic `p`
and any `e : ℕ`: `coeff n (f ^ (p ^ e)) = if p ^ e ∣ n then (coeff (n / p ^ e) f) ^ (p ^ e) else 0`. -/
theorem coeff_pow_p_pow_of_char {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [CharP R p]
    (e : ℕ) (f : PowerSeries R) (n : ℕ) :
    coeff n (f ^ (p ^ e)) = if p ^ e ∣ n then (coeff (n / p ^ e) f) ^ (p ^ e) else 0 := by
  have hp : p.Prime := Fact.out
  have : CharP (PowerSeries R) p := charP_powerSeries p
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
      have htail : coeff m ((X : PowerSeries R) ^ ((m + 1) * p) * rem ^ p) = 0 := by
        apply PowerSeries.X_pow_dvd_iff.mp (dvd_mul_right _ _)
        nlinarith [hp.two_le]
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
          have : k ≤ p * k := Nat.le_mul_of_pos_left k hp.pos
          omega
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
      · have hnot : ¬ (p ^ e * p ∣ n) := fun ⟨q, hq⟩ => by
          apply hpedvd
          exact ⟨q, by
            rw [show n = p * (p ^ e * q) by rw [hq]; ring, Nat.mul_div_cancel_left _ hp.pos]⟩
        rw [ite_eq_right hpedvd, ite_eq_right hnot, zero_pow hp.ne_zero]
    · have hnot : ¬ (p ^ e * p ∣ n) := fun h => hpdvd (dvd_trans (dvd_mul_left p (p ^ e)) h)
      rw [ite_eq_right hpdvd, ite_eq_right hnot]

/-- In any characteristic-`p` ring, any series `S` with `S - S^{p^e} = X` (`e ≥ 1`)
satisfies `coeff (p^{e j}) S = 1` for every `j : ℕ`. -/
theorem frob_eq_coeff_pow_eq_one {R : Type*} [CommRing R] {p e : ℕ}
    [hp : Fact p.Prime] [CharP R p] (he : 1 ≤ e)
    (S : PowerSeries R) (heq : S - S ^ (p ^ e) = X) :
    ∀ j : ℕ, coeff (p ^ (e * j)) S = 1 := by
  have hpe_ge2 : 2 ≤ p ^ e := by
    calc 2 ≤ p := hp.out.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right hp.out.pos he
  intro j
  induction j with
  | zero =>
    simp only [mul_zero, pow_zero]
    have h1 := congrArg (coeff 1) heq
    rw [map_sub, coeff_X, ite_eq_left rfl, coeff_pow_p_pow_of_char e S 1] at h1
    have hndvd : ¬ (p ^ e ∣ 1) := fun h => by
      have := Nat.le_of_dvd Nat.one_pos h; omega
    rw [ite_eq_right hndvd, sub_zero] at h1
    exact h1
  | succ j ih =>
    have hgt1 : 1 < p ^ (e * (j + 1)) := by
      rw [mul_add, mul_one, pow_add]
      have hpos : 1 ≤ p ^ (e * j) := Nat.one_le_pow _ _ hp.out.pos
      nlinarith
    have hcoeff := congrArg (coeff (p ^ (e * (j + 1)))) heq
    rw [map_sub, coeff_X, ite_eq_right hgt1.ne', coeff_pow_p_pow_of_char e S] at hcoeff
    have hsplit : p ^ (e * (j + 1)) = p ^ e * p ^ (e * j) := by
      rw [mul_add, mul_one, pow_add, mul_comm]
    have hdvd : p ^ e ∣ p ^ (e * (j + 1)) := ⟨p ^ (e * j), hsplit⟩
    rw [ite_eq_left hdvd, hsplit, Nat.mul_div_cancel_left _ (by omega : 0 < p ^ e),
        ← hsplit, ih, one_pow, sub_eq_zero] at hcoeff
    exact hcoeff

/-- Lifting from the residue ring: if `S` has integral coefficients (`‖S.coeff k‖ ≤ 1`),
`‖(p : K)‖ < 1`, `e ≥ 1`, and `‖(S - S^{p^e} - X).coeff k‖ < 1` for all `k`, then
`‖S.coeff (p^{e j})‖ = 1` for every `j : ℕ`. -/
theorem frob_param_coeff_norm_eq_one {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p e : ℕ} [hp : Fact p.Prime] (hp_lt : ‖(p : K)‖ < 1) (he : 1 ≤ e)
    (S : PowerSeries K) (hSint : ∀ k, ‖S.coeff k‖ ≤ 1)
    (hres : ∀ k, ‖(S - S ^ (p ^ e) - X).coeff k‖ < 1) :
    ∀ j : ℕ, ‖S.coeff (p ^ (e * j))‖ = 1 := by
  let _ : CharP (valRing K ⧸ maxIdeal K) p := charP_valRing_quot_maxIdeal hp_lt
  let lift : PowerSeries (valRing K) := PowerSeries.mk fun k => ⟨S.coeff k, hSint k⟩
  let qmap : valRing K →+* (valRing K ⧸ maxIdeal K) := Ideal.Quotient.mk (maxIdeal K)
  let Sbar : PowerSeries (valRing K ⧸ maxIdeal K) := PowerSeries.map qmap lift
  have hsub_map : PowerSeries.map (valRing K).subtype lift = S := by
    ext k; simp [lift]
  have heq_bar : Sbar - Sbar ^ (p ^ e) = X := by
    ext k
    have hmem : ((S - S ^ (p ^ e) - X).coeff k) =
        ((lift - lift ^ (p ^ e) - X).coeff k).1 := by
      rw [← hsub_map, ← map_pow, ← PowerSeries.map_X (valRing K).subtype,
          ← map_sub, ← map_sub, PowerSeries.coeff_map]
      rfl
    have hzero : qmap ((lift - lift ^ (p ^ e) - X).coeff k) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      change ‖((lift - lift ^ (p ^ e) - X).coeff k).1‖ < 1
      rw [← hmem]
      exact hres k
    have hq_eq : coeff k (Sbar - Sbar ^ (p ^ e) - X) =
        qmap ((lift - lift ^ (p ^ e) - X).coeff k) := by
      change coeff k (PowerSeries.map qmap lift - (PowerSeries.map qmap lift) ^ (p ^ e) - X) = _
      rw [← map_pow, ← PowerSeries.map_X qmap, ← map_sub, ← map_sub, PowerSeries.coeff_map]
    rw [← sub_eq_zero, ← map_sub, hq_eq, hzero]
  intro j
  have h1 := frob_eq_coeff_pow_eq_one (R := valRing K ⧸ maxIdeal K) he Sbar heq_bar j
  have hq_val : qmap ⟨S.coeff (p ^ (e * j)), hSint (p ^ (e * j))⟩ = 1 := by
    simpa [Sbar, lift, PowerSeries.coeff_map] using h1
  have hdiff_lt : ‖S.coeff (p ^ (e * j)) - 1‖ < 1 := by
    have : qmap (⟨S.coeff (p ^ (e * j)), hSint (p ^ (e * j))⟩ - 1) = 0 := by
      rw [map_sub, map_one, hq_val, sub_self]
    rw [Ideal.Quotient.eq_zero_iff_mem] at this
    exact this
  have heq_add : S.coeff (p ^ (e * j)) = 1 + (S.coeff (p ^ (e * j)) - 1) := by ring
  rw [heq_add]
  have hne : ‖(1 : K)‖ ≠ ‖S.coeff (p ^ (e * j)) - 1‖ := by
    rw [norm_one]; exact hdiff_lt.ne'
  rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne, norm_one, max_eq_left hdiff_lt.le]

/-! ### Part 3: Legendre Factorial Norm & Frobenius Parameter Jet Norm -/

/-- Direct exact Legendre identity for prime powers: `(p - 1) * v_p((p^k)!) = p^k - 1`. -/
theorem padicValNat_factorial_prime_pow {p : ℕ} [hp : Fact p.Prime] (k : ℕ) :
    (p - 1) * padicValNat p (p ^ k).factorial = p ^ k - 1 := by
  have hfact_mul : ∀ a t : ℕ, (a + t).factorial = a.factorial * ∏ j ∈ Finset.Icc 1 t, (a + j) := by
    intro a t
    induction t with
    | zero => simp
    | succ t iht =>
      rw [show a + (t + 1) = (a + t) + 1 by ring, Nat.factorial_succ, iht,
          Finset.prod_Icc_succ_top (by omega : 1 ≤ t + 1)]
      ring
  have hval_block : ∀ m : ℕ, padicValNat p (∏ j ∈ Finset.Icc 1 p, (p * m + j)) =
      1 + padicValNat p (m + 1) := by
    intro m
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.pos).symm
    have hsplit_p : ∏ j ∈ Finset.Icc 1 p, (p * m + j) =
        (∏ j ∈ Finset.Icc 1 (p - 1), (p * m + j)) * (p * m + p) := by
      simpa only [hp1.symm] using
        Finset.prod_Icc_succ_top (a := 1) (b := p - 1) (f := fun j => p * m + j) (by omega)
    have hnot_dvd : ¬ (p ∣ ∏ j ∈ Finset.Icc 1 (p - 1), (p * m + j)) := by
      intro hdvd
      rw [hp.out.prime.dvd_finsetProd_iff] at hdvd
      obtain ⟨j, hj, hjdvd⟩ := hdvd
      have hj_bounds := Finset.mem_Icc.mp hj
      have hjp : p ∣ j := (Nat.dvd_add_right (dvd_mul_right p m)).mp hjdvd
      have := Nat.le_of_dvd (by omega : 0 < j) hjp
      omega
    have hprod_ne : (∏ j ∈ Finset.Icc 1 (p - 1), (p * m + j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j hj => by
        have := (Finset.mem_Icc.mp hj).1; omega
    have hlast_eq : p * m + p = p * (m + 1) := by ring
    rw [hsplit_p, hlast_eq, padicValNat.mul hprod_ne (Nat.mul_ne_zero hp.out.ne_zero (by omega)),
        padicValNat.eq_zero_of_not_dvd hnot_dvd, zero_add,
        padicValNat.mul hp.out.ne_zero (by omega), padicValNat.self hp.out.one_lt]
  have hval_pm : ∀ m : ℕ, padicValNat p (p * m).factorial = m + padicValNat p m.factorial := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show p * (m + 1) = p * m + p by ring, hfact_mul (p * m) p,
          padicValNat.mul (Nat.factorial_ne_zero _)
            (Finset.prod_ne_zero_iff.mpr fun j hj => by
              have := (Finset.mem_Icc.mp hj).1; omega),
          ih, hval_block m, Nat.factorial_succ,
          padicValNat.mul (by omega : m + 1 ≠ 0) (Nat.factorial_ne_zero m)]
      omega
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', hval_pm (p ^ k), mul_add, ih]
    have hpos : 1 ≤ p ^ k := Nat.one_le_pow _ _ hp.out.pos
    have hpp : 1 ≤ p * p ^ k := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hp.out.ne_zero (by omega))
    zify [hp.out.pos, hpos, hpp]
    ring

/-- If `‖(p : K)‖ = p⁻¹` and units prime to `p` have norm `1`, then
`‖(n : K)‖ = p ^ (-(padicValNat p n : ℝ))` for every `n ≠ 0`. -/
theorem norm_natCast_eq_rpow_neg_padicValNat {K : Type*} [NormedField K]
    {p : ℕ} [hp : Fact p.Prime]
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (hcop_norm : ∀ m : ℕ, Nat.Coprime p m → ‖(m : K)‖ = 1)
    {n : ℕ} (hn : n ≠ 0) :
    ‖(n : K)‖ = (p : ℝ) ^ (-(padicValNat p n : ℝ)) := by
  set v := padicValNat p n
  obtain ⟨m, hm⟩ := pow_padicValNat_dvd (p := p) (n := n)
  have hnot_dvd : ¬ (p ∣ m) := fun ⟨q, hq⟩ => by
    have hdvd : p ^ (v + 1) ∣ n := ⟨q, by rw [hm, hq]; ring⟩
    have hle : v + 1 ≤ v := (padicValNat_dvd_iff_le hn).mp hdvd
    omega
  have hcop : Nat.Coprime p m := hp.out.coprime_iff_not_dvd.mpr hnot_dvd
  rw [hm, Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow, hp_norm, hcop_norm m hcop, mul_one,
      inv_pow, ← Real.rpow_natCast (p : ℝ) v, ← Real.rpow_neg (by exact_mod_cast hp.out.pos.le)]

/-- Exact norm of the Frobenius parameter jet at order `N_j = p^{e j}`:
if `T(ϖ X) = ϖ S(X)` with `‖ϖ‖ = p^{-ρ}`, `‖S.coeff N_j‖ = 1`, then
`‖(N_j! : K) * T.coeff N_j‖ = p ^ ((ρ - 1 / (p - 1)) * (N_j - 1))`. -/
theorem norm_frob_param_jet_eq {K : Type*} [NormedField K]
    {p e : ℕ} [hp : Fact p.Prime] {ρ : ℝ} {ϖ : K}
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (hcop_norm : ∀ m : ℕ, Nat.Coprime p m → ‖(m : K)‖ = 1)
    (hϖ_norm : ‖ϖ‖ = (p : ℝ) ^ (-ρ))
    {T S : PowerSeries K} (hrel : PowerSeries.rescale ϖ T = ϖ • S)
    {j : ℕ} (hS_coeff : ‖S.coeff (p ^ (e * j))‖ = 1) :
    let N := p ^ (e * j)
    ‖(N.factorial : K) * T.coeff N‖ =
      (p : ℝ) ^ ((ρ - 1 / ((p : ℝ) - 1)) * ((N : ℝ) - 1)) := by
  intro N
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp_sub_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.one_lt
    linarith
  have hcoeff_eq : ϖ ^ N * T.coeff N = ϖ * S.coeff N := by
    have h := congrArg (coeff N) hrel
    simpa [PowerSeries.coeff_rescale, smul_eq_mul] using h
  have hT_norm : ‖T.coeff N‖ = (p : ℝ) ^ (ρ * ((N : ℝ) - 1)) := by
    have h1 : ‖ϖ‖ ^ N * ‖T.coeff N‖ = ‖ϖ‖ * 1 := by
      rw [← norm_pow, ← norm_mul, hcoeff_eq, norm_mul, hS_coeff]
    rw [mul_one, hϖ_norm] at h1
    have hpos_pow : 0 < ((p : ℝ) ^ (-ρ)) ^ N := pow_pos (Real.rpow_pos_of_pos hp_pos _) N
    have h2 : ‖T.coeff N‖ = (p : ℝ) ^ (-ρ) / ((p : ℝ) ^ (-ρ)) ^ N := by
      rw [eq_div_iff hpos_pow.ne', mul_comm]
      exact h1
    rw [h2, ← Real.rpow_mul_natCast hp_pos.le (-ρ) N, ← Real.rpow_sub hp_pos]
    congr 1; ring
  have hfact_norm : ‖(N.factorial : K)‖ = (p : ℝ) ^ (-(((N : ℝ) - 1) / ((p : ℝ) - 1))) := by
    rw [norm_natCast_eq_rpow_neg_padicValNat hp_norm hcop_norm (Nat.factorial_ne_zero N)]
    congr 1
    have hleg := padicValNat_factorial_prime_pow (p := p) (e * j)
    have hN_ge1 : 1 ≤ N := Nat.one_le_pow _ _ hp.out.pos
    have hlegR : ((p : ℝ) - 1) * (padicValNat p N.factorial : ℝ) = (N : ℝ) - 1 := by
      have hcast : ((p - 1 : ℕ) : ℝ) * (padicValNat p N.factorial : ℝ) = ((N - 1 : ℕ) : ℝ) := by
        exact_mod_cast hleg
      rw [Nat.cast_sub hp.out.pos, Nat.cast_sub hN_ge1] at hcast
      simpa using hcast
    congr 1
    exact (eq_div_iff hp_sub_pos.ne').mpr (by linarith)
  rw [norm_mul, hfact_norm, hT_norm, ← Real.rpow_add hp_pos]
  congr 1; ring

/-! ### Part 4: Exact Maximal Jet Norm & Submultiplicativity -/

/-- Integrality predicate on univariate power series over `K`: all coefficients have norm `≤ 1`. -/
def IsIntPS {K : Type*} [NormedField K] (f : PowerSeries K) : Prop :=
  ∀ n : ℕ, ‖f.coeff n‖ ≤ 1

/-- Integrality predicate on bivariate power series over `K`: all coefficients have norm `≤ 1`. -/
def IsIntMV2 {K : Type*} [NormedField K] (F : MvPowerSeries (Fin 2) K) : Prop :=
  ∀ α : Fin 2 →₀ ℕ, ‖F.coeff α‖ ≤ 1

/-- Exact maximal jet norm of order `n` on `O⟦φ⟧`:
`max_{0 ≤ j ≤ n} ‖n! * [X^n] φ^j‖`. -/
noncomputable def maxJetNorm {K : Type*} [NormedField K] (φ : PowerSeries K) (n : ℕ) : ℝ :=
  (Finset.range (n + 1)).sup' (by simp) fun j => ‖(n.factorial : K) * (φ ^ j).coeff n‖

theorem maxJetNorm_nonneg {K : Type*} [NormedField K] (φ : PowerSeries K) (n : ℕ) :
    0 ≤ maxJetNorm φ n :=
  le_trans (norm_nonneg _)
    (Finset.le_sup' (f := fun j => ‖(n.factorial : K) * (φ ^ j).coeff n‖)
      (Finset.mem_range.mpr (Nat.succ_pos n)))

theorem maxJetNorm_zero_eq_one {K : Type*} [NormedField K] (φ : PowerSeries K) :
    maxJetNorm φ 0 = 1 := by
  unfold maxJetNorm; simp

theorem exists_maximizer_maxJetNorm {K : Type*} [NormedField K] (φ : PowerSeries K) (n : ℕ) :
    ∃ j ≤ n, ‖(n.factorial : K) * (φ ^ j).coeff n‖ = maxJetNorm φ n := by
  obtain ⟨j, hj, hEq⟩ := Finset.exists_mem_eq_sup' (s := Finset.range (n + 1)) (by simp)
    (fun j => ‖(n.factorial : K) * (φ ^ j).coeff n‖)
  exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), hEq.symm⟩

private theorem hasSubst_ps_of_coeff_zero {K : Type*} [NormedField K]
    {φ : PowerSeries K} (hφ0 : φ.coeff 0 = 0) : PowerSeries.HasSubst φ :=
  PowerSeries.HasSubst.of_constantCoeff_zero <| by
    change PowerSeries.constantCoeff φ = 0
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    exact hφ0

private theorem coeff_pow_eq_zero_of_lt {K : Type*} [NormedField K]
    {φ : PowerSeries K} (hφ0 : φ.coeff 0 = 0) {j n : ℕ} (h : n < j) :
    (φ ^ j).coeff n = 0 := by
  have hdvd : (X : PowerSeries K) ∣ φ := PowerSeries.X_dvd_iff.mpr <| by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]; exact hφ0
  exact PowerSeries.X_pow_dvd_iff.mp (pow_dvd_pow_of_dvd hdvd j) n h

private theorem coeff_subst_ps_eq_sum {K : Type*} [NormedField K]
    {φ : PowerSeries K} (hφ0 : φ.coeff 0 = 0) (g : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.subst φ g) =
      ∑ j ∈ Finset.range (n + 1), g.coeff j * (φ ^ j).coeff n := by
  have hhs : PowerSeries.HasSubst φ := hasSubst_ps_of_coeff_zero hφ0
  rw [PowerSeries.coeff_subst' hhs]
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · exact Finset.sum_congr rfl fun j _ => smul_eq_mul _ _
  · intro j hj
    rw [Function.mem_support] at hj
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge; push Not at hge
    have hz : (φ ^ j).coeff n = 0 := coeff_pow_eq_zero_of_lt hφ0 (by omega : n < j)
    exact hj (by rw [hz, smul_zero])

/-- Maximality over all `PowerSeries.subst φ g ∈ O⟦φ⟧`: `‖n! [X^n] g(φ)‖ ≤ maxJetNorm φ n`. -/
theorem norm_jet_le_maxJetNorm {K : Type*} [NormedField K] [IsUltrametricDist K]
    {φ g : PowerSeries K} (hφ0 : φ.coeff 0 = 0) (hg : IsIntPS g) (n : ℕ) :
    ‖(n.factorial : K) * PowerSeries.coeff n (PowerSeries.subst φ g)‖ ≤ maxJetNorm φ n := by
  rw [coeff_subst_ps_eq_sum hφ0 g n, Finset.mul_sum]
  have hultra : ∀ (S : Finset ℕ), S ⊆ Finset.range (n + 1) →
      ‖∑ j ∈ S, (n.factorial : K) * (g.coeff j * (φ ^ j).coeff n)‖ ≤ maxJetNorm φ n := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => simp [maxJetNorm_nonneg φ n]
    | @insert a S ha ih =>
      rw [Finset.sum_insert ha]
      have hterm : ‖(n.factorial : K) * (g.coeff a * (φ ^ a).coeff n)‖ ≤ maxJetNorm φ n := by
        calc ‖(n.factorial : K) * (g.coeff a * (φ ^ a).coeff n)‖
            = ‖g.coeff a‖ * ‖(n.factorial : K) * (φ ^ a).coeff n‖ := by
                rw [show (n.factorial : K) * (g.coeff a * (φ ^ a).coeff n) =
                    g.coeff a * ((n.factorial : K) * (φ ^ a).coeff n) by ring, norm_mul]
          _ ≤ 1 * ‖(n.factorial : K) * (φ ^ a).coeff n‖ :=
                mul_le_mul_of_nonneg_right (hg a) (norm_nonneg _)
          _ = ‖(n.factorial : K) * (φ ^ a).coeff n‖ := one_mul _
          _ ≤ maxJetNorm φ n :=
                Finset.le_sup' (f := fun j => ‖(n.factorial : K) * (φ ^ j).coeff n‖)
                  (hS (Finset.mem_insert_self a S))
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le hterm (ih (Finset.Subset.trans (Finset.subset_insert a S) hS)))
  exact hultra (Finset.range (n + 1)) (Finset.Subset.refl _)

/-- **Submultiplicativity of `maxJetNorm` from the integral formal group law:**
For any `φ ∈ K⟦X⟧` with `φ(0) = 0`, if `φ(X + Y) = F(φ(X), φ(Y))` in `K⟦X, Y⟧`
for some integral bivariate series `F ∈ O⟦U, V⟧` with `F(0, 0) = 0`, then
`maxJetNorm φ (n + m) ≤ maxJetNorm φ n * maxJetNorm φ m`. -/
theorem maxJetNorm_add_le_mul {K : Type*} [NormedField K] [IsUltrametricDist K]
    {φ : PowerSeries K} (hφ0 : φ.coeff 0 = 0)
    {F : MvPowerSeries (Fin 2) K} (hF0 : MvPowerSeries.constantCoeff F = 0)
    (hFint : IsIntMV2 F)
    (hgrp : PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) :
        MvPowerSeries (Fin 2) K) φ =
      MvPowerSeries.subst
        ![PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) K) φ,
          PowerSeries.subst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) K) φ] F)
    (n m : ℕ) :
    maxJetNorm φ (n + m) ≤ maxJetNorm φ n * maxJetNorm φ m := by
  let _ := hF0
  let φ0 : MvPowerSeries (Fin 2) K := PowerSeries.subst (MvPowerSeries.X (0 : Fin 2)) φ
  let φ1 : MvPowerSeries (Fin 2) K := PowerSeries.subst (MvPowerSeries.X (1 : Fin 2)) φ
  let addXY : MvPowerSeries (Fin 2) K := MvPowerSeries.X 0 + MvPowerSeries.X 1
  have hadd_hs : PowerSeries.HasSubst addXY :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp [addXY])
  have hX_hs : ∀ i : Fin 2, PowerSeries.HasSubst (MvPowerSeries.X i : MvPowerSeries (Fin 2) K) :=
    fun i => PowerSeries.HasSubst.of_constantCoeff_zero (by simp)
  have hconst_φi : ∀ i : Fin 2,
      MvPowerSeries.constantCoeff (PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) K) φ) = 0 := by
    intro i
    change MvPowerSeries.coeff 0 (PowerSeries.subst (MvPowerSeries.X i) φ) = 0
    rw [PowerSeries.coeff_subst (hX_hs i), finsum_eq_sum_of_support_subset _ (s := {0})]
    · simp [hφ0]
    · intro d hd
      rw [Function.mem_support] at hd
      simp only [Finset.coe_singleton, Set.mem_singleton_iff]
      by_contra hne
      have hz : (MvPowerSeries.coeff (0 : Fin 2 →₀ ℕ))
          ((MvPowerSeries.X i : MvPowerSeries (Fin 2) K) ^ d) = 0 := by
        rw [MvPowerSeries.coeff_X_pow, ite_eq_right]
        intro h
        have hi := congrArg (fun f : Fin 2 →₀ ℕ => f i) h
        simp at hi; exact hne hi.symm
      exact hd (by rw [hz, smul_zero])
  have hpair_hs : MvPowerSeries.HasSubst (![φ0, φ1] : Fin 2 → MvPowerSeries (Fin 2) K) :=
    MvPowerSeries.HasSubst.mk
      (fun i => by fin_cases i <;> simp [φ0, φ1, hconst_φi])
      (fun _ => Set.toFinite _)
  have hmul_int : ∀ {G H : MvPowerSeries (Fin 2) K}, IsIntMV2 G → IsIntMV2 H → IsIntMV2 (G * H) :=
    fun {G H} hG hH α => by
      rw [MvPowerSeries.coeff_mul]
      exact Finset.sum_induction _ (fun x : K => ‖x‖ ≤ 1)
        (fun a b ha hb => (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb))
        (by simp)
        (fun x _ => by
          rw [norm_mul]
          exact (mul_le_of_le_one_left (norm_nonneg _) (hG x.1)).trans (hH x.2))
  have hpow_int : ∀ j : ℕ, IsIntMV2 (F ^ j) := fun j => by
    induction j with
    | zero =>
      intro α; rw [pow_zero, MvPowerSeries.coeff_one]; split_ifs <;> simp
    | succ j ih => rw [pow_succ]; exact hmul_int ih hFint
  obtain ⟨j, _, hj_eq⟩ := exists_maximizer_maxJetNorm φ (n + m)
  rw [← hj_eq]
  have h_id_j : PowerSeries.subst addXY (φ ^ j) = MvPowerSeries.subst ![φ0, φ1] (F ^ j) := by
    rw [PowerSeries.subst_pow hadd_hs, MvPowerSeries.subst_pow hpair_hs, hgrp]
  have hcoeff_add_pow : ∀ k : ℕ,
      (MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 m)) (addXY ^ k) =
        if k = n + m then (Nat.choose (n + m) n : K) else 0 := fun k => by
    dsimp only [addXY]
    rw [add_pow, map_sum]
    have hmono_coeff : ∀ i : ℕ,
        (MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 m))
          ((MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) K) ^ i *
           (MvPowerSeries.X (1 : Fin 2)) ^ (k - i) * (Nat.choose k i : MvPowerSeries (Fin 2) K)) =
        if i = n ∧ k - i = m then (Nat.choose k i : K) else 0 := fun i => by
      rw [show (Nat.choose k i : MvPowerSeries (Fin 2) K) = MvPowerSeries.C (Nat.choose k i : K) by
            rw [map_natCast],
          MvPowerSeries.coeff_mul_C, MvPowerSeries.X_pow_eq, MvPowerSeries.X_pow_eq,
          MvPowerSeries.monomial_mul_monomial, MvPowerSeries.coeff_monomial, mul_one]
      have hiff : Finsupp.single (0 : Fin 2) n + Finsupp.single 1 m =
          Finsupp.single 0 i + Finsupp.single 1 (k - i) ↔ i = n ∧ k - i = m := by
        constructor
        · intro h
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) h
          simp at h0 h1; exact ⟨h0.symm, h1.symm⟩
        · rintro ⟨rfl, rfl⟩; rfl
      by_cases hc : i = n ∧ k - i = m
      · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc, one_mul]
      · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc, zero_mul]
    simp_rw [hmono_coeff]
    by_cases hk : k = n + m
    · subst hk
      rw [ite_eq_left rfl, Finset.sum_eq_single n]
      · simp
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    · rw [ite_eq_right hk]
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi_le : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [ite_eq_right]; rintro ⟨rfl, hm'⟩; exact hk (by omega)
  have hcoeff_lhs : (MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 m))
      (PowerSeries.subst addXY (φ ^ j)) =
      (Nat.choose (n + m) n : K) * (φ ^ j).coeff (n + m) := by
    rw [PowerSeries.coeff_subst hadd_hs]
    rw [finsum_eq_sum_of_support_subset _ (s := {n + m})]
    · simp [hcoeff_add_pow, smul_eq_mul, mul_comm]
    · intro k hk
      rw [Function.mem_support] at hk
      simp only [Finset.coe_singleton, Set.mem_singleton_iff]
      by_contra hne; exact hk (by simp [hcoeff_add_pow k, hne])
  have hfact_choose : ((n + m).factorial : K) * (φ ^ j).coeff (n + m) =
      (n.factorial : K) * (m.factorial : K) *
        (MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 m))
          (MvPowerSeries.subst ![φ0, φ1] (F ^ j)) := by
    rw [← h_id_j, hcoeff_lhs, ← mul_assoc]
    congr 1
    have hnat : (n + m).factorial = n.factorial * m.factorial * Nat.choose (n + m) n := by
      have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right n m)
      rw [Nat.add_sub_cancel_left] at h; linarith
    rw [hnat]; push_cast; rfl
  have hcoeff_single_gen : ∀ (i : Fin 2) (a : ℕ) (u : Fin 2 →₀ ℕ),
      (MvPowerSeries.coeff u)
        ((PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin 2) K) φ) ^ a) =
        if u (1 - i) = 0 then (φ ^ a).coeff (u i) else 0 := fun i a u => by
    rw [← PowerSeries.subst_pow (hX_hs i), PowerSeries.coeff_subst (hX_hs i)]
    by_cases hother : u (1 - i) = 0
    · rw [ite_eq_left hother, finsum_eq_sum_of_support_subset _ (s := {u i})]
      · simp only [Finset.sum_singleton, smul_eq_mul, MvPowerSeries.coeff_X_pow]
        have heq : u = Finsupp.single i (u i) := by
          ext k; fin_cases i <;> fin_cases k <;> simp_all
        rw [ite_eq_left heq, mul_one]
      · intro r hr
        rw [Function.mem_support] at hr
        simp only [Finset.coe_singleton, Set.mem_singleton_iff]
        by_contra hne
        have hmc : (MvPowerSeries.coeff u)
            ((MvPowerSeries.X i : MvPowerSeries (Fin 2) K) ^ r) = 0 := by
          rw [MvPowerSeries.coeff_X_pow, ite_eq_right]
          intro h
          have hi := congrArg (fun f : Fin 2 →₀ ℕ => f i) h
          simp at hi; exact hne hi.symm
        exact hr (by rw [hmc, smul_zero])
    · rw [ite_eq_right hother]
      refine finsum_eq_zero_of_forall_eq_zero fun r => ?_
      have hmc : (MvPowerSeries.coeff u)
          ((MvPowerSeries.X i : MvPowerSeries (Fin 2) K) ^ r) = 0 := by
        rw [MvPowerSeries.coeff_X_pow, ite_eq_right]
        intro h
        have ho := congrArg (fun f : Fin 2 →₀ ℕ => f (1 - i)) h
        have hne_idx : (1 - i : Fin 2) ≠ i := by fin_cases i <;> decide
        simp [hne_idx] at ho; exact hother ho
      rw [hmc, smul_zero]
  have hprod_coeff : ∀ (α : Fin 2 →₀ ℕ),
      (MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 m))
        (α.prod fun i e => (![φ0, φ1] i) ^ e) =
        (φ ^ (α 0)).coeff n * (φ ^ (α 1)).coeff m := fun α => by
    have hα_prod : (α.prod fun i e => (![φ0, φ1] i) ^ e) = φ0 ^ (α 0) * φ1 ^ (α 1) := by
      rw [Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]; simp
    rw [hα_prod, MvPowerSeries.coeff_mul]
    have hmem_pair : (Finsupp.single (0 : Fin 2) n, Finsupp.single (1 : Fin 2) m) ∈
        Finset.HasAntidiagonal.antidiagonal (Finsupp.single (0 : Fin 2) n + Finsupp.single 1 m) := by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
    refine (Finset.sum_eq_single_of_mem _ hmem_pair ?_).trans ?_
    · rintro ⟨u, v⟩ huv hne
      have hsum : u + v = Finsupp.single 0 n + Finsupp.single 1 m :=
        Finset.HasAntidiagonal.mem_antidiagonal.mp huv
      have h0 : u 0 + v 0 = n := by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hsum; simpa using this
      have h1 : u 1 + v 1 = m := by
        have := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hsum; simpa using this
      rw [hcoeff_single_gen 0 (α 0) u, hcoeff_single_gen 1 (α 1) v]
      by_cases hu1 : u 1 = 0
      · have hv0 : v 0 ≠ 0 := fun hv => hne (by
          apply Prod.ext <;> (ext k; fin_cases k <;> simp <;> omega))
        simp [hu1, hv0]
      · simp [hu1]
    · rw [hcoeff_single_gen 0 (α 0), hcoeff_single_gen 1 (α 1)]
      simp
  let box : Finset (Fin 2 →₀ ℕ) :=
    (Finset.range (n + 1) ×ˢ Finset.range (m + 1)).image
      fun p => Finsupp.single 0 p.1 + Finsupp.single 1 p.2
  rw [hfact_choose, MvPowerSeries.coeff_subst hpair_hs]
  rw [finsum_eq_sum_of_support_subset _ (s := box)]
  · rw [Finset.mul_sum]
    have hultra_box : ∀ (S : Finset (Fin 2 →₀ ℕ)), S ⊆ box →
        ‖∑ α ∈ S, (n.factorial : K) * (m.factorial : K) *
          ((MvPowerSeries.coeff α) (F ^ j) •
            (MvPowerSeries.coeff (Finsupp.single 0 n + Finsupp.single 1 m))
              (α.prod fun i e => (![φ0, φ1] i) ^ e))‖ ≤
        maxJetNorm φ n * maxJetNorm φ m := by
      intro S hS
      induction S using Finset.induction_on with
      | empty => simp [mul_nonneg (maxJetNorm_nonneg φ n) (maxJetNorm_nonneg φ m)]
      | @insert α S hα ih =>
        rw [Finset.sum_insert hα]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le ?_ (ih (Finset.Subset.trans (Finset.subset_insert α S) hS)))
        have hmem := Finset.mem_image.mp (hS (Finset.mem_insert_self α S))
        obtain ⟨⟨a, b⟩, hab, hαeq⟩ := hmem
        have ha_le : α 0 ≤ n := by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hab).1)
          have h0 := congrArg (fun f : Fin 2 →₀ ℕ => f 0) hαeq; simp at h0; omega
        have hb_le : α 1 ≤ m := by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hab).2)
          have h1 := congrArg (fun f : Fin 2 →₀ ℕ => f 1) hαeq; simp at h1; omega
        rw [hprod_coeff α, smul_eq_mul]
        calc ‖(n.factorial : K) * (m.factorial : K) *
                ((MvPowerSeries.coeff α) (F ^ j) * ((φ ^ (α 0)).coeff n * (φ ^ (α 1)).coeff m))‖
            = ‖(MvPowerSeries.coeff α) (F ^ j)‖ *
              (‖(n.factorial : K) * (φ ^ (α 0)).coeff n‖ *
               ‖(m.factorial : K) * (φ ^ (α 1)).coeff m‖) := by
                rw [show (n.factorial : K) * (m.factorial : K) *
                    ((MvPowerSeries.coeff α) (F ^ j) * ((φ ^ (α 0)).coeff n * (φ ^ (α 1)).coeff m)) =
                    (MvPowerSeries.coeff α) (F ^ j) * (((n.factorial : K) * (φ ^ (α 0)).coeff n) *
                      ((m.factorial : K) * (φ ^ (α 1)).coeff m)) by ring,
                    norm_mul, norm_mul]
          _ ≤ 1 * (maxJetNorm φ n * maxJetNorm φ m) := by
                refine mul_le_mul (hpow_int j α) ?_ (by positivity) zero_le_one
                exact mul_le_mul
                  (Finset.le_sup' (f := fun k => ‖(n.factorial : K) * (φ ^ k).coeff n‖)
                    (Finset.mem_range.mpr (by omega)))
                  (Finset.le_sup' (f := fun k => ‖(m.factorial : K) * (φ ^ k).coeff m‖)
                    (Finset.mem_range.mpr (by omega)))
                  (norm_nonneg _) (maxJetNorm_nonneg φ n)
          _ = maxJetNorm φ n * maxJetNorm φ m := one_mul _
    exact hultra_box box (Finset.Subset.refl _)
  · intro α hα
    rw [Function.mem_support] at hα
    rw [Finset.mem_coe, Finset.mem_image]
    by_contra hnot
    apply hα
    have hgt : n < α 0 ∨ m < α 1 := by
      by_contra hle; push Not at hle
      refine hnot ⟨(α 0, α 1), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
        Finset.mem_range.mpr (by omega)⟩, ?_⟩
      ext i; fin_cases i <;> simp
    rw [hprod_coeff α]
    rcases hgt with h0 | h1
    · simp [coeff_pow_eq_zero_of_lt hφ0 h0]
    · simp [coeff_pow_eq_zero_of_lt hφ0 h1]

/-! ### Part 5: Euclidean-Division Contradiction & Sharp Katz Lower Bound -/

/-- Abstract submultiplicative sequence lower bound: if `0 ≤ C n`, `C 0 = 1`,
`C (n + m) ≤ C n * C m`, and `c₀ ≤ C (p ^ (e * j))` for all `j : ℕ` with `0 < c₀`,
`2 ≤ p`, `1 ≤ e`, then `1 ≤ C n` for every `n : ℕ`. -/
theorem submult_ge_one_of_unif_pos_lb {C : ℕ → ℝ} {p e : ℕ} {c₀ : ℝ}
    (hp : 2 ≤ p) (he : 1 ≤ e) (hc₀ : 0 < c₀)
    (hnn : ∀ n, 0 ≤ C n) (h0 : C 0 = 1)
    (hsub : ∀ n m, C (n + m) ≤ C n * C m)
    (hlb : ∀ j : ℕ, c₀ ≤ C (p ^ (e * j))) :
    ∀ n : ℕ, 1 ≤ C n := by
  have hmul_pow : ∀ n₀ k r : ℕ, C (k * n₀ + r) ≤ C n₀ ^ k * C r := fun n₀ k r => by
    induction k with
    | zero => simp
    | succ k ih =>
      calc C ((k + 1) * n₀ + r)
          = C (n₀ + (k * n₀ + r)) := by congr 1; ring
        _ ≤ C n₀ * C (k * n₀ + r) := hsub n₀ (k * n₀ + r)
        _ ≤ C n₀ * (C n₀ ^ k * C r) := mul_le_mul_of_nonneg_left ih (hnn n₀)
        _ = C n₀ ^ (k + 1) * C r := by rw [pow_succ]; ring
  intro n₀
  by_cases hn0 : n₀ = 0
  · subst hn0; linarith [h0]
  have hn0_pos : 0 < n₀ := Nat.pos_of_ne_zero hn0
  by_contra hlt
  push Not at hlt
  let A : ℝ := (Finset.range n₀).sup' (Finset.nonempty_range_iff.mpr hn0) C
  have htend : Filter.Tendsto (fun j : ℕ => A * C n₀ ^ j) Filter.atTop (nhds 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (hnn n₀) hlt).const_mul A
  obtain ⟨j, hj⟩ := (htend.eventually (gt_mem_nhds hc₀)).exists
  let N := p ^ (e * (j * n₀))
  have hpe_ge2 : 2 ≤ p ^ e := by
    calc 2 ≤ p := hp
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ e := Nat.pow_le_pow_right (by omega) he
  have hN_ge : j * n₀ ≤ N := by
    have hpow_ge : ∀ m : ℕ, m ≤ (p ^ e) ^ m := fun m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        have : 1 ≤ (p ^ e) ^ m := Nat.one_le_pow _ _ (by omega)
        nlinarith
    rw [show N = (p ^ e) ^ (j * n₀) by rw [← pow_mul]]
    exact hpow_ge (j * n₀)
  have hk_ge : j ≤ N / n₀ := (Nat.le_div_iff_mul_le hn0_pos).mpr hN_ge
  have hrem_lt : N % n₀ < n₀ := Nat.mod_lt N hn0_pos
  have hdiv_eq : N = (N / n₀) * n₀ + N % n₀ := by
    have := Nat.div_add_mod N n₀; linarith
  have hC_bound : C N ≤ A * C n₀ ^ j := by
    calc C N
        = C ((N / n₀) * n₀ + N % n₀) := by rw [← hdiv_eq]
      _ ≤ C n₀ ^ (N / n₀) * C (N % n₀) := hmul_pow n₀ (N / n₀) (N % n₀)
      _ ≤ C n₀ ^ j * A :=
            mul_le_mul (pow_le_pow_of_le_one (hnn n₀) hlt.le hk_ge)
              (Finset.le_sup' (f := C) (Finset.mem_range.mpr hrem_lt))
              (hnn _) (pow_nonneg (hnn n₀) j)
      _ = A * C n₀ ^ j := mul_comm _ _
  linarith [hlb (j * n₀)]

/-- **Sharp Katz divisibility lower bound (self-contained core):**
Under an integral formal-group parameter `φ` (`φ(0) = 0`, `φ(X+Y) = F(φ(X), φ(Y))`)
and a Frobenius parameter `T = PowerSeries.subst φ g₀ ∈ O⟦φ⟧` with `T(ϖ X) = ϖ S(X)`
(`‖ϖ‖ = p^{-ρ}`, `S` integral, `S - S^{p^e} ≡ X (mod maxIdeal)`, `e ≥ 1`), for every
`n : ℕ` there exists `g` with `IsIntPS g` (in fact `g = X ^ j`, `j ≤ n`) satisfying
`p ^ ((ρ - 1 / (p - 1)) * n) ≤ ‖n! * (PowerSeries.subst φ g).coeff n‖`. -/
theorem katz_divisibility_limit_core {K : Type*} [NormedField K] [IsUltrametricDist K]
    {p e : ℕ} [hp : Fact p.Prime] {ρ : ℝ} {ϖ : K}
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (hcop_norm : ∀ m : ℕ, Nat.Coprime p m → ‖(m : K)‖ = 1)
    (he : 1 ≤ e) (hϖ_norm : ‖ϖ‖ = (p : ℝ) ^ (-ρ))
    {φ : PowerSeries K} (hφ0 : φ.coeff 0 = 0)
    {F : MvPowerSeries (Fin 2) K} (hF0 : MvPowerSeries.constantCoeff F = 0)
    (hFint : IsIntMV2 F)
    (hgrp : PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) + MvPowerSeries.X (1 : Fin 2) :
        MvPowerSeries (Fin 2) K) φ =
      MvPowerSeries.subst
        ![PowerSeries.subst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) K) φ,
          PowerSeries.subst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) K) φ] F)
    {g₀ S : PowerSeries K} (hg₀ : IsIntPS g₀)
    (hrel : PowerSeries.rescale ϖ (PowerSeries.subst φ g₀) = ϖ • S)
    (hSint : IsIntPS S)
    (hres : ∀ k, ‖(S - S ^ (p ^ e) - X).coeff k‖ < 1) :
    ∀ n : ℕ, ∃ g : PowerSeries K, IsIntPS g ∧
      (p : ℝ) ^ ((ρ - 1 / ((p : ℝ) - 1)) * (n : ℝ)) ≤
        ‖(n.factorial : K) * PowerSeries.coeff n (PowerSeries.subst φ g)‖ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.out.pos
  have hp_lt1 : ‖(p : K)‖ < 1 := by
    rw [hp_norm]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  set α : ℝ := 1 / ((p : ℝ) - 1) - ρ
  let C : ℕ → ℝ := fun n => maxJetNorm φ n * (p : ℝ) ^ (α * (n : ℝ))
  have hC_nn : ∀ n, 0 ≤ C n := fun n =>
    mul_nonneg (maxJetNorm_nonneg φ n) (Real.rpow_pos_of_pos hp_pos _).le
  have hC_0 : C 0 = 1 := by simp [C, maxJetNorm_zero_eq_one]
  have hC_sub : ∀ n m, C (n + m) ≤ C n * C m := fun n m => by
    dsimp only [C]
    have hpow : (p : ℝ) ^ (α * ((n + m : ℕ) : ℝ)) =
        (p : ℝ) ^ (α * (n : ℝ)) * (p : ℝ) ^ (α * (m : ℝ)) := by
      rw [← Real.rpow_add hp_pos]; congr 1; push_cast; ring
    rw [hpow]
    calc maxJetNorm φ (n + m) * ((p : ℝ) ^ (α * (n : ℝ)) * (p : ℝ) ^ (α * (m : ℝ)))
        ≤ (maxJetNorm φ n * maxJetNorm φ m) *
          ((p : ℝ) ^ (α * (n : ℝ)) * (p : ℝ) ^ (α * (m : ℝ))) :=
            mul_le_mul_of_nonneg_right
              (maxJetNorm_add_le_mul hφ0 hF0 hFint hgrp n m)
              (mul_nonneg (Real.rpow_pos_of_pos hp_pos _).le (Real.rpow_pos_of_pos hp_pos _).le)
      _ = (maxJetNorm φ n * (p : ℝ) ^ (α * (n : ℝ))) *
          (maxJetNorm φ m * (p : ℝ) ^ (α * (m : ℝ))) := by ring
  have hC_lb : ∀ j : ℕ, (p : ℝ) ^ α ≤ C (p ^ (e * j)) := fun j => by
    have hSn := frob_param_coeff_norm_eq_one hp_lt1 he S hSint hres j
    have hTn := norm_frob_param_jet_eq hp_norm hcop_norm hϖ_norm hrel hSn
    have hM_lb : (p : ℝ) ^ ((-α) * ((p ^ (e * j) : ℕ) - 1 : ℝ)) ≤ maxJetNorm φ (p ^ (e * j)) := by
      have := norm_jet_le_maxJetNorm hφ0 hg₀ (p ^ (e * j))
      rw [hTn] at this
      rwa [show -α = ρ - 1 / ((p : ℝ) - 1) by dsimp only [α]; ring]
    dsimp only [C]
    calc (p : ℝ) ^ α
        = (p : ℝ) ^ ((-α) * ((p ^ (e * j) : ℕ) - 1 : ℝ)) *
          (p : ℝ) ^ (α * ((p ^ (e * j) : ℕ) : ℝ)) := by
            rw [← Real.rpow_add hp_pos]; congr 1; ring
      _ ≤ maxJetNorm φ (p ^ (e * j)) * (p : ℝ) ^ (α * ((p ^ (e * j) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hM_lb (Real.rpow_pos_of_pos hp_pos _).le
  have hC_ge1 : ∀ n, 1 ≤ C n :=
    submult_ge_one_of_unif_pos_lb hp.out.two_le he (Real.rpow_pos_of_pos hp_pos α)
      hC_nn hC_0 hC_sub hC_lb
  intro n
  obtain ⟨j, _, hj_eq⟩ := exists_maximizer_maxJetNorm φ n
  have hXj_int : IsIntPS ((X : PowerSeries K) ^ j) := fun k => by
    rw [PowerSeries.coeff_X_pow]; split_ifs <;> simp
  have hhs : PowerSeries.HasSubst φ := hasSubst_ps_of_coeff_zero hφ0
  have hsubst_Xj : PowerSeries.subst φ ((X : PowerSeries K) ^ j) = φ ^ j := by
    rw [PowerSeries.subst_pow hhs, PowerSeries.subst_X hhs]
  refine ⟨X ^ j, hXj_int, ?_⟩
  rw [hsubst_Xj, hj_eq]
  have h1 := hC_ge1 n
  dsimp only [C] at h1
  have hpos : 0 < (p : ℝ) ^ (α * (n : ℝ)) := Real.rpow_pos_of_pos hp_pos _
  have hM_ge : (p : ℝ) ^ ((-α) * (n : ℝ)) ≤ maxJetNorm φ n := by
    have : 1 / (p : ℝ) ^ (α * (n : ℝ)) ≤ maxJetNorm φ n := (div_le_iff₀ hpos).mpr h1
    rwa [one_div, ← Real.rpow_neg hp_pos.le, ← neg_mul] at this
  rwa [show -α = ρ - 1 / ((p : ℝ) - 1) by dsimp only [α]; ring] at hM_ge

end GreenV11.B8
