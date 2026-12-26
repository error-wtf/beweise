import Mathlib
import RationalProductFormula
import RationalFamilyHeight
import ArithmeticTensorVolume
import GraphLiftPrimitive

/-!
# QuadraticPrimeChannels — Revision 11 (B2): Inert vs. Split Primes for the Graph-Lift Class

Formalizes Part IV (§§8–10) of **Revision 11 — B2**:

For prime `d ≡ 9239 [MOD 18480]` (in particular `d ≡ 3 [MOD 4]`) and any prime `p` with `p ≠ 2, p ≠ d`:

1. **Quadratic reciprocity:**
   `legendreSym_neg_d_eq`: `(-d / p) = (p / d)`.
2. **Inert primes (`(p / d) = -1`):**
   - `inert_not_dvd_quad_norm`: for `gcd(a, b) = 1`, `p ∤ b^2 + d a^2`.
   - `inert_padicValRat_chainN_eq_zero`: `ν_p(N_ξ) = 0`.
   - **`inert_local_balance_eq_const`:**
     `2 δ_p^{min}(ξ) - ν_p(Z(Θ₁) / Z(Θ_ξ)) = 2 D ν_p(B₁)`, strictly independent of the twist `ξ`!
   *Scope restriction:* this is an exact limitation of **this** rational quadratic graph-lift class
   `A_d(t) = (I, t I, ..., t I)^T`, NOT a general impossibility theorem for PTATG or all rational lifts.
3. **Split primes (`(p / d) = 1`):**
   - `split_exists_pow_dvd_norm` (elementary Hensel/Newton lift): for every `k ≥ 1`,
     `∃ a : ℤ, p^k ∣ 1 + d a^2`.
   - `split_finset_simultaneous_pow_dvd` (CRT): for any finite set `S` of distinct split primes
     `p ≠ 2, d` and any `k ≥ 1`, `∃ a : ℤ, ∀ p ∈ S, p^k ∣ 1 + d a^2`.
4. **Comparison to the producer weight `λ_d(p) = (1 - (p/d)) log p`:**
   - `producer_weight_inert`: `(1 - (p/d)) log p = 2 log p` while `ν_p(N_ξ) = 0`.
   - `producer_weight_split`: `(1 - (p/d)) log p = 0` while arbitrary valuations `p^k ∣ N_ξ` exist.

Zero `sorry`, zero extra axioms, zero external RH imports.
-/

set_option autoImplicit false
open scoped BigOperators
open Finset Real

namespace GreenV11.B2.QuadraticChannels

open GreenV11.B1.ProductFormula GreenV11.B1.TensorVolume GreenV11.B2.GraphLift

/-! ### 1. Quadratic Reciprocity: `(-d / p) = (p / d)` for `d ≡ 3 [MOD 4]` -/

theorem mod_four_eq_three_of_mod_18480 {d : ℕ} (hd : d ≡ 9239 [MOD 18480]) : d % 4 = 3 := by
  have h : d % 18480 = 9239 % 18480 := hd
  omega

theorem legendreSym_neg_d_eq {d p : ℕ} [Fact d.Prime] [Fact p.Prime]
    (hd4 : d % 4 = 3) (hp2 : p ≠ 2) (hpd : p ≠ d) :
    legendreSym p (-(d : ℤ)) = legendreSym d (p : ℤ) := by
  have hd2 : d ≠ 2 := by omega
  rw [show (-(d : ℤ)) = (-1 : ℤ) * (d : ℤ) by ring, legendreSym.mul,
      legendreSym.at_neg_one (by exact_mod_cast hp2)]
  have hne_d : ((d : ℤ) : ZMod p) ≠ 0 := by
    intro hz
    have hpd' : p ∣ d := Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz)
    exact hpd (((Fact.out : d.Prime).eq_one_or_self_of_dvd p hpd').resolve_left (Fact.out : p.Prime).ne_one)
  have hsq : legendreSym p (d : ℤ) * legendreSym p (d : ℤ) = 1 := by
    rw [← pow_two]; exact legendreSym.sq_one p hne_d
  have hqr := legendreSym.quadratic_reciprocity hp2 hd2 hpd
  have hpd_eq : legendreSym p (d : ℤ) = (-1 : ℤ) ^ (p / 2 * (d / 2)) * legendreSym d (p : ℤ) := by
    have hmul := congrArg (· * legendreSym p (d : ℤ)) hqr
    simp only [mul_assoc, hsq, mul_one] at hmul
    rw [hmul, ← mul_assoc, ← pow_add,
        show p / 2 * (d / 2) + p / 2 * (d / 2) = 2 * (p / 2 * (d / 2)) by ring,
        pow_mul, show (-1 : ℤ) ^ 2 = 1 by norm_num, one_pow, one_mul]
  rw [hpd_eq]
  have hdp : p % 4 = 1 ∨ p % 4 = 3 := by
    have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
    omega
  simp only [ZMod.χ₄_nat_eq_if_mod_four]
  rcases hdp with hp1 | hp3
  · rw [ite_eq_right (by omega), ite_eq_left hp1, one_mul]
    have h1 : (-1 : ℤ) ^ (p / 2 * (d / 2)) = 1 := by
      refine Even.neg_one_pow ?_
      exact (show Even (p / 2) from ⟨p / 4, by omega⟩).mul_right _
    rw [h1, one_mul]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    have h1 : (-1 : ℤ) ^ (p / 2 * (d / 2)) = -1 := by
      refine Odd.neg_one_pow ?_
      exact (show Odd (p / 2) from ⟨p / 4, by omega⟩).mul ⟨d / 4, by omega⟩
    rw [h1]
    ring

/-! ### 2. Inert Primes: `(p / d) = -1 ⇒ ν_p(N_ξ) = 0` -/

theorem inert_not_dvd_quad_norm {d p : ℕ} [Fact d.Prime] [Fact p.Prime]
    (hd4 : d % 4 = 3) (hp2 : p ≠ 2) (hpd : p ≠ d)
    (hinert : legendreSym d (p : ℤ) = -1)
    {a b : ℤ} (hgcd : Int.gcd a b = 1) :
    ¬ ((p : ℤ) ∣ b ^ 2 + (d : ℤ) * a ^ 2) := by
  intro hdvd
  have hleg : legendreSym p (-(d : ℤ)) = -1 := by rw [legendreSym_neg_d_eq hd4 hp2 hpd, hinert]
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
  have hmod : ((b : ZMod p)) ^ 2 + ((d : ZMod p)) * ((a : ZMod p)) ^ 2 = 0 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (b ^ 2 + (d : ℤ) * a ^ 2) p).mpr hdvd
    push_cast at this; exact this
  by_cases ha : (a : ZMod p) = 0
  · have hpa : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp ha
    rw [ha] at hmod
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
      pow_eq_zero_iff] at hmod
    have hpb : (p : ℤ) ∣ b := (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp hmod
    have hpg : p ∣ Int.gcd a b := Int.dvd_gcd hpa hpb
    rw [hgcd] at hpg
    exact (Fact.out : p.Prime).not_dvd_one hpg
  · have hsq : IsSquare ((-(d : ℤ) : ℤ) : ZMod p) := by
      refine ⟨(b : ZMod p) * (a : ZMod p)⁻¹, ?_⟩
      have h1 : (b : ZMod p) ^ 2 = -((d : ZMod p) * (a : ZMod p) ^ 2) := eq_neg_of_add_eq_zero_left hmod
      have h2 : ((b : ZMod p) * (a : ZMod p)⁻¹) * ((b : ZMod p) * (a : ZMod p)⁻¹) =
          (b : ZMod p) ^ 2 * ((a : ZMod p) ^ 2)⁻¹ := by ring
      rw [h2, h1]
      field_simp [ha]
      push_cast; ring
    have hne0 : ((-(d : ℤ) : ℤ) : ZMod p) ≠ 0 := by
      intro hz
      have hdvd' : (p : ℤ) ∣ -(d : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
      have hpd' : p ∣ d := Int.natCast_dvd_natCast.mp (dvd_neg.mp hdvd')
      have := (Fact.out : d.Prime).eq_one_or_self_of_dvd p hpd'
      exact hpd (this.resolve_left (Fact.out : p.Prime).ne_one)
    have h1 := (legendreSym.eq_one_iff p hne0).mpr hsq
    omega

theorem inert_padicValRat_chainN_eq_zero {k d p : ℕ} [Fact d.Prime] [Fact p.Prime]
    (hd4 : d % 4 = 3) (hp2 : p ≠ 2) (hpd : p ≠ d)
    (hinert : legendreSym d (p : ℤ) = -1)
    {a b : Fin k → ℤ} (hgcd : ∀ q, Int.gcd (a q) (b q) = 1) :
    padicValRat p (chainN d a b : ℚ) = 0 := by
  have hndvd : ¬ ((p : ℤ) ∣ chainN d a b) := by
    unfold chainN
    intro hdvd
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    obtain ⟨q, _, hq⟩ := Prime.exists_mem_finset_dvd hpZ hdvd
    exact inert_not_dvd_quad_norm hd4 hp2 hpd hinert (hgcd q) hq
  have habs : padicValRat p (chainN d a b : ℚ) = padicValRat p ((chainN d a b).natAbs : ℚ) := by
    rcases Int.natAbs_eq (chainN d a b) with h | h
    · conv_lhs => rw [h]
      simp
    · conv_lhs => rw [h]
      simp [padicValRat.neg]
  rw [habs, padicValRat.of_nat]
  have hndvdN : ¬ (p ∣ (chainN d a b).natAbs) := fun h => hndvd (Int.natCast_dvd.mpr h)
  rw [padicValNat.eq_zero_of_not_dvd hndvdN]
  rfl

/-- **Exact Inert-Prime Limitation of the Rational Quadratic Graph-Lift Class:**
At any inert prime `p ∤ 2d` with `(p / d) = -1`, the net local term
`2 δ_p^{min}(ξ) - ν_p(Z(Θ₁) / Z(Θ_ξ)) = 2 D ν_p(B₁)` is **independent of the twist `ξ`**.

(Scope: applies to `A_d(t) = (I, t I, ..., t I)^T`, NOT a general no-go theorem for all PTATG lifts.) -/
theorem inert_local_balance_eq_const {k d p : ℕ} [Fact d.Prime] [Fact p.Prime]
    (hd4 : d % 4 = 3) (hp2 : p ≠ 2) (hpd : p ≠ d)
    (hinert : legendreSym d (p : ℤ) = -1)
    {r : Fin k → ℕ} (hr : ∀ q, 0 < r q)
    {a₁ b₁ a b : Fin k → ℤ}
    (hgcd₁ : ∀ q, Int.gcd (a₁ q) (b₁ q) = 1) (hb₁ : ∀ q, 0 < b₁ q)
    (hgcd : ∀ q, Int.gcd (a q) (b q) = 1) (hb : ∀ q, 0 < b q) :
    let Θ₁ := graphChain d r (fun q => (a₁ q : ℚ) / (b₁ q : ℚ))
    let Θ := graphChain d r (fun q => (a q : ℚ) / (b q : ℚ))
    2 * (((∏ q : Fin k, r q : ℕ) : ℤ) * padicValRat p (chainB b : ℚ)) -
      padicValRat p (volumeZ Θ₁ / volumeZ Θ) =
    2 * ((∏ q : Fin k, r q : ℕ) : ℤ) * padicValRat p (chainB b₁ : ℚ) := by
  intro Θ₁ Θ
  have hZ₁_ne : volumeZ Θ₁ ≠ 0 := volumeZ_ne_zero_of_injective (graphChain_injective d r _)
  rw [local_volume_balance_eq Fact.out hr hb hZ₁_ne,
      inert_padicValRat_chainN_eq_zero hd4 hp2 hpd hinert hgcd]
  have hB₁_ne : (chainB b₁ : ℚ) ≠ 0 := by exact_mod_cast (chainB_pos hb₁).ne'
  have hN₁_ne : (chainN d a₁ b₁ : ℚ) ≠ 0 := by exact_mod_cast (chainN_pos d hb₁).ne'
  have hdiv_ne : (chainN d a₁ b₁ : ℚ) / (chainB b₁ : ℚ) ^ 2 ≠ 0 :=
    div_ne_zero hN₁_ne (pow_ne_zero 2 hB₁_ne)
  have hZ₁_val : padicValRat p (volumeZ Θ₁) =
      -2 * ((∏ q : Fin k, r q : ℕ) : ℤ) * padicValRat p (chainB b₁ : ℚ) := by
    rw [show volumeZ Θ₁ = ((chainN d a₁ b₁ : ℚ) / (chainB b₁ : ℚ) ^ 2) ^ (∏ q : Fin k, r q) from
        volumeZ_graphChain_prim d hr a₁ (fun q => (hb₁ q).ne'),
      padicValRat.pow ((chainN d a₁ b₁ : ℚ) / (chainB b₁ : ℚ) ^ 2),
      padicValRat.div hN₁_ne (pow_ne_zero 2 hB₁_ne),
      padicValRat.pow (chainB b₁ : ℚ),
      inert_padicValRat_chainN_eq_zero hd4 hp2 hpd hinert hgcd₁]
    push_cast; ring
  rw [hZ₁_val]; ring

/-! ### 3. Split Primes: Hensel/Newton Lifting & Simultaneous CRT -/

/-- Elementary Hensel/Newton lift for split primes `(p / d) = 1`, `p ≠ 2, p ≠ d`:
for every `k ≥ 1`, there exists `a : ℤ` with `p^k ∣ 1 + d a^2`. -/
theorem split_exists_pow_dvd_norm {d p : ℕ} [Fact d.Prime] [Fact p.Prime]
    (hd4 : d % 4 = 3) (hp2 : p ≠ 2) (hpd : p ≠ d)
    (hsplit : legendreSym d (p : ℤ) = 1) :
    ∀ k : ℕ, 1 ≤ k → ∃ a : ℤ, (p : ℤ) ^ k ∣ 1 + (d : ℤ) * a ^ 2 := by
  have hleg : legendreSym p (-(d : ℤ)) = 1 := by rw [legendreSym_neg_d_eq hd4 hp2 hpd, hsplit]
  have hne0 : ((-(d : ℤ) : ℤ) : ZMod p) ≠ 0 := by
    intro hz
    have hdvd' : (p : ℤ) ∣ -(d : ℤ) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
    have hpd' : p ∣ d := Int.natCast_dvd_natCast.mp (dvd_neg.mp hdvd')
    exact hpd (((Fact.out : d.Prime).eq_one_or_self_of_dvd p hpd').resolve_left (Fact.out : p.Prime).ne_one)
  obtain ⟨r₀, hr₀⟩ := (legendreSym.eq_one_iff p hne0).mp hleg
  -- Lift a₀ ∈ ℤ such that p ∣ 1 + d * a₀^2 and p ∤ a₀
  have hbase : ∃ a : ℤ, (p : ℤ) ∣ 1 + (d : ℤ) * a ^ 2 ∧ ¬ ((p : ℤ) ∣ a) := by
    have hr₀_ne : r₀ ≠ 0 := by
      intro hz; rw [hz, mul_zero] at hr₀; exact hne0 hr₀
    let a₀ : ℤ := (r₀⁻¹).val
    refine ⟨a₀, ?_, ?_⟩
    · have hmod : ((1 + (d : ℤ) * a₀ ^ 2 : ℤ) : ZMod p) = 0 := by
        simp only [a₀, Int.cast_add, Int.cast_one, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
          ZMod.natCast_zmod_val]
        have hd_eq : (d : ZMod p) = -(r₀ * r₀) := by
          have := congrArg Neg.neg hr₀; simpa using this
        rw [hd_eq]
        field_simp [hr₀_ne]
        ring
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod
    · intro hpa
      have hz : (a₀ : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd a₀ p).mpr hpa
      simp only [a₀, Int.cast_natCast, ZMod.natCast_zmod_val] at hz
      exact (inv_ne_zero hr₀_ne) hz
  -- Inductive Hensel/Newton step preserving p ∤ a
  have hind : ∀ m : ℕ, ∃ a : ℤ, (p : ℤ) ^ (m + 1) ∣ 1 + (d : ℤ) * a ^ 2 ∧ ¬ ((p : ℤ) ∣ a) := by
    intro m
    induction m with
    | zero => simpa using hbase
    | succ m ih =>
      obtain ⟨a, hdvd, hpa⟩ := ih
      obtain ⟨q, hq⟩ := hdvd
      have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
      have h2da_ne : ((2 * (d : ℤ) * a : ℤ) : ZMod p) ≠ 0 := by
        intro hz
        have hdiv : (p : ℤ) ∣ 2 * (d : ℤ) * a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hz
        rcases hpZ.dvd_or_dvd hdiv with h2d | ha'
        · rcases hpZ.dvd_or_dvd h2d with h2 | hd'
          · exact hp2 (((Nat.prime_two).eq_one_or_self_of_dvd p
              (Int.natCast_dvd_natCast.mp h2)).resolve_left (Fact.out : p.Prime).ne_one)
          · exact hpd (((Fact.out : d.Prime).eq_one_or_self_of_dvd p
              (Int.natCast_dvd_natCast.mp hd')).resolve_left (Fact.out : p.Prime).ne_one)
        · exact hpa ha'
      let sZ : ZMod p := -((q : ZMod p) * ((2 * (d : ℤ) * a : ℤ) : ZMod p)⁻¹)
      let s : ℤ := sZ.val
      refine ⟨a + s * (p : ℤ) ^ (m + 1), ?_, ?_⟩
      · have hcong : (p : ℤ) ∣ q + 2 * (d : ℤ) * a * s := by
          apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
          simp only [s, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val, sZ]
          have h2da_ne' : (2 : ZMod p) * (d : ZMod p) * (a : ZMod p) ≠ 0 := by
            simpa using h2da_ne
          push_cast
          rw [mul_neg, mul_comm ((2 : ZMod p) * d * a), mul_assoc,
              inv_mul_cancel₀ h2da_ne', mul_one, add_neg_cancel]
        obtain ⟨t, ht⟩ := hcong
        refine ⟨t + (d : ℤ) * s ^ 2 * (p : ℤ) ^ m, ?_⟩
        have hexp : 1 + (d : ℤ) * (a + s * (p : ℤ) ^ (m + 1)) ^ 2 =
            (1 + (d : ℤ) * a ^ 2) + 2 * (d : ℤ) * a * s * (p : ℤ) ^ (m + 1) +
            (d : ℤ) * s ^ 2 * ((p : ℤ) ^ (m + 1)) ^ 2 := by ring
        rw [hexp, hq]
        have hstep : (p : ℤ) ^ (m + 1) * q + 2 * (d : ℤ) * a * s * (p : ℤ) ^ (m + 1) =
            (p : ℤ) ^ (m + 1) * (q + 2 * (d : ℤ) * a * s) := by ring
        rw [hstep, ht]
        ring
      · intro hpa'
        have hpm : (p : ℤ) ∣ s * (p : ℤ) ^ (m + 1) :=
          dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero m)) s
        exact hpa ((dvd_add_left hpm).mp hpa')
  intro k hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  exact (hind m).imp fun a ha => ha.1

/-- Simultaneous CRT realization for any finite set `S` of distinct split primes `p ≠ 2, d`:
there exists a single integer `a` with `p^k ∣ 1 + d a^2` for every `p ∈ S`. -/
theorem split_finset_simultaneous_pow_dvd {d : ℕ} [Fact d.Prime] (hd4 : d % 4 = 3)
    (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ d ∧ legendreSym d (p : ℤ) = 1)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ a : ℤ, ∀ p ∈ S, (p : ℤ) ^ k ∣ 1 + (d : ℤ) * a ^ 2 := by
  classical
  induction S using Finset.induction with
  | empty => exact ⟨0, fun p hp => absurd hp (Finset.notMem_empty p)⟩
  | @insert p₀ S hp₀ ih =>
    have hp₀_spec := hS p₀ (Finset.mem_insert_self p₀ S)
    have hS_spec : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ d ∧ legendreSym d (p : ℤ) = 1 :=
      fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have : Fact p₀.Prime := ⟨hp₀_spec.1⟩
    obtain ⟨a₀, ha₀⟩ := split_exists_pow_dvd_norm hd4 hp₀_spec.2.1 hp₀_spec.2.2.1 hp₀_spec.2.2.2 k hk
    obtain ⟨a₁, ha₁⟩ := ih hS_spec
    let M₁ : ℕ := ∏ p ∈ S, p ^ k
    have hcop : Nat.Coprime (p₀ ^ k) M₁ := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hp_prime : p.Prime := (hS_spec p hp).1
      have hne : p₀ ≠ p := fun h => hp₀ (h ▸ hp)
      exact ((Nat.coprime_primes hp₀_spec.1 hp_prime).mpr hne).pow k k
    have hbez : (p₀ ^ k : ℤ) * Int.gcdA (p₀ ^ k : ℤ) (M₁ : ℤ) +
        (M₁ : ℤ) * Int.gcdB (p₀ ^ k : ℤ) (M₁ : ℤ) = 1 := by
      have hg : Int.gcd (p₀ ^ k : ℤ) (M₁ : ℤ) = 1 := by
        simpa [Int.gcd] using hcop
      have h := Int.gcd_eq_gcd_ab (p₀ ^ k : ℤ) (M₁ : ℤ)
      rw [hg] at h
      exact h.symm
    let a : ℤ := a₀ * (M₁ : ℤ) * Int.gcdB (p₀ ^ k : ℤ) (M₁ : ℤ) +
        a₁ * (p₀ ^ k : ℤ) * Int.gcdA (p₀ ^ k : ℤ) (M₁ : ℤ)
    refine ⟨a, fun p hp => ?_⟩
    rcases Finset.mem_insert.mp hp with rfl | hpS
    · have ha_mod : (p ^ k : ℤ) ∣ a - a₀ := by
        refine ⟨(a₁ - a₀) * Int.gcdA (p ^ k : ℤ) (M₁ : ℤ), ?_⟩
        dsimp [a]
        linear_combination a₀ * hbez
      obtain ⟨c, hc⟩ := ha_mod
      have hdiff : (1 + (d : ℤ) * a ^ 2) - (1 + (d : ℤ) * a₀ ^ 2) =
          (p : ℤ) ^ k * ((d : ℤ) * c * (a + a₀)) := by
        have haeq : a = a₀ + (p : ℤ) ^ k * c := by linarith
        rw [haeq]; ring
      have hd_sub : (p : ℤ) ^ k ∣ (1 + (d : ℤ) * a ^ 2) - (1 + (d : ℤ) * a₀ ^ 2) :=
        ⟨(d : ℤ) * c * (a + a₀), hdiff⟩
      have hsum := dvd_add hd_sub ha₀
      rwa [sub_add_cancel] at hsum
    · have hpk_dvd_M : (p : ℤ) ^ k ∣ (M₁ : ℤ) := by
        have hN : p ^ k ∣ M₁ := Finset.dvd_prod_of_mem (fun q => q ^ k) hpS
        exact_mod_cast hN
      have hM_diff : (M₁ : ℤ) ∣ a - a₁ := by
        refine ⟨(a₀ - a₁) * Int.gcdB (p₀ ^ k : ℤ) (M₁ : ℤ), ?_⟩
        dsimp [a]
        linear_combination a₁ * hbez
      obtain ⟨c, hc⟩ := dvd_trans hpk_dvd_M hM_diff
      have hdiff : (1 + (d : ℤ) * a ^ 2) - (1 + (d : ℤ) * a₁ ^ 2) =
          (p : ℤ) ^ k * ((d : ℤ) * c * (a + a₁)) := by
        have haeq : a = a₁ + (p : ℤ) ^ k * c := by linarith
        rw [haeq]; ring
      have hd_sub : (p : ℤ) ^ k ∣ (1 + (d : ℤ) * a ^ 2) - (1 + (d : ℤ) * a₁ ^ 2) :=
        ⟨(d : ℤ) * c * (a + a₁), hdiff⟩
      have hsum := dvd_add hd_sub (ha₁ p hpS)
      rwa [sub_add_cancel] at hsum

/-! ### 4. Producer-Weight Mismatch Summary -/

theorem producer_weight_inert {d p : ℕ} [Fact d.Prime] (hinert : legendreSym d (p : ℤ) = -1) :
    (1 - (legendreSym d (p : ℤ) : ℝ)) * Real.log (p : ℝ) = 2 * Real.log (p : ℝ) := by
  rw [hinert]; push_cast; ring

theorem producer_weight_split {d p : ℕ} [Fact d.Prime] (hsplit : legendreSym d (p : ℤ) = 1) :
    (1 - (legendreSym d (p : ℤ) : ℝ)) * Real.log (p : ℝ) = 0 := by
  rw [hsplit]; push_cast; ring

end GreenV11.B2.QuadraticChannels
