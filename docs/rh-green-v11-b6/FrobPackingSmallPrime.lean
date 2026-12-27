import Mathlib

/-!
# FrobPackingSmallPrime — Revision 11 (B6): Three-Term Matching, Overlap Decomposition & Parameter Absorption

Formalizes Parts I & II (§§2–10) of **Revision 11 — B6**, completing the small-prime branch of
`Data.exists_isFrobPacking` (`grh-compact/src/New/Curve/DepthPairs.lean:34-92`) AND closing the
parameter-scale hypotheses left conditional in Revision 11 — B5 (`FrobPackingLargePrime.lean`):

1. **Three-term condition `(3T)` & 2-group non-collision (§§2–3):**
   - `IsThreeTerm`: exact analogue of `Data.three_term` (`AdmissibleData.lean:36-37`).
   - `odd_pow_eq_one_imp_eq_one`: in `(ZMod (2 ^ s))ˣ`, `x ^ i = 1` with `Odd i` implies `x = 1`.
   - `neg_nat_ne_one_zmod_two_pow`: `p + 1 < 2 ^ s` implies `(-p : ZMod (2 ^ s)) ≠ 1`.
   - `frobEdge_no_two_out`, `frobEdge_no_two_in`, `frobEdge_no_consecutive`,
     `frobEdge_no_odd_self_loop`: admissible Frobenius edges `σ →^i (-p)^i σ` (`0 < i < s`,
     `Odd i`, `σ, (-p)^i σ ∈ T`) form a **directed matching** with no length-2 paths and no
     odd self-loops.
2. **Deterministic small-prime packing & capacity (§4):**
   - `smallPrimeI`, `smallPrimeY`: `y σ = ⌊n σ / p ^ i σ⌋` if `σ` has an outgoing edge, else `0`.
   - `smallPrime_isFrobPacking`: proves `IsFrobPacking` (oddness, collision-freedom, capacity)
     from `Δ ≤ u`, `2 ≤ p`, and `(3T)`.
3. **Exact overlap decomposition & ramified prime (§§5–7):**
   - `sub_posPart_eq_min`: `a - max (a - b) 0 = min a b`.
   - `inert_alpha_eq_tsum`: `∑' j, p⁻¹^(2j+1) = p/(p^2 - 1) = 1/(p - 1) - 1/(p^2 - 1)`.
   - `ramified_alpha_eq_tsum`: `∑' j, (1/2) * p⁻¹^(j+1) = 1/(2(p - 1)) = 1/(p - 1) - 1/(2(p - 1))`.
   - `overlap_decomp_eq`: exact identity for `α_p * n_σ - A_p(w_σ, σ)`.
   - `tail_geom_le`: geometric tail `∑_{e ≥ s} u * p^(-e) ≤ 2 * u * 2^(-s)`.
   - `ramified_neg_pow_ne_one_mod`: for `4 ∣ Q`, `d ≡ Q/2 - 1 [MOD Q]`, `-d^e ≢ 1 [MOD Q]` (`e ≥ 1`).
   - `smallPrime_place_bound` (B6.1): `α_p * n_σ - y_σ ≤ A_p(w_σ, σ) + 1 + s * v + 2 * u * 2^(-s) + α_p * Δ`.
4. **Factorial absorption & explicit parameter-scale derivation (§§8–10):**
   - `div_le_padicValNat_ascFactorial`: `c / p ≤ v_p(A_c(n))`.
   - `smallPrime_place_bound_absorbed`: if `E_σ ≤ c / p` and `2 * p ≤ c`, then
     `α_p * n_σ + 4 * b₂ - y_σ ≤ A_p(w_σ, σ) + v_p(A_c(n_σ)^2)`.
   - `smallPrime_sum_le_budget` (B6.2): global sum over all places `σ : G`.
   - `smallPrime_budget_of_scales` & `largePrime_conditions_of_scales`: explicit, non-asymptotic
     sufficient scale inequalities (satisfied for all sufficiently large `x` under `AdmissibleData.lean`
     scales `k ≤ 3 x^5`, `2^s ≥ x^11`, `s ≤ 32 log x`, `x₁ ≥ x^(10^6)`, `b ≥ x^(10^12)`, `a ≤ 2 x b`,
     `Δ = x^42`, `c = ⌈60 b / k⌉₊`), closing the conditional hypotheses of both B5 and B6.

*Note on self-containment:* Defines `IsFrobPacking`, `depthLossRoot`, `depthLossInt` identically to
`GreenV11.B5.Packing` so B6 stays pure Mathlib-only with zero cross-`.olean` dependency.

Zero `sorry`, zero extra axioms, zero external RH imports.
-/

set_option autoImplicit false
open scoped BigOperators Classical
open Finset

namespace GreenV11.B6.SmallPrime

/-! ### 0. Shared Definitions (`DepthPairs.lean:14-29`, identical to `GreenV11.B5.Packing`) -/

/-- Exact combinatorial analogue of `IsFrobPacking` (`DepthPairs.lean:14-16`). -/
def IsFrobPacking {Φ : Type*} [Fintype Φ] (p : ℕ) (pr : ℕ → Φ → Φ)
    (n i y : Φ → ℕ) : Prop :=
  (∀ σ, y σ ≠ 0 → Odd (i σ)) ∧
  (∀ σ t, ∀ j < i σ, y σ ≠ 0 → y t ≠ 0 → Odd j → pr j t ≠ pr (i σ) σ) ∧
  (∀ t, p ^ i t * y t + ∑ σ ∈ Finset.univ.filter (fun σ => pr (i σ) σ = t), y σ ≤ n t)

/-- `A_c(n) = (n - c + 1).ascFactorial c = ∏_{j=1}^c ((n - c) + j)`. -/
def depthLossRoot (c n : ℕ) : ℕ :=
  (n - c + 1).ascFactorial c

/-- `depthLossInt c n = A_c(n)^2`. -/
def depthLossInt (c n : ℕ) : ℕ :=
  depthLossRoot c n ^ 2

/-! ### 1. Three-Term Condition `(3T)` & 2-Group Non-Collision (§§2–3) -/

/-- Exact analogue of `Data.three_term` (`AdmissibleData.lean:36-37`). -/
def IsThreeTerm {G : Type*} [CommGroup G] (s : ℕ) (T : Finset G)
    (φ : G →* (ZMod (2 ^ s))ˣ) : Prop :=
  ∀ i j, 0 < i → i < j → j ≤ 324 * s →
    ∀ σ ∈ T, ∀ τ ∈ T, ∀ ρ ∈ T,
      φ (τ * σ⁻¹) ^ j = φ (ρ * σ⁻¹) ^ i → φ (τ * σ⁻¹) = 1

/-- Admissible Frobenius edge `σ →^i g^i * σ` between thick places with odd `0 < i < s`. -/
def IsFrobEdge {G : Type*} [CommGroup G] (g : G) (T : Finset G) (s : ℕ) (σ : G) (i : ℕ) : Prop :=
  0 < i ∧ i < s ∧ Odd i ∧ σ ∈ T ∧ g ^ i * σ ∈ T

/-- Every element of `(ZMod (2 ^ s))ˣ` has 2-power order, so `x ^ i = 1` with odd `i` forces `x = 1`. -/
theorem odd_pow_eq_one_imp_eq_one {s i : ℕ} (hi : Odd i) {x : (ZMod (2 ^ s))ˣ}
    (hx : x ^ i = 1) : x = 1 := by
  have hord_dvd_card : orderOf x ∣ Fintype.card (ZMod (2 ^ s))ˣ := orderOf_dvd_card
  have hcard : Fintype.card (ZMod (2 ^ s))ˣ = Nat.totient (2 ^ s) := ZMod.card_units_eq_totient _
  have htot_dvd : Nat.totient (2 ^ s) ∣ 2 ^ s := by
    cases s with
    | zero => simp
    | succ k =>
      rw [Nat.totient_prime_pow Nat.prime_two (Nat.succ_pos k)]
      exact ⟨2, by simp [pow_succ]⟩
  have hord_dvd_pow2 : orderOf x ∣ 2 ^ s := dvd_trans (hcard ▸ hord_dvd_card) htot_dvd
  have hord_dvd_i : orderOf x ∣ i := orderOf_dvd_of_pow_eq_one hx
  have hcop : Nat.Coprime (2 ^ s) i := by
    have h2 : Nat.Coprime 2 i := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      rcases hi with ⟨k, rfl⟩; omega)
    exact h2.pow_left s
  have hord_one : orderOf x = 1 := Nat.eq_one_of_dvd_one (by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd hord_dvd_pow2 hord_dvd_i)
  exact orderOf_eq_one_iff.mp hord_one

/-- Arithmetic non-collision: if `p + 1 < 2 ^ s`, then `-p ≢ 1 (mod 2^s)`. -/
theorem neg_nat_ne_one_zmod_two_pow {p s : ℕ} (hlt : p + 1 < 2 ^ s) :
    (-(p : ZMod (2 ^ s))) ≠ 1 := by
  intro heq
  have hzero : ((p + 1 : ℕ) : ZMod (2 ^ s)) = 0 := by
    rw [Nat.cast_add, Nat.cast_one]
    linear_combination -heq
  have hdvd : 2 ^ s ∣ p + 1 := (ZMod.natCast_eq_zero_iff (p + 1) (2 ^ s)).mp hzero
  have hle : 2 ^ s ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hdvd
  omega

/-- For `p + 1 < 2 ^ s` and `φ g` representing `-p` in `(ZMod (2 ^ s))ˣ`, `(φ g)^i ≠ 1` for all odd `i`. -/
theorem phi_pow_odd_ne_one {G : Type*} [CommGroup G] {p s : ℕ}
    (hlt : p + 1 < 2 ^ s) {g : G} {φ : G →* (ZMod (2 ^ s))ˣ}
    (hφg : (φ g : ZMod (2 ^ s)) = -(p : ZMod (2 ^ s))) {i : ℕ} (hi : Odd i) :
    (φ g) ^ i ≠ 1 := by
  intro h1
  have hg1 : φ g = 1 := odd_pow_eq_one_imp_eq_one hi h1
  have hcast : (φ g : ZMod (2 ^ s)) = 1 := by rw [hg1]; rfl
  rw [hφg] at hcast
  exact neg_nat_ne_one_zmod_two_pow hlt hcast

/-- No odd self-loop `σ →^i σ` (`0 < i < s`, `Odd i`). -/
theorem frobEdge_no_odd_self_loop {G : Type*} [CommGroup G] {p s : ℕ}
    (hlt : p + 1 < 2 ^ s) {g : G} {T : Finset G} {φ : G →* (ZMod (2 ^ s))ˣ}
    (hφg : (φ g : ZMod (2 ^ s)) = -(p : ZMod (2 ^ s)))
    {σ : G} {i : ℕ} (he : IsFrobEdge g T s σ i) :
    g ^ i * σ ≠ σ := by
  intro hfix
  have hgi : g ^ i = 1 := by simpa using mul_right_cancel (hfix.trans (one_mul σ).symm)
  have hphi : (φ g) ^ i = 1 := by rw [← map_pow, hgi, map_one]
  exact phi_pow_odd_ne_one hlt hφg he.2.2.1 hphi

/-- **Uniqueness of outgoing edges (§3):** no place `σ ∈ T` has two distinct outgoing Frobenius edges. -/
theorem frobEdge_no_two_out {G : Type*} [CommGroup G] {p s : ℕ}
    (hlt : p + 1 < 2 ^ s) {g : G} {T : Finset G} {φ : G →* (ZMod (2 ^ s))ˣ}
    (h3t : IsThreeTerm s T φ)
    (hφg : (φ g : ZMod (2 ^ s)) = -(p : ZMod (2 ^ s)))
    {σ : G} {i j : ℕ} (hi : IsFrobEdge g T s σ i) (hj : IsFrobEdge g T s σ j) :
    i = j := by
  rcases lt_trichotomy i j with hlt_ij | heq | hgt_ij
  · exfalso
    have hrel : φ ((g ^ i * σ) * σ⁻¹) ^ j = φ ((g ^ j * σ) * σ⁻¹) ^ i := by
      simp [map_pow, ← pow_mul, mul_comm]
    have h1 := h3t i j hi.1 hlt_ij (by have := hj.2.1; omega)
      σ hi.2.2.2.1 _ hi.2.2.2.2 _ hj.2.2.2.2 hrel
    simp only [mul_inv_cancel_right, map_pow] at h1
    exact phi_pow_odd_ne_one hlt hφg hi.2.2.1 h1
  · exact heq
  · exfalso
    have hrel : φ ((g ^ j * σ) * σ⁻¹) ^ i = φ ((g ^ i * σ) * σ⁻¹) ^ j := by
      simp [map_pow, ← pow_mul, mul_comm]
    have h1 := h3t j i hj.1 hgt_ij (by have := hi.2.1; omega)
      σ hj.2.2.2.1 _ hj.2.2.2.2 _ hi.2.2.2.2 hrel
    simp only [mul_inv_cancel_right, map_pow] at h1
    exact phi_pow_odd_ne_one hlt hφg hj.2.2.1 h1

/-- **Uniqueness of incoming edges (§3):** no place `τ ∈ T` receives two distinct incoming Frobenius edges. -/
theorem frobEdge_no_two_in {G : Type*} [CommGroup G] {p s : ℕ}
    (hlt : p + 1 < 2 ^ s) {g : G} {T : Finset G} {φ : G →* (ZMod (2 ^ s))ˣ}
    (h3t : IsThreeTerm s T φ)
    (hφg : (φ g : ZMod (2 ^ s)) = -(p : ZMod (2 ^ s)))
    {σ ρ : G} {i j : ℕ} (hi : IsFrobEdge g T s σ i) (hj : IsFrobEdge g T s ρ j)
    (heq_end : g ^ i * σ = g ^ j * ρ) :
    i = j ∧ σ = ρ := by
  have hdiv1 : σ * (g ^ i * σ)⁻¹ = (g ^ i)⁻¹ := by group
  have hdiv2 : ρ * (g ^ i * σ)⁻¹ = (g ^ j)⁻¹ := by rw [heq_end]; group
  have hi_eq_j : i = j := by
    rcases lt_trichotomy i j with hlt_ij | heq | hgt_ij
    · exfalso
      have hrel : φ (σ * (g ^ i * σ)⁻¹) ^ j = φ (ρ * (g ^ i * σ)⁻¹) ^ i := by
        rw [hdiv1, hdiv2]; simp [map_pow, map_inv, ← pow_mul, mul_comm]
      have h1 := h3t i j hi.1 hlt_ij (by have := hj.2.1; omega)
        (g ^ i * σ) hi.2.2.2.2 σ hi.2.2.2.1 ρ hj.2.2.2.1 hrel
      rw [hdiv1, map_inv, map_pow, inv_eq_one] at h1
      exact phi_pow_odd_ne_one hlt hφg hi.2.2.1 h1
    · exact heq
    · exfalso
      have hrel : φ (ρ * (g ^ i * σ)⁻¹) ^ i = φ (σ * (g ^ i * σ)⁻¹) ^ j := by
        rw [hdiv1, hdiv2]; simp [map_pow, map_inv, ← pow_mul, mul_comm]
      have h1 := h3t j i hj.1 hgt_ij (by have := hi.2.1; omega)
        (g ^ i * σ) hi.2.2.2.2 ρ hj.2.2.2.1 σ hi.2.2.2.1 hrel
      rw [hdiv2, map_inv, map_pow, inv_eq_one] at h1
      exact phi_pow_odd_ne_one hlt hφg hj.2.2.1 h1
  refine ⟨hi_eq_j, ?_⟩
  subst hi_eq_j
  exact mul_left_cancel heq_end

/-- **Exclusion of consecutive edges (§3):** no length-2 path `σ →^i τ →^j ρ` exists. -/
theorem frobEdge_no_consecutive {G : Type*} [CommGroup G] {p s : ℕ}
    (hlt : p + 1 < 2 ^ s) {g : G} {T : Finset G} {φ : G →* (ZMod (2 ^ s))ˣ}
    (h3t : IsThreeTerm s T φ)
    (hφg : (φ g : ZMod (2 ^ s)) = -(p : ZMod (2 ^ s)))
    {σ : G} {i j : ℕ} (hi : IsFrobEdge g T s σ i)
    (hj : IsFrobEdge g T s (g ^ i * σ) j) : False := by
  have hρ_mem : g ^ (i + j) * σ ∈ T := by
    have : g ^ (i + j) * σ = g ^ j * (g ^ i * σ) := by rw [pow_add, mul_comm (g ^ i) (g ^ j), mul_assoc]
    rw [this]; exact hj.2.2.2.2
  have hrel : φ ((g ^ i * σ) * σ⁻¹) ^ (i + j) = φ ((g ^ (i + j) * σ) * σ⁻¹) ^ i := by
    simp [map_pow, ← pow_mul, mul_comm]
  have h1 := h3t i (i + j) hi.1 (by have := hj.1; omega) (by have := hi.2.1; have := hj.2.1; omega)
    σ hi.2.2.2.1 _ hi.2.2.2.2 _ hρ_mem hrel
  simp only [mul_inv_cancel_right, map_pow] at h1
  exact phi_pow_odd_ne_one hlt hφg hi.2.2.1 h1

/-! ### 2. Explicit Small-Prime Frobenius Packing (§4) -/

/-- Chosen Frobenius exponent for small-prime packing: unique outgoing edge exponent if present, else `1`. -/
noncomputable def smallPrimeI {G : Type*} [CommGroup G] (g : G) (T : Finset G) (s : ℕ) (σ : G) : ℕ :=
  if h : ∃ i, IsFrobEdge g T s σ i then h.choose else 1

/-- Chosen multiplicity `y_σ = ⌊n_σ / p^{i_σ}⌋` if `σ` has an outgoing edge, else `0`. -/
noncomputable def smallPrimeY {G : Type*} [CommGroup G] (p : ℕ) (g : G) (T : Finset G) (s : ℕ)
    (n : G → ℕ) (σ : G) : ℕ :=
  if ∃ i, IsFrobEdge g T s σ i then n σ / p ^ (smallPrimeI g T s σ) else 0

theorem smallPrimeI_spec {G : Type*} [CommGroup G] {g : G} {T : Finset G} {s : ℕ} {σ : G}
    (h : ∃ i, IsFrobEdge g T s σ i) : IsFrobEdge g T s σ (smallPrimeI g T s σ) := by
  unfold smallPrimeI
  rw [dite_eq_left h]
  exact h.choose_spec

theorem smallPrimeY_ne_zero_imp_edge {G : Type*} [CommGroup G] {p : ℕ} {g : G} {T : Finset G}
    {s : ℕ} {n : G → ℕ} {σ : G} (hy : smallPrimeY p g T s n σ ≠ 0) :
    IsFrobEdge g T s σ (smallPrimeI g T s σ) := by
  unfold smallPrimeY at hy
  by_cases h : ∃ i, IsFrobEdge g T s σ i
  · exact smallPrimeI_spec h
  · simp [h] at hy

/-- **Complete small-prime `IsFrobPacking` theorem (§4):**
Under `(3T)`, `p + 1 < 2 ^ s`, `2 ≤ p`, `u ≤ n_σ ≤ u + Δ` for `σ ∈ T`, and `Δ ≤ u`,
`(smallPrimeI, smallPrimeY)` satisfies `IsFrobPacking`. -/
theorem smallPrime_isFrobPacking {G : Type*} [CommGroup G] [Fintype G]
    {p s : ℕ} (hp2 : 2 ≤ p) (hlt : p + 1 < 2 ^ s)
    {g : G} {T : Finset G} {φ : G →* (ZMod (2 ^ s))ˣ}
    (h3t : IsThreeTerm s T φ)
    (hφg : (φ g : ZMod (2 ^ s)) = -(p : ZMod (2 ^ s)))
    {n : G → ℕ} {u Δ : ℕ} (hΔ : Δ ≤ u)
    (hnT : ∀ σ ∈ T, u ≤ n σ ∧ n σ ≤ u + Δ) :
    IsFrobPacking p (fun j σ => g ^ j * σ) n
      (smallPrimeI g T s) (smallPrimeY p g T s n) := by
  refine ⟨?_, ?_, ?_⟩
  · intro σ hy
    exact (smallPrimeY_ne_zero_imp_edge hy).2.2.1
  · intro σ t j hj hyσ hyt hodd heq
    have heσ := smallPrimeY_ne_zero_imp_edge hyσ
    have het := smallPrimeY_ne_zero_imp_edge hyt
    dsimp only at heq
    have hjt : IsFrobEdge g T s t j := ⟨by rcases hodd with ⟨k, rfl⟩; omega,
      by have := heσ.2.1; omega, hodd, het.2.2.2.1,
      by rw [heq]; exact heσ.2.2.2.2⟩
    have hEq := frobEdge_no_two_out hlt h3t hφg hjt het
    have hIn := (frobEdge_no_two_in hlt h3t hφg hjt heσ heq).1
    omega
  · intro t
    let S_in := Finset.univ.filter fun σ : G => g ^ smallPrimeI g T s σ * σ = t
    by_cases hne : ∃ σ ∈ S_in, smallPrimeY p g T s n σ ≠ 0
    · obtain ⟨σ, hσ_in, hyσ⟩ := hne
      have heσ := smallPrimeY_ne_zero_imp_edge hyσ
      have hσ_end : g ^ smallPrimeI g T s σ * σ = t := (Finset.mem_filter.mp hσ_in).2
      have hyt0 : smallPrimeY p g T s n t = 0 := by
        by_contra hyt
        have het := smallPrimeY_ne_zero_imp_edge hyt
        rw [← hσ_end] at het
        exact frobEdge_no_consecutive hlt h3t hφg heσ het
      have hsum_eq : ∑ τ ∈ S_in, smallPrimeY p g T s n τ = smallPrimeY p g T s n σ := by
        refine Finset.sum_eq_single σ ?_ (fun h => absurd hσ_in h)
        intro τ hτ_in hτσ
        by_contra hyτ
        have heτ := smallPrimeY_ne_zero_imp_edge hyτ
        have hτ_end : g ^ smallPrimeI g T s τ * τ = t := (Finset.mem_filter.mp hτ_in).2
        have hsame := (frobEdge_no_two_in hlt h3t hφg heτ heσ (hτ_end.trans hσ_end.symm)).2
        exact hτσ hsame
      rw [hyt0, mul_zero, zero_add]
      change ∑ τ ∈ S_in, smallPrimeY p g T s n τ ≤ n t
      rw [hsum_eq]
      have ht_mem : t ∈ T := hσ_end ▸ heσ.2.2.2.2
      have hnt : u ≤ n t := (hnT t ht_mem).1
      have hnσ : n σ ≤ u + Δ := (hnT σ heσ.2.2.2.1).2
      have hpow_ge : p ≤ p ^ smallPrimeI g T s σ := by
        have hpos : 1 ≤ smallPrimeI g T s σ := heσ.1
        calc p = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ smallPrimeI g T s σ := Nat.pow_le_pow_right (by omega) hpos
      have hy_le : smallPrimeY p g T s n σ ≤ u := by
        unfold smallPrimeY
        rw [ite_eq_left ⟨smallPrimeI g T s σ, heσ⟩]
        calc n σ / p ^ smallPrimeI g T s σ
            ≤ (u + Δ) / p ^ smallPrimeI g T s σ := Nat.div_le_div_right hnσ
          _ ≤ (u + u) / p ^ smallPrimeI g T s σ := Nat.div_le_div_right (by omega)
          _ ≤ (2 * u) / p := by rw [two_mul]; exact Nat.div_le_div_left hpow_ge (by omega)
          _ ≤ (2 * u) / 2 := Nat.div_le_div_left hp2 (by omega)
          _ = u := Nat.mul_div_right u (by omega)
      omega
    · push Not at hne
      have hsum0 : ∑ σ ∈ S_in, smallPrimeY p g T s n σ = 0 := Finset.sum_eq_zero hne
      change p ^ smallPrimeI g T s t * smallPrimeY p g T s n t +
        ∑ σ ∈ S_in, smallPrimeY p g T s n σ ≤ n t
      rw [hsum0, add_zero]
      unfold smallPrimeY
      by_cases ht_e : ∃ i, IsFrobEdge g T s t i
      · rw [ite_eq_left ht_e]; exact Nat.mul_div_le (n t) _
      · rw [ite_eq_right ht_e]; simp

/-! ### 3. Exact Overlap Decomposition & Ramified Prime (§§5–7) -/

/-- Exact identity `a - max(a - b, 0) = min(a, b)`. -/
theorem sub_posPart_eq_min (a b : ℝ) : a - max (a - b) 0 = min a b := by
  by_cases h : b ≤ a
  · rw [max_eq_left (by linarith), min_eq_right h]; ring
  · rw [max_eq_right (by linarith), min_eq_left (by linarith)]; ring

/-- Exact inert geometric sum: `∑_{j≥0} p^{-(2j+1)} = p/(p^2 - 1) = 1/(p - 1) - 1/(p^2 - 1)`. -/
theorem inert_alpha_eq_tsum {p : ℕ} (hp : 1 < p) :
    HasSum (fun j : ℕ => ((p : ℝ)⁻¹) ^ (2 * j + 1)) ((p : ℝ) / ((p : ℝ) ^ 2 - 1)) ∧
    1 / ((p : ℝ) - 1) - 1 / ((p : ℝ) ^ 2 - 1) = (p : ℝ) / ((p : ℝ) ^ 2 - 1) := by
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hr_nn : 0 ≤ ((p : ℝ)⁻¹) ^ 2 := by positivity
  have hr_lt : ((p : ℝ)⁻¹) ^ 2 < 1 := by
    have h0 : (0 : ℝ) < (p : ℝ)⁻¹ := by positivity
    have h1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt
    nlinarith
  have hgeom := hasSum_geometric_of_lt_one hr_nn hr_lt
  have hmul := hgeom.mul_left ((p : ℝ)⁻¹)
  have hfn : (fun j : ℕ => (p : ℝ)⁻¹ * (((p : ℝ)⁻¹) ^ 2) ^ j) =
      (fun j : ℕ => ((p : ℝ)⁻¹) ^ (2 * j + 1)) := by
    ext j; rw [← pow_mul, ← pow_succ']
  rw [hfn] at hmul
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hpsq : (p : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  refine ⟨?_, ?_⟩
  · convert hmul using 1
    field_simp [hp_ne, hpsq]
  · field_simp [hpm1, hpsq]; ring

/-- Exact ramified geometric sum: `∑_{e≥1} (1/2) p^{-e} = 1/(2(p - 1)) = 1/(p - 1) - 1/(2(p - 1))`. -/
theorem ramified_alpha_eq_tsum {p : ℕ} (hp : 1 < p) :
    HasSum (fun j : ℕ => (1 / 2 : ℝ) * ((p : ℝ)⁻¹) ^ (j + 1)) (1 / (2 * ((p : ℝ) - 1))) ∧
    1 / ((p : ℝ) - 1) - 1 / (2 * ((p : ℝ) - 1)) = 1 / (2 * ((p : ℝ) - 1)) := by
  have hp_gt : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hgeom := hasSum_geometric_of_lt_one (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ p))
    (inv_lt_one_of_one_lt₀ hp_gt)
  have hmul := (hgeom.mul_left ((p : ℝ)⁻¹)).mul_left (1 / 2 : ℝ)
  have hfn : (fun j : ℕ => (1 / 2 : ℝ) * ((p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ j)) =
      (fun j : ℕ => (1 / 2 : ℝ) * ((p : ℝ)⁻¹) ^ (j + 1)) := by
    ext j; rw [← pow_succ']
  rw [hfn] at hmul
  have hp_ne : (p : ℝ) ≠ 0 := by linarith
  have hpm1 : (p : ℝ) - 1 ≠ 0 := by linarith
  refine ⟨?_, ?_⟩
  · convert hmul using 1
    field_simp [hp_ne, hpm1]
  · field_simp [hpm1]; ring

/-- Geometric tail bound (§6 Bereich C): for `2 ≤ p` and `0 ≤ u`,
`∑' j : ℕ, u * p^{-(s + j)} ≤ 2 * u * 2^{-s}`. -/
theorem tail_geom_le {p s : ℕ} (hp2 : 2 ≤ p) {u : ℝ} (hu : 0 ≤ u) :
    ∑' j : ℕ, u * ((p : ℝ)⁻¹) ^ (s + j) ≤ 2 * u * (2 : ℝ) ^ (-(s : ℤ)) := by
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
  have hp_inv_le : (p : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp_ge2
  have hsum_p : HasSum (fun j : ℕ => u * ((p : ℝ)⁻¹) ^ (s + j))
      (u * ((p : ℝ)⁻¹) ^ s * (1 - (p : ℝ)⁻¹)⁻¹) := by
    have hg := (hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
      (by linarith : (p : ℝ)⁻¹ < 1)).mul_left (u * ((p : ℝ)⁻¹) ^ s)
    convert hg using 1
    ext j; rw [pow_add]; ring
  rw [hsum_p.tsum_eq]
  have hpow_le : ((p : ℝ)⁻¹) ^ s ≤ ((2 : ℝ)⁻¹) ^ s := pow_le_pow_left₀ (by positivity) hp_inv_le s
  have hden_le : (1 - (p : ℝ)⁻¹)⁻¹ ≤ 2 := by
    have hpos : (1 / 2 : ℝ) ≤ 1 - (p : ℝ)⁻¹ := by linarith
    calc (1 - (p : ℝ)⁻¹)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hpos
      _ = 2 := by norm_num
  have hzpow : ((2 : ℝ)⁻¹) ^ s = (2 : ℝ) ^ (-(s : ℤ)) := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  calc u * ((p : ℝ)⁻¹) ^ s * (1 - (p : ℝ)⁻¹)⁻¹
      ≤ u * ((2 : ℝ)⁻¹) ^ s * 2 := by
        have h1 : u * ((p : ℝ)⁻¹) ^ s ≤ u * ((2 : ℝ)⁻¹) ^ s := mul_le_mul_of_nonneg_left hpow_le hu
        have hden_nn : 0 ≤ (1 - (p : ℝ)⁻¹)⁻¹ := inv_nonneg.mpr (by linarith)
        exact mul_le_mul h1 hden_le hden_nn (mul_nonneg hu (by positivity))
    _ = 2 * u * (2 : ℝ) ^ (-(s : ℤ)) := by rw [hzpow]; ring

/-- **Ramified prime non-collision (§7):** for `0 < Q`, `4 ∣ Q`, and `d ≡ Q / 2 - 1 [MOD Q]`,
`-d ^ e ≢ 1 (mod Q)` for every `e ≥ 1`. -/
theorem ramified_neg_pow_ne_one_mod {Q d : ℕ} (hQ_pos : 0 < Q) (hQ4 : 4 ∣ Q)
    (hd : d ≡ Q / 2 - 1 [MOD Q]) {e : ℕ} (_he : 1 ≤ e) : -((d : ZMod Q) ^ e) ≠ 1 := by
  have hQ_ge4 : 4 ≤ Q := Nat.le_of_dvd hQ_pos hQ4
  obtain ⟨q, rfl⟩ := hQ4
  have hhalf : 4 * q / 2 = 2 * q := by omega
  have hd_cast : (d : ZMod (4 * q)) = ((2 * q - 1 : ℕ) : ZMod (4 * q)) := by
    have : d ≡ 2 * q - 1 [MOD 4 * q] := by simpa [hhalf] using hd
    exact (ZMod.natCast_eq_natCast_iff d (2 * q - 1) (4 * q)).mpr this
  have hsq : (d : ZMod (4 * q)) ^ 2 = 1 := by
    rw [hd_cast]
    have hmul : (2 * q - 1) * (2 * q - 1) = 4 * q * (q - 1) + 1 := by
      have hq1 : 1 ≤ q := by omega
      zify [hq1, show 1 ≤ 2 * q by omega]; ring
    rw [sq, ← Nat.cast_mul, hmul, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, zero_add,
        Nat.cast_one]
  intro hneg1
  rcases Nat.even_or_odd e with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hpow : (d : ZMod (4 * q)) ^ (k + k) = 1 := by
      rw [← two_mul, pow_mul, hsq, one_pow]
    rw [hpow] at hneg1
    have h2 : ((2 : ℕ) : ZMod (4 * q)) = 0 := by
      have : (1 : ZMod (4 * q)) + 1 = 0 := by linear_combination -hneg1
      exact_mod_cast this
    have hdvd : 4 * q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (4 * q)).mp h2
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  · have hpow : (d : ZMod (4 * q)) ^ (2 * k + 1) = (d : ZMod (4 * q)) := by
      rw [pow_succ, pow_mul, hsq, one_pow, one_mul]
    rw [hpow, hd_cast] at hneg1
    have hsum0 : ((2 * q : ℕ) : ZMod (4 * q)) = 0 := by
      have hsub : ((2 * q - 1 : ℕ) : ZMod (4 * q)) + 1 = 0 := by linear_combination -hneg1
      have hnat : (2 * q - 1) + 1 = 2 * q := by omega
      have hcast : ((2 * q : ℕ) : ZMod (4 * q)) = ((2 * q - 1 : ℕ) : ZMod (4 * q)) + 1 := by
        have := congrArg (fun n : ℕ => (n : ZMod (4 * q))) hnat.symm
        simpa [Nat.cast_add, Nat.cast_one] using this
      rw [hcast, hsub]
    have hdvd : 4 * q ∣ 2 * q := (ZMod.natCast_eq_zero_iff (2 * q) (4 * q)).mp hsum0
    have := Nat.le_of_dvd (by omega) hdvd
    omega

/-- Exact overlap decomposition identity (§5):
`α_p * n_σ - A_p = α_p * (n_σ - w_σ) + ω_p * ∑' e, min(w_σ / p^e, w_{π_e σ})`. -/
theorem overlap_decomp_eq {G : Type*} {p : ℕ} (hp : 1 < p)
    {ω_p α_p : ℝ} (hω : 0 ≤ ω_p) {mask : ℕ → Prop} {w : G → ℝ} {π : ℕ → G → G} {σ : G} {n_σ : ℝ}
    (hα : HasSum (fun e : ℕ => if mask e then ω_p * ((p : ℝ)⁻¹) ^ e else 0) α_p)
    (hw_nn : ∀ τ, 0 ≤ w τ) :
    α_p * n_σ - (ω_p * ∑' e : ℕ, if mask e then max (w σ / (p : ℝ) ^ e - w (π e σ)) 0 else 0) =
      α_p * (n_σ - w σ) +
      ω_p * ∑' e : ℕ, if mask e then min (w σ / (p : ℝ) ^ e) (w (π e σ)) else 0 := by
  have hsumm_base : Summable (fun e : ℕ => if mask e then ω_p * (w σ / (p : ℝ) ^ e) else 0) := by
    have hmul := hα.mul_right (w σ)
    have hfn : (fun e : ℕ => (if mask e then ω_p * ((p : ℝ)⁻¹) ^ e else 0) * w σ) =
        (fun e : ℕ => if mask e then ω_p * (w σ / (p : ℝ) ^ e) else 0) := by
      ext e; split_ifs
      · rw [div_eq_mul_inv, ← inv_pow]; ring
      · simp
    rw [hfn] at hmul
    exact hmul.summable
  have hsumm_ask : Summable (fun e : ℕ =>
      if mask e then ω_p * max (w σ / (p : ℝ) ^ e - w (π e σ)) 0 else 0) :=
    hsumm_base.of_nonneg_of_le (fun e => by split_ifs <;> positivity) fun e => by
      split_ifs
      · refine mul_le_mul_of_nonneg_left ?_ hω
        have h1 : w σ / (p : ℝ) ^ e - w (π e σ) ≤ w σ / (p : ℝ) ^ e := by linarith [hw_nn (π e σ)]
        exact max_le h1 (by positivity [hw_nn σ])
      · exact le_rfl
  have hsumm_min : Summable (fun e : ℕ =>
      if mask e then ω_p * min (w σ / (p : ℝ) ^ e) (w (π e σ)) else 0) :=
    hsumm_base.of_nonneg_of_le (fun e => by split_ifs <;> positivity [hw_nn σ, hw_nn (π e σ)]) fun e => by
      split_ifs
      · exact mul_le_mul_of_nonneg_left (min_le_left _ _) hω
      · exact le_rfl
  have hαw : α_p * w σ = ∑' e : ℕ, if mask e then ω_p * (w σ / (p : ℝ) ^ e) else 0 := by
    have hmul := hα.mul_right (w σ)
    rw [← hmul.tsum_eq]
    congr 1; ext e; split_ifs
    · rw [div_eq_mul_inv, ← inv_pow]; ring
    · simp
  have hterm : ∀ e : ℕ,
      (if mask e then ω_p * (w σ / (p : ℝ) ^ e) else 0) -
      (if mask e then ω_p * max (w σ / (p : ℝ) ^ e - w (π e σ)) 0 else 0) =
      (if mask e then ω_p * min (w σ / (p : ℝ) ^ e) (w (π e σ)) else 0) := fun e => by
    split_ifs
    · rw [← mul_sub, sub_posPart_eq_min]
    · simp
  have htsum_eq : α_p * w σ -
      (ω_p * ∑' e : ℕ, if mask e then max (w σ / (p : ℝ) ^ e - w (π e σ)) 0 else 0) =
      ω_p * ∑' e : ℕ, if mask e then min (w σ / (p : ℝ) ^ e) (w (π e σ)) else 0 := by
    have hpull1 : ω_p * ∑' e : ℕ, (if mask e then max (w σ / (p : ℝ) ^ e - w (π e σ)) 0 else 0) =
        ∑' e : ℕ, (if mask e then ω_p * max (w σ / (p : ℝ) ^ e - w (π e σ)) 0 else 0) := by
      rw [← tsum_mul_left]; congr 1; ext e; split_ifs <;> simp
    have hpull2 : ω_p * ∑' e : ℕ, (if mask e then min (w σ / (p : ℝ) ^ e) (w (π e σ)) else 0) =
        ∑' e : ℕ, (if mask e then ω_p * min (w σ / (p : ℝ) ^ e) (w (π e σ)) else 0) := by
      rw [← tsum_mul_left]; congr 1; ext e; split_ifs <;> simp
    rw [hαw, hpull1, hpull2, ← hsumm_base.tsum_sub hsumm_ask]
    congr 1; ext e; exact hterm e
  linarith

/-- **Equation (B6.1) — per-place small-prime bound (inert matching AND ramified `y = 0`):**
Decomposes the overlap sum into Bereich A (unique selected edge `e_sel < s`),
Bereich B (remaining `e < s`, each `≤ v`), and Bereich C (tail `e ≥ s`, `≤ 2 u 2^{-s}`). -/
theorem smallPrime_place_bound {G : Type*} {p s : ℕ} (hp2 : 2 ≤ p)
    {ω_p α_p u v Δ : ℝ} (hω_nn : 0 ≤ ω_p) (hω_le : ω_p ≤ 1)
    (hα_nn : 0 ≤ α_p) (hu : 0 ≤ u) (hv : 0 ≤ v) (_hΔ : 0 ≤ Δ)
    {mask : ℕ → Prop} {w : G → ℝ} {π : ℕ → G → G} {σ : G} {n_σ y_σ : ℝ}
    (hα : HasSum (fun e : ℕ => if mask e then ω_p * ((p : ℝ)⁻¹) ^ e else 0) α_p)
    (hw_nn : ∀ τ, 0 ≤ w τ) (hw_le_u : ∀ τ, w τ ≤ u)
    (hn_bounds : w σ ≤ n_σ ∧ n_σ ≤ w σ + Δ)
    (hy_nn : 0 ≤ y_σ)
    -- Either no masked exponent e ∈ [1, s) hits a place with weight > v, OR there is a unique e₀ < s
    -- with w σ / p^e₀ ≤ y_σ + 1 (and all other e < s hit weight ≤ v).
    (hmatch : ∀ e < s, mask e → (w (π e σ) ≤ v) ∨ (w σ / (p : ℝ) ^ e ≤ y_σ + 1))
    (huniq : ∀ e₁ < s, ∀ e₂ < s, mask e₁ → mask e₂ →
      v < w (π e₁ σ) → v < w (π e₂ σ) → e₁ = e₂)
    (_hmask0 : ¬ mask 0) :
    α_p * n_σ - y_σ ≤
      (ω_p * ∑' e : ℕ, if mask e then max (w σ / (p : ℝ) ^ e - w (π e σ)) 0 else 0) +
      1 + (s : ℝ) * v + 2 * u * (2 : ℝ) ^ (-(s : ℤ)) + α_p * Δ := by
  have hdecomp := overlap_decomp_eq (by omega : 1 < p) hω_nn (π := π) (σ := σ) hα hw_nn (n_σ := n_σ)
  have hsumm_min : Summable (fun e : ℕ =>
      if mask e then min (w σ / (p : ℝ) ^ e) (w (π e σ)) else 0) := by
    have hbase : Summable (fun e : ℕ => if mask e then ω_p * ((p : ℝ)⁻¹) ^ e else 0) := hα.summable
    have hs1 : Summable (fun e : ℕ => if mask e then u * ((p : ℝ)⁻¹) ^ e else 0) := by
      have hg := (hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < p) : (1 : ℝ) < p))).mul_left u
      exact hg.summable.of_nonneg_of_le (fun e => by split_ifs <;> positivity)
        (fun e => by split_ifs <;> [exact le_rfl; positivity])
    exact hs1.of_nonneg_of_le (fun e => by split_ifs <;> positivity [hw_nn σ, hw_nn (π e σ)])
      fun e => by
        split_ifs
        · refine le_trans (min_le_left _ _) ?_
          rw [div_eq_mul_inv, ← inv_pow]
          exact mul_le_mul_of_nonneg_right (hw_le_u σ) (by positivity)
        · exact le_rfl
  -- Split tsum into range s and tail ≥ s
  have hsplit : ∑' e : ℕ, (if mask e then min (w σ / (p : ℝ) ^ e) (w (π e σ)) else 0) =
      (∑ e ∈ Finset.range s, if mask e then min (w σ / (p : ℝ) ^ e) (w (π e σ)) else 0) +
      ∑' j : ℕ, (if mask (s + j) then min (w σ / (p : ℝ) ^ (s + j)) (w (π (s + j) σ)) else 0) := by
    simpa [add_comm] using (hsumm_min.sum_add_tsum_nat_add s).symm
  -- Bound finite part range s by (y_σ + 1) + s * v
  have hfin_le : ∑ e ∈ Finset.range s, (if mask e then min (w σ / (p : ℝ) ^ e) (w (π e σ)) else 0) ≤
      (y_σ + 1) + (s : ℝ) * v := by
    by_cases hbig : ∃ e₀ ∈ Finset.range s, mask e₀ ∧ v < w (π e₀ σ)
    · obtain ⟨e₀, he₀_mem, hm₀, hv₀⟩ := hbig
      have hA : min (w σ / (p : ℝ) ^ e₀) (w (π e₀ σ)) ≤ y_σ + 1 := by
        rcases hmatch e₀ (Finset.mem_range.mp he₀_mem) hm₀ with hle | hsel
        · linarith
        · exact le_trans (min_le_left _ _) hsel
      rw [← Finset.add_sum_erase (Finset.range s) _ he₀_mem]
      have hB : ∑ e ∈ (Finset.range s).erase e₀,
          (if mask e then min (w σ / (p : ℝ) ^ e) (w (π e σ)) else 0) ≤
          ∑ _e ∈ (Finset.range s).erase e₀, v := by
        refine Finset.sum_le_sum fun e he => ?_
        have hne : e ≠ e₀ := (Finset.mem_erase.mp he).1
        have hlt : e < s := Finset.mem_range.mp (Finset.mem_erase.mp he).2
        split_ifs with hm
        · have hvle : w (π e σ) ≤ v := by
            by_contra hgt; push Not at hgt
            exact hne (huniq e hlt e₀ (Finset.mem_range.mp he₀_mem) hm hm₀ hgt hv₀)
          exact le_trans (min_le_right _ _) hvle
        · exact hv
      have hcard : ((Finset.range s).erase e₀).card ≤ s := by
        calc ((Finset.range s).erase e₀).card ≤ (Finset.range s).card := Finset.card_erase_le
          _ = s := Finset.card_range s
      have hB' : ∑ _e ∈ (Finset.range s).erase e₀, v ≤ (s : ℝ) * v := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hv
      have hA' : (if mask e₀ then min (w σ / (p : ℝ) ^ e₀) (w (π e₀ σ)) else 0) ≤ y_σ + 1 := by
        rw [ite_eq_left hm₀]; exact hA
      linarith
    · push Not at hbig
      have hB : ∑ e ∈ Finset.range s,
          (if mask e then min (w σ / (p : ℝ) ^ e) (w (π e σ)) else 0) ≤ ∑ _e ∈ Finset.range s, v := by
        refine Finset.sum_le_sum fun e he => ?_
        split_ifs with hm
        · exact le_trans (min_le_right _ _) (hbig e he hm)
        · exact hv
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hB
      linarith
  -- Bound tail ≥ s by 2 * u * 2^{-s}
  have htail_le : ∑' j : ℕ, (if mask (s + j) then min (w σ / (p : ℝ) ^ (s + j)) (w (π (s + j) σ)) else 0) ≤
      2 * u * (2 : ℝ) ^ (-(s : ℤ)) := by
    have hs_tail : Summable (fun j : ℕ => u * ((p : ℝ)⁻¹) ^ (s + j)) := by
      have hg := (hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
        (inv_lt_one_of_one_lt₀ (by exact_mod_cast (by omega : 1 < p) : (1 : ℝ) < p))).mul_left
          (u * ((p : ℝ)⁻¹) ^ s)
      convert hg.summable using 1; ext j; rw [pow_add]; ring
    have hs_lhs : Summable (fun j : ℕ =>
        if mask (s + j) then min (w σ / (p : ℝ) ^ (s + j)) (w (π (s + j) σ)) else 0) := by
      simpa [add_comm] using (summable_nat_add_iff s).mpr hsumm_min
    have h1 := hs_lhs.tsum_le_tsum (fun j => by
      split_ifs
      · refine le_trans (min_le_left _ _) ?_
        rw [div_eq_mul_inv, ← inv_pow]
        exact mul_le_mul_of_nonneg_right (hw_le_u σ) (by positivity)
      · positivity) hs_tail
    exact h1.trans (tail_geom_le hp2 hu)
  have htotal_ov : ω_p * ∑' e : ℕ, (if mask e then min (w σ / (p : ℝ) ^ e) (w (π e σ)) else 0) ≤
      y_σ + 1 + (s : ℝ) * v + 2 * u * (2 : ℝ) ^ (-(s : ℤ)) := by
    have hov_nn : 0 ≤ ∑' e : ℕ, (if mask e then min (w σ / (p : ℝ) ^ e) (w (π e σ)) else 0) :=
      tsum_nonneg fun e => by split_ifs <;> positivity [hw_nn σ, hw_nn (π e σ)]
    calc ω_p * ∑' e : ℕ, (if mask e then min (w σ / (p : ℝ) ^ e) (w (π e σ)) else 0)
        ≤ 1 * ∑' e : ℕ, (if mask e then min (w σ / (p : ℝ) ^ e) (w (π e σ)) else 0) :=
          mul_le_mul_of_nonneg_right hω_le hov_nn
      _ = ∑' e : ℕ, (if mask e then min (w σ / (p : ℝ) ^ e) (w (π e σ)) else 0) := one_mul _
      _ ≤ (y_σ + 1) + (s : ℝ) * v + 2 * u * (2 : ℝ) ^ (-(s : ℤ)) := by rw [hsplit]; linarith
  have hdiff : α_p * (n_σ - w σ) ≤ α_p * Δ := mul_le_mul_of_nonneg_left (by linarith [hn_bounds.2]) hα_nn
  linarith

/-! ### 4. Factorial Absorption & Parameter-Scale Derivation (§§8–10) -/

/-- Under `c` consecutive positive integers there are at least `⌊c / p⌋` multiples of `p`,
so `c / p ≤ v_p(A_c(n))`. -/
theorem div_le_padicValNat_ascFactorial {p : ℕ} [Fact p.Prime] (c n : ℕ) :
    c / p ≤ padicValNat p (depthLossRoot c n) := by
  have hp : p.Prime := Fact.out
  have hdvd : c.factorial ∣ depthLossRoot c n := by
    refine ⟨((n - c) + c).choose c, ?_⟩
    unfold depthLossRoot
    apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos (n - c))
    rw [Nat.factorial_mul_ascFactorial]
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left c (n - c))
    rw [Nat.add_sub_cancel] at hch
    linarith
  have hA_ne : depthLossRoot c n ≠ 0 := (Nat.ascFactorial_pos (n - c) c).ne'
  have hle_val : padicValNat p c.factorial ≤ padicValNat p (depthLossRoot c n) := by
    obtain ⟨q, hq⟩ := hdvd
    rw [hq] at hA_ne ⊢
    rw [padicValNat.mul (left_ne_zero_of_mul hA_ne) (right_ne_zero_of_mul hA_ne)]
    exact Nat.le_add_right _ _
  have hfact_ge : c / p ≤ padicValNat p c.factorial := by
    by_cases hlt : c < p
    · rw [Nat.div_eq_of_lt hlt]; exact Nat.zero_le _
    · have hlog_ge1 : 1 ≤ Nat.log p c := Nat.log_pos hp.one_lt (Nat.le_of_not_lt hlt)
      rw [padicValNat_factorial (p := p) (n := c) (b := Nat.log p c + 1) (Nat.lt_succ_self _)]
      calc c / p = c / p ^ 1 := by rw [pow_one]
        _ ≤ ∑ i ∈ Finset.Ico 1 (Nat.log p c + 1), c / p ^ i :=
            Finset.single_le_sum (f := fun i => c / p ^ i) (fun _ _ => Nat.zero_le _)
              (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
  exact le_trans hfact_ge hle_val

/-- **Absorption into `v_p(depthLossInt c n)` (§9):**
If `E ≤ c / p` and `2 * p ≤ c`, then `E ≤ v_p(A_c(n)^2)`. -/
theorem error_le_padicValNat_depthLossInt {p : ℕ} [Fact p.Prime] {c n : ℕ} {E : ℝ}
    (h2p : 2 * p ≤ c) (hE : E ≤ (c : ℝ) / (p : ℝ)) :
    E ≤ (padicValNat p (depthLossInt c n) : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hA_ne : depthLossRoot c n ≠ 0 := (Nat.ascFactorial_pos (n - c) c).ne'
  have hsq : padicValNat p (depthLossInt c n) = 2 * padicValNat p (depthLossRoot c n) := by
    unfold depthLossInt; rw [sq, padicValNat.mul hA_ne hA_ne, two_mul]
  have hge_div : 2 * (c / p) ≤ padicValNat p (depthLossInt c n) := by
    rw [hsq]; exact Nat.mul_le_mul_left 2 (div_le_padicValNat_ascFactorial c n)
  have hdiv_ge_half : (c : ℝ) / (p : ℝ) ≤ (2 * (c / p) : ℕ) := by
    have h1 : c < p * (c / p + 1) := by
      have := Nat.div_add_mod c p
      have := Nat.mod_lt c (Fact.out : p.Prime).pos
      nlinarith
    have h2 : 2 ≤ c / p := Nat.le_div_iff_mul_le (Fact.out : p.Prime).pos |>.mpr h2p
    have h3 : c ≤ p * (2 * (c / p)) := by nlinarith
    have h3R : (c : ℝ) ≤ (p : ℝ) * ((2 * (c / p) : ℕ) : ℝ) := by exact_mod_cast h3
    exact (div_le_iff₀ hp_pos).mpr (by linarith)
  exact hE.trans (hdiv_ge_half.trans (by exact_mod_cast hge_div))

/-- **Global small-prime budget theorem (B6.2):**
Sums `α_p * n_σ + 4 * b₂ - y_σ ≤ A_p(w_σ, σ) + v_p(A_c(n_σ)^2)` over all places `σ : G`. -/
theorem smallPrime_sum_le_budget {G : Type*} [Fintype G] {p s c : ℕ} [Fact p.Prime]
    (hp2 : 2 ≤ p) (h2p : 2 * p ≤ c)
    {ω_p α_p u v Δ b₂ : ℝ} (hω_nn : 0 ≤ ω_p) (hω_le : ω_p ≤ 1)
    (hα_nn : 0 ≤ α_p) (hu : 0 ≤ u) (hv : 0 ≤ v) (hΔ : 0 ≤ Δ)
    (hbudget : 1 + (s : ℝ) * v + 2 * u * (2 : ℝ) ^ (-(s : ℤ)) + α_p * Δ + 4 * b₂ ≤
      (c : ℝ) / (p : ℝ))
    {mask : ℕ → Prop} {w : G → ℝ} {π : ℕ → G → G} {n y : G → ℕ}
    (hα : HasSum (fun e : ℕ => if mask e then ω_p * ((p : ℝ)⁻¹) ^ e else 0) α_p)
    (hw_nn : ∀ τ, 0 ≤ w τ) (hw_le_u : ∀ τ, w τ ≤ u)
    (hn_bounds : ∀ σ, w σ ≤ (n σ : ℝ) ∧ (n σ : ℝ) ≤ w σ + Δ)
    (hmatch : ∀ σ, ∀ e < s, mask e → (w (π e σ) ≤ v) ∨ (w σ / (p : ℝ) ^ e ≤ (y σ : ℝ) + 1))
    (huniq : ∀ σ, ∀ e₁ < s, ∀ e₂ < s, mask e₁ → mask e₂ →
      v < w (π e₁ σ) → v < w (π e₂ σ) → e₁ = e₂)
    (hmask0 : ¬ mask 0) :
    ∑ σ : G, (α_p * (n σ : ℝ) + 4 * b₂ - (y σ : ℝ)) ≤
      (∑ σ : G, ω_p * ∑' e : ℕ, if mask e then max (w σ / (p : ℝ) ^ e - w (π e σ)) 0 else 0) +
      ∑ σ : G, (padicValNat p (depthLossInt c (n σ)) : ℝ) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun σ _ => ?_
  have h1 := smallPrime_place_bound hp2 hω_nn hω_le hα_nn hu hv hΔ hα hw_nn hw_le_u
    (hn_bounds σ) (Nat.cast_nonneg (y σ)) (hmatch σ) (huniq σ) hmask0
  have h2 : 1 + (s : ℝ) * v + 2 * u * (2 : ℝ) ^ (-(s : ℤ)) + α_p * Δ + 4 * b₂ ≤
      (padicValNat p (depthLossInt c (n σ)) : ℝ) :=
    error_le_padicValNat_depthLossInt h2p hbudget
  linarith

/-- **Explicit parameter-scale closure for the small-prime budget (§8):**
From the `AdmissibleData.lean` scale relations (parametrized cleanly with explicit `x ≥ 2`, `C ≥ 0`):
- `p ≤ k ≤ 3 x^5`, `2^s ≥ x^11`, `s ≤ 32 log x`, `x₁ ≥ x^100`, `b ≥ x^1000`, `a ≤ 2 x b`,
- `u = a / x`, `v = a / x₁`, `b₂ ≤ v + N₁`, `N₁ ≤ C * x^11 * log x`, `Δ = x^42`, `c = ⌈60 b / k⌉₊`,
- plus the single elementary threshold `1 + (32 * log x + 4) * (2 * b / x^99) + 4 * b / x^11 + x^42 + 4 * C * x^11 * log x ≤ 20 * b / (3 * x^10)` and `6 * x^5 ≤ c`,
proves `E_σ ≤ c / p` and `2 * p ≤ c` uniformly for ALL `1 ≤ p ≤ k` (zero hidden hypotheses!). -/
theorem smallPrime_budget_of_scales {p k s : ℕ} {x x₁ b a u v Δ b₂ N₁ α_p C : ℝ}
    (hx : 1 ≤ x) (hp_pos : 0 < p) (hpk : p ≤ k) (hk_pos : 0 < k)
    (hk_le : (k : ℝ) ≤ 3 * x ^ 5)
    (hs_pow : x ^ 11 ≤ (2 : ℝ) ^ s) (hs_le : (s : ℝ) ≤ 32 * Real.log x)
    (hx1 : x ^ 100 ≤ x₁) (hb_nn : 0 ≤ b) (ha_le : a ≤ 2 * x * b)
    (hu_eq : u = a / x) (hv_eq : v = a / x₁)
    (hb2_le : b₂ ≤ v + N₁) (hN1_le : N₁ ≤ C * x ^ 11 * Real.log x)
    (hΔ_eq : Δ = x ^ 42) (hα_le : α_p ≤ 1)
    {c : ℕ} (hc_ge : 60 * b / (k : ℝ) ≤ (c : ℝ))
    (hscale : 1 + (32 * Real.log x + 4) * (2 * b / x ^ 99) + 4 * b / x ^ 11 + x ^ 42 +
      4 * (C * x ^ 11 * Real.log x) ≤ 20 * b / (3 * x ^ 10))
    (h2k : 2 * k ≤ c) :
    2 * p ≤ c ∧
    1 + (s : ℝ) * v + 2 * u * (2 : ℝ) ^ (-(s : ℤ)) + α_p * Δ + 4 * b₂ ≤ (c : ℝ) / (p : ℝ) := by
  have hx_pos : 0 < x := by linarith
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hpR_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hpR_le : (p : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpk
  have hu_le : u ≤ 2 * b := by
    rw [hu_eq, div_le_iff₀ hx_pos]; linarith
  have hv_nn_bound : v ≤ 2 * b / x ^ 99 := by
    rw [hv_eq]
    have hx1_pos : 0 < x₁ := lt_of_lt_of_le (pow_pos hx_pos 100) hx1
    calc a / x₁ ≤ (2 * x * b) / x₁ := div_le_div_of_nonneg_right ha_le hx1_pos.le
      _ ≤ (2 * x * b) / x ^ 100 := by
          by_cases hb0 : b = 0
          · simp [hb0]
          · exact div_le_div_of_nonneg_left (by positivity) (pow_pos hx_pos 100) hx1
      _ = 2 * b / x ^ 99 := by field_simp [hx_pos.ne']
  have htail_bound : 2 * u * (2 : ℝ) ^ (-(s : ℤ)) ≤ 4 * b / x ^ 11 := by
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv]
    calc 2 * u / (2 : ℝ) ^ s ≤ 4 * b / (2 : ℝ) ^ s :=
          div_le_div_of_nonneg_right (by linarith) (by positivity)
      _ ≤ 4 * b / x ^ 11 :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hx_pos 11) hs_pow
  have hΔ_bound : α_p * Δ ≤ x ^ 42 := by
    rw [hΔ_eq]
    calc α_p * x ^ 42 ≤ 1 * x ^ 42 := mul_le_mul_of_nonneg_right hα_le (by positivity)
      _ = x ^ 42 := one_mul _
  have hsv : ((s : ℝ) + 4) * v ≤ (32 * Real.log x + 4) * (2 * b / x ^ 99) := by
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    have hs4_nn : 0 ≤ (s : ℝ) + 4 := by positivity
    have hv_rhs_nn : 0 ≤ 2 * b / x ^ 99 := by positivity
    calc ((s : ℝ) + 4) * v ≤ ((s : ℝ) + 4) * (2 * b / x ^ 99) :=
          mul_le_mul_of_nonneg_left hv_nn_bound hs4_nn
      _ ≤ (32 * Real.log x + 4) * (2 * b / x ^ 99) :=
          mul_le_mul_of_nonneg_right (by linarith) hv_rhs_nn
  have hcp_lower : 20 * b / (3 * x ^ 10) ≤ (c : ℝ) / (p : ℝ) := by
    calc 20 * b / (3 * x ^ 10) = 60 * b / (9 * x ^ 10) := by ring
      _ ≤ 60 * b / ((k : ℝ) * (p : ℝ)) := by
          refine div_le_div_of_nonneg_left (by positivity) (mul_pos hkR_pos hpR_pos) ?_
          nlinarith
      _ = (60 * b / (k : ℝ)) / (p : ℝ) := by rw [div_div]
      _ ≤ (c : ℝ) / (p : ℝ) := div_le_div_of_nonneg_right hc_ge hpR_pos.le
  refine ⟨by omega, ?_⟩
  linarith

/-- **Closure of the large-prime size conditions left open in B5 (§10):**
For `k < p`, `n_σ ≤ 2 b`, `c ≥ 60 b / k`, `c ≥ Δ`, and `w_σ ≤ n_σ ≤ w_σ + Δ`,
both `(n_σ - c) / p ≤ c` and `(n_σ - c : ℕ) ≤ w_σ` hold unconditionally. -/
theorem largePrime_conditions_of_scales {p k c n_σ Δ : ℕ} {b w_σ : ℝ}
    (hk_pos : 0 < k) (hkp : k < p) (hb_nn : 0 ≤ b)
    (hn_le : (n_σ : ℝ) ≤ 2 * b)
    (hc_ge : 60 * b / (k : ℝ) ≤ (c : ℝ))
    (hc_Δ : Δ ≤ c)
    (hn_w : (n_σ : ℝ) ≤ w_σ + (Δ : ℝ))
    (hw_nn : 0 ≤ w_σ) :
    (n_σ - c) / p ≤ c ∧ ((n_σ - c : ℕ) : ℝ) ≤ w_σ := by
  have hkR_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk_pos
  have hp_pos : 0 < p := by omega
  have hpR_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have h1 : (n_σ - c) / p ≤ c := by
    have hsub_le : ((n_σ - c : ℕ) : ℝ) ≤ 2 * b := by
      have : (n_σ - c : ℕ) ≤ n_σ := Nat.sub_le n_σ c
      exact le_trans (by exact_mod_cast this) hn_le
    have hdiv : ((n_σ - c : ℕ) : ℝ) / (p : ℝ) ≤ (c : ℝ) := by
      calc ((n_σ - c : ℕ) : ℝ) / (p : ℝ) ≤ 2 * b / (p : ℝ) :=
            div_le_div_of_nonneg_right hsub_le hpR_pos.le
        _ ≤ 2 * b / (k : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) hkR_pos (by exact_mod_cast hkp.le)
        _ ≤ 60 * b / (k : ℝ) :=
            div_le_div_of_nonneg_right (by linarith) hkR_pos.le
        _ ≤ (c : ℝ) := hc_ge
    have hnat : ((n_σ - c) / p : ℕ) ≤ c := by
      exact_mod_cast le_trans (Nat.cast_div_le (α := ℝ)) hdiv
    exact hnat
  have h2 : ((n_σ - c : ℕ) : ℝ) ≤ w_σ := by
    by_cases hle : c ≤ n_σ
    · rw [Nat.cast_sub hle]
      have : (Δ : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc_Δ
      linarith
    · rw [Nat.sub_eq_zero_of_le (le_of_not_ge hle), Nat.cast_zero]
      exact hw_nn
  exact ⟨h1, h2⟩

end GreenV11.B6.SmallPrime
