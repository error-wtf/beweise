import Mathlib
import RationalProductFormula

/-!
# RationalFamilyHeight — Revision 11 (B1): Signed Rational Specialization of `New.HeightLe`

Formalizes the exact rational specialization of the signed height calculus (`New.HeightLe`
in the pinned external reference `lsernau/grh-lean@72fead1`):

> **IMPORTANT:** This is a **signed** height (it may be **negative**!), NOT the classical
> nonnegative logarithmic Weil height.

1. **`HeightLe y c`:** exists a common global multiplier `H ∈ ℚ^\times`, `α ∈ ℝ`, and `e_p ≥ 0`
   such that `|H| ≤ e^α`, `|H y_p|_p ≤ p^{e_p}` for all primes `p`, and
   `α + ∑_{p ∈ P} e_p log p ≤ c` for every finite prime set `P`.
2. **Algebraic rules:** monotonicity (`HeightLe.mono`), unit (`heightLe_one`),
   multiplicativity (`HeightLe.mul`), finite products (`heightLe_prod`), powers (`HeightLe.pow`).
3. **Explicit signed family height & optimal multiplier** (for finite valuation support):
   - `familyHeight y := - ∑ᶠ p : Nat.Primes, ν_p(y_p) * log p`
   - `optMultiplier y := ∏ᶠ p : Nat.Primes, p^{-ν_p(y_p)}`
   - **`heightLe_iff_familyHeight_le`:** `HeightLe y c ↔ familyHeight y ≤ c`
     (lower bound via product formula; attainability via `optMultiplier` and `e_p = 0`!).
   - Exact additivity: `familyHeight_mul`, `familyHeight_pow`, `familyHeight_prod`,
     `familyHeight_inv`, `familyHeight_div`, `familyHeight_one`.
4. **Constant families & negative-height witness:**
   - `familyHeight_const`: `familyHeight (fun _ => q) = -log |q|` for `q ≠ 0`.
   - `familyHeight_neg_example`: `y_2 = 8, y_3 = 9, y_p = 1` (`p ≠ 2, 3`) gives
     `familyHeight y = -log 72 < 0` and `optMultiplier y = 1 / 72`.

Zero `sorry`, zero extra axioms, zero external RH imports.
-/

set_option autoImplicit false
open scoped BigOperators
open Finset Real

namespace GreenV11.B1.FamilyHeight

open GreenV11.B1.ProductFormula

/-- Signed rational specialization of `New.HeightLe`:
common nonzero global multiplier `H ∈ ℚ^\times`, archimedean bound `α ∈ ℝ`, and local
nonnegative exponents `e_p ≥ 0` with `α + ∑_{p ∈ P} e_p log p ≤ c` for every finite `P`. -/
def HeightLe (y : Nat.Primes → ℚ) (c : ℝ) : Prop :=
  ∃ (H : ℚ) (α : ℝ) (e : Nat.Primes → ℝ),
    H ≠ 0 ∧
    |(H : ℝ)| ≤ Real.exp α ∧
    (∀ p : Nat.Primes, 0 ≤ e p) ∧
    (∀ p : Nat.Primes, padicAbsRat p.1 (H * y p) ≤ (p.1 : ℝ) ^ (e p)) ∧
    (∀ P : Finset Nat.Primes, α + ∑ p ∈ P, e p * Real.log (p.1 : ℝ) ≤ c)

/-- Monotonicity of `HeightLe` in the upper bound `c`. -/
theorem HeightLe.mono {y : Nat.Primes → ℚ} {c₁ c₂ : ℝ} (hle : c₁ ≤ c₂)
    (h : HeightLe y c₁) : HeightLe y c₂ := by
  obtain ⟨H, α, e, hH, hα, he_nn, hloc, hsum⟩ := h
  exact ⟨H, α, e, hH, hα, he_nn, hloc, fun P => (hsum P).trans hle⟩

/-- Unit family `y_p = 1` has height `≤ 0`. -/
theorem heightLe_one : HeightLe (fun _ => 1) 0 := by
  refine ⟨1, 0, fun _ => 0, one_ne_zero, by simp, fun _ => le_rfl, ?_, fun P => by simp⟩
  intro p; simp [padicAbsRat_one]

/-- Multiplicativity: `HeightLe y c_y ∧ HeightLe z c_z → HeightLe (y * z) (c_y + c_z)`. -/
theorem HeightLe.mul {y z : Nat.Primes → ℚ} {cy cz : ℝ}
    (hy : HeightLe y cy) (hz : HeightLe z cz) :
    HeightLe (fun p => y p * z p) (cy + cz) := by
  obtain ⟨Hy, αy, ey, hHy, hαy, hey, hly, hsy⟩ := hy
  obtain ⟨Hz, αz, ez, hHz, hαz, hez, hlz, hsz⟩ := hz
  refine ⟨Hy * Hz, αy + αz, fun p => ey p + ez p, mul_ne_zero hHy hHz, ?_,
    fun p => add_nonneg (hey p) (hez p), ?_, ?_⟩
  · rw [Rat.cast_mul, abs_mul, Real.exp_add]
    exact mul_le_mul hαy hαz (abs_nonneg _) (Real.exp_nonneg _)
  · intro p
    have hrew : Hy * Hz * (y p * z p) = (Hy * y p) * (Hz * z p) := by ring
    rw [hrew, padicAbsRat_mul p.2, Real.rpow_add (by exact_mod_cast p.2.pos)]
    exact mul_le_mul (hly p) (hlz p) (padicAbsRat_nonneg _ _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · intro P
    have hsp : ∑ p ∈ P, (ey p + ez p) * Real.log (p.1 : ℝ) =
        ∑ p ∈ P, ey p * Real.log (p.1 : ℝ) + ∑ p ∈ P, ez p * Real.log (p.1 : ℝ) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun p _ => by ring
    linarith [hsy P, hsz P]

/-- Finite products add height bounds: `∑_{j ∈ s} c_j`. -/
theorem heightLe_prod {ι : Type*} (s : Finset ι) (y : ι → Nat.Primes → ℚ) (c : ι → ℝ)
    (h : ∀ j ∈ s, HeightLe (y j) (c j)) :
    HeightLe (fun p => ∏ j ∈ s, y j p) (∑ j ∈ s, c j) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using heightLe_one
  | @insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hm := h1.mul h2
    have hfeq : (fun p : Nat.Primes => ∏ j ∈ insert a s, y j p) =
        fun p => y a p * ∏ j ∈ s, y j p := by
      ext p; exact Finset.prod_insert ha
    rw [hfeq, Finset.sum_insert ha]; exact hm

/-- Powers multiply height bounds: `HeightLe y c → HeightLe (y ^ m) (m * c)`. -/
theorem HeightLe.pow {y : Nat.Primes → ℚ} {c : ℝ} (h : HeightLe y c) (m : ℕ) :
    HeightLe (fun p => y p ^ m) ((m : ℝ) * c) := by
  induction m with
  | zero => simpa using heightLe_one
  | succ m ih =>
    have hm := ih.mul h
    have hfeq : (fun p : Nat.Primes => y p ^ (m + 1)) = fun p => y p ^ m * y p := by
      ext p; exact pow_succ (y p) m
    rw [hfeq, Nat.cast_succ, add_mul, one_mul]; exact hm

/-! ### 1. Exact Signed Family Height & Optimal Multiplier (Finite Valuation Support) -/

/-- Exact signed rational family height `𝔥(y) = -∑ᶠ p, ν_p(y_p) log p`. -/
noncomputable def familyHeight (y : Nat.Primes → ℚ) : ℝ :=
  -∑ᶠ p : Nat.Primes, (padicValRat p.1 (y p) : ℝ) * Real.log (p.1 : ℝ)

/-- Optimal common multiplier `H_*(y) = ∏ᶠ p, p^{-ν_p(y_p)}`. -/
noncomputable def optMultiplier (y : Nat.Primes → ℚ) : ℚ :=
  ∏ᶠ p : Nat.Primes, (p.1 : ℚ) ^ (-(padicValRat p.1 (y p)))

private theorem mulSupport_optMultiplier_subset {y : Nat.Primes → ℚ}
    (hfin : {p : Nat.Primes | padicValRat p.1 (y p) ≠ 0}.Finite) :
    Function.mulSupport (fun p : Nat.Primes => (p.1 : ℚ) ^ (-(padicValRat p.1 (y p)))) ⊆ hfin.toFinset := by
  intro p hp
  rw [Finset.mem_coe, Set.Finite.mem_toFinset]
  intro hz
  exact hp (by simp [hz])

theorem optMultiplier_eq_prod {y : Nat.Primes → ℚ}
    (hfin : {p : Nat.Primes | padicValRat p.1 (y p) ≠ 0}.Finite) :
    optMultiplier y = ∏ p ∈ hfin.toFinset, (p.1 : ℚ) ^ (-(padicValRat p.1 (y p))) := by
  unfold optMultiplier
  exact finprod_eq_prod_of_mulSupport_subset _ (mulSupport_optMultiplier_subset hfin)

theorem optMultiplier_ne_zero {y : Nat.Primes → ℚ}
    (hfin : {p : Nat.Primes | padicValRat p.1 (y p) ≠ 0}.Finite) :
    optMultiplier y ≠ 0 := by
  rw [optMultiplier_eq_prod hfin]
  exact Finset.prod_ne_zero_iff.mpr fun p _ => zpow_ne_zero _ (by exact_mod_cast p.2.ne_zero)

theorem padicValRat_optMultiplier {y : Nat.Primes → ℚ}
    (hfin : {p : Nat.Primes | padicValRat p.1 (y p) ≠ 0}.Finite) (q : Nat.Primes) :
    padicValRat q.1 (optMultiplier y) = -padicValRat q.1 (y q) := by
  have : Fact q.1.Prime := ⟨q.2⟩
  rw [optMultiplier_eq_prod hfin]
  have hprod_val : ∀ s : Finset Nat.Primes,
      padicValRat q.1 (∏ p ∈ s, (p.1 : ℚ) ^ (-(padicValRat p.1 (y p)))) =
        ∑ p ∈ s, padicValRat q.1 ((p.1 : ℚ) ^ (-(padicValRat p.1 (y p)))) := by
    intro s; classical
    induction s using Finset.induction with
    | empty => simp [padicValRat.one]
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        padicValRat.mul (zpow_ne_zero _ (by exact_mod_cast a.2.ne_zero))
          (Finset.prod_ne_zero_iff.mpr fun p _ => zpow_ne_zero _ (by exact_mod_cast p.2.ne_zero)), ih]
  rw [hprod_val]
  have hterm : ∀ p : Nat.Primes,
      padicValRat q.1 ((p.1 : ℚ) ^ (-(padicValRat p.1 (y p)))) =
        if p = q then -padicValRat q.1 (y q) else 0 := fun p => by
    rw [padicValRat_zpow_eq q.2 (by exact_mod_cast p.2.ne_zero)]
    by_cases heq : p = q
    · subst heq; simp [padicValRat.self p.2.one_lt]
    · have hnd : ¬q.1 ∣ p.1 := fun hd =>
        heq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 p.2).mp hd).symm)
      rw [padicValRat.of_nat, padicValNat.eq_zero_of_not_dvd hnd]; simp [heq]
  simp_rw [hterm]
  by_cases hmem : q ∈ hfin.toFinset
  · simp [hmem]
  · have hz : padicValRat q.1 (y q) = 0 := by
      by_contra hne; exact hmem ((Set.Finite.mem_toFinset hfin).mpr hne)
    simp [hz]

theorem padicAbsRat_optMultiplier_mul_eq_one {y : Nat.Primes → ℚ}
    (hy : ∀ p : Nat.Primes, y p ≠ 0)
    (hfin : {p : Nat.Primes | padicValRat p.1 (y p) ≠ 0}.Finite) (q : Nat.Primes) :
    padicAbsRat q.1 (optMultiplier y * y q) = 1 := by
  have : Fact q.1.Prime := ⟨q.2⟩
  rw [padicAbsRat_of_ne_zero q.1 (mul_ne_zero (optMultiplier_ne_zero hfin) (hy q)),
    padicValRat.mul (optMultiplier_ne_zero hfin) (hy q),
    padicValRat_optMultiplier hfin q]
  simp

theorem log_abs_optMultiplier_eq_familyHeight {y : Nat.Primes → ℚ}
    (hfin : {p : Nat.Primes | padicValRat p.1 (y p) ≠ 0}.Finite) :
    Real.log |(optMultiplier y : ℝ)| = familyHeight y := by
  rw [optMultiplier_eq_prod hfin, Rat.cast_prod, Finset.abs_prod, Real.log_prod]
  · unfold familyHeight
    have hsupp : Function.support (fun p : Nat.Primes => (padicValRat p.1 (y p) : ℝ) * Real.log (p.1 : ℝ)) ⊆
        hfin.toFinset := by
      intro p hp; rw [Finset.mem_coe, Set.Finite.mem_toFinset]; intro hz; exact hp (by simp [hz])
    rw [finsum_eq_sum_of_support_subset _ hsupp, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Rat.cast_zpow, Rat.cast_natCast, abs_zpow, abs_of_pos (by exact_mod_cast p.2.pos : (0 : ℝ) < p.1),
      Real.log_zpow]
    push_cast; ring
  · intro p _
    exact abs_ne_zero.mpr (by rw [Rat.cast_zpow]; exact zpow_ne_zero _ (by exact_mod_cast p.2.ne_zero))

/-- **Exact Characterization of Signed Rational Height (Revision 11, B1):**
for any family `y_p ∈ ℚ^\times` with finite valuation support,
`HeightLe y c ↔ familyHeight y ≤ c`. -/
theorem heightLe_iff_familyHeight_le {y : Nat.Primes → ℚ} {c : ℝ}
    (hy : ∀ p : Nat.Primes, y p ≠ 0)
    (hfin : {p : Nat.Primes | padicValRat p.1 (y p) ≠ 0}.Finite) :
    HeightLe y c ↔ familyHeight y ≤ c := by
  constructor
  · -- Lower bound via rational product formula
    rintro ⟨H, α, e, hH, hα, he_nn, hloc, hsum⟩
    have hfinH := finite_support_padicValRat H
    set P : Finset Nat.Primes := hfin.toFinset ∪ hfinH.toFinset
    have hloc_val : ∀ p : Nat.Primes, -(padicValRat p.1 (y p) : ℝ) * Real.log (p.1 : ℝ) ≤
        (padicValRat p.1 H : ℝ) * Real.log (p.1 : ℝ) + e p * Real.log (p.1 : ℝ) := fun p => by
      have : Fact p.1.Prime := ⟨p.2⟩
      have hlogp_pos : 0 < Real.log (p.1 : ℝ) := Real.log_pos (by exact_mod_cast p.2.one_lt)
      have hle := Real.log_le_log (padicAbsRat_pos p.2 (mul_ne_zero hH (hy p))) (hloc p)
      rw [log_padicAbsRat_eq p.2 (mul_ne_zero hH (hy p)),
        padicValRat.mul hH (hy p), Real.log_rpow (by exact_mod_cast p.2.pos)] at hle
      push_cast at hle
      linarith
    have hfam_eq : familyHeight y = -∑ p ∈ P, (padicValRat p.1 (y p) : ℝ) * Real.log (p.1 : ℝ) := by
      unfold familyHeight
      congr 1
      exact finsum_eq_sum_of_support_subset _ fun p hp =>
        Finset.mem_union_left _ ((Set.Finite.mem_toFinset hfin).mpr fun hz => hp (by simp [hz]))
    have hH_eq : Real.log |(H : ℝ)| = ∑ p ∈ P, (padicValRat p.1 H : ℝ) * Real.log (p.1 : ℝ) := by
      rw [log_abs_rat_eq_finsum_padicValRat hH]
      exact finsum_eq_sum_of_support_subset _ fun p hp =>
        Finset.mem_union_right _ ((Set.Finite.mem_toFinset hfinH).mpr fun hz => hp (by simp [hz]))
    have hlogH_le : Real.log |(H : ℝ)| ≤ α := by
      have := Real.log_le_log (abs_pos.mpr (by exact_mod_cast hH)) hα
      rwa [Real.log_exp] at this
    calc familyHeight y
        = ∑ p ∈ P, -(padicValRat p.1 (y p) : ℝ) * Real.log (p.1 : ℝ) := by
            rw [hfam_eq, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ ∑ p ∈ P, ((padicValRat p.1 H : ℝ) * Real.log (p.1 : ℝ) + e p * Real.log (p.1 : ℝ)) :=
            Finset.sum_le_sum fun p _ => hloc_val p
      _ = Real.log |(H : ℝ)| + ∑ p ∈ P, e p * Real.log (p.1 : ℝ) := by
            rw [Finset.sum_add_distrib, ← hH_eq]
      _ ≤ α + ∑ p ∈ P, e p * Real.log (p.1 : ℝ) := add_le_add hlogH_le le_rfl
      _ ≤ c := hsum P
  · -- Attainability via optimal multiplier H_* and e_p = 0
    intro hle
    refine ⟨optMultiplier y, familyHeight y, fun _ => 0, optMultiplier_ne_zero hfin, ?_,
      fun _ => le_rfl, ?_, ?_⟩
    · rw [← log_abs_optMultiplier_eq_familyHeight hfin,
        Real.exp_log (abs_pos.mpr (by exact_mod_cast optMultiplier_ne_zero hfin))]
    · intro p
      rw [padicAbsRat_optMultiplier_mul_eq_one hy hfin p, Real.rpow_zero]
    · intro P; simp [hle]

/-! ### 2. Exact Additivity & Negative-Height Witness -/

theorem familyHeight_one : familyHeight (fun _ => 1) = 0 := by
  simp [familyHeight, padicValRat.one]

theorem familyHeight_mul {y z : Nat.Primes → ℚ}
    (hy : ∀ p, y p ≠ 0) (hz : ∀ p, z p ≠ 0)
    (hfy : {p : Nat.Primes | padicValRat p.1 (y p) ≠ 0}.Finite)
    (hfz : {p : Nat.Primes | padicValRat p.1 (z p) ≠ 0}.Finite) :
    familyHeight (fun p => y p * z p) = familyHeight y + familyHeight z := by
  unfold familyHeight
  have hsy : Function.support (fun p : Nat.Primes => (padicValRat p.1 (y p) : ℝ) * Real.log (p.1 : ℝ)) ⊆ hfy.toFinset :=
    fun p hp => (Set.Finite.mem_toFinset hfy).mpr fun hz0 => hp (by simp [hz0])
  have hsz : Function.support (fun p : Nat.Primes => (padicValRat p.1 (z p) : ℝ) * Real.log (p.1 : ℝ)) ⊆ hfz.toFinset :=
    fun p hp => (Set.Finite.mem_toFinset hfz).mpr fun hz0 => hp (by simp [hz0])
  have hadd : (fun p : Nat.Primes => (padicValRat p.1 (y p * z p) : ℝ) * Real.log (p.1 : ℝ)) =
      fun p => (padicValRat p.1 (y p) : ℝ) * Real.log (p.1 : ℝ) +
               (padicValRat p.1 (z p) : ℝ) * Real.log (p.1 : ℝ) := by
    ext p; have : Fact p.1.Prime := ⟨p.2⟩
    rw [padicValRat.mul (hy p) (hz p)]; push_cast; ring
  rw [hadd, finsum_add_distrib (hfy.subset fun p hp => by
      have : p ∈ hfy.toFinset := hsy hp; exact (Set.Finite.mem_toFinset hfy).mp this)
    (hfz.subset fun p hp => by
      have : p ∈ hfz.toFinset := hsz hp; exact (Set.Finite.mem_toFinset hfz).mp this)]
  ring

theorem familyHeight_inv {y : Nat.Primes → ℚ} :
    familyHeight (fun p => (y p)⁻¹) = -familyHeight y := by
  unfold familyHeight
  have heq : (fun p : Nat.Primes => (padicValRat p.1 (y p)⁻¹ : ℝ) * Real.log (p.1 : ℝ)) =
      fun p => -((padicValRat p.1 (y p) : ℝ) * Real.log (p.1 : ℝ)) := by
    ext p; have : Fact p.1.Prime := ⟨p.2⟩; rw [padicValRat.inv]; push_cast; ring
  rw [heq, finsum_neg_distrib]

theorem familyHeight_div {y z : Nat.Primes → ℚ}
    (hy : ∀ p, y p ≠ 0) (hz : ∀ p, z p ≠ 0)
    (hfy : {p : Nat.Primes | padicValRat p.1 (y p) ≠ 0}.Finite)
    (hfz : {p : Nat.Primes | padicValRat p.1 (z p) ≠ 0}.Finite) :
    familyHeight (fun p => y p / z p) = familyHeight y - familyHeight z := by
  have hfeq : (fun p : Nat.Primes => y p / z p) = fun p => y p * (z p)⁻¹ := by
    ext p; exact div_eq_mul_inv _ _
  have hfz_inv : {p : Nat.Primes | padicValRat p.1 (z p)⁻¹ ≠ 0}.Finite := by
    refine hfz.subset fun p hp => ?_
    have : Fact p.1.Prime := ⟨p.2⟩; simpa [padicValRat.inv] using hp
  rw [hfeq, familyHeight_mul hy (fun p => inv_ne_zero (hz p)) hfy hfz_inv, familyHeight_inv, sub_eq_add_neg]

theorem familyHeight_pow {y : Nat.Primes → ℚ} (m : ℕ) :
    familyHeight (fun p => y p ^ m) = (m : ℝ) * familyHeight y := by
  unfold familyHeight
  by_cases hm : m = 0
  · subst hm; simp [padicValRat.one]
  have heq : (fun p : Nat.Primes => (padicValRat p.1 (y p ^ m) : ℝ) * Real.log (p.1 : ℝ)) =
      fun p => (m : ℝ) * ((padicValRat p.1 (y p) : ℝ) * Real.log (p.1 : ℝ)) := by
    ext p; have : Fact p.1.Prime := ⟨p.2⟩
    by_cases hp : y p = 0
    · simp [hp, zero_pow hm, padicValRat.zero]
    · rw [padicValRat.pow (y p)]; push_cast; ring
  rw [heq]
  have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast hm
  set f : Nat.Primes → ℝ := fun p => (padicValRat p.1 (y p) : ℝ) * Real.log (p.1 : ℝ)
  have hsupp_eq : Function.support (fun p => (m : ℝ) * f p) = Function.support f := by
    ext p; simp [Function.mem_support, hm_ne]
  change -∑ᶠ p : Nat.Primes, (m : ℝ) * f p = (m : ℝ) * -∑ᶠ p : Nat.Primes, f p
  by_cases hfin : (Function.support f).Finite
  · have hfin' : (Function.support (fun p => (m : ℝ) * f p)).Finite := by rwa [hsupp_eq]
    rw [finsum_eq_sum _ hfin', finsum_eq_sum _ hfin]
    have hfs : hfin'.toFinset = hfin.toFinset := by ext p; simp [hsupp_eq]
    rw [hfs, ← Finset.mul_sum]; ring
  · have hfin' : ¬(Function.support (fun p => (m : ℝ) * f p)).Finite := by rwa [hsupp_eq]
    rw [finsum_of_infinite_support hfin', finsum_of_infinite_support hfin]; ring

/-- Constant family height: `𝔥(q) = -log |q|` for every `q ≠ 0`. -/
theorem familyHeight_const {q : ℚ} (hq : q ≠ 0) :
    familyHeight (fun _ => q) = -Real.log |(q : ℝ)| := by
  unfold familyHeight
  rw [← log_abs_rat_eq_finsum_padicValRat hq]

/-- Explicit negative-height family: `y_2 = 8 = 2^3`, `y_3 = 9 = 3^2`, `y_p = 1` for `p ≠ 2, 3`. -/
def negExampleFamily (p : Nat.Primes) : ℚ :=
  if p.1 = 2 then 8 else if p.1 = 3 then 9 else 1

theorem familyHeight_neg_example :
    familyHeight negExampleFamily = -Real.log 72 ∧
    optMultiplier negExampleFamily = 1 / 72 ∧
    familyHeight negExampleFamily < 0 := by
  set p2 : Nat.Primes := ⟨2, Nat.prime_two⟩
  set p3 : Nat.Primes := ⟨3, Nat.prime_three⟩
  have h23 : p2 ≠ p3 := fun h => by
    have hv : p2.1 = p3.1 := congrArg Subtype.val h
    norm_num [p2, p3] at hv
  have hval2 : padicValRat 2 (8 : ℚ) = 3 := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [show (8 : ℚ) = ((2 : ℕ) : ℚ) ^ (3 : ℕ) by norm_num, padicValRat.pow ((2 : ℕ) : ℚ),
      padicValRat.self (p := 2) (by norm_num)]; norm_num
  have hval3 : padicValRat 3 (9 : ℚ) = 2 := by
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    rw [show (9 : ℚ) = ((3 : ℕ) : ℚ) ^ (2 : ℕ) by norm_num, padicValRat.pow ((3 : ℕ) : ℚ),
      padicValRat.self (p := 3) (by norm_num)]; norm_num
  have hsupp : {p : Nat.Primes | padicValRat p.1 (negExampleFamily p) ≠ 0} ⊆ ({p2, p3} : Set Nat.Primes) := by
    intro p hp
    by_contra hnot
    have hne2 : p.1 ≠ 2 := fun h => hnot (Or.inl (Subtype.ext h))
    have hne3 : p.1 ≠ 3 := fun h => hnot (Or.inr (Subtype.ext h))
    exact hp (by simp [negExampleFamily, hne2, hne3, padicValRat.one])
  have hfin : {p : Nat.Primes | padicValRat p.1 (negExampleFamily p) ≠ 0}.Finite :=
    (Set.toFinite ({p2, p3} : Set Nat.Primes)).subset hsupp
  have hfh : familyHeight negExampleFamily = -Real.log 72 := by
    unfold familyHeight
    have hfs : Function.support (fun p : Nat.Primes => (padicValRat p.1 (negExampleFamily p) : ℝ) * Real.log (p.1 : ℝ)) ⊆
        ({p2, p3} : Finset Nat.Primes) := by
      intro p hp
      have hm : p ∈ ({p2, p3} : Set Nat.Primes) := hsupp fun hz => hp (by simp [hz])
      simpa using hm
    rw [finsum_eq_sum_of_support_subset _ hfs, Finset.sum_pair h23]
    have hv2 : padicValRat p2.1 (negExampleFamily p2) = 3 := by simp [negExampleFamily, p2, hval2]
    have hv3 : padicValRat p3.1 (negExampleFamily p3) = 2 := by simp [negExampleFamily, p3, hval3]
    rw [hv2, hv3]
    have h72 : (72 : ℝ) = (2 : ℝ) ^ 3 * (3 : ℝ) ^ 2 := by norm_num
    rw [h72, Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    push_cast; simp [p2, p3]
  have hopt : optMultiplier negExampleFamily = 1 / 72 := by
    rw [optMultiplier_eq_prod hfin]
    have hsub : hfin.toFinset ⊆ ({p2, p3} : Finset Nat.Primes) := by
      intro p hp; simpa using hsupp ((Set.Finite.mem_toFinset hfin).mp hp)
    have heq := Finset.prod_subset
      (f := fun p : Nat.Primes => (p.1 : ℚ) ^ (-(padicValRat p.1 (negExampleFamily p))))
      hsub (fun p _ hnot => by
        have hz : padicValRat p.1 (negExampleFamily p) = 0 := by
          by_contra hne; exact hnot ((Set.Finite.mem_toFinset hfin).mpr hne)
        rw [hz]; norm_num)
    rw [heq, Finset.prod_pair h23]
    have hv2 : padicValRat p2.1 (negExampleFamily p2) = 3 := by simp [negExampleFamily, p2, hval2]
    have hv3 : padicValRat p3.1 (negExampleFamily p3) = 2 := by simp [negExampleFamily, p3, hval3]
    rw [hv2, hv3]; norm_num [p2, p3]
  refine ⟨hfh, hopt, ?_⟩
  rw [hfh]; exact neg_lt_zero.mpr (Real.log_pos (by norm_num))

/-- Sanity witness: signed family height can be strictly negative (contrast with Weil height). -/
theorem familyHeight_can_be_negative :
    ∃ y : Nat.Primes → ℚ, (∀ p, y p ≠ 0) ∧
      {p : Nat.Primes | padicValRat p.1 (y p) ≠ 0}.Finite ∧ familyHeight y < 0 := by
  refine ⟨negExampleFamily, ?_, ?_, familyHeight_neg_example.2.2⟩
  · intro p; unfold negExampleFamily; split_ifs <;> norm_num
  · refine (Set.toFinite ({⟨2, Nat.prime_two⟩, ⟨3, Nat.prime_three⟩} : Set Nat.Primes)).subset ?_
    intro p hp; by_contra hnot
    have hne2 : p.1 ≠ 2 := fun h => hnot (Or.inl (Subtype.ext h))
    have hne3 : p.1 ≠ 3 := fun h => hnot (Or.inr (Subtype.ext h))
    exact hp (by simp [negExampleFamily, hne2, hne3, padicValRat.one])

end GreenV11.B1.FamilyHeight
