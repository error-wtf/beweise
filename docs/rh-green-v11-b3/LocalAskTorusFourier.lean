import Mathlib

/-!
# LocalAskTorusFourier — Revision 11 (B3): `localAsk`, Prime-Power Identity & Torus Fourier Formula

Formalizes Parts I–II (§§1–4) of **Revision 11 — B3**, matching `Data.localAsk` and
`Data.forcedPart` in `grh-compact/src/New/Curve/LiveSum.lean:19-24`:

1. **Exact local divisibility budget (`localAsk`, `forcedPart`):**
   - `localAsk d χ act w p y σ = ((1 - χ p) / 2) * ∑'_{e : ℕ} [e ≥ 1 ∧ (Odd e ∨ p = d)] (y / p^e - w (act (p^e) σ))_+`.
   - `forcedPart d χ act w p = ∑ σ : Φ, localAsk d χ act w p (w σ) σ`.
   - Exact split / inert / ramified specializations (`localAsk_split_eq_zero`,
     `localAsk_inert_eq`, `localAsk_ramified_eq`).
2. **Exact prime-power identity:**
   - `two_mul_sum_forcedPart_eq_vonMangoldt`:
     `2 * ∑ᶠ_p forcedPart(p) * log p = ∑_σ ∑ᶠ_n Λ(n) * (1 - χ(n)) * (w(σ)/n - w(act n σ))_+`,
     for any strictly positive nominal weight `w : Φ → ℝ` (finitely supported sums!),
     plus concrete instantiation with `legendreSym d` (`two_mul_sum_forcedPart_legendreSym`).
3. **Two-level weights & directed transition count `C_T`:**
   - For `0 < v < u`, `T : Finset Φ`, `twoLevelWeight T u v σ = if σ ∈ T then u else v`,
     and **arbitrary** map `act : ℕ → Φ → Φ` (no invertibility assumed — covers non-invertible
     residue classes as well!):
     `forcedPart_twoLevel_eq`:
     `forcedPart = ((1 - χ p) / 2) * ∑'_e [e ≥ 1 ∧ (Odd e ∨ p = d)] (u / p^e - v)_+ * C_T(act (p^e))`.
4. **Exact finite abelian Fourier identity on `G`:**
   - `CT_eq_fourier`:
     `C_T(g) = (1 / |G|) * ∑_{θ ∈ Ĝ} |∑_{σ ∈ T} θ(σ)̄|² * (1 - Re θ(g))`.
   - `CT_eq_fourier_sin_sq`:
     `C_T(g) = (2 / |G|) * ∑_{θ ∈ Ĝ} |∑_{σ ∈ T} θ(σ)̄|² * sin²(arg(θ(g)) / 2)`.
   - `CT_fourier_term_nonneg`: every summand is nonnegative (and the trivial character vanishes).

*Scope warning:* `CT_eq_fourier` is a **symmetric autocorrelation** identity on a finite abelian
group (requiring invertible action `σ ↦ g * σ`); non-invertible residue classes (`gcd(p, M) > 1`)
and ramified primes (`p = d`) must be treated separately, and this identity alone does NOT yield
directed quantitative cancellation or `HeightLe (6 B₀ - U)`.

Zero `sorry`, zero extra axioms, zero external RH imports.
-/

set_option autoImplicit false
open scoped BigOperators Classical
open Finset Real ArithmeticFunction

namespace GreenV11.B3.TorusAsk

/-! ### 1. Exact `localAsk` and `forcedPart` (matching `LiveSum.lean:19-24`) -/

/-- Exact analogue of `Data.localAsk` (`grh-compact/src/New/Curve/LiveSum.lean:19`). -/
noncomputable def localAsk {Φ : Type*} (d : ℕ) (χ : ℕ → ℝ) (act : ℕ → Φ → Φ)
    (w : Φ → ℝ) (p : ℕ) (y : ℝ) (σ : Φ) : ℝ :=
  ((1 - χ p) / 2) * ∑' e : ℕ,
    if 0 < e ∧ (Odd e ∨ p = d) then max (y / (p : ℝ) ^ e - w (act (p ^ e) σ)) 0 else 0

/-- Exact analogue of `Data.forcedPart` (`grh-compact/src/New/Curve/LiveSum.lean:24`). -/
noncomputable def forcedPart {Φ : Type*} [Fintype Φ] (d : ℕ) (χ : ℕ → ℝ) (act : ℕ → Φ → Φ)
    (w : Φ → ℝ) (p : ℕ) : ℝ :=
  ∑ σ : Φ, localAsk d χ act w p (w σ) σ

theorem localAsk_split_eq_zero {Φ : Type*} (d : ℕ) (χ : ℕ → ℝ) (act : ℕ → Φ → Φ)
    (w : Φ → ℝ) {p : ℕ} (hsplit : χ p = 1) (y : ℝ) (σ : Φ) :
    localAsk d χ act w p y σ = 0 := by
  simp [localAsk, hsplit]

theorem localAsk_inert_eq {Φ : Type*} (d : ℕ) (χ : ℕ → ℝ) (act : ℕ → Φ → Φ)
    (w : Φ → ℝ) {p : ℕ} (hinert : χ p = -1) (hpd : p ≠ d) (y : ℝ) (σ : Φ) :
    localAsk d χ act w p y σ =
      ∑' j : ℕ, max (y / (p : ℝ) ^ (2 * j + 1) - w (act (p ^ (2 * j + 1)) σ)) 0 := by
  unfold localAsk
  rw [hinert]
  have hpre : (1 - (-1 : ℝ)) / 2 = 1 := by norm_num
  rw [hpre, one_mul]
  let f : ℕ → ℝ := fun e =>
    if 0 < e ∧ (Odd e ∨ p = d) then max (y / (p : ℝ) ^ e - w (act (p ^ e) σ)) 0 else 0
  change (∑' e : ℕ, f e) = ∑' j : ℕ, max (y / (p : ℝ) ^ (2 * j + 1) - w (act (p ^ (2 * j + 1)) σ)) 0
  have hinj : Function.Injective (fun j : ℕ => 2 * j + 1) := fun a b h => by dsimp only at h; omega
  have hsupp : Function.support f ⊆ Set.range (fun j : ℕ => 2 * j + 1) := by
    intro e he
    simp only [Function.mem_support, f] at he
    by_cases hc : 0 < e ∧ (Odd e ∨ p = d)
    · have hodd : Odd e := hc.2.resolve_right hpd
      obtain ⟨j, hj⟩ := hodd
      exact ⟨j, hj.symm⟩
    · simp only [ite_eq_right hc, ne_eq, not_true_eq_false] at he
  rw [← hinj.tsum_eq hsupp]
  refine tsum_congr fun j => ?_
  have hcond : 0 < 2 * j + 1 ∧ (Odd (2 * j + 1) ∨ p = d) := ⟨by omega, Or.inl ⟨j, rfl⟩⟩
  simp [f, hcond]

theorem localAsk_ramified_eq {Φ : Type*} (d : ℕ) (χ : ℕ → ℝ) (act : ℕ → Φ → Φ)
    (w : Φ → ℝ) (hram : χ d = 0) (y : ℝ) (σ : Φ) :
    2 * localAsk d χ act w d y σ =
      ∑' e : ℕ, if 0 < e then max (y / (d : ℝ) ^ e - w (act (d ^ e) σ)) 0 else 0 := by
  unfold localAsk
  rw [hram]
  simp only [sub_zero, or_true, and_true]
  ring

/-! ### 2. Exact Prime-Power Identity with `Λ(n)(1 - χ(n))` -/

/-- Helper: positive nominal weights yield finite support of `n ↦ max (w σ / n - w (act n σ)) 0`. -/
theorem finite_support_max_div {Φ : Type*} [Fintype Φ] (act : ℕ → Φ → Φ)
    {w : Φ → ℝ} (hw : ∀ σ, 0 < w σ) (σ : Φ) :
    (Function.support fun n : ℕ => max (w σ / (n : ℝ) - w (act n σ)) 0).Finite := by
  by_cases hΦ : Nonempty Φ
  · obtain ⟨τ₀, _, hmin⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
    have hm_pos : 0 < w τ₀ := hw τ₀
    let N : ℕ := ⌈w σ / w τ₀⌉₊ + 1
    refine (Finset.finite_toSet (Finset.range N)).subset fun n hn => ?_
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra hge
    have hn_ge : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Nat.le_of_not_lt hge)
    have hgt : w σ / w τ₀ < (n : ℝ) := by
      have hc : w σ / w τ₀ ≤ (⌈w σ / w τ₀⌉₊ : ℝ) := Nat.le_ceil _
      push_cast [N] at hn_ge; linarith
    have hn_pos : 0 < (n : ℝ) := lt_trans (div_pos (hw σ) hm_pos) hgt
    have hlt : w σ / (n : ℝ) < w (act n σ) := by
      calc w σ / (n : ℝ) < w τ₀ := (div_lt_iff₀ hn_pos).mpr (by
            have := (div_lt_iff₀ hm_pos).mp hgt; linarith)
        _ ≤ w (act n σ) := hmin (act n σ) (Finset.mem_univ _)
    simp only [Function.mem_support, ne_eq] at hn
    exact hn (max_eq_right (by linarith))
  · exact absurd ⟨σ⟩ hΦ

/-- **Exact Prime-Power Identity (Revision 11, B3 §2):**
`2 ∑ᶠ_p forcedPart(p) log p = ∑_σ ∑ᶠ_n Λ(n) (1 - χ(n)) (w(σ)/n - w(act n σ))_+`. -/
theorem two_mul_sum_forcedPart_eq_vonMangoldt {Φ : Type*} [Fintype Φ]
    (d : ℕ) (χ : ℕ → ℝ) (act : ℕ → Φ → Φ) {w : Φ → ℝ} (hw : ∀ σ, 0 < w σ)
    (hχ_split : ∀ p : ℕ, p.Prime → p ≠ d → χ p = 1 ∨ χ p = -1)
    (hχ_ram : χ d = 0)
    (hχ_pow : ∀ p e : ℕ, p.Prime → χ (p ^ e) = (χ p) ^ e) :
    2 * ∑ᶠ p : Nat.Primes, forcedPart d χ act w p.1 * Real.log (p.1 : ℝ) =
      ∑ σ : Φ, ∑ᶠ n : ℕ, vonMangoldt n * (1 - χ n) *
        max (w σ / (n : ℝ) - w (act n σ)) 0 := by
  have hterm_eq : ∀ (σ : Φ) (p : ℕ), p.Prime →
      2 * localAsk d χ act w p (w σ) σ * Real.log (p : ℝ) =
      ∑ᶠ e : ℕ, if 0 < e then vonMangoldt (p ^ e) * (1 - χ (p ^ e)) *
        max (w σ / ((p ^ e : ℕ) : ℝ) - w (act (p ^ e) σ)) 0 else 0 := by
    intro σ p hp
    unfold localAsk
    have hcoeff : 2 * (((1 - χ p) / 2) * ∑' e : ℕ,
        if 0 < e ∧ (Odd e ∨ p = d) then max (w σ / (p : ℝ) ^ e - w (act (p ^ e) σ)) 0 else 0) *
        Real.log (p : ℝ) =
        ∑' e : ℕ, (1 - χ p) * Real.log (p : ℝ) *
          (if 0 < e ∧ (Odd e ∨ p = d) then max (w σ / (p : ℝ) ^ e - w (act (p ^ e) σ)) 0 else 0) := by
      rw [show 2 * (((1 - χ p) / 2) * ∑' e : ℕ,
          if 0 < e ∧ (Odd e ∨ p = d) then max (w σ / (p : ℝ) ^ e - w (act (p ^ e) σ)) 0 else 0) *
          Real.log (p : ℝ) =
        ((1 - χ p) * Real.log (p : ℝ)) * ∑' e : ℕ,
          if 0 < e ∧ (Odd e ∨ p = d) then max (w σ / (p : ℝ) ^ e - w (act (p ^ e) σ)) 0 else 0 by ring,
        ← tsum_mul_left]
    rw [hcoeff]
    have hfin_e : (Function.support fun e : ℕ =>
        if 0 < e then vonMangoldt (p ^ e) * (1 - χ (p ^ e)) *
          max (w σ / ((p ^ e : ℕ) : ℝ) - w (act (p ^ e) σ)) 0 else 0).Finite := by
      have : Nonempty Φ := ⟨σ⟩
      obtain ⟨τ₀, _, hmin⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
      let N : ℕ := ⌈w σ / w τ₀⌉₊ + 1
      refine (Finset.finite_toSet (Finset.range N)).subset fun e he => ?_
      rw [Finset.mem_coe, Finset.mem_range]
      by_contra hge
      have he_ge : N ≤ e := Nat.le_of_not_lt hge
      have hpow_ge : (N : ℝ) ≤ ((p ^ e : ℕ) : ℝ) := by
        have : e < p ^ e := Nat.lt_pow_self hp.one_lt
        exact_mod_cast (by omega : N ≤ p ^ e)
      have hgt : w σ / w τ₀ < ((p ^ e : ℕ) : ℝ) := by
        have hc : w σ / w τ₀ ≤ (⌈w σ / w τ₀⌉₊ : ℝ) := Nat.le_ceil _
        dsimp only [N] at hpow_ge
        rw [Nat.cast_add, Nat.cast_one] at hpow_ge
        linarith
      have hm_pos : 0 < w τ₀ := hw τ₀
      have hlt : w σ / ((p ^ e : ℕ) : ℝ) < w (act (p ^ e) σ) :=
        calc w σ / ((p ^ e : ℕ) : ℝ) < w τ₀ := (div_lt_iff₀ (lt_trans (div_pos (hw σ) hm_pos) hgt)).mpr
              (by have := (div_lt_iff₀ hm_pos).mp hgt; linarith)
          _ ≤ w (act (p ^ e) σ) := hmin (act (p ^ e) σ) (Finset.mem_univ _)
      simp only [Function.mem_support, ne_eq] at he
      split_ifs at he with hpos
      · exact he (by rw [max_eq_right (by linarith), mul_zero])
      · exact he rfl
    have hpt_e : ∀ e : ℕ,
        (1 - χ p) * Real.log (p : ℝ) *
          (if 0 < e ∧ (Odd e ∨ p = d) then max (w σ / (p : ℝ) ^ e - w (act (p ^ e) σ)) 0 else 0) =
        if 0 < e then vonMangoldt (p ^ e) * (1 - χ (p ^ e)) *
          max (w σ / ((p ^ e : ℕ) : ℝ) - w (act (p ^ e) σ)) 0 else 0 := fun e => by
      by_cases he : 0 < e
      · have hvm : vonMangoldt (p ^ e) = Real.log (p : ℝ) := by
          rw [vonMangoldt_apply_pow he.ne', vonMangoldt_apply_prime hp]
        rw [ite_eq_left he, hvm, hχ_pow p e hp]
        push_cast
        by_cases hpd : p = d
        · subst hpd
          simp only [hχ_ram, zero_pow he.ne', sub_zero, he, or_true, and_self, ite_true]
          ring
        · rcases hχ_split p hp hpd with hs | hi
          · simp only [hs, sub_self, zero_mul, one_pow, mul_zero]
          · rw [hi]
            by_cases hodd : Odd e
            · simp only [he, hodd, true_or, and_self, ite_true, hodd.neg_one_pow]
              ring
            · have heven : Even e := Nat.not_odd_iff_even.mp hodd
              simp only [he, hodd, hpd, or_self, and_false, ite_false, heven.neg_one_pow,
                sub_self, mul_zero, zero_mul]
      · simp only [he, false_and, ite_false, mul_zero]
    rw [tsum_congr hpt_e]
    rw [tsum_eq_sum (s := hfin_e.toFinset) (fun e he => by
      by_contra hne; exact he (hfin_e.mem_toFinset.mpr hne))]
    exact (finsum_eq_sum _ hfin_e).symm
  have hfin_global : ∀ σ : Φ,
      (Function.support fun n : ℕ => vonMangoldt n * (1 - χ n) *
        max (w σ / (n : ℝ) - w (act n σ)) 0).Finite := fun σ =>
    (finite_support_max_div act hw σ).subset fun n hn => by
      intro hz; apply hn; simp [hz]
  have hfin_all : (⋃ σ : Φ, Function.support fun n : ℕ => vonMangoldt n * (1 - χ n) *
      max (w σ / (n : ℝ) - w (act n σ)) 0).Finite :=
    Set.finite_iUnion hfin_global
  set S_n : Finset ℕ := hfin_all.toFinset
  set S_p : Finset Nat.Primes :=
    ((S_n.biUnion fun n => n.primeFactors).subtype Nat.Prime)
  have hLHS_supp : (Function.support fun p : Nat.Primes =>
      forcedPart d χ act w p.1 * Real.log (p.1 : ℝ)) ⊆ (S_p : Set Nat.Primes) := by
    intro p hp
    simp only [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hp
    have hlog_ne : Real.log (p.1 : ℝ) ≠ 0 := hp.2
    have hfp_ne : forcedPart d χ act w p.1 ≠ 0 := hp.1
    have hex_σ : ∃ σ : Φ, localAsk d χ act w p.1 (w σ) σ ≠ 0 := by
      by_contra h; push Not at h; exact hfp_ne (Finset.sum_eq_zero fun σ _ => h σ)
    obtain ⟨σ, hσ⟩ := hex_σ
    have h2ne : 2 * localAsk d χ act w p.1 (w σ) σ * Real.log (p.1 : ℝ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hσ) hlog_ne
    rw [hterm_eq σ p.1 p.2] at h2ne
    have hex_e : ∃ e : ℕ, 0 < e ∧ vonMangoldt (p.1 ^ e) * (1 - χ (p.1 ^ e)) *
        max (w σ / ((p.1 ^ e : ℕ) : ℝ) - w (act (p.1 ^ e) σ)) 0 ≠ 0 := by
      by_contra h; push Not at h
      refine h2ne (finsum_eq_zero_of_forall_eq_zero fun e => ?_)
      split_ifs with he
      · exact h e he
      · rfl
    obtain ⟨e, he, he_ne⟩ := hex_e
    rw [Finset.mem_coe]
    refine Finset.mem_subtype.mpr (Finset.mem_biUnion.mpr ⟨p.1 ^ e, ?_, ?_⟩)
    · rw [Set.Finite.mem_toFinset]
      exact Set.mem_iUnion.mpr ⟨σ, he_ne⟩
    · exact Nat.mem_primeFactors.mpr ⟨p.2, dvd_pow_self p.1 he.ne', pow_ne_zero e p.2.ne_zero⟩
  rw [finsum_eq_sum_of_support_subset _ hLHS_supp, Finset.mul_sum]
  calc ∑ p ∈ S_p, 2 * (forcedPart d χ act w p.1 * Real.log (p.1 : ℝ))
      = ∑ σ : Φ, ∑ p ∈ S_p, 2 * localAsk d χ act w p.1 (w σ) σ * Real.log (p.1 : ℝ) := by
          simp_rw [forcedPart, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun p _ => by ring
    _ = ∑ σ : Φ, ∑ᶠ n : ℕ, vonMangoldt n * (1 - χ n) *
          max (w σ / (n : ℝ) - w (act n σ)) 0 := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          have hRHS : (∑ᶠ n : ℕ, vonMangoldt n * (1 - χ n) * max (w σ / (n : ℝ) - w (act n σ)) 0) =
              ∑ n ∈ S_n, vonMangoldt n * (1 - χ n) * max (w σ / (n : ℝ) - w (act n σ)) 0 :=
            finsum_eq_sum_of_support_subset _ fun n hn => by
              rw [Finset.mem_coe, Set.Finite.mem_toFinset]
              exact Set.mem_iUnion.mpr ⟨σ, hn⟩
          rw [hRHS]
          have hpp_sum : ∀ n ∈ S_n,
              vonMangoldt n * (1 - χ n) * max (w σ / (n : ℝ) - w (act n σ)) 0 =
              ∑ p ∈ S_p, if n ∈ (Finset.range (n + 1)).image (fun e => p.1 ^ e) ∧ 0 < Nat.factorization n p.1
                then vonMangoldt n * (1 - χ n) * max (w σ / (n : ℝ) - w (act n σ)) 0 else 0 := by
            intro n hn
            by_cases hpp : IsPrimePow n
            · obtain ⟨p₀, e₀, hp₀, he₀, rfl⟩ := hpp
              have hp₀_nat : p₀.Prime := Nat.prime_iff.mpr hp₀
              have hp₀_mem : (⟨p₀, hp₀_nat⟩ : Nat.Primes) ∈ S_p := by
                by_contra hnot
                exact absurd (Finset.mem_subtype.mpr (Finset.mem_biUnion.mpr ⟨p₀ ^ e₀, hn,
                  Nat.mem_primeFactors.mpr ⟨hp₀_nat, dvd_pow_self p₀ he₀.ne',
                    pow_ne_zero e₀ hp₀_nat.ne_zero⟩⟩)) hnot
              rw [Finset.sum_eq_single ⟨p₀, hp₀_nat⟩]
              · have hcond : p₀ ^ e₀ ∈ (Finset.range (p₀ ^ e₀ + 1)).image (fun e => p₀ ^ e) ∧
                    0 < Nat.factorization (p₀ ^ e₀) p₀ := by
                  refine ⟨Finset.mem_image.mpr ⟨e₀, Finset.mem_range.mpr ?_, rfl⟩, ?_⟩
                  · have : e₀ < p₀ ^ e₀ := Nat.lt_pow_self hp₀_nat.one_lt
                    omega
                  · rw [hp₀_nat.factorization_pow]; simpa using he₀
                exact (ite_eq_left hcond).symm
              · intro q _ hq
                rw [ite_eq_right]
                intro ⟨_, hpos⟩
                have hne : q.1 ≠ p₀ := fun h => hq (Subtype.ext h)
                rw [hp₀_nat.factorization_pow, Finsupp.single_apply, ite_eq_right (Ne.symm hne)] at hpos
                exact lt_irrefl 0 hpos
              · intro h; exact absurd hp₀_mem h
            · have hvm0 : vonMangoldt n = 0 := vonMangoldt_eq_zero_iff.mpr hpp
              rw [hvm0, zero_mul, zero_mul]
              exact (Finset.sum_eq_zero fun p _ => by simp).symm
          calc ∑ p ∈ S_p, 2 * localAsk d χ act w p.1 (w σ) σ * Real.log (p.1 : ℝ)
              = ∑ p ∈ S_p, ∑ n ∈ S_n,
                  if n ∈ (Finset.range (n + 1)).image (fun e => p.1 ^ e) ∧ 0 < Nat.factorization n p.1
                  then vonMangoldt n * (1 - χ n) * max (w σ / (n : ℝ) - w (act n σ)) 0 else 0 := by
                  refine Finset.sum_congr rfl fun p _ => ?_
                  rw [hterm_eq σ p.1 p.2]
                  set M := S_n.sup id + 1
                  have hLHS_e : (∑ᶠ e : ℕ, if 0 < e then vonMangoldt (p.1 ^ e) * (1 - χ (p.1 ^ e)) *
                      max (w σ / ((p.1 ^ e : ℕ) : ℝ) - w (act (p.1 ^ e) σ)) 0 else 0) =
                      ∑ e ∈ Finset.Ico 1 M, vonMangoldt (p.1 ^ e) * (1 - χ (p.1 ^ e)) *
                        max (w σ / ((p.1 ^ e : ℕ) : ℝ) - w (act (p.1 ^ e) σ)) 0 := by
                    have hsub : (Function.support fun e : ℕ =>
                        if 0 < e then vonMangoldt (p.1 ^ e) * (1 - χ (p.1 ^ e)) *
                          max (w σ / ((p.1 ^ e : ℕ) : ℝ) - w (act (p.1 ^ e) σ)) 0 else 0) ⊆
                        (Finset.Ico 1 M : Set ℕ) := by
                      intro e he
                      rw [Finset.mem_coe, Finset.mem_Ico]
                      by_cases hpos : 0 < e
                      · simp only [Function.mem_support, ite_eq_left hpos] at he
                        have hmem : p.1 ^ e ∈ S_n := by
                          rw [Set.Finite.mem_toFinset]
                          exact Set.mem_iUnion.mpr ⟨σ, he⟩
                        have hle : p.1 ^ e ≤ S_n.sup id := Finset.le_sup (f := id) hmem
                        have hlt : e < p.1 ^ e := Nat.lt_pow_self p.2.one_lt
                        omega
                      · simp [hpos] at he
                    rw [finsum_eq_sum_of_support_subset _ hsub]
                    refine Finset.sum_congr rfl fun e he => ?_
                    rw [Finset.mem_Ico] at he
                    exact ite_eq_left he.1
                  rw [hLHS_e]
                  refine Finset.sum_bij_ne_zero (fun e _ _ => p.1 ^ e) ?_ ?_ ?_ ?_
                  · intro e he hne
                    rw [Finset.mem_Ico] at he
                    rw [Set.Finite.mem_toFinset]
                    exact Set.mem_iUnion.mpr ⟨σ, hne⟩
                  · intro e₁ he₁ _ e₂ he₂ _ heq
                    exact Nat.pow_right_injective p.2.two_le heq
                  · intro n hn hne
                    split_ifs at hne with hcond
                    · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hcond.1
                      have he_pos : 0 < e := by
                        rw [p.2.factorization_pow] at hcond
                        simpa using hcond.2
                      have hle : p.1 ^ e ≤ S_n.sup id := Finset.le_sup (f := id) hn
                      have hlt : e < p.1 ^ e := Nat.lt_pow_self p.2.one_lt
                      exact ⟨e, Finset.mem_Ico.mpr ⟨he_pos, by omega⟩, hne, rfl⟩
                    · exact absurd rfl hne
                  · intro e he hne
                    rw [Finset.mem_Ico] at he
                    have hcond : p.1 ^ e ∈ (Finset.range (p.1 ^ e + 1)).image (fun k => p.1 ^ k) ∧
                        0 < Nat.factorization (p.1 ^ e) p.1 := by
                      refine ⟨Finset.mem_image.mpr ⟨e, Finset.mem_range.mpr ?_, rfl⟩, ?_⟩
                      · have : e < p.1 ^ e := Nat.lt_pow_self p.2.one_lt; omega
                      · rw [p.2.factorization_pow, Finsupp.single_eq_same]; omega
                    exact (ite_eq_left hcond).symm
            _ = ∑ n ∈ S_n, ∑ p ∈ S_p,
                  if n ∈ (Finset.range (n + 1)).image (fun e => p.1 ^ e) ∧ 0 < Nat.factorization n p.1
                  then vonMangoldt n * (1 - χ n) * max (w σ / (n : ℝ) - w (act n σ)) 0 else 0 :=
                  Finset.sum_comm
            _ = ∑ n ∈ S_n, vonMangoldt n * (1 - χ n) * max (w σ / (n : ℝ) - w (act n σ)) 0 :=
                  Finset.sum_congr rfl fun n hn => (hpp_sum n hn).symm

/-- Concrete specialization of `two_mul_sum_forcedPart_eq_vonMangoldt` to `χ_d(n) = (n / d)`. -/
theorem two_mul_sum_forcedPart_legendreSym {Φ : Type*} [Fintype Φ]
    (d : ℕ) [Fact d.Prime] (act : ℕ → Φ → Φ) {w : Φ → ℝ} (hw : ∀ σ, 0 < w σ) :
    2 * ∑ᶠ p : Nat.Primes, forcedPart d (fun n => (legendreSym d (n : ℤ) : ℝ)) act w p.1 *
        Real.log (p.1 : ℝ) =
      ∑ σ : Φ, ∑ᶠ n : ℕ, vonMangoldt n * (1 - (legendreSym d (n : ℤ) : ℝ)) *
        max (w σ / (n : ℝ) - w (act n σ)) 0 := by
  refine two_mul_sum_forcedPart_eq_vonMangoldt d (fun n => (legendreSym d (n : ℤ) : ℝ)) act hw
    ?_ ?_ ?_
  · intro p hp hpd
    have hne : ((p : ℤ) : ZMod d) ≠ 0 := by
      intro hz
      have hdp : d ∣ p := Int.natCast_dvd_natCast.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ d).mp hz)
      exact hpd (((hp.eq_one_or_self_of_dvd d hdp).resolve_left (Fact.out : d.Prime).ne_one).symm)
    rcases legendreSym.eq_one_or_neg_one d hne with h1 | hm1
    · left; simp [h1]
    · right; simp [hm1]
  · simp [legendreSym.eq_zero_iff]
  · intro p e _
    have hpow : ∀ k : ℕ, legendreSym d ((p : ℤ) ^ k) = (legendreSym d (p : ℤ)) ^ k := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, legendreSym.mul, ih, pow_succ]
    rw [Nat.cast_pow, hpow]
    push_cast; rfl

/-! ### 3. Two-Level Weights & Transition Count `C_T` (no invertibility required!) -/

/-- Two-level nominal weight `w(σ) = u` for `σ ∈ T`, `v` for `σ ∉ T`. -/
noncomputable def twoLevelWeight {Φ : Type*} (T : Finset Φ) (u v : ℝ) (σ : Φ) : ℝ :=
  if σ ∈ T then u else v

/-- Directed transition count `C_T(g) = |{σ ∈ T : g σ ∉ T}|`. -/
noncomputable def CT {Φ : Type*} (T : Finset Φ) (g : Φ → Φ) : ℕ :=
  (T.filter fun σ => g σ ∉ T).card

/-- Exact two-level formula for `forcedPart` (holds for ANY map `act`, including non-invertible classes!). -/
theorem forcedPart_twoLevel_eq {Φ : Type*} [Fintype Φ]
    (d : ℕ) (χ : ℕ → ℝ) (act : ℕ → Φ → Φ) (T : Finset Φ) {u v : ℝ}
    (hv : 0 < v) (hvu : v < u) {p : ℕ} (hp : p.Prime) :
    forcedPart d χ act (twoLevelWeight T u v) p =
      ((1 - χ p) / 2) * ∑' e : ℕ,
        if 0 < e ∧ (Odd e ∨ p = d)
        then max (u / (p : ℝ) ^ e - v) 0 * (CT T (act (p ^ e)) : ℝ)
        else 0 := by
  have hw_pos : ∀ σ, 0 < twoLevelWeight T u v σ := fun σ => by
    unfold twoLevelWeight; split_ifs <;> linarith
  have hsumm : ∀ σ : Φ, Summable fun e : ℕ =>
      if 0 < e ∧ (Odd e ∨ p = d)
      then max (twoLevelWeight T u v σ / (p : ℝ) ^ e - twoLevelWeight T u v (act (p ^ e) σ)) 0
      else 0 := fun σ => by
    obtain ⟨τ₀, _, hmin⟩ := Finset.exists_min_image Finset.univ (twoLevelWeight T u v)
      ⟨σ, Finset.mem_univ σ⟩
    let N : ℕ := ⌈twoLevelWeight T u v σ / twoLevelWeight T u v τ₀⌉₊ + 1
    refine summable_of_ne_finset_zero (s := Finset.range N) fun e he => ?_
    rw [Finset.mem_range, not_lt] at he
    split_ifs with hc
    · have hpow_ge : (N : ℝ) ≤ ((p ^ e : ℕ) : ℝ) := by
        have : e < p ^ e := Nat.lt_pow_self hp.one_lt
        exact_mod_cast (by omega : N ≤ p ^ e)
      have hgt : twoLevelWeight T u v σ / twoLevelWeight T u v τ₀ < ((p ^ e : ℕ) : ℝ) := by
        have hc' : twoLevelWeight T u v σ / twoLevelWeight T u v τ₀ ≤
            (⌈twoLevelWeight T u v σ / twoLevelWeight T u v τ₀⌉₊ : ℝ) := Nat.le_ceil _
        dsimp only [N] at hpow_ge
        rw [Nat.cast_add, Nat.cast_one] at hpow_ge
        linarith
      have hm_pos : 0 < twoLevelWeight T u v τ₀ := hw_pos τ₀
      have hpe_pos : (0 : ℝ) < ((p ^ e : ℕ) : ℝ) := lt_trans (div_pos (hw_pos σ) hm_pos) hgt
      have hmul_gt : twoLevelWeight T u v σ < twoLevelWeight T u v τ₀ * ((p ^ e : ℕ) : ℝ) :=
        (div_lt_iff₀ hm_pos).mp hgt |>.trans_eq (mul_comm _ _)
      have hlt : twoLevelWeight T u v σ / (p : ℝ) ^ e < twoLevelWeight T u v (act (p ^ e) σ) := by
        have hcast : ((p ^ e : ℕ) : ℝ) = (p : ℝ) ^ e := by rw [Nat.cast_pow]
        have h1 : twoLevelWeight T u v σ / ((p ^ e : ℕ) : ℝ) < twoLevelWeight T u v τ₀ :=
          (div_lt_iff₀ hpe_pos).mpr hmul_gt
        rw [hcast] at h1
        exact lt_of_lt_of_le h1 (hmin _ (Finset.mem_univ _))
      exact max_eq_right (by linarith)
    · rfl
  unfold forcedPart localAsk
  rw [← Finset.mul_sum, ← Summable.tsum_finsetSum (fun σ _ => hsumm σ)]
  congr 1
  refine tsum_congr fun e => ?_
  by_cases hc : 0 < e ∧ (Odd e ∨ p = d)
  · simp only [ite_eq_left hc]
    have hpe_gt : (1 : ℝ) < (p : ℝ) ^ e := one_lt_pow₀ (by exact_mod_cast hp.one_lt) hc.1.ne'
    have hpt : ∀ σ : Φ,
        max (twoLevelWeight T u v σ / (p : ℝ) ^ e - twoLevelWeight T u v (act (p ^ e) σ)) 0 =
        if σ ∈ T ∧ act (p ^ e) σ ∉ T then max (u / (p : ℝ) ^ e - v) 0 else 0 := fun σ => by
      unfold twoLevelWeight
      by_cases h1 : σ ∈ T <;> by_cases h2 : act (p ^ e) σ ∈ T
      · simp only [h1, h2, ite_true, not_true_eq_false, and_false, ite_false]
        exact max_eq_right (by
          have : u / (p : ℝ) ^ e < u := div_lt_self (by linarith) hpe_gt
          linarith)
      · simp [h1, h2]
      · simp only [h1, h2, ite_false, ite_true, false_and]
        exact max_eq_right (by
          have : v / (p : ℝ) ^ e < v := div_lt_self hv hpe_gt
          linarith)
      · simp only [h1, h2, ite_false, not_false_eq_true]
        exact max_eq_right (by
          have : v / (p : ℝ) ^ e < v := div_lt_self hv hpe_gt
          linarith)
    simp_rw [hpt]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    refine congrArg (Nat.cast : ℕ → ℝ) ?_
    unfold CT
    refine congrArg Finset.card ?_
    ext σ; simp
  · simp [hc]

/-! ### 4. Exact Finite Abelian Fourier Representation of `C_T` -/

private theorem char_norm_eq_one {G : Type*} [CommGroup G] [Fintype G]
    (θ : AddChar (Additive G) ℂ) (x : G) :
    ‖θ (Additive.ofMul x)‖ = 1 := by
  have hfin : (θ (Additive.ofMul x)) ^ Fintype.card G = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    have hx : Fintype.card G • Additive.ofMul x = 0 := by
      change Additive.ofMul (x ^ Fintype.card G) = Additive.ofMul 1
      rw [pow_card_eq_one]
    rw [hx, AddChar.map_zero_eq_one]
  have hn : ‖θ (Additive.ofMul x)‖ ^ Fintype.card G = 1 := by
    rw [← norm_pow, hfin, norm_one]
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one Fintype.card_ne_zero).mp
    (hn.trans (one_pow _).symm)

/-- Note: every finite abelian group `G` has character orthogonality for `AddChar (Additive G) ℂ`.
Every summand is nonnegative (symmetric autocorrelation). -/
theorem CT_fourier_term_nonneg {G : Type*} [CommGroup G] [Fintype G]
    (T : Finset G) (g : G) (θ : AddChar (Additive G) ℂ) :
    0 ≤ ‖∑ σ ∈ T, star (θ (Additive.ofMul σ))‖ ^ 2 * (1 - (θ (Additive.ofMul g)).re) := by
  have hnorm : ‖θ (Additive.ofMul g)‖ = 1 := char_norm_eq_one θ g
  have hre_le : (θ (Additive.ofMul g)).re ≤ 1 :=
    (Complex.re_le_norm _).trans_eq hnorm
  exact mul_nonneg (sq_nonneg _) (by linarith)

/-- **Exact Finite Fourier Identity for `C_T` (Revision 11, B3 §4):**
`C_T(g) = (1 / |G|) * ∑_{θ ∈ Ĝ} |∑_{σ ∈ T} θ(σ)̄|² * (1 - Re θ(g))`. -/
theorem CT_eq_fourier {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (T : Finset G) (g : G) :
    (CT T (fun σ => g * σ) : ℝ) =
      (1 / (Fintype.card G : ℝ)) *
        ∑ θ : AddChar (Additive G) ℂ,
          ‖∑ σ ∈ T, star (θ (Additive.ofMul σ))‖ ^ 2 * (1 - (θ (Additive.ofMul g)).re) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by exact_mod_cast Fintype.card_pos
  have hchar_norm : ∀ (θ : AddChar (Additive G) ℂ) (x : G),
      star (θ (Additive.ofMul x)) = θ (Additive.ofMul x⁻¹) := fun θ x => by
    have hnorm : ‖θ (Additive.ofMul x)‖ = 1 := char_norm_eq_one θ x
    have hmul : θ (Additive.ofMul x) * θ (Additive.ofMul x⁻¹) = 1 := by
      rw [← AddChar.map_add_eq_mul, ← ofMul_mul, mul_inv_cancel, ofMul_one, AddChar.map_zero_eq_one]
    have hconj : θ (Additive.ofMul x) * star (θ (Additive.ofMul x)) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    have hne : θ (Additive.ofMul x) ≠ 0 := fun hz => by simp [hz] at hnorm
    exact mul_left_cancel₀ hne (hconj.trans hmul.symm)
  have horth : ∀ x : G,
      ∑ θ : AddChar (Additive G) ℂ, θ (Additive.ofMul x) =
        if x = 1 then (Fintype.card G : ℂ) else 0 := fun x => by
    have h := AddChar.sum_apply_eq_ite (α := Additive G) (Additive.ofMul x)
    rw [h]
    change (if Additive.ofMul x = 0 then (Fintype.card (Additive G) : ℂ) else 0) = _
    have hiff : Additive.ofMul x = 0 ↔ x = 1 := by
      change Additive.ofMul x = Additive.ofMul 1 ↔ x = 1
      exact Additive.ofMul.injective.eq_iff
    have hcard : Fintype.card (Additive G) = Fintype.card G := Fintype.card_congr Additive.ofMul.symm
    rw [hcard]
    simp [hiff]
  have hsum_C : ∀ h : G,
      (∑ θ : AddChar (Additive G) ℂ,
        ((‖∑ σ ∈ T, star (θ (Additive.ofMul σ))‖ ^ 2 : ℝ) : ℂ) * θ (Additive.ofMul h)) =
      (Fintype.card G : ℂ) * ((T.filter fun σ => h * σ ∈ T).card : ℂ) := fun h => by
    have hexp : ∀ θ : AddChar (Additive G) ℂ,
        ((‖∑ σ ∈ T, star (θ (Additive.ofMul σ))‖ ^ 2 : ℝ) : ℂ) * θ (Additive.ofMul h) =
        ∑ σ₁ ∈ T, ∑ σ₂ ∈ T, θ (Additive.ofMul (h * σ₂ * σ₁⁻¹)) := fun θ => by
      have hsq : ((‖∑ σ ∈ T, star (θ (Additive.ofMul σ))‖ ^ 2 : ℝ) : ℂ) =
          (∑ σ₁ ∈ T, star (θ (Additive.ofMul σ₁))) *
          star (∑ σ₂ ∈ T, star (θ (Additive.ofMul σ₂))) := by
        rw [Complex.star_def, Complex.mul_conj']
        push_cast; rfl
      rw [hsq]
      have hstar_sum : star (∑ σ₂ ∈ T, star (θ (Additive.ofMul σ₂))) =
          ∑ σ₂ ∈ T, θ (Additive.ofMul σ₂) := by
        rw [star_sum]
        exact Finset.sum_congr rfl fun σ₂ _ => star_star _
      rw [hstar_sum]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ₁ _ => Finset.sum_congr rfl fun σ₂ _ => ?_
      rw [hchar_norm θ σ₁, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
          ← ofMul_mul, ← ofMul_mul]
      congr 1; congr 1
      rw [mul_comm (σ₁⁻¹ * σ₂) h, mul_comm σ₁⁻¹ σ₂, ← mul_assoc]
    simp_rw [hexp]
    rw [Finset.sum_comm]
    calc ∑ σ₁ ∈ T, ∑ θ : AddChar (Additive G) ℂ, ∑ σ₂ ∈ T, θ (Additive.ofMul (h * σ₂ * σ₁⁻¹))
        = ∑ σ₁ ∈ T, ∑ σ₂ ∈ T, ∑ θ : AddChar (Additive G) ℂ, θ (Additive.ofMul (h * σ₂ * σ₁⁻¹)) :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ σ₁ ∈ T, ∑ σ₂ ∈ T, if h * σ₂ * σ₁⁻¹ = 1 then (Fintype.card G : ℂ) else 0 := by
            simp_rw [horth]
      _ = (Fintype.card G : ℂ) * ∑ σ₂ ∈ T, if h * σ₂ ∈ T then (1 : ℂ) else 0 := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ₂ _ => ?_
            have hcond : ∀ σ₁ : G, (h * σ₂ * σ₁⁻¹ = 1) ↔ σ₁ = h * σ₂ := fun σ₁ => by
              constructor
              · intro heq; exact (eq_of_mul_inv_eq_one heq).symm
              · intro heq; rw [heq, mul_inv_cancel]
            simp_rw [hcond]
            by_cases hm : h * σ₂ ∈ T
            · simp [hm]
            · simp [hm]
      _ = (Fintype.card G : ℂ) * ((T.filter fun σ => h * σ ∈ T).card : ℂ) := by
            congr 1
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hparseval : (∑ θ : AddChar (Additive G) ℂ,
      ‖∑ σ ∈ T, star (θ (Additive.ofMul σ))‖ ^ 2) = (Fintype.card G : ℝ) * (T.card : ℝ) := by
    have h1 := congrArg Complex.re (hsum_C 1)
    simp only [ofMul_one, AddChar.map_zero_eq_one, mul_one, one_mul,
      Complex.re_sum, Complex.ofReal_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
      mul_zero, sub_zero] at h1
    have hflt : T.filter (fun σ => σ ∈ T) = T := by
      ext σ; simp
    rw [hflt] at h1
    exact h1
  have hcorr : (∑ θ : AddChar (Additive G) ℂ,
      ‖∑ σ ∈ T, star (θ (Additive.ofMul σ))‖ ^ 2 * (θ (Additive.ofMul g)).re) =
      (Fintype.card G : ℝ) * ((T.filter fun σ => g * σ ∈ T).card : ℝ) := by
    have hg := congrArg Complex.re (hsum_C g)
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, Complex.natCast_re, Complex.natCast_im, mul_zero] at hg
    exact hg
  have hCT_sub : (CT T (fun σ => g * σ) : ℝ) =
      (T.card : ℝ) - ((T.filter fun σ => g * σ ∈ T).card : ℝ) := by
    have hpart : (T.filter fun σ => g * σ ∈ T).card + CT T (fun σ => g * σ) = T.card := by
      unfold CT
      have hp := Finset.card_filter_add_card_filter_not (s := T) (p := fun σ => g * σ ∈ T)
      convert hp using 2
      exact congrArg Finset.card (by ext σ; simp)
    have hR : ((T.filter fun σ => g * σ ∈ T).card : ℝ) +
        (CT T (fun σ => g * σ) : ℝ) = (T.card : ℝ) := by exact_mod_cast hpart
    linarith
  have hRHS : ∑ θ : AddChar (Additive G) ℂ,
      ‖∑ σ ∈ T, star (θ (Additive.ofMul σ))‖ ^ 2 * (1 - (θ (Additive.ofMul g)).re) =
      (Fintype.card G : ℝ) * ((T.card : ℝ) - ((T.filter fun σ => g * σ ∈ T).card : ℝ)) := by
    simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hparseval, hcorr]
  rw [hRHS, hCT_sub]
  field_simp [hcard_pos.ne']

/-- Equivalent `sin²(arg/2)` form of `CT_eq_fourier`. -/
theorem CT_eq_fourier_sin_sq {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (T : Finset G) (g : G) :
    (CT T (fun σ => g * σ) : ℝ) =
      (2 / (Fintype.card G : ℝ)) *
        ∑ θ : AddChar (Additive G) ℂ,
          ‖∑ σ ∈ T, star (θ (Additive.ofMul σ))‖ ^ 2 *
            Real.sin (Complex.arg (θ (Additive.ofMul g)) / 2) ^ 2 := by
  rw [CT_eq_fourier]
  have htrig : ∀ θ : AddChar (Additive G) ℂ,
      1 - (θ (Additive.ofMul g)).re = 2 * Real.sin (Complex.arg (θ (Additive.ofMul g)) / 2) ^ 2 := by
    intro θ
    have hnorm : ‖θ (Additive.ofMul g)‖ = 1 := char_norm_eq_one θ g
    have hne : θ (Additive.ofMul g) ≠ 0 := fun hz => by simp [hz] at hnorm
    have hre : (θ (Additive.ofMul g)).re = Real.cos (Complex.arg (θ (Additive.ofMul g))) := by
      have := Complex.cos_arg (x := θ (Additive.ofMul g)) hne
      rw [hnorm, div_one] at this
      exact this.symm
    rw [hre]
    have hcos := Real.cos_two_mul (Complex.arg (θ (Additive.ofMul g)) / 2)
    have hsq := Real.sin_sq_add_cos_sq (Complex.arg (θ (Additive.ofMul g)) / 2)
    have harg : 2 * (Complex.arg (θ (Additive.ofMul g)) / 2) = Complex.arg (θ (Additive.ofMul g)) := by ring
    rw [harg] at hcos
    linarith
  simp_rw [htrig]
  have hpull : ∑ θ : AddChar (Additive G) ℂ,
      ‖∑ σ ∈ T, star (θ (Additive.ofMul σ))‖ ^ 2 *
        (2 * Real.sin (Complex.arg (θ (Additive.ofMul g)) / 2) ^ 2) =
      2 * ∑ θ : AddChar (Additive G) ℂ,
        ‖∑ σ ∈ T, star (θ (Additive.ofMul σ))‖ ^ 2 *
          Real.sin (Complex.arg (θ (Additive.ofMul g)) / 2) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ => by ring
  rw [hpull]
  ring

end GreenV11.B3.TorusAsk
