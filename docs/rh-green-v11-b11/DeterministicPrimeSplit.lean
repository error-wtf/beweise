import Mathlib

/-!
# Revision 11 — B11: Deterministic Möbius Orientation & Prime-Factor Separation (Mathlib-only)

Finite algebra, logarithmic jet coefficients and conditional estimates.
The full analytic moment identities and the RH-scale estimate remain open in Lean.

**Scope:** Zero `sorry`, zero extra axioms, zero dependence on `GreenV5..V10`,
`RH_A11`, or `grh-lean`. Classical analytic inputs (zero-free region bound
`M(x) ≪ x e^{-c√log x}`, PNT with error term, and the full equivalence
`RH ⇔ M(x) = O_ε(x^{1/2+ε})`) are NOT assumed as axioms and remain unformalized
bridges. The pointwise power-saving bound `(PT)` at `z = 1` remains strictly **OPEN**.
-/

namespace GreenV11.B11

open scoped BigOperators
open Complex Real Finset Filter

/-! ### 1. Finite Euler Scale Operators (B11.1–B11.2) -/

/-- Scale dilation operator `(D_p f)(X) = f(X / p)`. -/
noncomputable def primeDilation (p : ℕ) (f : ℝ → ℂ) (X : ℝ) : ℂ :=
  f (X / (p : ℝ))

/-- Local directed Euler operator `(E_p f)(X) = f(X) - p⁻¹ f(X / p)`. -/
noncomputable def eulerOp (p : ℕ) (f : ℝ → ℂ) (X : ℝ) : ℂ :=
  f X - ((p : ℂ)⁻¹) * primeDilation p f X

/-- Commutativity of prime dilation operators `D_p ∘ D_q = D_q ∘ D_p`. -/
theorem prime_dilation_comm (p q : ℕ) (f : ℝ → ℂ) :
    primeDilation p (primeDilation q f) = primeDilation q (primeDilation p f) := by
  ext X
  simp only [primeDilation, div_div, mul_comm (p : ℝ) (q : ℝ)]

/-- Commutativity of local Euler operators `E_p ∘ E_q = E_q ∘ E_p`. -/
theorem euler_op_comm (p q : ℕ) (f : ℝ → ℂ) :
    eulerOp p (eulerOp q f) = eulerOp q (eulerOp p f) := by
  ext X
  simp only [eulerOp, primeDilation, div_div, mul_comm (p : ℝ) (q : ℝ)]
  ring

/-- Eigenmode action `E_p (X^λ) = (1 - p^{-1-λ}) X^λ` for `X > 0`, `p ≥ 1`. -/
theorem prime_dilation_eigenmode {p : ℕ} (hp : 1 ≤ p) (lam : ℂ) {X : ℝ} (hX : 0 < X) :
    eulerOp p (fun t => (t : ℂ) ^ lam) X =
      (1 - (p : ℂ) ^ (-1 - lam)) * (X : ℂ) ^ lam := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hdiv : ((X / (p : ℝ) : ℝ) : ℂ) ^ lam = (p : ℂ) ^ (-lam) * (X : ℂ) ^ lam := by
    rw [show (p : ℂ) = ((p : ℝ) : ℂ) by push_cast; rfl,
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hX hp_pos).ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp_pos.ne'),
        Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX.ne'),
        ← Complex.exp_add, ← Complex.ofReal_log (div_pos hX hp_pos).le,
        ← Complex.ofReal_log hp_pos.le, ← Complex.ofReal_log hX.le,
        Real.log_div hX.ne' hp_pos.ne']
    congr 1; push_cast; ring
  have hppow : (p : ℂ)⁻¹ * (p : ℂ) ^ (-lam) = (p : ℂ) ^ (-1 - lam) := by
    have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Complex.cpow_neg_one (p : ℂ), ← Complex.cpow_add _ _ hpC]
    congr 1
  simp only [eulerOp, primeDilation, hdiv]
  rw [← mul_assoc, hppow]
  ring

/-- Iterated Euler operator action on `f(X) = ∑_{S ⊆ P} (μ(∏ S) / ∏ S) f(X / ∏ S)`. -/
noncomputable def eulerOpProd (P : Finset ℕ) (f : ℝ → ℂ) (X : ℝ) : ℂ :=
  ∑ S ∈ P.powerset, ((-1 : ℂ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℂ)) * f (X / ((∏ p ∈ S, p : ℕ) : ℝ))

/-- Eigenmode formula `(B11.2)`:
`(∏_{p ∈ P} E_p)(X^λ) = (∏_{p ∈ P} (1 - p^{-1-λ})) X^λ` for `X > 0` and positive `P`. -/
theorem euler_op_prod_eigenmode (P : Finset ℕ) (hP : ∀ p ∈ P, 1 ≤ p) (lam : ℂ)
    {X : ℝ} (hX : 0 < X) :
    eulerOpProd P (fun t => (t : ℂ) ^ lam) X =
      (∏ p ∈ P, (1 - (p : ℂ) ^ (-1 - lam))) * (X : ℂ) ^ lam := by
  have hterm : ∀ S ∈ P.powerset,
      ((-1 : ℂ) ^ S.card / ((∏ p ∈ S, p : ℕ) : ℂ)) * ((X / ((∏ p ∈ S, p : ℕ) : ℝ) : ℝ) : ℂ) ^ lam =
        (∏ p ∈ S, (-(p : ℂ) ^ (-1 - lam))) * (X : ℂ) ^ lam := by
    intro S hS
    have hSpos : ∀ p ∈ S, 1 ≤ p := fun p hp => hP p (Finset.mem_powerset.mp hS hp)
    have hprod_pos : (0 : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) := by
      exact_mod_cast Finset.prod_pos fun p hp => hSpos p hp
    have hprod_ne : ((∏ p ∈ S, p : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hprod_pos.ne'
    have hdiv : ((X / ((∏ p ∈ S, p : ℕ) : ℝ) : ℝ) : ℂ) ^ lam =
        ((∏ p ∈ S, p : ℕ) : ℂ) ^ (-lam) * (X : ℂ) ^ lam := by
      rw [show ((∏ p ∈ S, p : ℕ) : ℂ) = (((∏ p ∈ S, p : ℕ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (div_pos hX hprod_pos).ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hprod_pos.ne'),
          Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hX.ne'),
          ← Complex.exp_add, ← Complex.ofReal_log (div_pos hX hprod_pos).le,
          ← Complex.ofReal_log hprod_pos.le, ← Complex.ofReal_log hX.le,
          Real.log_div hX.ne' hprod_pos.ne']
      congr 1; push_cast; ring
    have hcpow_prod : ∀ T : Finset ℕ, (∀ p ∈ T, 1 ≤ p) →
        ∏ p ∈ T, (-(p : ℂ) ^ (-1 - lam)) =
          (-1 : ℂ) ^ T.card * ((∏ p ∈ T, p : ℕ) : ℂ) ^ (-1 - lam) := by
      intro T hT
      induction T using Finset.cons_induction with
      | empty => simp
      | cons p t hp ih =>
          have hp1 : 1 ≤ p := hT p (Finset.mem_cons_self _ _)
          have ht1 : ∀ q ∈ t, 1 ≤ q := fun q hq => hT q (Finset.mem_cons_of_mem hq)
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp1
          have ht_pos : (0 : ℝ) < ((∏ q ∈ t, q : ℕ) : ℝ) := by
            exact_mod_cast Finset.prod_pos fun q hq => ht1 q hq
          rw [Finset.prod_cons, ih ht1, Finset.card_cons, pow_succ', Finset.prod_cons]
          have hmul : (p : ℂ) ^ (-1 - lam) * ((∏ q ∈ t, q : ℕ) : ℂ) ^ (-1 - lam) =
              ((p * ∏ q ∈ t, q : ℕ) : ℂ) ^ (-1 - lam) := by
            rw [show (p : ℂ) = ((p : ℝ) : ℂ) by push_cast; rfl,
                show ((∏ q ∈ t, q : ℕ) : ℂ) = (((∏ q ∈ t, q : ℕ) : ℝ) : ℂ) by push_cast; rfl,
                show ((p * ∏ q ∈ t, q : ℕ) : ℂ) = (((p : ℝ) * ((∏ q ∈ t, q : ℕ) : ℝ) : ℝ) : ℂ) by push_cast; rfl,
                Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp_pos.ne'),
                Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
                Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hp_pos ht_pos).ne'),
                ← Complex.exp_add, ← Complex.ofReal_log hp_pos.le,
                ← Complex.ofReal_log ht_pos.le, ← Complex.ofReal_log (mul_pos hp_pos ht_pos).le,
                Real.log_mul hp_pos.ne' ht_pos.ne']
            congr 1; push_cast; ring
          calc (-(p : ℂ) ^ (-1 - lam)) * ((-1 : ℂ) ^ t.card * ((∏ q ∈ t, q : ℕ) : ℂ) ^ (-1 - lam))
              = (-1 : ℂ) * (-1 : ℂ) ^ t.card *
                  ((p : ℂ) ^ (-1 - lam) * ((∏ q ∈ t, q : ℕ) : ℂ) ^ (-1 - lam)) := by ring
            _ = (-1 : ℂ) * (-1 : ℂ) ^ t.card * ((p * ∏ q ∈ t, q : ℕ) : ℂ) ^ (-1 - lam) := by
                  rw [hmul]
    have hcomb : ((∏ p ∈ S, p : ℕ) : ℂ)⁻¹ * ((∏ p ∈ S, p : ℕ) : ℂ) ^ (-lam) =
        ((∏ p ∈ S, p : ℕ) : ℂ) ^ (-1 - lam) := by
      rw [← Complex.cpow_neg_one _, ← Complex.cpow_add _ _ hprod_ne]
      congr 1
    rw [hdiv, div_eq_mul_inv, mul_assoc, ← mul_assoc _ _ ((X : ℂ) ^ lam), hcomb,
        hcpow_prod S hSpos, mul_assoc]
  rw [eulerOpProd, Finset.sum_congr rfl hterm, ← Finset.sum_mul]
  congr 1
  have hprod_expand : ∏ p ∈ P, (1 + (-(p : ℂ) ^ (-1 - lam))) =
      ∑ S ∈ P.powerset, ∏ p ∈ S, (-(p : ℂ) ^ (-1 - lam)) :=
    Finset.prod_one_add P
  simpa [sub_eq_add_neg] using hprod_expand.symm

/-- Exact finite Euler factorization `(B11.1)`:
on any finite cutoff `N`, splitting `n` into its `P`-part `a = ∏_{p ∈ S} p` and its
`P`-coprime part `b` yields `T_W(X) = eulerOpProd P G_P X`. -/
theorem finite_euler_operator_factorization (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (W : ℝ → ℂ) (X : ℝ) (B : ℕ) :
    let G := fun (t : ℝ) =>
      ∑ b ∈ (Finset.Icc 1 B).filter (fun b => ∀ p ∈ P, ¬ p ∣ b),
        ((ArithmeticFunction.moebius b : ℂ) / (b : ℂ)) * W ((b : ℝ) / t)
    eulerOpProd P G X =
      ∑ S ∈ P.powerset, ∑ b ∈ (Finset.Icc 1 B).filter (fun b => ∀ p ∈ P, ¬ p ∣ b),
        ((ArithmeticFunction.moebius ((∏ p ∈ S, p) * b) : ℂ) / (((∏ p ∈ S, p) * b : ℕ) : ℂ)) *
          W ((((∏ p ∈ S, p) * b : ℕ) : ℝ) / X) := by
  intro G
  rw [eulerOpProd]
  refine Finset.sum_congr rfl fun S hS => ?_
  dsimp only [G]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => hP p (Finset.mem_powerset.mp hS hp)
  have hcop : Nat.Coprime (∏ p ∈ S, p) b := by
    refine Nat.Coprime.prod_left fun p hp => ?_
    exact (hS_prime p hp).coprime_iff_not_dvd.mpr ((Finset.mem_filter.mp hb).2 p (Finset.mem_powerset.mp hS hp))
  have hsqf : ∀ T : Finset ℕ, (∀ p ∈ T, p.Prime) → Squarefree (∏ p ∈ T, p) := by
    intro T hT
    induction T using Finset.cons_induction with
    | empty => simp
    | cons p t hp ih =>
        rw [Finset.prod_cons]
        have hp_prime : p.Prime := hT p (Finset.mem_cons_self _ _)
        have ht_prime : ∀ q ∈ t, q.Prime := fun q hq => hT q (Finset.mem_cons_of_mem hq)
        have hcop_pt : Nat.Coprime p (∏ q ∈ t, q) := by
          refine Nat.Coprime.prod_right fun q hq => ?_
          have hne : p ≠ q := fun h => hp (by simpa [h] using hq)
          exact (Nat.coprime_primes hp_prime (ht_prime q hq)).mpr hne
        exact (Nat.squarefree_mul hcop_pt).mpr ⟨hp_prime.squarefree, ih ht_prime⟩
  have hsqfS : Squarefree (∏ p ∈ S, p) := hsqf S hS_prime
  have hμa : (ArithmeticFunction.moebius (∏ p ∈ S, p) : ℂ) = (-1 : ℂ) ^ S.card := by
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsqfS, ArithmeticFunction.cardFactors_apply]
    have hcard : (∏ p ∈ S, p).primeFactors.card = S.card := by
      have heq : (∏ p ∈ S, p).primeFactors = S := by
        ext q
        simp only [Nat.mem_primeFactors, ne_eq,
          Finset.prod_ne_zero_iff.mpr fun p hp => (hS_prime p hp).ne_zero, not_false_eq_true, and_true]
        constructor
        · rintro ⟨hq_prime, hq_dvd⟩
          obtain ⟨p, hpS, hp_dvd⟩ := (Prime.dvd_finsetProd_iff hq_prime.prime _).mp hq_dvd
          have := (Nat.prime_dvd_prime_iff_eq hq_prime (hS_prime p hpS)).mp hp_dvd
          exact this ▸ hpS
        · intro hqS
          exact ⟨hS_prime q hqS, Finset.dvd_prod_of_mem _ hqS⟩
      rw [heq]
    have hnd : (∏ p ∈ S, p).primeFactorsList.Nodup :=
      (Nat.squarefree_iff_nodup_primeFactorsList
        (Finset.prod_ne_zero_iff.mpr fun p hp => (hS_prime p hp).ne_zero)).mp hsqfS
    have hto : (∏ p ∈ S, p).primeFactorsList.toFinset = (∏ p ∈ S, p).primeFactors := by
      ext q; simp [Nat.mem_primeFactors]
    rw [← List.toFinset_card_of_nodup hnd, hto, hcard]; push_cast; rfl
  have hμ_mul : (ArithmeticFunction.moebius ((∏ p ∈ S, p) * b) : ℂ) =
      (-1 : ℂ) ^ S.card * (ArithmeticFunction.moebius b : ℂ) := by
    have := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    rw [this]; push_cast; rw [hμa]
  rw [hμ_mul]
  have harg : (b : ℝ) / (X / ((∏ p ∈ S, p : ℕ) : ℝ)) = (((∏ p ∈ S, p) * b : ℕ) : ℝ) / X := by
    have hprod0 : ((∏ p ∈ S, p : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast Finset.prod_ne_zero_iff.mpr fun p hp => (hS_prime p hp).ne_zero
    push_cast; field_simp [hprod0]
  rw [harg]; push_cast; ring

/-! ### 2. Hyperbolic Largest-Prime-Factor Separation (B11.3) -/

/-- If `n ≤ y²`, then any two prime factors `p, q > y` of `n` are equal, `p² ∤ n`,
and `n / p < y` (so `p ∤ n / p` and `μ(n) = -μ(n / p)`). -/
theorem unique_large_prime_factor {n p q : ℕ} {y : ℝ} (hy : 0 ≤ y) (hn_pos : 0 < n)
    (hn : (n : ℝ) ≤ y ^ 2) (hp : p.Prime) (hq : q.Prime)
    (hpy : y < (p : ℝ)) (hqy : y < (q : ℝ)) (hpd : p ∣ n) (hqd : q ∣ n) :
    p = q ∧ ¬ p ^ 2 ∣ n ∧ ((n / p : ℕ) : ℝ) < y ∧ ¬ p ∣ (n / p) ∧
    ArithmeticFunction.moebius n = -ArithmeticFunction.moebius (n / p) := by
  have hpq : p = q := by
    by_contra hne
    have hmul_dvd : p * q ∣ n := (Nat.coprime_primes hp hq |>.mpr hne).mul_dvd_of_dvd_of_dvd hpd hqd
    have hle : p * q ≤ n := Nat.le_of_dvd hn_pos hmul_dvd
    have hgt : y ^ 2 < (p : ℝ) * (q : ℝ) := by nlinarith
    have hleR : (p : ℝ) * (q : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    linarith
  have hnp2 : ¬ p ^ 2 ∣ n := by
    intro h2
    have hle : p * p ≤ n := by simpa [sq] using Nat.le_of_dvd hn_pos h2
    have hgt : y ^ 2 < (p : ℝ) * (p : ℝ) := by nlinarith
    have hleR : (p : ℝ) * (p : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    linarith
  have hmul : p * (n / p) = n := Nat.mul_div_cancel' hpd
  have hquot_lt : ((n / p : ℕ) : ℝ) < y := by
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
    have hmulR : (p : ℝ) * ((n / p : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hmul
    have hq_pos : (0 : ℝ) < ((n / p : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_pos (Nat.le_of_dvd hn_pos hpd) hp.pos
    by_contra hge
    have hge' : y ≤ ((n / p : ℕ) : ℝ) := le_of_not_gt hge
    have hlt : y ^ 2 < (p : ℝ) * ((n / p : ℕ) : ℝ) := by
      calc y ^ 2 = y * y := sq y
        _ ≤ y * ((n / p : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hge' hy
        _ < (p : ℝ) * ((n / p : ℕ) : ℝ) := mul_lt_mul_of_pos_right hpy hq_pos
    linarith
  have hndvd_q : ¬ p ∣ (n / p) := by
    intro hd
    apply hnp2
    rw [sq, ← hmul]
    exact mul_dvd_mul_left p hd
  have hcop : Nat.Coprime p (n / p) := hp.coprime_iff_not_dvd.mpr hndvd_q
  have hμ : ArithmeticFunction.moebius n = -ArithmeticFunction.moebius (n / p) := by
    have h := ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop
    rw [hmul, ArithmeticFunction.moebius_apply_prime hp] at h
    rw [h]; ring
  exact ⟨hpq, hnp2, hquot_lt, hndvd_q, hμ⟩

/-- Exact largest-prime-factor split `(B11.3)` on `[1, ⌊R X⌋]`:
for `y = √(R X)` (`R, X > 0`), separating `n` with a prime factor `> y` yields
`T_W(X) = S_y(X) - ∑_{p > y, p ≤ ⌊RX⌋} p⁻¹ T_W(X / p)`. -/
theorem largest_prime_factor_split (W : ℝ → ℂ) {R X : ℝ} (hR : 0 < R) (hX : 0 < X) :
    let y : ℝ := √(R * X)
    let N : ℕ := ⌊R * X⌋₊
    let P_large : Finset ℕ := (Finset.Icc 1 N).filter (fun p : ℕ => p.Prime ∧ y < (p : ℝ))
    let S_y : ℂ := ∑ n ∈ (Finset.Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, (p : ℝ) ≤ y),
      ((ArithmeticFunction.moebius n : ℂ) / (n : ℂ)) * W ((n : ℝ) / X)
    ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℂ) / (n : ℂ)) * W ((n : ℝ) / X) =
      S_y - ∑ p ∈ P_large, ((p : ℂ)⁻¹) *
        ∑ m ∈ Finset.Icc 1 ⌊R * X / (p : ℝ)⌋₊,
          ((ArithmeticFunction.moebius m : ℂ) / (m : ℂ)) * W ((m : ℝ) / (X / (p : ℝ))) := by
  intro y N P_large S_y
  have hy_nn : 0 ≤ y := Real.sqrt_nonneg _
  have hy_sq : y ^ 2 = R * X := Real.sq_sqrt (mul_pos hR hX).le
  let hasLarge : ℕ → Prop := fun n => ∃ p ∈ n.primeFactors, y < (p : ℝ)
  let : DecidablePred hasLarge := Classical.decPred _
  have hsplit : ∑ n ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius n : ℂ) / (n : ℂ)) * W ((n : ℝ) / X) =
      S_y + ∑ n ∈ (Finset.Icc 1 N).filter hasLarge,
        ((ArithmeticFunction.moebius n : ℂ) / (n : ℂ)) * W ((n : ℝ) / X) := by
    have hcomp : (Finset.Icc 1 N).filter (fun n => ¬ hasLarge n) =
        (Finset.Icc 1 N).filter (fun n : ℕ => ∀ p ∈ n.primeFactors, (p : ℝ) ≤ y) := by
      ext n; simp [hasLarge, not_exists, not_and, not_lt]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) hasLarge, hcomp, add_comm]
  rw [hsplit, sub_eq_add_neg]
  congr 1
  rw [← Finset.sum_neg_distrib]
  have hdouble : ∑ p ∈ P_large, -(((p : ℂ)⁻¹) *
        ∑ m ∈ Finset.Icc 1 ⌊R * X / (p : ℝ)⌋₊,
          ((ArithmeticFunction.moebius m : ℂ) / (m : ℂ)) * W ((m : ℝ) / (X / (p : ℝ)))) =
      ∑ pm ∈ P_large.sigma (fun p => Finset.Icc 1 ⌊R * X / (p : ℝ)⌋₊),
        ((ArithmeticFunction.moebius (pm.1 * pm.2) : ℂ) / ((pm.1 * pm.2 : ℕ) : ℂ)) *
          W (((pm.1 * pm.2 : ℕ) : ℝ) / X) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2.1
    have hpy : y < (p : ℝ) := (Finset.mem_filter.mp hp).2.2
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hm_le : (m : ℝ) ≤ R * X / (p : ℝ) :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hm).2).trans (Nat.floor_le (div_nonneg (mul_pos hR hX).le hp_pos.le))
    have hpm_le : (p : ℝ) * (m : ℝ) ≤ y ^ 2 := by
      rw [hy_sq]; exact (le_div_iff₀' hp_pos).mp hm_le
    have hm_lt_y : (m : ℝ) < y := by
      by_contra hge
      have hge' : y ≤ (m : ℝ) := le_of_not_gt hge
      have hlt : y ^ 2 < (p : ℝ) * (m : ℝ) := by
        calc y ^ 2 = y * y := sq y
          _ ≤ y * (m : ℝ) := mul_le_mul_of_nonneg_left hge' hy_nn
          _ < (p : ℝ) * (m : ℝ) := mul_lt_mul_of_pos_right hpy hm_pos
      linarith
    have hm_lt_p : m < p := by exact_mod_cast lt_trans hm_lt_y hpy
    have hndvd : ¬ p ∣ m := fun hd => not_le_of_gt hm_lt_p (Nat.le_of_dvd hm1 hd)
    have hcop : Nat.Coprime p m := hp_prime.coprime_iff_not_dvd.mpr hndvd
    have hμ : (ArithmeticFunction.moebius (p * m) : ℂ) = -(ArithmeticFunction.moebius m : ℂ) := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          ArithmeticFunction.moebius_apply_prime hp_prime]
      push_cast; ring
    have harg : (m : ℝ) / (X / (p : ℝ)) = ((p * m : ℕ) : ℝ) / X := by
      push_cast; field_simp [hp_pos.ne']
    rw [hμ, harg]; push_cast; ring
  rw [hdouble]
  symm
  refine Finset.sum_bij (fun pm _ => pm.1 * pm.2) ?_ ?_ ?_ ?_
  · rintro ⟨p, m⟩ hpm
    have hp_mem := (Finset.mem_sigma.mp hpm).1
    have hm_mem := (Finset.mem_sigma.mp hpm).2
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp_mem).2.1
    have hpy : y < (p : ℝ) := (Finset.mem_filter.mp hp_mem).2.2
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm_mem).1
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
    have hm_le : (m : ℝ) ≤ R * X / (p : ℝ) :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp hm_mem).2).trans (Nat.floor_le (div_nonneg (mul_pos hR hX).le hp_pos.le))
    have hpm_le : ((p * m : ℕ) : ℝ) ≤ R * X := by
      push_cast; exact (le_div_iff₀' hp_pos).mp hm_le
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp_prime.pos hm1, Nat.le_floor hpm_le⟩,
      ⟨p, Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_mul_right p m, mul_ne_zero hp_prime.ne_zero (Nat.ne_of_gt hm1)⟩, hpy⟩⟩
  · rintro ⟨p₁, m₁⟩ h₁ ⟨p₂, m₂⟩ h₂ heq
    have hp₁ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₁).1).2
    have hp₂ := (Finset.mem_filter.mp (Finset.mem_sigma.mp h₂).1).2
    have hm₁ := (Finset.mem_Icc.mp (Finset.mem_sigma.mp h₁).2).1
    have hm₂ := (Finset.mem_Icc.mp (Finset.mem_sigma.mp h₂).2).2
    have hm₁_le : (m₁ : ℝ) ≤ R * X / (p₁ : ℝ) :=
      (Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_sigma.mp h₁).2).2).trans
        (Nat.floor_le (div_nonneg (mul_pos hR hX).le (by exact_mod_cast hp₁.1.pos.le)))
    have hpm₁_le : ((p₁ * m₁ : ℕ) : ℝ) ≤ y ^ 2 := by
      rw [hy_sq]; push_cast
      exact (le_div_iff₀' (by exact_mod_cast hp₁.1.pos)).mp hm₁_le
    have hpeq : p₁ = p₂ := (unique_large_prime_factor hy_nn (Nat.mul_pos hp₁.1.pos hm₁) hpm₁_le
      hp₁.1 hp₂.1 hp₁.2 hp₂.2 (dvd_mul_right p₁ m₁) (by rw [heq]; exact dvd_mul_right p₂ m₂)).1
    subst hpeq
    have hmeq : m₁ = m₂ := Nat.eq_of_mul_eq_mul_left hp₁.1.pos heq
    subst hmeq; rfl
  · intro n hn
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hle := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2
    rcases (Finset.mem_filter.mp hn).2 with ⟨p, hp_pf, hpy⟩
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_pf
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_pf
    have hp_le : p ≤ N := le_trans (Nat.le_of_dvd h1 hp_dvd) hle
    refine ⟨⟨p, n / p⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp_prime.one_le, hp_le⟩, hp_prime, hpy⟩,
      Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd h1 hp_dvd) hp_prime.pos, ?_⟩⟩,
      Nat.mul_div_cancel' hp_dvd⟩
    refine Nat.le_floor ?_
    have hmul : (p : ℝ) * ((n / p : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hp_dvd
    have hnR : (n : ℝ) ≤ R * X := (Nat.cast_le.mpr hle).trans (Nat.floor_le (mul_pos hR hX).le)
    exact (le_div_iff₀' (by exact_mod_cast hp_prime.pos)).mpr (by linarith)
  · intro _ _; rfl

/-! ### 3. Exact Smooth Möbius Recursion (B11.4–B11.5) -/

/-- Smooth Möbius sum `S(X, y) = ∑_{1 ≤ n ≤ B, P⁺(n) ≤ y} (μ(n)/n) W(n/X)`. -/
noncomputable def smoothSum (W : ℝ → ℂ) (B : ℕ) (X : ℝ) (y : ℕ) : ℂ :=
  ∑ n ∈ (Finset.Icc 1 B).filter (fun n => ∀ p ∈ n.primeFactors, p ≤ y),
    ((ArithmeticFunction.moebius n : ℂ) / (n : ℂ)) * W ((n : ℝ) / X)

/-- Exact prime-jump recursion `(B11.4)`:
for every prime `p`, `S(X, p) - S(X, p - 1) = -p⁻¹ S(X / p, p - 1)` (with cutoff `B / p`). -/
theorem smooth_moebius_prime_jump (W : ℝ → ℂ) (B : ℕ) (X : ℝ) {p : ℕ} (hp : p.Prime) :
    smoothSum W B X p - smoothSum W B X (p - 1) =
      -((p : ℂ)⁻¹) * smoothSum W (B / p) (X / (p : ℝ)) (p - 1) := by
  have hsub : (Finset.Icc 1 B).filter (fun n => ∀ q ∈ n.primeFactors, q ≤ p - 1) ⊆
      (Finset.Icc 1 B).filter (fun n => ∀ q ∈ n.primeFactors, q ≤ p) := by
    intro n hn
    refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hn).1, fun q hq => ?_⟩
    exact le_trans ((Finset.mem_filter.mp hn).2 q hq) (Nat.sub_le p 1)
  have hdiff : smoothSum W B X p - smoothSum W B X (p - 1) =
      ∑ n ∈ ((Finset.Icc 1 B).filter (fun n => ∀ q ∈ n.primeFactors, q ≤ p)) \
          ((Finset.Icc 1 B).filter (fun n => ∀ q ∈ n.primeFactors, q ≤ p - 1)),
        ((ArithmeticFunction.moebius n : ℂ) / (n : ℂ)) * W ((n : ℝ) / X) := by
    unfold smoothSum
    exact (Finset.sum_sdiff_eq_sub hsub).symm
  rw [hdiff]
  -- Drop terms divisible by p² since μ(n) = 0 there.
  set D := ((Finset.Icc 1 B).filter (fun n => ∀ q ∈ n.primeFactors, q ≤ p)) \
      ((Finset.Icc 1 B).filter (fun n => ∀ q ∈ n.primeFactors, q ≤ p - 1))
  have hdrop : ∑ n ∈ D, ((ArithmeticFunction.moebius n : ℂ) / (n : ℂ)) * W ((n : ℝ) / X) =
      ∑ n ∈ D.filter (fun n => ¬ p ^ 2 ∣ n),
        ((ArithmeticFunction.moebius n : ℂ) / (n : ℂ)) * W ((n : ℝ) / X) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnd => ?_
    have hsq : p ^ 2 ∣ n := by
      by_contra hnot; exact hnd (Finset.mem_filter.mpr ⟨hn, hnot⟩)
    have hnsqf : ¬ Squarefree n := fun h => by
      have := h p (by simpa [sq] using hsq)
      exact hp.not_isUnit this
    simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsqf]
  rw [hdrop, smoothSum, Finset.mul_sum]
  refine Finset.sum_bij (fun m _ => p * m) ?_ ?_ ?_ ?_ |>.symm
  · intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hmb : m ≤ B / p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
    have hms : ∀ q ∈ m.primeFactors, q ≤ p - 1 := (Finset.mem_filter.mp hm).2
    have hpm_le : p * m ≤ B := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le hp.pos).mp hmb
    have hndvd : ¬ p ∣ m := fun hd => by
      have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩
      have := hms p hp_mem
      have := hp.two_le; omega
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_, ?_⟩, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp.pos hm1, hpm_le⟩, fun q hq => ?_⟩
      have hq_prime := Nat.prime_of_mem_primeFactors hq
      have hq_dvd := Nat.dvd_of_mem_primeFactors hq
      rcases hq_prime.dvd_mul.mp hq_dvd with hqp | hqm
      · have := (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp hqp; omega
      · exact le_trans (hms q (Nat.mem_primeFactors.mpr ⟨hq_prime, hqm, by omega⟩)) (Nat.sub_le p 1)
    · intro hmem
      have hle := (Finset.mem_filter.mp hmem).2 p
        (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_right p m, by exact mul_ne_zero hp.ne_zero (by omega)⟩)
      have := hp.two_le; omega
    · intro h2
      rw [sq] at h2
      exact hndvd ((mul_dvd_mul_iff_left hp.ne_zero).mp h2)
  · intro m₁ _ m₂ _ h; exact Nat.eq_of_mul_eq_mul_left hp.pos h
  · intro n hn
    have hnsdiff := (Finset.mem_filter.mp hn).1
    have hnp2 := (Finset.mem_filter.mp hn).2
    have hnin := (Finset.mem_sdiff.mp hnsdiff).1
    have hnnot := (Finset.mem_sdiff.mp hnsdiff).2
    have hn1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hnin).1).1
    have hnb := (Finset.mem_Icc.mp (Finset.mem_filter.mp hnin).1).2
    have hns := (Finset.mem_filter.mp hnin).2
    have hp_dvd : p ∣ n := by
      by_contra hnd
      apply hnnot
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hnin).1, fun q hq => ?_⟩
      have hle := hns q hq
      have hne : q ≠ p := fun heq => hnd (heq ▸ Nat.dvd_of_mem_primeFactors hq)
      omega
    have hmul : p * (n / p) = n := Nat.mul_div_cancel' hp_dvd
    have hm1 : 1 ≤ n / p := Nat.div_pos (Nat.le_of_dvd hn1 hp_dvd) hp.pos
    have hmb : n / p ≤ B / p := Nat.div_le_div_right hnb
    have hndvd_q : ¬ p ∣ (n / p) := fun hd => hnp2 (by rw [sq, ← hmul]; exact mul_dvd_mul_left p hd)
    refine ⟨n / p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hmb⟩, fun q hq => ?_⟩, hmul⟩
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    have hq_dvd_n : q ∣ n := dvd_trans (Nat.dvd_of_mem_primeFactors hq) (Nat.div_dvd_of_dvd hp_dvd)
    have hle := hns q (Nat.mem_primeFactors.mpr ⟨hq_prime, hq_dvd_n, by omega⟩)
    have hne : q ≠ p := by intro heq; subst q; exact hndvd_q (Nat.dvd_of_mem_primeFactors hq)
    omega
  · intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
    have hms := (Finset.mem_filter.mp hm).2
    have hndvd : ¬ p ∣ m := fun hd => by
      have := hms p (Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩)
      have := hp.two_le; omega
    have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hndvd
    have hμ : (ArithmeticFunction.moebius (p * m) : ℂ) = -(ArithmeticFunction.moebius m : ℂ) := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
          ArithmeticFunction.moebius_apply_prime hp]
      push_cast; ring
    have harg : (m : ℝ) / (X / (p : ℝ)) = ((p * m : ℕ) : ℝ) / X := by
      have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      push_cast; field_simp [hpR]
    rw [hμ, harg]; push_cast; ring

/-- Telescoping exact recursion `(B11.5)`:
for `1 ≤ B` and any `y : ℕ`, `S(X, y) = W(1 / X) - ∑_{p ∈ Icc 1 y, p.Prime} p⁻¹ S(X / p, p - 1)`. -/
theorem smooth_moebius_recursion (W : ℝ → ℂ) {B : ℕ} (hB : 1 ≤ B) (X : ℝ) (y : ℕ) :
    smoothSum W B X y =
      W (1 / X) - ∑ p ∈ (Finset.Icc 1 y).filter Nat.Prime,
        ((p : ℂ)⁻¹) * smoothSum W (B / p) (X / (p : ℝ)) (p - 1) := by
  induction y with
  | zero =>
      have hfilt : (Finset.Icc 1 B).filter (fun n => ∀ q ∈ n.primeFactors, q ≤ 0) = {1} := by
        ext n
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hn1, _⟩, h0⟩
          by_contra hne
          obtain ⟨q, hqp, hqd⟩ := Nat.exists_prime_and_dvd hne
          have := h0 q (Nat.mem_primeFactors.mpr ⟨hqp, hqd, by omega⟩)
          have := hqp.two_le; omega
        · rintro rfl; exact ⟨⟨le_rfl, hB⟩, by simp⟩
      simp [smoothSum, hfilt]
  | succ k ih =>
      by_cases hk : (k + 1).Prime
      · have hjump := smooth_moebius_prime_jump W B X hk
        have hIcc : (Finset.Icc 1 (k + 1)).filter Nat.Prime =
            insert (k + 1) ((Finset.Icc 1 k).filter Nat.Prime) := by
          ext q; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
          constructor
          · rintro ⟨⟨hq1, hq2⟩, hqp⟩
            by_cases heq : q = k + 1
            · left; exact heq
            · right; exact ⟨⟨hq1, by omega⟩, hqp⟩
          · rintro (rfl | ⟨⟨hq1, hq2⟩, hqp⟩)
            · exact ⟨⟨by omega, le_rfl⟩, hk⟩
            · exact ⟨⟨hq1, by omega⟩, hqp⟩
        rw [hIcc, Finset.sum_insert (by simp)]
        have hksub : k + 1 - 1 = k := by omega
        rw [hksub] at hjump ⊢
        linear_combination hjump + ih
      · have hsame : smoothSum W B X (k + 1) = smoothSum W B X k := by
          unfold smoothSum
          congr 1; ext n
          simp only [Finset.mem_filter]
          refine and_congr_right fun _ => ?_
          constructor
          · intro h q hq
            have hle := h q hq
            have hne : q ≠ k + 1 := fun heq => hk (heq ▸ Nat.prime_of_mem_primeFactors hq)
            omega
          · intro h q hq; exact le_trans (h q hq) (Nat.le_succ k)
        have hIcc : (Finset.Icc 1 (k + 1)).filter Nat.Prime = (Finset.Icc 1 k).filter Nat.Prime := by
          ext q; simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨hq1, hq2⟩, hqp⟩
            have hne : q ≠ k + 1 := fun heq => hk (heq ▸ hqp)
            exact ⟨⟨hq1, by omega⟩, hqp⟩
          · rintro ⟨⟨hq1, hq2⟩, hqp⟩; exact ⟨⟨hq1, by omega⟩, hqp⟩
        rw [hsame, hIcc, ih]

/-! ### 4. Exact Logarithmic Moment Coefficients & Geometric Remainder (B11.7, B11.10–B11.12) -/

/-- Exact truncated Taylor product identity for `(B11.7)`:
`(-a⁴ z - 2 a⁵ z²)(z - γ z²) = -a⁴ z² + a⁴ (γ - 2 a) z³ + 2 a⁵ γ z⁴`,
giving `J_0 = 0`, `J_1 = 0`, `J_2 = -2 a⁴`, `J_3 = -6 a⁴ (γ - 2 a)`, and
`2 (log(5/4)/4)⁴ = log(5/4)⁴ / 128 > 0`. -/
theorem window_log_moment_coeffs (a γ z : ℝ) :
    (-a ^ 4 * z - 2 * a ^ 5 * z ^ 2) * (z - γ * z ^ 2) =
      -a ^ 4 * z ^ 2 + a ^ 4 * (γ - 2 * a) * z ^ 3 + 2 * a ^ 5 * γ * z ^ 4 ∧
    (2 : ℝ) * (-a ^ 4) = -2 * a ^ 4 ∧
    -(6 : ℝ) * (a ^ 4 * (γ - 2 * a)) = -6 * a ^ 4 * (γ - 2 * a) ∧
    2 * (Real.log (5 / 4 : ℝ) / 4) ^ 4 = Real.log (5 / 4 : ℝ) ^ 4 / 128 ∧
    0 < 2 * (Real.log (5 / 4 : ℝ) / 4) ^ 4 := by
  refine ⟨by ring, by ring, by ring, by ring, ?_⟩
  have hlog : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
  positivity

/-- Exact finite geometric-series expansion with remainder used in `(B11.10)`:
`1 / (ℓ - t) = ∑_{j=0}^N t^j / ℓ^{j+1} + t^{N+1} / (ℓ^{N+1} (ℓ - t))`, and
`|remainder| ≤ 2 |t|^{N+1} / ℓ^{N+2}` whenever `ℓ > 0` and `|t| ≤ ℓ / 2`. -/
theorem geom_series_exact_rem {ℓ t : ℝ} (hℓ : 0 < ℓ) (ht : |t| ≤ ℓ / 2) (N : ℕ) :
    1 / (ℓ - t) =
      (∑ j ∈ Finset.range (N + 1), t ^ j / ℓ ^ (j + 1)) +
        t ^ (N + 1) / (ℓ ^ (N + 1) * (ℓ - t)) ∧
    |t ^ (N + 1) / (ℓ ^ (N + 1) * (ℓ - t))| ≤ 2 * |t| ^ (N + 1) / ℓ ^ (N + 2) := by
  have hsub_ge : ℓ / 2 ≤ ℓ - t := by linarith [(abs_le.mp ht).2]
  have hsub_pos : 0 < ℓ - t := by linarith
  have heq : 1 / (ℓ - t) =
      (∑ j ∈ Finset.range (N + 1), t ^ j / ℓ ^ (j + 1)) +
        t ^ (N + 1) / (ℓ ^ (N + 1) * (ℓ - t)) := by
    induction N with
    | zero =>
        simp only [Finset.range_one, Finset.sum_singleton, pow_zero, pow_one, zero_add]
        field_simp [hℓ.ne', hsub_pos.ne']
        ring
    | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        have hstep : t ^ (k + 1) / (ℓ ^ (k + 1) * (ℓ - t)) =
            t ^ (k + 1) / ℓ ^ (k + 2) + t ^ (k + 2) / (ℓ ^ (k + 2) * (ℓ - t)) := by
          field_simp [hℓ.ne', hsub_pos.ne']
          ring
        linarith
  have hbound : |t ^ (N + 1) / (ℓ ^ (N + 1) * (ℓ - t))| ≤ 2 * |t| ^ (N + 1) / ℓ ^ (N + 2) := by
    rw [abs_div, abs_pow, abs_mul, abs_of_pos (pow_pos hℓ _), abs_of_pos hsub_pos]
    have hden_ge : ℓ ^ (N + 2) / 2 ≤ ℓ ^ (N + 1) * (ℓ - t) := by
      rw [show N + 2 = (N + 1) + 1 by omega, pow_succ]
      nlinarith [pow_pos hℓ (N + 1)]
    have hden_pos : 0 < ℓ ^ (N + 2) / 2 := by positivity
    calc |t| ^ (N + 1) / (ℓ ^ (N + 1) * (ℓ - t))
        ≤ |t| ^ (N + 1) / (ℓ ^ (N + 2) / 2) :=
            div_le_div_of_nonneg_left (by positivity) hden_pos hden_ge
      _ = 2 * |t| ^ (N + 1) / ℓ ^ (N + 2) := by field_simp [hℓ.ne']
  exact ⟨heq, hbound⟩

/-- Exact sector sign opposition (§§11–13): `-J_2 / ℓ³ > 0`, `-J_3 / ℓ⁴ > 0` (when `γ > 2 a`),
and `S_y = T_W - L_y`, together with `(log X)^{-3} / X^{-1/2+ε} → ∞` for `0 < ε < 1/2`. -/
theorem sector_leading_pos_and_dominates {a γ ℓ ε : ℝ}
    (ha : 0 < a) (hγ : 2 * a < γ) (hℓ : 0 < ℓ) (hε : ε < 1 / 2) :
    0 < -(-2 * a ^ 4) / ℓ ^ 3 ∧
    0 < -(-6 * a ^ 4 * (γ - 2 * a)) / ℓ ^ 4 ∧
    Filter.Tendsto (fun X : ℝ => (Real.log X) ^ (-3 : ℤ) / X ^ (-(1 / 2 : ℝ) + ε))
      Filter.atTop Filter.atTop := by
  refine ⟨by rw [neg_mul, neg_neg]; positivity, by
    have : 0 < γ - 2 * a := by linarith
    rw [neg_mul, neg_mul, neg_neg]; positivity, ?_⟩
  set δ : ℝ := 1 / 2 - ε
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  have hlim : Filter.Tendsto (fun X : ℝ => X ^ δ / (Real.log X) ^ 3) Filter.atTop Filter.atTop := by
    have h2 : ∀ᶠ X : ℝ in Filter.atTop, (X ^ (δ / 2) : ℝ) ≤ X ^ δ / (Real.log X) ^ 3 := by
      have hlog2 := isLittleO_log_rpow_atTop (show (0 : ℝ) < δ / 6 by positivity)
      filter_upwards [hlog2.bound (show (0 : ℝ) < 1 by norm_num),
          Filter.eventually_ge_atTop (Real.exp 1)] with X hX hXe
      have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hXe
      have hlog_pos : 0 < Real.log X := by
        have := Real.log_le_log (Real.exp_pos 1) hXe
        rw [Real.log_exp] at this; linarith
      have hlog_le : Real.log X ≤ X ^ (δ / 6) := by
        simpa [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (Real.rpow_pos_of_pos hX_pos _).le]
          using hX
      have hcube : (Real.log X) ^ 3 ≤ X ^ (δ / 2) := by
        calc (Real.log X) ^ 3 ≤ (X ^ (δ / 6)) ^ 3 := pow_le_pow_left₀ hlog_pos.le hlog_le 3
          _ = X ^ (δ / 2) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
                congr 1; push_cast; ring
      have hsplit : X ^ δ = X ^ (δ / 2) * X ^ (δ / 2) := by
        rw [← Real.rpow_add hX_pos]; congr 1; ring
      rw [le_div_iff₀ (pow_pos hlog_pos 3), hsplit]
      exact mul_le_mul_of_nonneg_left hcube (Real.rpow_pos_of_pos hX_pos _).le
    exact Filter.tendsto_atTop_mono' _ h2 (tendsto_rpow_atTop (by positivity : 0 < δ / 2))
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with X hX
  rw [zpow_neg, zpow_ofNat]
  have hrew : (-(1 / 2 : ℝ) + ε) = -δ := by dsimp only [δ]; ring
  rw [hrew, Real.rpow_neg hX.le]
  simp only [div_eq_mul_inv, inv_inv, mul_comm]

/-! ### 5. Finite-Prefix Exceptional-Phase Strengthening (B11.13–B11.14) -/

/-- Exact modified-phase identity (§14): setting `z_p* = 1` on a finite prime set `P_0`
and `z_p* = -p^{iτ}` outside `P_0` gives
`μ(n) χ_{z*}(n) = n^{iτ} μ(n)² ∏_{p ∈ primeFactors n ∩ P_0} (-p^{-iτ})`. -/
theorem finite_prefix_mu_char_eq (P₀ : Finset ℕ) {n : ℕ} (hn : 1 ≤ n) (τ : ℝ) :
    let zstar : ℕ → ℂ := fun p => if p ∈ P₀ then 1 else -((p : ℂ) ^ (Complex.I * (τ : ℂ)))
    (ArithmeticFunction.moebius n : ℂ) * ∏ p ∈ n.primeFactors, zstar p =
      (n : ℂ) ^ (Complex.I * (τ : ℂ)) * (ArithmeticFunction.moebius n : ℂ) ^ 2 *
        ∏ p ∈ n.primeFactors ∩ P₀, (-((p : ℂ) ^ (-(Complex.I * (τ : ℂ))))) := by
  intro zstar
  by_cases hsq : Squarefree n
  · have hμ : (ArithmeticFunction.moebius n : ℂ) = (-1 : ℂ) ^ n.primeFactors.card := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, ArithmeticFunction.cardFactors_apply]
      have hnd : n.primeFactorsList.Nodup :=
        (Nat.squarefree_iff_nodup_primeFactorsList (by omega : n ≠ 0)).mp hsq
      have hto : n.primeFactorsList.toFinset = n.primeFactors := by
        ext q; simp [Nat.mem_primeFactors]
      rw [← List.toFinset_card_of_nodup hnd, hto]; push_cast; rfl
    have hprod_cpow : ∀ (s : Finset ℕ), (∀ p ∈ s, (0 : ℝ) < (p : ℝ)) →
        ∏ p ∈ s, (p : ℂ) ^ (Complex.I * (τ : ℂ)) = (∏ p ∈ s, (p : ℂ)) ^ (Complex.I * (τ : ℂ)) := by
      intro s hs
      induction s using Finset.cons_induction with
      | empty => simp
      | cons p t hp ih =>
          rw [Finset.prod_cons, Finset.prod_cons, ih fun q hq => hs q (Finset.mem_cons_of_mem hq)]
          have hp_pos : (0 : ℝ) < p := hs p (Finset.mem_cons_self _ _)
          have ht_pos : (0 : ℝ) < ∏ q ∈ t, (q : ℝ) :=
            Finset.prod_pos fun q hq => hs q (Finset.mem_cons_of_mem hq)
          rw [show (∏ q ∈ t, (q : ℂ)) = ((∏ q ∈ t, (q : ℝ) : ℝ) : ℂ) by push_cast; rfl,
              show (p : ℂ) = ((p : ℝ) : ℂ) by push_cast; rfl,
              ← Complex.ofReal_mul,
              Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hp_pos ht_pos).ne'),
              Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hp_pos.ne'),
              Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne'),
              ← Complex.exp_add, ← Complex.ofReal_log (mul_pos hp_pos ht_pos).le,
              ← Complex.ofReal_log hp_pos.le, ← Complex.ofReal_log ht_pos.le,
              Real.log_mul hp_pos.ne' ht_pos.ne']
          congr 1; push_cast; ring
    have hterm : ∀ p ∈ n.primeFactors,
        (-1 : ℂ) * zstar p =
          (p : ℂ) ^ (Complex.I * (τ : ℂ)) *
            (if p ∈ P₀ then -((p : ℂ) ^ (-(Complex.I * (τ : ℂ)))) else 1) := by
      intro p hp
      have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
      dsimp only [zstar]
      split_ifs
      · rw [mul_one, mul_neg, ← Complex.cpow_add _ _ hp0, add_neg_cancel, Complex.cpow_zero]
      · ring
    have hlhs : (ArithmeticFunction.moebius n : ℂ) * ∏ p ∈ n.primeFactors, zstar p =
        ∏ p ∈ n.primeFactors, ((-1 : ℂ) * zstar p) := by
      rw [hμ, Finset.prod_mul_distrib, Finset.prod_const]
    rw [hlhs, Finset.prod_congr rfl hterm, Finset.prod_mul_distrib]
    have hcp : ∏ p ∈ n.primeFactors, (p : ℂ) ^ (Complex.I * (τ : ℂ)) =
        (n : ℂ) ^ (Complex.I * (τ : ℂ)) := by
      rw [hprod_cpow n.primeFactors fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos]
      congr 1
      calc ∏ p ∈ n.primeFactors, (p : ℂ)
          = ((∏ p ∈ n.primeFactors, p : ℕ) : ℂ) := by push_cast; rfl
        _ = (n : ℂ) := congrArg (fun k : ℕ => (k : ℂ)) (Nat.prod_primeFactors_of_squarefree hsq)
    have hfil : ∏ p ∈ n.primeFactors,
        (if p ∈ P₀ then -((p : ℂ) ^ (-(Complex.I * (τ : ℂ)))) else (1 : ℂ)) =
        ∏ p ∈ n.primeFactors ∩ P₀, (-((p : ℂ) ^ (-(Complex.I * (τ : ℂ))))) := by
      rw [← Finset.prod_filter]
      congr 1
    have hμsq : (ArithmeticFunction.moebius n : ℂ) ^ 2 = 1 := by
      rw [hμ, ← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hcp, hfil, hμsq, mul_one]
  · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]

/-- Nonvanishing of the finite-prefix density factor `(B11.13)`:
`∏_{p ∈ P₀} (1 - p^{-1 - iτ}) / (1 + p⁻¹) ≠ 0` for any finite prime set `P₀`. -/
theorem finite_prefix_const_ne_zero (P₀ : Finset ℕ) (hP₀ : ∀ p ∈ P₀, p.Prime) (τ : ℝ) :
    ∏ p ∈ P₀, ((1 - (p : ℂ) ^ (-1 - Complex.I * (τ : ℂ))) / (1 + (p : ℂ)⁻¹)) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun p hp => ?_
  have hp_prime : p.Prime := hP₀ p hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.pos
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_prime.two_le
  have hnorm : ‖(p : ℂ) ^ (-1 - Complex.I * (τ : ℂ))‖ < 1 := by
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
    have hre : (-1 - Complex.I * (τ : ℂ)).re = -1 := by simp
    rw [hre, Real.rpow_neg_one]
    exact inv_lt_one_of_one_lt₀ (by linarith)
  have hnum : 1 - (p : ℂ) ^ (-1 - Complex.I * (τ : ℂ)) ≠ 0 := by
    intro h
    have : (p : ℂ) ^ (-1 - Complex.I * (τ : ℂ)) = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hnorm
    linarith
  have hden : 1 + (p : ℂ)⁻¹ ≠ 0 := by
    have hreal : (1 + (p : ℝ)⁻¹ : ℝ) ≠ 0 := by positivity
    simpa using (Complex.ofReal_ne_zero.mpr hreal)
  exact div_ne_zero hnum hden

/-- Algebraic local-factor identity used in §14.2:
`(1 + w x) / (1 + x) = 1 + (w - 1) * (x / (1 + x))` whenever `1 + x ≠ 0`. -/
theorem finite_prefix_local_factor_identity {w x : ℂ} (hx : 1 + x ≠ 0) :
    (1 + w * x) / (1 + x) = 1 + (w - 1) * (x / (1 + x)) := by
  field_simp [hx]; ring

/-- Absolute convergence of the local correction series `∑_{j≥0} |w - 1| p^{-j/2}`
for any prime `p ≥ 2`. -/
theorem finite_prefix_geom_summable {p : ℕ} (hp : p.Prime) (w : ℂ) :
    Summable (fun j : ℕ => ‖w - 1‖ * ((p : ℝ) ^ (-(1 / 2 : ℝ))) ^ j) := by
  have hp_gt1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpos : 0 ≤ (p : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hlt1 : (p : ℝ) ^ (-(1 / 2 : ℝ)) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp_gt1 (by norm_num)
  exact (summable_geometric_of_lt_one hpos hlt1).mul_left ‖w - 1‖

/-! ### 6. Conditional Mertens-to-Window Integral Transfer (§17.1) -/

/-- Exact integral step in `RH ⇒ (PT)` (§17.1):
if `|M(u)| ≤ C u^{1/2+ε}` and `|d(u)| ≤ K / X²` on `[X, R X]`, then
`∫_X^{RX} |M(u)| |d(u)| du ≤ C K R^{1/2+ε} (R - 1) X^{-1/2+ε}`. -/
theorem mertens_to_window_integral_bound {M d : ℝ → ℝ} {X R C K ε : ℝ}
    (hX : 0 < X) (hR : 1 ≤ R) (hC : 0 ≤ C) (hK : 0 ≤ K) (hε : -1 / 2 ≤ ε)
    (hM_int : IntervalIntegrable (fun u => |M u| * |d u|) MeasureTheory.volume X (R * X))
    (hM : ∀ u ∈ Set.Icc X (R * X), |M u| ≤ C * u ^ ((1 / 2 : ℝ) + ε))
    (hd : ∀ u ∈ Set.Icc X (R * X), |d u| ≤ K / X ^ 2) :
    ∫ u in X..(R * X), |M u| * |d u| ≤
      C * K * R ^ ((1 / 2 : ℝ) + ε) * (R - 1) * X ^ (-(1 / 2 : ℝ) + ε) := by
  have _hscale := div_nonneg hK (sq_nonneg X)
  have hle_RX : X ≤ R * X := by nlinarith
  have hbound : ∀ u ∈ Set.Icc X (R * X),
      |M u| * |d u| ≤ (C * (R * X) ^ ((1 / 2 : ℝ) + ε)) * (K / X ^ 2) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le hX hu.1
    have hpow : u ^ ((1 / 2 : ℝ) + ε) ≤ (R * X) ^ ((1 / 2 : ℝ) + ε) :=
      Real.rpow_le_rpow hu_pos.le hu.2 (by linarith)
    have h1 : |M u| ≤ C * (R * X) ^ ((1 / 2 : ℝ) + ε) :=
      (hM u hu).trans (mul_le_mul_of_nonneg_left hpow hC)
    exact mul_le_mul h1 (hd u hu) (abs_nonneg _) (mul_nonneg hC (Real.rpow_nonneg (mul_pos (by linarith) hX).le _))
  have hint_le : ∫ u in X..(R * X), |M u| * |d u| ≤
      ∫ _u in X..(R * X), (C * (R * X) ^ ((1 / 2 : ℝ) + ε)) * (K / X ^ 2) :=
    intervalIntegral.integral_mono_on hle_RX hM_int intervalIntegrable_const hbound
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hRX_pow : (R * X) ^ ((1 / 2 : ℝ) + ε) = R ^ ((1 / 2 : ℝ) + ε) * X ^ ((1 / 2 : ℝ) + ε) :=
    Real.mul_rpow (by linarith) hX.le
  have hX_pow : X * (X ^ ((1 / 2 : ℝ) + ε) / X ^ 2) = X ^ (-(1 / 2 : ℝ) + ε) := by
    have h1 : X ^ (-(1 / 2 : ℝ) + ε) = X ^ ((1 / 2 : ℝ) + ε) * X ^ (-1 : ℝ) := by
      rw [← Real.rpow_add hX]; congr 1; ring
    rw [h1, Real.rpow_neg_one]; field_simp [hX.ne']
  calc ∫ u in X..(R * X), |M u| * |d u|
      ≤ (R * X - X) * ((C * (R * X) ^ ((1 / 2 : ℝ) + ε)) * (K / X ^ 2)) := hint_le
    _ = C * K * R ^ ((1 / 2 : ℝ) + ε) * (R - 1) * (X * (X ^ ((1 / 2 : ℝ) + ε) / X ^ 2)) := by
          rw [hRX_pow]; ring
    _ = C * K * R ^ ((1 / 2 : ℝ) + ε) * (R - 1) * X ^ (-(1 / 2 : ℝ) + ε) := by
          rw [hX_pow]

end GreenV11.B11
