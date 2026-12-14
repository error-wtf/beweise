import Mathlib

/-!
Torus–Möbius–Mellin Bridge (§6, §8, §9, §10 of the Independent RH Research Program):
1. Prime-phase polynomial `M_H(t) = ∑_{1 ≤ n ≤ H} (μ(n)/√n) exp(i t log n)` and exact
   prime-factorization representation `exp(i t log n) = ∏_{p ∣ n} exp(i t log p)` on squarefree `n`.
2. Exact Fourier-inversion representation of the bilinear Möbius sum:
     ∑_{1 ≤ a,b ≤ H} (μ(a)μ(b)/(ab)) K(ab/X)
       = (1 / (2 π √X)) * ∫ t : ℝ, khat t * exp(-i t log X) * M_H(t) ^ 2
   for `K(y) = √y * k(log y)` and `k(v) = (1/(2π)) ∫ khat(t) exp(i t v) dt`.
3. Exact generalization to the restricted rectangle sum `F₁(Y; A, B)` (`gcd(a,b) ∣ P`, `P` squarefree):
     F₁(Y; A, B) = (1 / (2 π √Y)) * ∫ t : ℝ, khat t * exp(-i t log Y) *
       ∑_{1 ≤ d ≤ min A B, Coprime d P} μ(d) * M_{A,d}(t) * M_{B,d}(t).
4. Explicit counterexample showing `M_H(t)^2 ≠ ‖M_H(t)‖^2` (phase preservation).
-/

noncomputable section
namespace RH.TorusMoebiusMellin

open Complex MeasureTheory Filter Set
open scoped BigOperators

/-- Finite critical Möbius phase polynomial `M_H(t) = ∑_{1 ≤ n ≤ H} (μ(n)/√n) exp(i t log n)`. -/
def M_poly (H : ℕ) (t : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 H,
    ((ArithmeticFunction.moebius n : ℂ) / (Real.sqrt n : ℂ)) *
      Complex.exp (Complex.I * t * Real.log n)

/-- Restricted critical Möbius phase polynomial `M_{A,d}(t)` over `1 ≤ a ≤ A` with `d ∣ a`. -/
def M_poly_div (A d : ℕ) (t : ℝ) : ℂ :=
  ∑ a ∈ (Finset.Icc 1 A).filter (fun a => d ∣ a),
    ((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) *
      Complex.exp (Complex.I * t * Real.log a)

/-- On squarefree `n ≥ 1`, `exp(i t log n)` factors as the product of prime phases `∏_{p ∈ n.primeFactors} exp(i t log p)`. -/
theorem prime_phase_factorization {n : ℕ} (hn : 1 ≤ n) (hsq : Squarefree n) (t : ℝ) :
    Complex.exp (Complex.I * t * Real.log n) =
      ∏ p ∈ n.primeFactors, Complex.exp (Complex.I * t * Real.log p) := by
  have _ : n ≠ 0 := by omega
  have hprod : (∏ p ∈ n.primeFactors, p) = n := Nat.prod_primeFactors_of_squarefree hsq
  have hlog : Real.log (n : ℝ) = ∑ p ∈ n.primeFactors, Real.log (p : ℝ) := by
    conv_lhs => rw [← hprod]
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact Nat.cast_ne_zero.mpr (Nat.pos_of_mem_primeFactors hp).ne'
  rw [hlog]
  simp only [Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]

/-- Log-coordinate scaling identity for the kernel `K(y) = √y * k(log y)` at `y = a * b / X`. -/
private lemma kernel_ab_div_X {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {X : ℝ} (hX : 0 < X)
    (k : ℝ → ℂ) (khat : ℝ → ℂ)
    (hinv : ∀ v : ℝ, k v = (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, khat t * Complex.exp (Complex.I * t * v)) :
    let K : ℝ → ℂ := fun y => (Real.sqrt y : ℂ) * k (Real.log y)
    ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) / ((a : ℂ) * (b : ℂ))) *
      K ((a * b : ℝ) / X) =
    (1 / (2 * Real.pi * Real.sqrt X : ℂ)) *
      ∫ t : ℝ, khat t * Complex.exp (-Complex.I * t * Real.log X) *
        (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
        (((ArithmeticFunction.moebius b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b)) := by
  intro K
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (by omega)
  have ha_ne : (Real.sqrt a : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr ha_pos).ne'
  have hb_ne : (Real.sqrt b : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hb_pos).ne'
  have hX_ne : (Real.sqrt X : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hX).ne'
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have ha_sq : (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) = (a : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt ha_pos.le
  have hb_sq : (Real.sqrt b : ℂ) * (Real.sqrt b : ℂ) = (b : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt hb_pos.le
  have hsqrt : Real.sqrt ((a * b : ℝ) / X) = Real.sqrt a * Real.sqrt b / Real.sqrt X := by
    rw [Real.sqrt_div (mul_nonneg ha_pos.le hb_pos.le), Real.sqrt_mul ha_pos.le]
  have hlog : Real.log ((a * b : ℝ) / X) = Real.log a + Real.log b - Real.log X := by
    rw [Real.log_div (mul_ne_zero ha_pos.ne' hb_pos.ne') hX.ne',
      Real.log_mul ha_pos.ne' hb_pos.ne']
  dsimp [K]
  rw [hsqrt, hinv (Real.log ((a * b : ℝ) / X)), hlog]
  have hexp_split : ∀ t : ℝ,
      Complex.exp (Complex.I * t * (Real.log a + Real.log b - Real.log X : ℝ)) =
      Complex.exp (-Complex.I * t * Real.log X) *
        Complex.exp (Complex.I * t * Real.log a) *
        Complex.exp (Complex.I * t * Real.log b) := by
    intro t
    have harg : Complex.I * (t : ℂ) * ((Real.log a + Real.log b - Real.log X : ℝ) : ℂ) =
        (-Complex.I * (t : ℂ) * (Real.log X : ℂ) + Complex.I * (t : ℂ) * (Real.log a : ℂ)) +
        Complex.I * (t : ℂ) * (Real.log b : ℂ) := by
      push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_add]
  have hconst_in : ∀ (c : ℂ) (f : ℝ → ℂ), c * ∫ t : ℝ, f t = ∫ t : ℝ, c * f t :=
    fun c f => (integral_const_mul c f).symm
  have h1 : ∀ J : ℂ, (ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) / ((a : ℂ) * (b : ℂ)) *
      ((Real.sqrt a : ℂ) * (Real.sqrt b : ℂ) / (Real.sqrt X : ℂ) *
        ((1 / (2 * Real.pi : ℂ)) * J)) =
      (1 / (2 * Real.pi * Real.sqrt X : ℂ)) *
        (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) *
         ((ArithmeticFunction.moebius b : ℂ) / (Real.sqrt b : ℂ)) * J) := by
    intro J
    rw [← ha_sq, ← hb_sq]
    field_simp [ha_ne, hb_ne, hX_ne, hpi_ne]
  push_cast
  rw [h1]
  congr 1
  rw [hconst_in]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  have hexp' := hexp_split t
  push_cast at hexp'
  rw [hexp']
  ring

private lemma integrable_khat_phase {khat : ℝ → ℂ} (hkhat : Integrable khat)
    (c : ℂ) (α : ℝ) :
    Integrable (fun t : ℝ => c * khat t * Complex.exp (Complex.I * (α : ℂ) * (t : ℂ))) := by
  refine Integrable.mono' (hkhat.norm.const_mul ‖c‖) ?_ ?_
  · have hmeas : AEStronglyMeasurable (fun t : ℝ => Complex.exp (Complex.I * (α : ℂ) * (t : ℂ))) :=
      (by fun_prop : Continuous fun t : ℝ => Complex.exp (Complex.I * (α : ℂ) * (t : ℂ))).aestronglyMeasurable
    exact (hkhat.aestronglyMeasurable.const_mul c).mul hmeas
  · filter_upwards with t
    have hnorm : ‖Complex.exp (Complex.I * (α : ℂ) * (t : ℂ))‖ = 1 := by
      have harg : Complex.I * (α : ℂ) * (t : ℂ) = (((α * t : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, norm_mul, hnorm, mul_one]

/-- Exact Torus–Möbius–Mellin representation of the bilinear sum `B(X)`:
    `∑_{1 ≤ a,b ≤ H} (μ(a)μ(b)/(ab)) K(ab/X) = (1/(2π√X)) ∫ khat(t) e^{-it log X} M_H(t)^2 dt`. -/
theorem bilinear_B_eq_fourier_M_sq (H : ℕ) {X : ℝ} (hX : 0 < X)
    (k khat : ℝ → ℂ) (hkhat : Integrable khat)
    (hinv : ∀ v : ℝ, k v = (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, khat t * Complex.exp (Complex.I * t * v)) :
    let K : ℝ → ℂ := fun y => (Real.sqrt y : ℂ) * k (Real.log y)
    (∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
      ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) / ((a : ℂ) * (b : ℂ))) *
        K ((a * b : ℝ) / X)) =
    (1 / (2 * Real.pi * Real.sqrt X : ℂ)) *
      ∫ t : ℝ, khat t * Complex.exp (-Complex.I * t * Real.log X) * (M_poly H t) ^ 2 := by
  intro K
  have hterm : ∀ a ∈ Finset.Icc 1 H, ∀ b ∈ Finset.Icc 1 H,
      ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) / ((a : ℂ) * (b : ℂ))) *
        K ((a * b : ℝ) / X) =
      (1 / (2 * Real.pi * Real.sqrt X : ℂ)) *
        ∫ t : ℝ, khat t * Complex.exp (-Complex.I * t * Real.log X) *
          (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
          (((ArithmeticFunction.moebius b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b)) := by
    intro a ha b hb
    exact kernel_ab_div_X (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1 hX k khat hinv
  have hsum_congr :
      (∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
        ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) / ((a : ℂ) * (b : ℂ))) *
          K ((a * b : ℝ) / X)) =
      (1 / (2 * Real.pi * Real.sqrt X : ℂ)) *
        ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
          ∫ t : ℝ, khat t * Complex.exp (-Complex.I * t * Real.log X) *
            (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
            (((ArithmeticFunction.moebius b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => hterm a ha b hb
  rw [hsum_congr]
  congr 1
  have hint : ∀ a ∈ Finset.Icc 1 H, ∀ b ∈ Finset.Icc 1 H,
      Integrable (fun t : ℝ =>
        khat t * Complex.exp (-Complex.I * t * Real.log X) *
          (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
          (((ArithmeticFunction.moebius b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b))) := by
    intro a _ b _
    have h0 := integrable_khat_phase hkhat
      (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) *
       ((ArithmeticFunction.moebius b : ℂ) / (Real.sqrt b : ℂ)))
      (Real.log a + Real.log b - Real.log X)
    refine h0.congr (Filter.Eventually.of_forall fun t => ?_)
    have hexp : Complex.exp (Complex.I * ((Real.log a + Real.log b - Real.log X : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp (-Complex.I * (t : ℂ) * (Real.log X : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) * (Real.log a : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) * (Real.log b : ℂ)) := by
      have harg : Complex.I * ((Real.log a + Real.log b - Real.log X : ℝ) : ℂ) * (t : ℂ) =
          (-Complex.I * (t : ℂ) * (Real.log X : ℂ) + Complex.I * (t : ℂ) * (Real.log a : ℂ)) +
          Complex.I * (t : ℂ) * (Real.log b : ℂ) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_add]
    dsimp only
    rw [hexp]
    ring
  have hswap1 : ∀ a ∈ Finset.Icc 1 H,
      (∑ b ∈ Finset.Icc 1 H,
        ∫ t : ℝ, khat t * Complex.exp (-Complex.I * t * Real.log X) *
          (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
          (((ArithmeticFunction.moebius b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b))) =
      ∫ t : ℝ, ∑ b ∈ Finset.Icc 1 H,
        khat t * Complex.exp (-Complex.I * t * Real.log X) *
          (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
          (((ArithmeticFunction.moebius b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b)) := by
    intro a ha
    exact (integral_finsetSum _ (fun b hb => hint a ha b hb)).symm
  rw [Finset.sum_congr rfl (fun a ha => hswap1 a ha)]
  have hint_a : ∀ a ∈ Finset.Icc 1 H,
      Integrable (fun t : ℝ => ∑ b ∈ Finset.Icc 1 H,
        khat t * Complex.exp (-Complex.I * t * Real.log X) *
          (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
          (((ArithmeticFunction.moebius b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b))) := by
    intro a ha
    exact integrable_finsetSum _ (fun b hb => hint a ha b hb)
  rw [← integral_finsetSum _ hint_a]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have hinner_b : ∀ a : ℕ,
      (∑ b ∈ Finset.Icc 1 H,
        khat t * Complex.exp (-Complex.I * t * Real.log X) *
          (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
          (((ArithmeticFunction.moebius b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b))) =
      khat t * Complex.exp (-Complex.I * t * Real.log X) *
        (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
        M_poly H t := by
    intro a
    rw [← Finset.mul_sum]
    rfl
  simp_rw [hinner_b]
  have houter : (∑ a ∈ Finset.Icc 1 H,
      khat t * Complex.exp (-Complex.I * t * Real.log X) *
        (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
        M_poly H t) =
      khat t * Complex.exp (-Complex.I * t * Real.log X) * M_poly H t * M_poly H t := by
    rw [← Finset.sum_mul]
    congr 1
    rw [← Finset.mul_sum]
    rfl
  rw [houter, sq]
  ring

/-- Exact indicator for `gcd(a, b) ∣ P` on squarefree `a, b, P` via Möbius inversion over `d ∣ gcd(a, b)` coprime to `P`. -/
theorem coprime_primorial_indicator_eq_sum {A B P a b : ℕ}
    (ha1 : 1 ≤ a) (haA : a ≤ A) (hb1 : 1 ≤ b) (hbB : b ≤ B)
    (hP : Squarefree P) (hsq_a : Squarefree a) :
    (if Nat.gcd a b ∣ P then (1 : ℂ) else 0) =
      ∑ d ∈ (Finset.Icc 1 (min A B)).filter (fun d => Nat.Coprime d P),
        if d ∣ a ∧ d ∣ b then (ArithmeticFunction.moebius d : ℂ) else 0 := by
  let g := Nat.gcd a b
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left b (by omega)
  have hg_le : g ≤ min A B := by
    refine le_min ?_ ?_
    · exact (Nat.gcd_le_left b (by omega)).trans haA
    · exact (Nat.gcd_le_right a (by omega)).trans hbB
  have hsq_g : Squarefree g := hsq_a.squarefree_of_dvd (Nat.gcd_dvd_left a b)
  let q := ∏ p ∈ g.primeFactors.filter (fun p => ¬ p ∣ P), p
  have hq_pos : 0 < q := Finset.prod_pos fun p hp => Nat.pos_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hq_dvd : q ∣ g := by
    have hsub : g.primeFactors.filter (fun p => ¬ p ∣ P) ⊆ g.primeFactors := Finset.filter_subset _ _
    have hprod := Nat.prod_primeFactors_of_squarefree hsq_g
    calc
      q ∣ ∏ p ∈ g.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hsub
      _ = g := hprod
  have hd_iff : ∀ d : ℕ, (d ∈ (Finset.Icc 1 (min A B)).filter (fun d => Nat.Coprime d P) ∧ (d ∣ a ∧ d ∣ b)) ↔ d ∣ q := by
    intro d
    constructor
    · rintro ⟨hd_mem, hda, hdb⟩
      rw [Finset.mem_filter] at hd_mem
      obtain ⟨_, hd_cop⟩ := hd_mem
      have hd_g : d ∣ g := Nat.dvd_gcd hda hdb
      have hd_sq : Squarefree d := hsq_g.squarefree_of_dvd hd_g
      have hsub : d.primeFactors ⊆ g.primeFactors.filter (fun p => ¬ p ∣ P) := by
        intro p hp
        rw [Finset.mem_filter]
        have hp_d : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        have hp_prime : Nat.Prime p := Nat.prime_of_mem_primeFactors hp
        refine ⟨Nat.mem_primeFactors.mpr ⟨hp_prime, hp_d.trans hd_g, hg_pos.ne'⟩, ?_⟩
        intro hpP
        exact hp_prime.not_dvd_one ((hd_cop.coprime_dvd_left hp_d).gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hpP)
      calc
        d = ∏ p ∈ d.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hd_sq).symm
        _ ∣ q := Finset.prod_dvd_prod_of_subset _ _ _ hsub
    · intro hdq
      have hd_g : d ∣ g := hdq.trans hq_dvd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdq hq_pos
      have hd_le : d ≤ min A B := (Nat.le_of_dvd hg_pos hd_g).trans hg_le
      have hd_cop : Nat.Coprime d P := by
        refine Nat.coprime_of_dvd fun p hp hpd hpP => ?_
        have hp_q : p ∣ q := hpd.trans hdq
        obtain ⟨r, hr, hpr⟩ := ((Nat.prime_iff.mp hp).dvd_finsetProd_iff _).mp hp_q
        have hr_mem := Finset.mem_filter.mp hr
        have hr_prime : Nat.Prime r := Nat.prime_of_mem_primeFactors hr_mem.1
        rw [Nat.prime_dvd_prime_iff_eq hp hr_prime] at hpr
        subst hpr
        exact hr_mem.2 hpP
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hd_cop⟩,
        hd_g.trans (Nat.gcd_dvd_left a b), hd_g.trans (Nat.gcd_dvd_right a b)⟩
  have hsum_q : (∑ d ∈ (Finset.Icc 1 (min A B)).filter (fun d => Nat.Coprime d P),
      if d ∣ a ∧ d ∣ b then (ArithmeticFunction.moebius d : ℂ) else 0) =
      ∑ d ∈ Nat.divisors q, (ArithmeticFunction.moebius d : ℂ) := by
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors]
    constructor
    · intro h
      exact ⟨(hd_iff d).mp ⟨Finset.mem_filter.mpr h.1, h.2⟩, hq_pos.ne'⟩
    · rintro ⟨hdq, _⟩
      have h' := (hd_iff d).mpr hdq
      exact ⟨Finset.mem_filter.mp h'.1, h'.2⟩
  rw [hsum_q]
  have hmoeb : (∑ d ∈ Nat.divisors q, (ArithmeticFunction.moebius d : ℂ)) = if q = 1 then 1 else 0 := by
    have hZ : (∑ d ∈ Nat.divisors q, ArithmeticFunction.moebius d) = if q = 1 then 1 else 0 := by
      have h1 := congr_arg (fun f : ArithmeticFunction ℤ => f q) ArithmeticFunction.moebius_mul_coe_zeta
      simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
      have h1' : (∑ x ∈ q.divisorsAntidiagonal, ArithmeticFunction.moebius x.1) = if q = 1 then 1 else 0 := by
        rw [← h1]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hx2 : x.2 ≠ 0 := right_ne_zero_of_mul ((Nat.mem_divisorsAntidiagonal.mp hx).1.symm ▸ hq_pos.ne')
        simp [hx2]
      have h2 : (∑ x ∈ q.divisorsAntidiagonal, ArithmeticFunction.moebius x.1) =
          ∑ d ∈ q.divisors, ArithmeticFunction.moebius d :=
        Nat.sum_divisorsAntidiagonal (fun d _ => ArithmeticFunction.moebius d)
      exact h2.symm.trans h1'
    have hC : (∑ d ∈ Nat.divisors q, (ArithmeticFunction.moebius d : ℂ)) =
        ((∑ d ∈ Nat.divisors q, ArithmeticFunction.moebius d : ℤ) : ℂ) := by
      push_cast; rfl
    rw [hC, hZ]
    split_ifs <;> simp
  rw [hmoeb]
  have hq_one_iff : q = 1 ↔ g ∣ P := by
    constructor
    · intro hq1
      have hemp : g.primeFactors.filter (fun p => ¬ p ∣ P) = ∅ := by
        by_contra hne
        obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        have hp_gt : 1 < p := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_lt
        have hp_dvd : p ∣ q := Finset.dvd_prod_of_mem _ hp
        rw [hq1] at hp_dvd
        have : p = 1 := Nat.dvd_one.mp hp_dvd
        omega
      have hsub : g.primeFactors ⊆ P.primeFactors := by
        intro p hp
        have hpP : p ∣ P := by
          by_contra hnd
          have hmem : p ∈ g.primeFactors.filter (fun p => ¬ p ∣ P) := Finset.mem_filter.mpr ⟨hp, hnd⟩
          rw [hemp] at hmem
          simp at hmem
        exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpP, hP.ne_zero⟩
      calc
        g = ∏ p ∈ g.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hsq_g).symm
        _ ∣ ∏ p ∈ P.primeFactors, p := Finset.prod_dvd_prod_of_subset _ _ _ hsub
        _ = P := Nat.prod_primeFactors_of_squarefree hP
    · intro hgP
      have hemp : g.primeFactors.filter (fun p => ¬ p ∣ P) = ∅ := by
        ext p
        simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and, not_not]
        intro hp
        exact (Nat.dvd_of_mem_primeFactors hp).trans hgP
      simp [q, hemp]
  change (if g ∣ P then (1 : ℂ) else 0) = if q = 1 then 1 else 0
  by_cases hgP : g ∣ P <;> simp [hq_one_iff, hgP]

/-- Exact Torus–Möbius–Mellin representation of the restricted rectangle sum `F₁(Y; A, B)`:
    `∑_{a≤A, b≤B, gcd(a,b)∣P} (μ(a)μ(b)/(ab)) K(ab/Y)
       = (1/(2π√Y)) ∫ khat(t) e^{-it log Y} ∑_{d≤min A B, Coprime d P} μ(d) M_{A,d}(t) M_{B,d}(t) dt`. -/
theorem F1_eq_fourier_M_div (A B P : ℕ) (hP : Squarefree P) {Y : ℝ} (hY : 0 < Y)
    (k khat : ℝ → ℂ) (hkhat : Integrable khat)
    (hinv : ∀ v : ℝ, k v = (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, khat t * Complex.exp (Complex.I * t * v)) :
    let K : ℝ → ℂ := fun y => (Real.sqrt y : ℂ) * k (Real.log y)
    (∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B,
      (if Nat.gcd a b ∣ P then
        ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) / ((a : ℂ) * (b : ℂ))) *
          K ((a * b : ℝ) / Y)
      else 0)) =
    (1 / (2 * Real.pi * Real.sqrt Y : ℂ)) *
      ∫ t : ℝ, khat t * Complex.exp (-Complex.I * t * Real.log Y) *
        (∑ d ∈ (Finset.Icc 1 (min A B)).filter (fun d => Nat.Coprime d P),
          (ArithmeticFunction.moebius d : ℂ) * M_poly_div A d t * M_poly_div B d t) := by
  intro K
  let D := (Finset.Icc 1 (min A B)).filter (fun d => Nat.Coprime d P)
  have hrewrite :
      (∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B,
        (if Nat.gcd a b ∣ P then
          ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) / ((a : ℂ) * (b : ℂ))) *
            K ((a * b : ℝ) / Y)
        else 0)) =
      ∑ d ∈ D, (ArithmeticFunction.moebius d : ℂ) *
        ∑ a ∈ (Finset.Icc 1 A).filter (fun a => d ∣ a),
          ∑ b ∈ (Finset.Icc 1 B).filter (fun b => d ∣ b),
            ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) / ((a : ℂ) * (b : ℂ))) *
              K ((a * b : ℝ) / Y) := by
    have hind : ∀ a ∈ Finset.Icc 1 A, ∀ b ∈ Finset.Icc 1 B,
        (if Nat.gcd a b ∣ P then
          ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) / ((a : ℂ) * (b : ℂ))) *
            K ((a * b : ℝ) / Y)
        else 0) =
        ∑ d ∈ D, (if d ∣ a ∧ d ∣ b then (ArithmeticFunction.moebius d : ℂ) else 0) *
          (((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) / ((a : ℂ) * (b : ℂ))) *
            K ((a * b : ℝ) / Y)) := by
      intro a ha b hb
      by_cases hsq_a : Squarefree a
      · have hc := coprime_primorial_indicator_eq_sum (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp ha).2
          (Finset.mem_Icc.mp hb).1 (Finset.mem_Icc.mp hb).2 hP hsq_a
        rw [← Finset.sum_mul, ← hc]
        split_ifs <;> simp
      · have hmu : ArithmeticFunction.moebius a = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq_a
        simp [hmu]
    calc
      (∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B,
        if Nat.gcd a b ∣ P then
          ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) / ((a : ℂ) * (b : ℂ))) *
            K ((a * b : ℝ) / Y)
        else 0)
          = ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B, ∑ d ∈ D,
              (if d ∣ a ∧ d ∣ b then (ArithmeticFunction.moebius d : ℂ) else 0) *
                (((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) / ((a : ℂ) * (b : ℂ))) *
                  K ((a * b : ℝ) / Y)) :=
            Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hind a ha b hb
      _ = ∑ d ∈ D, ∑ a ∈ Finset.Icc 1 A, ∑ b ∈ Finset.Icc 1 B,
            (if d ∣ a ∧ d ∣ b then (ArithmeticFunction.moebius d : ℂ) else 0) *
              (((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) / ((a : ℂ) * (b : ℂ))) *
                K ((a * b : ℝ) / Y)) := by
            have h1 : ∀ a ∈ Finset.Icc 1 A,
                (∑ b ∈ Finset.Icc 1 B, ∑ d ∈ D,
                  (if d ∣ a ∧ d ∣ b then (ArithmeticFunction.moebius d : ℂ) else 0) *
                    (((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) / ((a : ℂ) * (b : ℂ))) *
                      K ((a * b : ℝ) / Y))) =
                ∑ d ∈ D, ∑ b ∈ Finset.Icc 1 B,
                  (if d ∣ a ∧ d ∣ b then (ArithmeticFunction.moebius d : ℂ) else 0) *
                    (((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) / ((a : ℂ) * (b : ℂ))) *
                      K ((a * b : ℝ) / Y)) := fun a _ => Finset.sum_comm
            rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      _ = ∑ d ∈ D, (ArithmeticFunction.moebius d : ℂ) *
            ∑ a ∈ (Finset.Icc 1 A).filter (fun a => d ∣ a),
              ∑ b ∈ (Finset.Icc 1 B).filter (fun b => d ∣ b),
                ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) / ((a : ℂ) * (b : ℂ))) *
                  K ((a * b : ℝ) / Y) := by
            refine Finset.sum_congr rfl fun d _ => ?_
            rw [Finset.mul_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases hda : d ∣ a
            · simp only [hda, ↓reduceIte, Finset.mul_sum, Finset.sum_filter]
              refine Finset.sum_congr rfl fun b _ => ?_
              by_cases hdb : d ∣ b <;> simp [hdb]
            · simp [hda]
  rw [hrewrite]
  have hsingle : ∀ d ∈ D,
      (∑ a ∈ (Finset.Icc 1 A).filter (fun a => d ∣ a),
        ∑ b ∈ (Finset.Icc 1 B).filter (fun b => d ∣ b),
          ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) / ((a : ℂ) * (b : ℂ))) *
            K ((a * b : ℝ) / Y)) =
      (1 / (2 * Real.pi * Real.sqrt Y : ℂ)) *
        ∫ t : ℝ, khat t * Complex.exp (-Complex.I * t * Real.log Y) *
          (M_poly_div A d t * M_poly_div B d t) := by
    intro d _
    have hterm : ∀ a ∈ (Finset.Icc 1 A).filter (fun a => d ∣ a),
        ∀ b ∈ (Finset.Icc 1 B).filter (fun b => d ∣ b),
        ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) / ((a : ℂ) * (b : ℂ))) *
          K ((a * b : ℝ) / Y) =
        (1 / (2 * Real.pi * Real.sqrt Y : ℂ)) *
          ∫ t : ℝ, khat t * Complex.exp (-Complex.I * t * Real.log Y) *
            (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
            (((ArithmeticFunction.moebius b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b)) := by
      intro a ha b hb
      exact kernel_ab_div_X (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1
        (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1 hY k khat hinv
    have hint : ∀ a ∈ (Finset.Icc 1 A).filter (fun a => d ∣ a),
        ∀ b ∈ (Finset.Icc 1 B).filter (fun b => d ∣ b),
        Integrable (fun t : ℝ =>
          khat t * Complex.exp (-Complex.I * t * Real.log Y) *
            (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
            (((ArithmeticFunction.moebius b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b))) := by
      intro a _ b _
      have h0 := integrable_khat_phase hkhat
        (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) *
         ((ArithmeticFunction.moebius b : ℂ) / (Real.sqrt b : ℂ)))
        (Real.log a + Real.log b - Real.log Y)
      refine h0.congr (Filter.Eventually.of_forall fun t => ?_)
      have hexp : Complex.exp (Complex.I * ((Real.log a + Real.log b - Real.log Y : ℝ) : ℂ) * (t : ℂ)) =
          Complex.exp (-Complex.I * (t : ℂ) * (Real.log Y : ℂ)) *
          Complex.exp (Complex.I * (t : ℂ) * (Real.log a : ℂ)) *
          Complex.exp (Complex.I * (t : ℂ) * (Real.log b : ℂ)) := by
        have harg : Complex.I * ((Real.log a + Real.log b - Real.log Y : ℝ) : ℂ) * (t : ℂ) =
            (-Complex.I * (t : ℂ) * (Real.log Y : ℂ) + Complex.I * (t : ℂ) * (Real.log a : ℂ)) +
            Complex.I * (t : ℂ) * (Real.log b : ℂ) := by
          push_cast; ring
        rw [harg, Complex.exp_add, Complex.exp_add]
      dsimp only
      rw [hexp]
      ring
    have hsum_congr :
        (∑ a ∈ (Finset.Icc 1 A).filter (fun a => d ∣ a),
          ∑ b ∈ (Finset.Icc 1 B).filter (fun b => d ∣ b),
            ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) / ((a : ℂ) * (b : ℂ))) *
              K ((a * b : ℝ) / Y)) =
        ∑ a ∈ (Finset.Icc 1 A).filter (fun a => d ∣ a),
          (1 / (2 * Real.pi * Real.sqrt Y : ℂ)) *
            ∫ t : ℝ, ∑ b ∈ (Finset.Icc 1 B).filter (fun b => d ∣ b),
              khat t * Complex.exp (-Complex.I * t * Real.log Y) *
                (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
                (((ArithmeticFunction.moebius b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b)) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      have h1 : (∑ b ∈ (Finset.Icc 1 B).filter (fun b => d ∣ b),
          ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) / ((a : ℂ) * (b : ℂ))) *
            K ((a * b : ℝ) / Y)) =
          ∑ b ∈ (Finset.Icc 1 B).filter (fun b => d ∣ b),
            (1 / (2 * Real.pi * Real.sqrt Y : ℂ)) *
              ∫ t : ℝ, khat t * Complex.exp (-Complex.I * t * Real.log Y) *
                (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
                (((ArithmeticFunction.moebius b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b)) :=
        Finset.sum_congr rfl fun b hb => hterm a ha b hb
      rw [h1, ← Finset.mul_sum, integral_finsetSum _ (fun b hb => hint a ha b hb)]
    rw [hsum_congr, ← Finset.mul_sum]
    congr 1
    have hint_a : ∀ a ∈ (Finset.Icc 1 A).filter (fun a => d ∣ a),
        Integrable (fun t : ℝ => ∑ b ∈ (Finset.Icc 1 B).filter (fun b => d ∣ b),
          khat t * Complex.exp (-Complex.I * t * Real.log Y) *
            (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
            (((ArithmeticFunction.moebius b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b))) := by
      intro a ha
      exact integrable_finsetSum _ (fun b hb => hint a ha b hb)
    rw [← integral_finsetSum _ hint_a]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    have hinner_b : ∀ a : ℕ,
        (∑ b ∈ (Finset.Icc 1 B).filter (fun b => d ∣ b),
          khat t * Complex.exp (-Complex.I * t * Real.log Y) *
            (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
            (((ArithmeticFunction.moebius b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b))) =
        khat t * Complex.exp (-Complex.I * t * Real.log Y) *
          (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
          M_poly_div B d t := by
      intro a
      rw [← Finset.mul_sum]
      rfl
    simp_rw [hinner_b]
    rw [← Finset.sum_mul, ← Finset.mul_sum]
    change (khat t * Complex.exp (-Complex.I * t * Real.log Y) * M_poly_div A d t) * M_poly_div B d t = _
    ring
  have hsum_d :
      (∑ d ∈ D, (ArithmeticFunction.moebius d : ℂ) *
        ∑ a ∈ (Finset.Icc 1 A).filter (fun a => d ∣ a),
          ∑ b ∈ (Finset.Icc 1 B).filter (fun b => d ∣ b),
            ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) / ((a : ℂ) * (b : ℂ))) *
              K ((a * b : ℝ) / Y)) =
      (1 / (2 * Real.pi * Real.sqrt Y : ℂ)) *
        ∑ d ∈ D, ∫ t : ℝ,
          khat t * Complex.exp (-Complex.I * t * Real.log Y) *
            ((ArithmeticFunction.moebius d : ℂ) * M_poly_div A d t * M_poly_div B d t) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [hsingle d hd, mul_left_comm, ← integral_const_mul]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
  rw [hsum_d]
  congr 1
  have hint_d : ∀ d ∈ D,
      Integrable (fun t : ℝ =>
        khat t * Complex.exp (-Complex.I * t * Real.log Y) *
          ((ArithmeticFunction.moebius d : ℂ) * M_poly_div A d t * M_poly_div B d t)) := by
    intro d _
    have hrewrite_d : (fun t : ℝ =>
        khat t * Complex.exp (-Complex.I * t * Real.log Y) *
          ((ArithmeticFunction.moebius d : ℂ) * M_poly_div A d t * M_poly_div B d t)) =
        fun t : ℝ =>
          ∑ a ∈ (Finset.Icc 1 A).filter (fun a => d ∣ a),
            ∑ b ∈ (Finset.Icc 1 B).filter (fun b => d ∣ b),
              (ArithmeticFunction.moebius d : ℂ) *
                (khat t * Complex.exp (-Complex.I * t * Real.log Y) *
                  (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
                  (((ArithmeticFunction.moebius b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b))) := by
      ext t
      unfold M_poly_div
      calc
        khat t * Complex.exp (-Complex.I * t * Real.log Y) *
            ((ArithmeticFunction.moebius d : ℂ) *
              (∑ a ∈ (Finset.Icc 1 A).filter (fun a => d ∣ a),
                ((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
              (∑ b ∈ (Finset.Icc 1 B).filter (fun b => d ∣ b),
                ((ArithmeticFunction.moebius b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b)))
            = (∑ a ∈ (Finset.Icc 1 A).filter (fun a => d ∣ a),
                khat t * Complex.exp (-Complex.I * t * Real.log Y) * (ArithmeticFunction.moebius d : ℂ) *
                  (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a))) *
              (∑ b ∈ (Finset.Icc 1 B).filter (fun b => d ∣ b),
                ((ArithmeticFunction.moebius b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b)) := by
              rw [← mul_assoc, ← mul_assoc]; congr 1; rw [Finset.mul_sum]
        _ = ∑ a ∈ (Finset.Icc 1 A).filter (fun a => d ∣ a),
              ∑ b ∈ (Finset.Icc 1 B).filter (fun b => d ∣ b),
                (ArithmeticFunction.moebius d : ℂ) *
                  (khat t * Complex.exp (-Complex.I * t * Real.log Y) *
                    (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
                    (((ArithmeticFunction.moebius b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b))) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun b _ => by ring
    rw [hrewrite_d]
    refine integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ?_
    have h0 := integrable_khat_phase hkhat
      ((ArithmeticFunction.moebius d : ℂ) *
       ((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) *
       ((ArithmeticFunction.moebius b : ℂ) / (Real.sqrt b : ℂ)))
      (Real.log a + Real.log b - Real.log Y)
    refine h0.congr (Filter.Eventually.of_forall fun t => ?_)
    have hexp : Complex.exp (Complex.I * ((Real.log a + Real.log b - Real.log Y : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp (-Complex.I * (t : ℂ) * (Real.log Y : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) * (Real.log a : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) * (Real.log b : ℂ)) := by
      have harg : Complex.I * ((Real.log a + Real.log b - Real.log Y : ℝ) : ℂ) * (t : ℂ) =
          (-Complex.I * (t : ℂ) * (Real.log Y : ℂ) + Complex.I * (t : ℂ) * (Real.log a : ℂ)) +
          Complex.I * (t : ℂ) * (Real.log b : ℂ) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_add]
    dsimp only
    rw [hexp]
    ring
  rw [← integral_finsetSum _ hint_d]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp [D]
  rw [← Finset.mul_sum]

/-- Explicit counterexample showing `M_H(t)^2 ≠ (‖M_H(t)‖^2 : ℂ)`:
    at `H = 2` and `t = π / (2 log 2)`, `M_2(t) = 1 - i/√2`, so `Im(M_2(t)^2) = -√2 ≠ 0`. -/
theorem M_sq_ne_normSq_counterexample :
    let t := Real.pi / (2 * Real.log 2)
    M_poly 2 t ^ 2 ≠ ((‖M_poly 2 t‖ ^ 2 : ℝ) : ℂ) := by
  intro t heq
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hlog2c : (Real.log 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlog2
  have hM : M_poly 2 t = 1 - Complex.I / (Real.sqrt 2 : ℂ) := by
    unfold M_poly
    rw [show Finset.Icc 1 2 = {1, 2} by decide, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    have hmu1 : ArithmeticFunction.moebius 1 = 1 := by simp
    have hmu2 : ArithmeticFunction.moebius 2 = -1 := by
      rw [ArithmeticFunction.moebius_apply_prime Nat.prime_two]
    have harg : Complex.I * (t : ℂ) * (Real.log 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
      dsimp [t]
      push_cast
      field_simp [hlog2c]
    simp only [Nat.cast_one, Real.sqrt_one, Real.log_one, hmu1, hmu2, Nat.cast_ofNat]
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
    ring
  have him : (M_poly 2 t ^ 2).im = -Real.sqrt 2 := by
    rw [hM]
    have hs2 : (Real.sqrt 2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    simp [sq, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.div_re, Complex.div_im]
    field_simp [hs2]
    ring
  have him_zero : (M_poly 2 t ^ 2).im = 0 := by
    rw [heq]
    norm_cast
  rw [him] at him_zero
  have : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  linarith

end RH.TorusMoebiusMellin

#print axioms RH.TorusMoebiusMellin.prime_phase_factorization
#print axioms RH.TorusMoebiusMellin.bilinear_B_eq_fourier_M_sq
#print axioms RH.TorusMoebiusMellin.coprime_primorial_indicator_eq_sum
#print axioms RH.TorusMoebiusMellin.F1_eq_fourier_M_div
#print axioms RH.TorusMoebiusMellin.M_sq_ne_normSq_counterexample
