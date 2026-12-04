/-
MuMuCoefficients.lean — coefficient structure of μ∗μ (RH line). The full signed convolution
F(X) = Σ_n (μ∗μ)(n)/n·K(n/X) has the Dirichlet series 1/ζ(s)²; this module fixes what its coefficients ARE.
It corrects the earlier "squarefree only" reading of the box mechanism: μ∗μ lives on the cube-free numbers.

  (1) mumu_ne_zero_split:            (μ∗μ)(n) ≠ 0 → n = a·b with a, b squarefree
  (2) not_prime_cube_dvd_mul:        a, b squarefree → p³ ∤ a·b for a prime p
  (3) mumu_eq_zero_of_prime_cube_dvd: (μ∗μ)(n) ≠ 0 → p³ ∤ n
  (4) divisorsAntidiagonal_eq_sum_divisors: pair form = divisor form (m ≠ 0)
  (5) mumu_squarefree:               (μ∗μ)(m) = μ(m)·τ(m)   (m squarefree)
  (6) mumu_square:                   (μ∗μ)(d²) = 1          (d squarefree)
  (7) mumu_coefficient:              (μ∗μ)(d²·m) = μ(m)·τ(m) (d, m squarefree, coprime) — i.e. μ(m)·2^ω(m).

Finite combinatorics only; no analytic input. τ(m) is kept as the cardinality of the divisor set.
-/
import Mathlib

open Nat ArithmeticFunction

theorem mumu_ne_zero_split {n : ℕ} (h : (moebius * moebius) n ≠ 0) :
    ∃ a b, n = a * b ∧ Squarefree a ∧ Squarefree b := by
  rw [ArithmeticFunction.mul_apply] at h
  obtain ⟨x, hx, hx0⟩ : ∃ x ∈ n.divisorsAntidiagonal, moebius x.1 * moebius x.2 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h (Finset.sum_eq_zero fun x hx => hc x hx)
  rw [Nat.mem_divisorsAntidiagonal] at hx
  exact ⟨x.1, x.2, hx.1.symm, (moebius_ne_zero_iff_squarefree).mp (mul_ne_zero_iff.mp hx0).1,
    (moebius_ne_zero_iff_squarefree).mp (mul_ne_zero_iff.mp hx0).2⟩

theorem not_prime_cube_dvd_mul {a b p : ℕ} (ha : Squarefree a) (hb : Squarefree b) (hp : p.Prime) :
    ¬ p ^ 3 ∣ a * b := by
  intro h
  have h3 : p ^ (2 + 1) ∣ a * b := by simpa using h
  have h2 : p ^ 2 ∣ b := Squarefree.pow_dvd_of_squarefree_of_pow_succ_dvd_mul_right ha (Nat.prime_iff.mp hp) h3
  have hu : IsUnit p := hb p (by rw [Nat.pow_two] at h2; exact h2)
  exact hp.ne_one (Nat.isUnit_iff.mp hu)

theorem mumu_eq_zero_of_prime_cube_dvd {n : ℕ} (hn : (moebius * moebius) n ≠ 0) {p : ℕ} (hp : p.Prime) :
    ¬ p ^ 3 ∣ n := by
  obtain ⟨a, b, rfl, ha, hb⟩ := mumu_ne_zero_split hn
  exact not_prime_cube_dvd_mul ha hb hp

theorem divisorsAntidiagonal_eq_sum_divisors {M : Type*} [AddCommMonoid M] {m : ℕ} (hm : m ≠ 0)
    (f : ℕ → ℕ → M) : ∑ x ∈ m.divisorsAntidiagonal, f x.1 x.2 = ∑ r ∈ m.divisors, f r (m / r) := by
  apply Finset.sum_nbij' (fun x => x.1) (fun r => (r, m / r))
  · intro x hx
    exact Nat.mem_divisors.mpr ⟨⟨x.2, (Nat.mem_divisorsAntidiagonal.mp hx).1.symm⟩,
      hm⟩
  · intro r hr
    obtain ⟨hrs, hr0⟩ := Nat.mem_divisors.mp hr
    exact Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hrs, hm⟩
  · intro x hx
    obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hpos : 0 < x.1 := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx)
    apply Prod.ext
    · rfl
    · rw [← hprod]; exact Nat.mul_div_cancel_left x.2 hpos
  · intro r hr; rfl
  · intro x hx
    obtain ⟨hprod, _⟩ := Nat.mem_divisorsAntidiagonal.mp hx
    have hpos : 0 < x.1 := Nat.pos_of_ne_zero (Nat.left_ne_zero_of_mem_divisorsAntidiagonal hx)
    congr 1
    rw [← hprod]; exact (Nat.mul_div_cancel_left x.2 hpos).symm

theorem mumu_squarefree {m : ℕ} (hm : Squarefree m) :
    (moebius * moebius) m = moebius m * ((Nat.divisors m).card : ℤ) := by
  rw [ArithmeticFunction.mul_apply,
    divisorsAntidiagonal_eq_sum_divisors hm.ne_zero (fun a b => (moebius a : ℤ) * moebius b)]
  have key : ∀ r ∈ m.divisors, (moebius r : ℤ) * moebius (m / r) = moebius m := by
    intro r hr
    have hrs : r ∣ m := (Nat.mem_divisors.mp hr).1
    have hcop : Nat.Coprime r (m / r) := by
      show Nat.gcd r (m / r) = 1
      have hgg : Nat.gcd r (m / r) * Nat.gcd r (m / r) ∣ m := by
        have hmul := mul_dvd_mul (Nat.gcd_dvd_left r (m / r)) (Nat.gcd_dvd_right r (m / r))
        rwa [Nat.mul_div_cancel' hrs] at hmul
      exact Nat.isUnit_iff.mp (hm _ hgg)
    rw [← isMultiplicative_moebius.map_mul_of_coprime hcop, Nat.mul_div_cancel' hrs]
  rw [Finset.sum_congr rfl key, Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem mumu_square {d : ℕ} (hd : Squarefree d) : (moebius * moebius) (d ^ 2) = 1 := by
  have hd0 : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  rw [ArithmeticFunction.mul_apply,
    divisorsAntidiagonal_eq_sum_divisors (pow_ne_zero 2 hd.ne_zero) (fun a b => (moebius a : ℤ) * moebius b)]
  rw [Finset.sum_eq_single d]
  · rw [Nat.pow_two, Nat.mul_div_cancel_left d hd0, ← pow_two, moebius_sq_eq_one_of_squarefree hd]
  · intro a ha had
    by_cases h0 : moebius a = 0
    · simp [h0]
    by_cases h1 : moebius (d ^ 2 / a) = 0
    · simp [h1]
    have hsa : Squarefree a := moebius_ne_zero_iff_squarefree.mp h0
    have hsb : Squarefree (d ^ 2 / a) := moebius_ne_zero_iff_squarefree.mp h1
    have hadv : a ∣ d ^ 2 := (Nat.mem_divisors.mp ha).1
    have hbdv : d ^ 2 / a ∣ d ^ 2 := ⟨a, (Nat.div_mul_cancel hadv).symm⟩
    have ha1 : a ∣ d := (Squarefree.dvd_pow_iff_dvd hsa (by decide)).mp hadv
    have hb1 : d ^ 2 / a ∣ d := (Squarefree.dvd_pow_iff_dvd hsb (by decide)).mp hbdv
    obtain ⟨u, rfl⟩ := ha1
    have hz : 0 < a := Nat.pos_of_ne_zero hsa.ne_zero
    have hau : 0 < a * u := Nat.pos_of_ne_zero hd.ne_zero
    have e1 : (a * u) ^ 2 / a = a * u * u := by
      rw [Nat.pow_two, show a * u * (a * u) = a * (u * (a * u)) by ring, Nat.mul_div_cancel_left _ hz]
      ring
    obtain ⟨w, hw⟩ := hb1
    rw [e1] at hw
    have hcancel : a * u * (u * w) = a * u * 1 := by
      calc a * u * (u * w) = a * u * u * w := by ring
        _ = a * u := hw.symm
        _ = a * u * 1 := (mul_one _).symm
    have hww : u * w = 1 := Nat.mul_left_cancel hau hcancel
    have hu1 : u = 1 := Nat.dvd_one.mp ⟨w, hww.symm⟩
    exact absurd (by rw [hu1, mul_one]) had
  · intro hdvd
    exact absurd (Nat.mem_divisors.mpr ⟨⟨d, by rw [Nat.pow_two]⟩, pow_ne_zero 2 hd.ne_zero⟩) hdvd

theorem mumu_coefficient {d m : ℕ} (hd : Squarefree d) (hm : Squarefree m) (hdm : Nat.Coprime d m) :
    (moebius * moebius) (d ^ 2 * m) = moebius m * ((Nat.divisors m).card : ℤ) := by
  have hmul := (isMultiplicative_moebius.mul isMultiplicative_moebius).map_mul_of_coprime
    ((Nat.coprime_pow_left_iff (by norm_num : 0 < 2) d m).mpr hdm)
  rw [hmul, mumu_square hd, mumu_squarefree hm, one_mul]

#print axioms mumu_ne_zero_split
#print axioms not_prime_cube_dvd_mul
#print axioms mumu_eq_zero_of_prime_cube_dvd
#print axioms divisorsAntidiagonal_eq_sum_divisors
#print axioms mumu_squarefree
#print axioms mumu_square
#print axioms mumu_coefficient
