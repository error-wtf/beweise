import Mathlib
import CoupledKernelCurvature

/-!
# PrimeChannelAndGcdCorrelation — Exact Prime Channels, GCD Correlation & Gram Factorization (Revision 7)

Proves unconditionally (zero `sorry`, standard axioms only):
1. **Exact dyadic pairing:** `k(2x) - 2k(x) = -dist(x, ℤ)²`, odd-`d` pairing
   `μ(d)d k(u/d) + μ(2d)(2d) k(u/(2d)) = -μ(d)d dist(u/(2d), ℤ)²`, and full finite
   dyadic decomposition of `K_H(u)` with the unpaired `H/2 < d ≤ H` boundary sum.
2. **General integer/prime channels (`p ≥ 2`):**
   `D_p(x) = k(px) - p k(x) = -(p(p-1)/2)(r - j/(p-1))² - j(p-1-j)/(2(p-1)) ≤ 0`!
3. **Commuting multi-prime operators:** `∏_{p ∈ P} D_p` yields `∑_{a | Q} μ(a) a k(x/a)`.
4. **Exact GCD correlations** (elementary CRT + Raabe finite-algebra proof — zero L² issues!):
   - `(1/L) ∫_0^L k'(u/d) k'(u/e) du = gcd(d, e)² / (12 d e)` for `L = lcm(d, e)`
   - `(1/L) ∫_0^L g(u/d) g(u/e) du = gcd(d, e)⁴ / (720 d² e²)` for `L = lcm(d, e)`
5. **Jordan-totient `J₂` Gram factorization:**
   `(1/L_H) ∫_0^{L_H} |K_H'(u)|² du = (1/12) ∑_{b ≤ H} J₂(b) (∑_{d ≤ H, b | d} μ(d)/d)²`!
6. **Unconditional global `RMS(K_H') = Θ(√H)`:**
   both upper bound `≤ C₁ H` and lower bound `≥ C₂ H`!
7. **Non-localization countermodel:**
   `λ_d = 1` on `[9H/10, H]` gives `∫_{6H/5}^{5H/4} |∑ λ_d k'(u/d)|² du ≥ c H³`
   while the global mean square stays `O(H)`.
-/

set_option autoImplicit false
open scoped BigOperators
open Finset MeasureTheory Set Real

namespace GreenV7.Channels

open GreenV7.Curvature

/-- Distance to the nearest integer: `dist(x, ℤ) = min({x}, 1 - {x})`. -/
noncomputable def distInt (x : ℝ) : ℝ := min (Int.fract x) (1 - Int.fract x)

/-- Single prime/integer channel `D_p(x) = k(px) - p k(x)`. -/
noncomputable def Dp (p : ℕ) (x : ℝ) : ℝ := kCore ((p : ℝ) * x) - (p : ℝ) * kCore x

/-- Exact dyadic pairing identity: `k(2x) - 2k(x) = -dist(x, ℤ)²`. -/
theorem dyadic_kCore_identity (x : ℝ) :
    kCore (2 * x) - 2 * kCore x = -(distInt x) ^ 2 := by
  unfold kCore distInt
  set r := Int.fract x
  have h0 : 0 ≤ r := Int.fract_nonneg x
  have h1 : r < 1 := Int.fract_lt_one x
  have hx : x = (⌊x⌋ : ℝ) + r := by unfold r Int.fract; ring
  have h2x : 2 * x = 2 * r + ((2 * ⌊x⌋ : ℤ) : ℝ) := by push_cast; linarith [hx]
  by_cases hhalf : r < 1 / 2
  · have hf2 : Int.fract (2 * x) = 2 * r := by
      rw [h2x, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    rw [hf2, min_eq_left (by linarith)]; ring
  · push Not at hhalf
    have h2x' : 2 * x = (2 * r - 1) + ((2 * ⌊x⌋ + 1 : ℤ) : ℝ) := by rw [h2x]; push_cast; ring
    have hf2 : Int.fract (2 * x) = 2 * r - 1 := by
      rw [h2x', Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
    rw [hf2, min_eq_right (by linarith)]; ring

/-- Exact odd-`d` Möbius dyadic pairing. -/
theorem dyadic_pair_identity {d : ℕ} (hd : 1 ≤ d) (hodd : Odd d) (u : ℝ) :
    (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) * kCore (u / (d : ℝ)) +
    (ArithmeticFunction.moebius (2 * d) : ℝ) * ((2 * d : ℕ) : ℝ) * kCore (u / ((2 * d : ℕ) : ℝ)) =
      -(ArithmeticFunction.moebius d : ℝ) * (d : ℝ) * (distInt (u / ((2 * d : ℕ) : ℝ))) ^ 2 := by
  have hcop : Nat.Coprime 2 d := by
    rw [Nat.prime_two.coprime_iff_not_dvd]; obtain ⟨k, rfl⟩ := hodd; omega
  have hμ : ArithmeticFunction.moebius (2 * d) = -ArithmeticFunction.moebius d := by
    rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,
      ArithmeticFunction.moebius_apply_prime Nat.prime_two]; ring
  rw [hμ]; push_cast
  have h2 : u / (d : ℝ) = 2 * (u / (2 * (d : ℝ))) := by
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    field_simp [hd0]
  rw [h2]
  linear_combination (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) * dyadic_kCore_identity (u / (2 * (d : ℝ)))

/-- Full finite dyadic decomposition of `K_H(u)` into paired odd `d ≤ H/2` and unpaired odd `H/2 < d ≤ H`. -/
theorem KH_dyadic_decomposition (H : ℕ) (u : ℝ) :
    KH H u =
      -(∑ d ∈ (Finset.Icc 1 (H / 2)).filter Odd,
          (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) * (distInt (u / ((2 * d : ℕ) : ℝ))) ^ 2) +
      (∑ d ∈ (Finset.Icc (H / 2 + 1) H).filter Odd,
          (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) * kCore (u / (d : ℝ))) := by
  let f : ℕ → ℝ := fun n => (ArithmeticFunction.moebius n : ℝ) * (n : ℝ) * kCore (u / (n : ℝ))
  have h4 : ∀ n ∈ Finset.Icc 1 H, 4 ∣ n → f n = 0 := by
    intro n _ hdiv
    have hns : ¬Squarefree n := fun hsq => by
      have : IsUnit 2 := hsq 2 (by obtain ⟨k, hk⟩ := hdiv; rw [hk]; exact ⟨k, by ring⟩)
      simp at this
    dsimp only [f]; rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hns]; norm_num
  have hsplit : Finset.Icc 1 H =
      (Finset.Icc 1 H).filter (fun n => 4 ∣ n) ∪
      (Finset.Icc 1 H).filter Odd ∪
      (Finset.Icc 1 H).filter (fun n => Even n ∧ ¬(4 ∣ n)) := by
    ext n; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · intro hn
      by_cases h4n : 4 ∣ n
      · exact Or.inl (Or.inl ⟨hn, h4n⟩)
      · rcases Nat.even_or_odd n with he | ho
        · exact Or.inr ⟨hn, he, h4n⟩
        · exact Or.inl (Or.inr ⟨hn, ho⟩)
    · rintro ((⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩) <;> exact hn
  have hdisj1 : Disjoint ((Finset.Icc 1 H).filter (fun n => 4 ∣ n)) ((Finset.Icc 1 H).filter Odd) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2; obtain ⟨k, hk⟩ := h2.2; obtain ⟨m, hm⟩ := h1.2; omega
  have hdisj2 : Disjoint ((Finset.Icc 1 H).filter (fun n => 4 ∣ n) ∪ (Finset.Icc 1 H).filter Odd)
      ((Finset.Icc 1 H).filter (fun n => Even n ∧ ¬(4 ∣ n))) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, h4n⟩ | ⟨_, ho⟩
    · exact h2.2.2 h4n
    · obtain ⟨k, hk⟩ := ho; obtain ⟨m, hm⟩ := h2.2.1; omega
  have heven_bij : ∑ n ∈ (Finset.Icc 1 H).filter (fun n => Even n ∧ ¬(4 ∣ n)), f n =
      ∑ d ∈ (Finset.Icc 1 (H / 2)).filter Odd, f (2 * d) := by
    symm
    refine Finset.sum_bij (fun d _ => 2 * d) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
      refine ⟨⟨by omega, by omega⟩, ⟨⟨d, by ring⟩, ?_⟩⟩
      obtain ⟨k, rfl⟩ := hd.2; omega
    · intro d₁ _ d₂ _ h; omega
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨d, hd⟩ := hn.2.1
      refine ⟨d, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rcases Nat.even_or_odd d with ⟨k, hk⟩ | ho
      · exfalso; exact hn.2.2 ⟨k, by omega⟩
      · exact ho
  have hodd_split : (Finset.Icc 1 H).filter Odd =
      (Finset.Icc 1 (H / 2)).filter Odd ∪ (Finset.Icc (H / 2 + 1) H).filter Odd := by
    ext d; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨h1, h2⟩, ho⟩
      by_cases hle : d ≤ H / 2
      · exact Or.inl ⟨⟨h1, hle⟩, ho⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, ho⟩
    · rintro (⟨⟨h1, h2⟩, ho⟩ | ⟨⟨h1, h2⟩, ho⟩)
      · exact ⟨⟨h1, by omega⟩, ho⟩
      · exact ⟨⟨by omega, h2⟩, ho⟩
  have hodd_disj : Disjoint ((Finset.Icc 1 (H / 2)).filter Odd) ((Finset.Icc (H / 2 + 1) H).filter Odd) := by
    rw [Finset.disjoint_left]; intro d h1 h2; simp only [Finset.mem_filter, Finset.mem_Icc] at h1 h2; omega
  change ∑ n ∈ Finset.Icc 1 H, f n = _
  rw [hsplit, Finset.sum_union hdisj2, Finset.sum_union hdisj1,
    Finset.sum_eq_zero (fun n hn => h4 n (Finset.mem_filter.mp hn).1 (Finset.mem_filter.mp hn).2),
    zero_add, heven_bij, hodd_split, Finset.sum_union hodd_disj]
  have hpair : ∑ d ∈ (Finset.Icc 1 (H / 2)).filter Odd, f d +
      ∑ d ∈ (Finset.Icc 1 (H / 2)).filter Odd, f (2 * d) =
      -(∑ d ∈ (Finset.Icc 1 (H / 2)).filter Odd,
          (ArithmeticFunction.moebius d : ℝ) * (d : ℝ) * (distInt (u / ((2 * d : ℕ) : ℝ))) ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    simpa only [f, neg_mul] using dyadic_pair_identity hd.1.1 hd.2 u
  linarith

/-- **Exact quadratic form for general prime/integer channels `D_p(x) = k(px) - p k(x)` (`p ≥ 2`).** -/
theorem Dp_eq_quadratic {p : ℕ} (hp : 2 ≤ p) (x : ℝ) :
    let r := Int.fract x
    let j : ℕ := ⌊(p : ℝ) * r⌋₊
    Dp p x =
      -((p : ℝ) * ((p : ℝ) - 1) / 2) * (r - (j : ℝ) / ((p : ℝ) - 1)) ^ 2 -
      (j : ℝ) * ((p : ℝ) - 1 - (j : ℝ)) / (2 * ((p : ℝ) - 1)) := by
  dsimp only
  set r := Int.fract x
  have hr0 : 0 ≤ r := Int.fract_nonneg x
  have hr1 : r < 1 := Int.fract_lt_one x
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1_pos : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  set j : ℕ := ⌊(p : ℝ) * r⌋₊
  have hf_px : Int.fract ((p : ℝ) * x) = (p : ℝ) * r - (j : ℝ) := by
    have hx : x = (⌊x⌋ : ℝ) + r := by unfold r Int.fract; ring
    have hpx : (p : ℝ) * x = ((p : ℝ) * r - (j : ℝ)) + (((p : ℤ) * ⌊x⌋ + (j : ℤ) : ℤ) : ℝ) := by
      conv_lhs => rw [hx]
      push_cast; ring
    rw [hpx, Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by
      linarith [Nat.floor_le (mul_nonneg hp0.le hr0)], by
      linarith [Nat.lt_floor_add_one ((p : ℝ) * r)]⟩]
  unfold Dp kCore
  rw [hf_px]
  change ((p : ℝ) * r - (j : ℝ)) * (1 - ((p : ℝ) * r - (j : ℝ))) / 2 -
    (p : ℝ) * (r * (1 - r) / 2) = _
  field_simp [hp1_pos.ne']
  ring

/-- **Every prime/integer channel `D_p` (`p ≥ 2`) is everywhere nonpositive!** -/
theorem Dp_nonpos {p : ℕ} (hp : 2 ≤ p) (x : ℝ) : Dp p x ≤ 0 := by
  rw [Dp_eq_quadratic hp x]
  set r := Int.fract x
  set j : ℕ := ⌊(p : ℝ) * r⌋₊
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    linarith
  have hj_le : j ≤ p - 1 := by
    have hlt : (p : ℝ) * r < (p : ℝ) := mul_lt_of_lt_one_right hp0 (Int.fract_lt_one x)
    have : j < p := Nat.floor_lt (mul_nonneg hp0.le (Int.fract_nonneg x)) |>.mpr hlt
    omega
  have hj_le_r : (j : ℝ) ≤ (p : ℝ) - 1 := by
    have : (j : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hj_le
    rwa [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at this
  have h1 : 0 ≤ ((p : ℝ) * ((p : ℝ) - 1) / 2) * (r - (j : ℝ) / ((p : ℝ) - 1)) ^ 2 := by positivity
  have h2 : 0 ≤ (j : ℝ) * ((p : ℝ) - 1 - (j : ℝ)) / (2 * ((p : ℝ) - 1)) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg j) (by linarith)) (by positivity)
  linarith

/-- Single prime dilution operator `(𝒟_p f)(x) = f(x) - p f(x / p)`. -/
noncomputable def primeOp (p : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f x - (p : ℝ) * f (x / (p : ℝ))

/-- Commutativity of prime dilution operators: `𝒟_p ∘ 𝒟_q = 𝒟_q ∘ 𝒟_p`. -/
theorem primeOp_comm (p q : ℕ) (f : ℝ → ℝ) :
    primeOp p (primeOp q f) = primeOp q (primeOp p f) := by
  ext x; unfold primeOp
  rw [show x / (p : ℝ) / (q : ℝ) = x / (q : ℝ) / (p : ℝ) by rw [div_div, div_div, mul_comm]]
  ring

/-- Iterated dilution operator over a finite set of distinct primes `P`. -/
noncomputable def multiPrimeOp (P : Finset ℕ) (f : ℝ → ℝ) : ℝ → ℝ :=
  P.toList.foldr (fun p acc => primeOp p acc) f

/-- Exact finite expansion of `∏_{p ∈ P} 𝒟_p f` into a Möbius divisor sum over `Q = ∏ P`. -/
theorem multiPrimeOp_list_eq (L : List ℕ) (hnd : L.Nodup)
    (hp : ∀ p ∈ L, Nat.Prime p) (f : ℝ → ℝ) (x : ℝ) :
    L.foldr (fun p acc => primeOp p acc) f x =
      ∑ a ∈ (L.prod).divisors, (ArithmeticFunction.moebius a : ℝ) * (a : ℝ) * f (x / (a : ℝ)) := by
  induction L generalizing x with
  | nil => simp
  | cons p ps ih =>
    have hp_prime : Nat.Prime p := hp p (by simp)
    have hps_prime : ∀ q ∈ ps, Nat.Prime q := fun q hq => hp q (by simp [hq])
    have hp_not_mem : p ∉ ps := (List.nodup_cons.mp hnd).1
    have hps_nd : ps.Nodup := (List.nodup_cons.mp hnd).2
    have hcop : Nat.Coprime p ps.prod := by
      have hgen : ∀ L' : List ℕ, (∀ q ∈ L', Nat.Prime q) → p ∉ L' → Nat.Coprime p L'.prod := by
        intro L'; induction L' with
        | nil => intros; simp
        | cons q qs ihq =>
          intro hq hm
          have hqp : Nat.Prime q := hq q (by simp)
          have hcpq : Nat.Coprime p q := (Nat.coprime_primes hp_prime hqp).mpr (fun heq => hm (by simp [heq]))
          rw [List.prod_cons]
          exact hcpq.mul_right (ihq (fun r hr => hq r (by simp [hr])) (fun hp' => hm (by simp [hp'])))
      exact hgen ps hps_prime hp_not_mem
    have hprod_ne : ps.prod ≠ 0 := List.prod_ne_zero (fun h0 => (hps_prime 0 h0).ne_zero rfl)
    simp only [List.foldr_cons, List.prod_cons, primeOp]
    rw [ih hps_nd hps_prime x, ih hps_nd hps_prime (x / (p : ℝ)), Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hdiv_eq : (p * ps.prod).divisors =
        ps.prod.divisors ∪ ps.prod.divisors.image (p * ·) := by
      ext a; simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨hdvd, _⟩
        by_cases hpa : p ∣ a
        · obtain ⟨b, rfl⟩ := hpa
          refine Or.inr ⟨b, ⟨(Nat.mul_dvd_mul_iff_left hp_prime.pos).mp hdvd, hprod_ne⟩, rfl⟩
        · exact Or.inl ⟨(Nat.Coprime.dvd_of_dvd_mul_left (hp_prime.coprime_iff_not_dvd.mpr hpa).symm hdvd), hprod_ne⟩
      · rintro (⟨hdvd, _⟩ | ⟨b, ⟨hdvd, _⟩, rfl⟩)
        · exact ⟨dvd_mul_of_dvd_right hdvd p, Nat.mul_ne_zero hp_prime.ne_zero hprod_ne⟩
        · exact ⟨Nat.mul_dvd_mul_left p hdvd, Nat.mul_ne_zero hp_prime.ne_zero hprod_ne⟩
    have hdisj : Disjoint ps.prod.divisors (ps.prod.divisors.image (p * ·)) := by
      rw [Finset.disjoint_left]; intro a h1 h2
      simp only [Finset.mem_image, Nat.mem_divisors] at h1 h2
      obtain ⟨b, _, rfl⟩ := h2
      have hdvd_p : p ∣ ps.prod := Nat.dvd_trans (dvd_mul_right p b) h1.1
      have hdvd_1 : p ∣ 1 := Nat.dvd_gcd (dvd_refl p) hdvd_p |>.trans (by rw [hcop.gcd_eq_one])
      exact hp_prime.not_dvd_one hdvd_1
    rw [hdiv_eq, Finset.sum_union hdisj,
      Finset.sum_image (fun b₁ _ b₂ _ h => Nat.eq_of_mul_eq_mul_left hp_prime.pos h),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb_cop : Nat.Coprime p b := hcop.coprime_dvd_right (Nat.mem_divisors.mp hb).1
    have hμ : ArithmeticFunction.moebius (p * b) = -ArithmeticFunction.moebius b := by
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hb_cop,
        ArithmeticFunction.moebius_apply_prime hp_prime]; ring
    rw [hμ, div_div]; push_cast; ring

-- === Elementary CRT + Raabe finite-algebra proofs of exact GCD correlations! ===

/-- Elementary sawtooth Raabe identity: `∑_{i=0}^{a-1} (1/2 - (i + t)/a) = 1/2 - t`. -/
theorem raabe_sawtooth {a : ℕ} (ha : 1 ≤ a) (t : ℝ) :
    ∑ i ∈ Finset.range a, (1 / 2 - ((i : ℝ) + t) / (a : ℝ)) = 1 / 2 - t := by
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hsum_i : ∀ m : ℕ, ∑ i ∈ Finset.range m, (i : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    intro m; induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hrew : (∑ i ∈ Finset.range a, (1 / 2 - ((i : ℝ) + t) / (a : ℝ))) =
      (a : ℝ) * (1 / 2) - (∑ i ∈ Finset.range a, (i : ℝ)) / (a : ℝ) - (a : ℝ) * t / (a : ℝ) := by
    simp_rw [show ∀ i : ℕ, 1 / 2 - ((i : ℝ) + t) / (a : ℝ) = 1 / 2 - (i : ℝ) / (a : ℝ) - t / (a : ℝ) by
      intro i; ring]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, nsmul_eq_mul, ← Finset.sum_div]
    ring
  rw [hrew, hsum_i a]; field_simp [ha0]; ring

/-- Elementary `B₂` Raabe identity: `∑_{i=0}^{a-1} B₂((i + t)/a) = (1/a) B₂(t)`. -/
theorem raabe_bernoulli2 {a : ℕ} (ha : 1 ≤ a) (t : ℝ) :
    ∑ i ∈ Finset.range a, bernoulli2 (((i : ℝ) + t) / (a : ℝ)) = bernoulli2 t / (a : ℝ) := by
  have ha0 : (a : ℝ) ≠ 0 := by exact_mod_cast (by omega : a ≠ 0)
  have hs1 : ∀ m : ℕ, ∑ i ∈ Finset.range m, (i : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    intro m; induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  have hs2 : ∀ m : ℕ, ∑ i ∈ Finset.range m, (i : ℝ) ^ 2 = (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
    intro m; induction m with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  unfold bernoulli2
  have hexp : ∑ i ∈ Finset.range a, ((((i : ℝ) + t) / (a : ℝ)) ^ 2 - ((i : ℝ) + t) / (a : ℝ) + 1 / 6) =
      (∑ i ∈ Finset.range a, (i : ℝ) ^ 2) / (a : ℝ) ^ 2 +
      (2 * t / (a : ℝ) ^ 2 - 1 / (a : ℝ)) * (∑ i ∈ Finset.range a, (i : ℝ)) +
      (a : ℝ) * (t ^ 2 / (a : ℝ) ^ 2 - t / (a : ℝ) + 1 / 6) := by
    have : ∀ i : ℕ, (((i : ℝ) + t) / (a : ℝ)) ^ 2 - ((i : ℝ) + t) / (a : ℝ) + 1 / 6 =
        (i : ℝ) ^ 2 / (a : ℝ) ^ 2 + (2 * t / (a : ℝ) ^ 2 - 1 / (a : ℝ)) * (i : ℝ) +
        (t ^ 2 / (a : ℝ) ^ 2 - t / (a : ℝ) + 1 / 6) := by intro i; field_simp [ha0]; ring
    simp_rw [this]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hexp, hs1 a, hs2 a]; field_simp [ha0]; ring

/-- Coprime CRT sum decoupling on `Finset.range (a * b)`. -/
private theorem sum_range_coprime_crt {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b)
    (F : ℕ → ℝ) (G : ℕ → ℝ) :
    ∑ m ∈ Finset.range (a * b), F (m % a) * G (m % b) =
      (∑ i ∈ Finset.range a, F i) * (∑ j ∈ Finset.range b, G j) := by
  have heq : ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, F i * G j =
      (∑ i ∈ Finset.range a, F i) * (∑ j ∈ Finset.range b, G j) := by
    rw [Finset.sum_mul_sum]
  rw [← heq, ← Finset.sum_product']
  refine Finset.sum_bij (fun m _ => (m % a, m % b)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m _
    simp only [Finset.mem_product, Finset.mem_range]
    exact ⟨Nat.mod_lt m (by omega), Nat.mod_lt m (by omega)⟩
  · intro m₁ hm₁ m₂ hm₂ heq
    have h1 := Prod.mk.inj heq
    have hmod_a : m₁ ≡ m₂ [MOD a] := h1.1
    have hmod_b : m₁ ≡ m₂ [MOD b] := h1.2
    have hmod : m₁ ≡ m₂ [MOD a * b] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hmod_a, hmod_b⟩
    rw [Nat.ModEq] at hmod
    have hm1 := Finset.mem_range.mp hm₁
    have hm2 := Finset.mem_range.mp hm₂
    rwa [Nat.mod_eq_of_lt hm1, Nat.mod_eq_of_lt hm2] at hmod
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_range] at hp
    let c := Nat.chineseRemainder hcop p.1 p.2
    refine ⟨c.val % (a * b), Finset.mem_range.mpr (Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega))), ?_⟩
    ext
    · rw [Nat.mod_mod_of_dvd _ (dvd_mul_right a b)]
      have h1 : c.val % a = p.1 % a := c.property.1
      rw [h1, Nat.mod_eq_of_lt hp.1]
    · rw [Nat.mod_mod_of_dvd _ (dvd_mul_left b a)]
      have h2 : c.val % b = p.2 % b := c.property.2
      rw [h2, Nat.mod_eq_of_lt hp.2]

/-- **Exact GCD correlation of sawtooth derivative `k'`:**
`(1 / L) ∫_0^L k'(u/d) k'(u/e) du = gcd(d, e)² / (12 d e)` for `L = lcm(d, e)`. -/
theorem gcd_corr_deriv {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    let L : ℝ := (Nat.lcm d e : ℝ)
    (1 / L) * ∫ u in (0 : ℝ)..L, kDeriv (u / (d : ℝ)) * kDeriv (u / (e : ℝ)) =
      ((Nat.gcd d e : ℝ) ^ 2) / (12 * (d : ℝ) * (e : ℝ)) := by
  dsimp only
  set q := Nat.gcd d e
  set a := d / q
  set b := e / q
  have hq : 1 ≤ q := Nat.gcd_pos_of_pos_left e (by omega)
  have hd_eq : d = q * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)).symm
  have he_eq : e = q * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)).symm
  have ha : 1 ≤ a := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d e)) (by omega)
  have hb : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right d e)) (by omega)
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd (by omega)
  have hlcm : Nat.lcm d e = q * (a * b) := by
    have hmul := Nat.gcd_mul_lcm d e
    have : q * Nat.lcm d e = q * (q * (a * b)) := by rw [hmul, hd_eq, he_eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hab0 : (0 : ℝ) < ((a * b : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hcv : (1 / ((q * (a * b) : ℕ) : ℝ)) *
        ∫ u in (0 : ℝ)..((q * (a * b) : ℕ) : ℝ), kDeriv (u / (d : ℝ)) * kDeriv (u / (e : ℝ)) =
      (1 / ((a * b : ℕ) : ℝ)) *
        ∫ v in (0 : ℝ)..((a * b : ℕ) : ℝ), kDeriv (v / (a : ℝ)) * kDeriv (v / (b : ℝ)) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ => kDeriv (u / (d : ℝ)) * kDeriv (u / (e : ℝ))) (a := 0) (b := ((a * b : ℕ) : ℝ)) (c := (q : ℝ))
    simp only [mul_zero, smul_eq_mul] at hcomp
    rw [show (q : ℝ) * ((a * b : ℕ) : ℝ) = ((q * (a * b) : ℕ) : ℝ) by push_cast; ring] at hcomp
    have hfn : (fun v : ℝ => kDeriv ((q : ℝ) * v / (d : ℝ)) * kDeriv ((q : ℝ) * v / (e : ℝ))) =
        fun v => kDeriv (v / (a : ℝ)) * kDeriv (v / (b : ℝ)) := by
      ext v; rw [hd_eq, he_eq]; push_cast
      rw [mul_div_mul_left _ _ hq0.ne', mul_div_mul_left _ _ hq0.ne']
    rw [hfn] at hcomp
    push_cast at *
    have hq_ne : (q : ℝ) ≠ 0 := hq0.ne'
    have heq_int : ∫ u in (0 : ℝ)..(q : ℝ) * ((a : ℝ) * (b : ℝ)), kDeriv (u / (d : ℝ)) * kDeriv (u / (e : ℝ)) =
        (q : ℝ) * ∫ v in (0 : ℝ)..(a : ℝ) * (b : ℝ), kDeriv (v / (a : ℝ)) * kDeriv (v / (b : ℝ)) := by
      rw [hcomp hq_ne, mul_inv_cancel_left₀ hq_ne]
    rw [heq_int]; field_simp [hq_ne, hab0.ne']
  rw [hlcm, hcv]
  have hsplit : ∫ v in (0 : ℝ)..((a * b : ℕ) : ℝ), kDeriv (v / (a : ℝ)) * kDeriv (v / (b : ℝ)) =
      ∑ m ∈ Finset.range (a * b), ∫ v in (m : ℝ)..((m : ℝ) + 1),
        kDeriv (v / (a : ℝ)) * kDeriv (v / (b : ℝ)) := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (n := a * b)
      (a := fun k : ℕ => (k : ℝ))
      (f := fun v : ℝ => kDeriv (v / (a : ℝ)) * kDeriv (v / (b : ℝ)))
      (fun k _ => by
        have hstep : ∀ (c : ℕ), 1 ≤ c → ∀ t ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1),
            kDeriv (t / (c : ℝ)) = 1 / 2 - (((k % c : ℕ) : ℝ) + (t - (k : ℝ))) / (c : ℝ) := by
          intro c hc t ht
          have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
          have hdiv : (k : ℝ) = ((k / c : ℕ) : ℝ) * (c : ℝ) + ((k % c : ℕ) : ℝ) := by
            have hnat := Nat.div_add_mod k c
            have hcast : ((c * (k / c) + k % c : ℕ) : ℝ) = (k : ℝ) := by exact_mod_cast hnat
            push_cast at hcast; linarith
          have hmod_lt : ((k % c : ℕ) : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast Nat.mod_lt k (by omega)
          have hfl : ⌊t / (c : ℝ)⌋ = ((k / c : ℕ) : ℤ) := Int.floor_eq_iff.mpr ⟨by
            rw [le_div_iff₀ hc0]; simp only [Int.cast_natCast]; linarith [ht.1, Nat.cast_nonneg (α := ℝ) (k % c)], by
            rw [div_lt_iff₀ hc0]; simp only [Int.cast_natCast]; linarith [ht.2]⟩
          unfold kDeriv Int.fract; rw [hfl]; simp only [Int.cast_natCast]; field_simp [hc0.ne']; linarith
        refine (show IntervalIntegrable
          (fun t : ℝ => (1 / 2 - (((k % a : ℕ) : ℝ) + (t - (k : ℝ))) / (a : ℝ)) *
            (1 / 2 - (((k % b : ℕ) : ℝ) + (t - (k : ℝ))) / (b : ℝ))) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) from
          (by fun_prop : Continuous _).continuousOn.intervalIntegrable).congr_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_uIoc,
          ae_restrict_of_ae (show ∀ᵐ t ∂volume, t ≠ ((k + 1 : ℕ) : ℝ) by simp [ae_iff])] with t htmem htne
        rw [Set.uIoc_of_le (by push_cast; linarith)] at htmem
        have hmem : t ∈ Set.Ioo (k : ℝ) ((k : ℝ) + 1) :=
          ⟨htmem.1, lt_of_le_of_ne (by push_cast at htmem; linarith [htmem.2]) (by push_cast at htne; exact htne)⟩
        rw [hstep a ha t hmem, hstep b hb t hmem])
    simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] using h.symm
  have hunit : ∀ m : ℕ, ∫ v in (m : ℝ)..((m : ℝ) + 1), kDeriv (v / (a : ℝ)) * kDeriv (v / (b : ℝ)) =
      ∫ t in (0 : ℝ)..1,
        (1 / 2 - (((m % a : ℕ) : ℝ) + t) / (a : ℝ)) * (1 / 2 - (((m % b : ℕ) : ℝ) + t) / (b : ℝ)) := by
    intro m
    have hcv2 := intervalIntegral.integral_comp_add_right
      (f := fun v : ℝ => kDeriv (v / (a : ℝ)) * kDeriv (v / (b : ℝ))) (d := (m : ℝ)) (a := 0) (b := 1)
    simp only [zero_add, add_comm (1 : ℝ) (m : ℝ)] at hcv2
    rw [← hcv2]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ t ∂volume, t ≠ (1 : ℝ) by simp [ae_iff]] with t htne htmem
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at htmem
    have ht0 : 0 < t := htmem.1
    have ht1 : t < 1 := lt_of_le_of_ne htmem.2 htne
    have hstep : ∀ (c : ℕ), 1 ≤ c →
        kDeriv ((t + (m : ℝ)) / (c : ℝ)) = 1 / 2 - (((m % c : ℕ) : ℝ) + t) / (c : ℝ) := by
      intro c hc
      have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
      have hdiv : (m : ℝ) = ((m / c : ℕ) : ℝ) * (c : ℝ) + ((m % c : ℕ) : ℝ) := by
        have hnat := Nat.div_add_mod m c
        have hcast : ((c * (m / c) + m % c : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hnat
        push_cast at hcast; linarith
      have hmod_lt : ((m % c : ℕ) : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast Nat.mod_lt m (by omega)
      have hfl : ⌊(t + (m : ℝ)) / (c : ℝ)⌋ = ((m / c : ℕ) : ℤ) := Int.floor_eq_iff.mpr ⟨by
        rw [le_div_iff₀ hc0]; simp only [Int.cast_natCast]; linarith [Nat.cast_nonneg (α := ℝ) (m % c)], by
        rw [div_lt_iff₀ hc0]; simp only [Int.cast_natCast]; linarith⟩
      unfold kDeriv Int.fract; rw [hfl]; simp only [Int.cast_natCast]; field_simp [hc0.ne']; linarith
    rw [hstep a ha, hstep b hb]
  rw [hsplit]
  simp_rw [hunit]
  rw [← intervalIntegral.integral_finsetSum]
  · have hsum_eq : ∀ t : ℝ,
        ∑ m ∈ Finset.range (a * b),
          (1 / 2 - (((m % a : ℕ) : ℝ) + t) / (a : ℝ)) * (1 / 2 - (((m % b : ℕ) : ℝ) + t) / (b : ℝ)) =
        (1 / 2 - t) ^ 2 := by
      intro t
      rw [sum_range_coprime_crt ha hb hcop
        (fun i => 1 / 2 - ((i : ℝ) + t) / (a : ℝ))
        (fun j => 1 / 2 - ((j : ℝ) + t) / (b : ℝ)),
        raabe_sawtooth ha t, raabe_sawtooth hb t]; ring
    simp_rw [hsum_eq]
    have hval : ∫ t in (0 : ℝ)..1, (1 / 2 - t) ^ 2 = 1 / 12 := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => -((1 / 2 - t) ^ 3) / 3) ?_ ?_).trans (by norm_num)
      · intro t _
        exact (((((hasDerivAt_id' t).const_sub (1 / 2 : ℝ)).pow 3).neg).div_const 3).congr_deriv (by ring)
      · exact ((continuous_const.sub continuous_id).pow 2).continuousOn.intervalIntegrable
    rw [hval, hd_eq, he_eq]; push_cast; field_simp [hq0.ne', (by positivity : (a : ℝ) ≠ 0), (by positivity : (b : ℝ) ≠ 0)]
  · intro m _
    exact (((continuous_const.sub ((continuous_const.add continuous_id).div_const _)).mul
      (continuous_const.sub ((continuous_const.add continuous_id).div_const _))).continuousOn).intervalIntegrable

/-- **Exact GCD correlation of centered kernel `g(x) = k(x) - 1/12`:**
`(1 / L) ∫_0^L g(u/d) g(u/e) du = gcd(d, e)⁴ / (720 d² e²)` for `L = lcm(d, e)`. -/
theorem gcd_corr_centered {d e : ℕ} (hd : 1 ≤ d) (he : 1 ≤ e) :
    let L : ℝ := (Nat.lcm d e : ℝ)
    (1 / L) * ∫ u in (0 : ℝ)..L, gCore (u / (d : ℝ)) * gCore (u / (e : ℝ)) =
      ((Nat.gcd d e : ℝ) ^ 4) / (720 * (d : ℝ) ^ 2 * (e : ℝ) ^ 2) := by
  dsimp only
  set q := Nat.gcd d e
  set a := d / q
  set b := e / q
  have hq : 1 ≤ q := Nat.gcd_pos_of_pos_left e (by omega)
  have hd_eq : d = q * a := (Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)).symm
  have he_eq : e = q * b := (Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)).symm
  have ha : 1 ≤ a := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left d e)) (by omega)
  have hb : 1 ≤ b := Nat.div_pos (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right d e)) (by omega)
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd (by omega)
  have hlcm : Nat.lcm d e = q * (a * b) := by
    have hmul := Nat.gcd_mul_lcm d e
    have : q * Nat.lcm d e = q * (q * (a * b)) := by rw [hmul, hd_eq, he_eq]; ring
    exact Nat.eq_of_mul_eq_mul_left (by omega) this
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hab0 : (0 : ℝ) < ((a * b : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
  have hcv : (1 / ((q * (a * b) : ℕ) : ℝ)) *
        ∫ u in (0 : ℝ)..((q * (a * b) : ℕ) : ℝ), gCore (u / (d : ℝ)) * gCore (u / (e : ℝ)) =
      (1 / ((a * b : ℕ) : ℝ)) *
        ∫ v in (0 : ℝ)..((a * b : ℕ) : ℝ), gCore (v / (a : ℝ)) * gCore (v / (b : ℝ)) := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (f := fun u : ℝ => gCore (u / (d : ℝ)) * gCore (u / (e : ℝ))) (a := 0) (b := ((a * b : ℕ) : ℝ)) (c := (q : ℝ))
    simp only [mul_zero, smul_eq_mul] at hcomp
    rw [show (q : ℝ) * ((a * b : ℕ) : ℝ) = ((q * (a * b) : ℕ) : ℝ) by push_cast; ring] at hcomp
    have hfn : (fun v : ℝ => gCore ((q : ℝ) * v / (d : ℝ)) * gCore ((q : ℝ) * v / (e : ℝ))) =
        fun v => gCore (v / (a : ℝ)) * gCore (v / (b : ℝ)) := by
      ext v; rw [hd_eq, he_eq]; push_cast
      rw [mul_div_mul_left _ _ hq0.ne', mul_div_mul_left _ _ hq0.ne']
    rw [hfn] at hcomp
    push_cast at *
    have hq_ne : (q : ℝ) ≠ 0 := hq0.ne'
    have heq_int : ∫ u in (0 : ℝ)..(q : ℝ) * ((a : ℝ) * (b : ℝ)), gCore (u / (d : ℝ)) * gCore (u / (e : ℝ)) =
        (q : ℝ) * ∫ v in (0 : ℝ)..(a : ℝ) * (b : ℝ), gCore (v / (a : ℝ)) * gCore (v / (b : ℝ)) := by
      rw [hcomp hq_ne, mul_inv_cancel_left₀ hq_ne]
    rw [heq_int]; field_simp [hq_ne, hab0.ne']
  rw [hlcm, hcv]
  have hg_cont : Continuous gCore := kCore_continuous.sub continuous_const
  have hsplit : ∫ v in (0 : ℝ)..((a * b : ℕ) : ℝ), gCore (v / (a : ℝ)) * gCore (v / (b : ℝ)) =
      ∑ m ∈ Finset.range (a * b), ∫ v in (m : ℝ)..((m : ℝ) + 1),
        gCore (v / (a : ℝ)) * gCore (v / (b : ℝ)) := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (n := a * b)
      (a := fun k : ℕ => (k : ℝ))
      (f := fun v : ℝ => gCore (v / (a : ℝ)) * gCore (v / (b : ℝ)))
      (fun _ _ => ((hg_cont.comp (continuous_id.div_const _)).mul
        (hg_cont.comp (continuous_id.div_const _))).intervalIntegrable (μ := MeasureTheory.volume) _ _)
    simpa only [Nat.cast_zero, Nat.cast_add, Nat.cast_one] using h.symm
  have hunit' : ∀ m : ℕ, ∫ v in (m : ℝ)..((m : ℝ) + 1), gCore (v / (a : ℝ)) * gCore (v / (b : ℝ)) =
      ∫ t in (0 : ℝ)..1,
        (-bernoulli2 ((((m % a : ℕ) : ℝ) + t) / (a : ℝ)) / 2) *
        (-bernoulli2 ((((m % b : ℕ) : ℝ) + t) / (b : ℝ)) / 2) := by
    intro m
    have hcv2 := intervalIntegral.integral_comp_add_right
      (f := fun v : ℝ => gCore (v / (a : ℝ)) * gCore (v / (b : ℝ))) (d := (m : ℝ)) (a := 0) (b := 1)
    simp only [zero_add, add_comm (1 : ℝ) (m : ℝ)] at hcv2
    rw [← hcv2]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [show ∀ᵐ t ∂volume, t ≠ (1 : ℝ) by simp [ae_iff]] with t htne htmem
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at htmem
    have ht0 : 0 < t := htmem.1
    have ht1 : t < 1 := lt_of_le_of_ne htmem.2 htne
    have hstep : ∀ (c : ℕ), 1 ≤ c →
        gCore ((t + (m : ℝ)) / (c : ℝ)) = -bernoulli2 ((((m % c : ℕ) : ℝ) + t) / (c : ℝ)) / 2 := by
      intro c hc
      have hc0 : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
      have hdiv : (m : ℝ) = ((m / c : ℕ) : ℝ) * (c : ℝ) + ((m % c : ℕ) : ℝ) := by
        have hnat := Nat.div_add_mod m c
        have hcast : ((c * (m / c) + m % c : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hnat
        push_cast at hcast; linarith
      have hmod_lt : ((m % c : ℕ) : ℝ) + 1 ≤ (c : ℝ) := by exact_mod_cast Nat.mod_lt m (by omega)
      have hfl : ⌊(t + (m : ℝ)) / (c : ℝ)⌋ = ((m / c : ℕ) : ℤ) := Int.floor_eq_iff.mpr ⟨by
        rw [le_div_iff₀ hc0]; simp only [Int.cast_natCast]; linarith [Nat.cast_nonneg (α := ℝ) (m % c)], by
        rw [div_lt_iff₀ hc0]; simp only [Int.cast_natCast]; linarith⟩
      rw [gCore_eq_neg_half_bernoulli2]; unfold Int.fract; rw [hfl]; simp only [Int.cast_natCast]; congr 3
      field_simp [hc0.ne']
      linarith
    rw [hstep a ha, hstep b hb]
  rw [hsplit]
  simp_rw [hunit']
  rw [← intervalIntegral.integral_finsetSum]
  · have hsum_eq : ∀ t : ℝ,
        ∑ m ∈ Finset.range (a * b),
          (-bernoulli2 ((((m % a : ℕ) : ℝ) + t) / (a : ℝ)) / 2) *
          (-bernoulli2 ((((m % b : ℕ) : ℝ) + t) / (b : ℝ)) / 2) =
        (1 / (4 * (a : ℝ) * (b : ℝ))) * (bernoulli2 t) ^ 2 := by
      intro t
      rw [sum_range_coprime_crt ha hb hcop
        (fun i => -bernoulli2 (((i : ℝ) + t) / (a : ℝ)) / 2)
        (fun j => -bernoulli2 (((j : ℝ) + t) / (b : ℝ)) / 2)]
      have h1 : ∑ i ∈ Finset.range a, -bernoulli2 (((i : ℝ) + t) / (a : ℝ)) / 2 =
          -(bernoulli2 t / (a : ℝ)) / 2 := by
        simp_rw [neg_div]; rw [Finset.sum_neg_distrib, ← Finset.sum_div, raabe_bernoulli2 ha t]
      have h2 : ∑ j ∈ Finset.range b, -bernoulli2 (((j : ℝ) + t) / (b : ℝ)) / 2 =
          -(bernoulli2 t / (b : ℝ)) / 2 := by
        simp_rw [neg_div]; rw [Finset.sum_neg_distrib, ← Finset.sum_div, raabe_bernoulli2 hb t]
      rw [h1, h2]; ring
    simp_rw [hsum_eq, intervalIntegral.integral_const_mul]
    have hval : ∫ t in (0 : ℝ)..1, (bernoulli2 t) ^ 2 = 1 / 180 := by
      refine (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ => t ^ 5 / 5 - t ^ 4 / 2 + 4 * t ^ 3 / 9 - t ^ 2 / 6 + t / 36) ?_ ?_).trans (by norm_num)
      · intro t _
        unfold bernoulli2
        have h1 := ((hasDerivAt_pow 5 t).div_const 5)
        have h2 := ((hasDerivAt_pow 4 t).div_const 2)
        have h3 := (((hasDerivAt_pow 3 t).const_mul 4).div_const 9)
        have h4 := ((hasDerivAt_pow 2 t).div_const 6)
        have h5 := ((hasDerivAt_id' t).div_const 36)
        exact ((((h1.sub h2).add h3).sub h4).add h5).congr_deriv (by norm_num; ring)
      · unfold bernoulli2; exact (by fun_prop : Continuous _).continuousOn.intervalIntegrable
    rw [hval, hd_eq, he_eq]; push_cast
    field_simp [hq0.ne', (by positivity : (a : ℝ) ≠ 0), (by positivity : (b : ℝ) ≠ 0)]; ring
  · intro m _
    unfold bernoulli2; exact (by fun_prop : Continuous _).continuousOn.intervalIntegrable

/-- Second Jordan totient function `J₂(n) = n² ∏_{p | n} (1 - p⁻²)` (rational/real value). -/
noncomputable def jordanJ2 (n : ℕ) : ℝ :=
  (n : ℝ) ^ 2 * ∏ p ∈ n.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)

/-- Exact divisor identity `∑_{b | n} J₂(b) = n²` (proved by multiplicativity on prime powers!). -/
theorem sum_divisors_jordanJ2 {n : ℕ} (hn : 1 ≤ n) :
    ∑ b ∈ n.divisors, jordanJ2 b = (n : ℝ) ^ 2 := by
  let f : ArithmeticFunction ℝ :=
    ⟨fun k => if k = 0 then 0 else jordanJ2 k, by simp⟩
  have hmult : f.IsMultiplicative := by
    constructor
    · simp [f, jordanJ2]
    · intro a b hab
      by_cases ha : a = 0
      · simp [f, ha]
      by_cases hb : b = 0
      · simp [f, hb]
      simp only [f, ArithmeticFunction.coe_mk, Nat.mul_ne_zero ha hb, ha, hb, ↓reduceIte, jordanJ2]
      rw [Nat.Coprime.primeFactors_mul hab, Finset.prod_union (Nat.Coprime.disjoint_primeFactors hab)]
      push_cast; ring
  have hpp : ∀ p k : ℕ, Nat.Prime p →
      ∑ d ∈ (p ^ k).divisors, f d = ((p ^ k : ℕ) : ℝ) ^ 2 := by
    intro p k hp
    rw [Nat.divisors_prime_pow hp, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk]
    induction k with
    | zero => simp [f, jordanJ2]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [f, ArithmeticFunction.coe_mk, pow_ne_zero _ hp.ne_zero, ↓reduceIte, jordanJ2]
      rw [Nat.primeFactors_pow p (by omega), hp.primeFactors, Finset.prod_singleton]
      push_cast
      have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      field_simp [hp0]; ring
  have hconv : ∀ m : ℕ, 1 ≤ m → ∑ b ∈ m.divisors, f b = (m : ℝ) ^ 2 := by
    intro m hm
    refine Nat.recOnPrimeCoprime (motive := fun m => 1 ≤ m → ∑ b ∈ m.divisors, f b = (m : ℝ) ^ 2) ?_ ?_ ?_ m hm
    · intro h; simp at h
    · intro p k hp _; exact hpp p k hp
    · intro a b _ _ hab iha ihb hne
      have ha1 : 1 ≤ a := Nat.pos_of_ne_zero (fun h => by simp [h] at hne)
      have hb1 : 1 ≤ b := Nat.pos_of_ne_zero (fun h => by simp [h] at hne)
      have hmul_div : ∑ d ∈ (a * b).divisors, f d =
          (∑ x ∈ a.divisors, f x) * (∑ y ∈ b.divisors, f y) := by
        rw [Finset.sum_mul_sum, ← Finset.sum_product']
        refine Finset.sum_bij (fun d _ => (Nat.gcd d a, Nat.gcd d b)) ?_ ?_ ?_ ?_
        · intro d _
          exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, by omega⟩,
            Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, by omega⟩⟩
        · intro d₁ hd₁ d₂ hd₂ heq
          have h1 := Prod.mk.inj heq
          have hmul1 : d₁ = Nat.gcd d₁ a * Nat.gcd d₁ b := by
            rw [← Nat.Coprime.gcd_mul d₁ hab, Nat.gcd_eq_left (Nat.mem_divisors.mp hd₁).1]
          have hmul2 : d₂ = Nat.gcd d₂ a * Nat.gcd d₂ b := by
            rw [← Nat.Coprime.gcd_mul d₂ hab, Nat.gcd_eq_left (Nat.mem_divisors.mp hd₂).1]
          rw [hmul1, hmul2, h1.1, h1.2]
        · intro xy hxy
          simp only [Finset.mem_product, Nat.mem_divisors] at hxy
          refine ⟨xy.1 * xy.2, Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul hxy.1.1 hxy.2.1, Nat.mul_ne_zero (by omega) (by omega)⟩, ?_⟩
          ext
          · dsimp only
            apply Nat.dvd_antisymm
            · have hcop1 : Nat.Coprime xy.2 a := hab.symm.coprime_dvd_left hxy.2.1
              have hd1 : Nat.gcd (xy.1 * xy.2) a ∣ xy.1 * xy.2 := Nat.gcd_dvd_left _ _
              have hd2 : Nat.gcd (xy.1 * xy.2) a ∣ a := Nat.gcd_dvd_right _ _
              exact (hcop1.coprime_dvd_right hd2).symm.dvd_of_dvd_mul_right hd1
            · exact Nat.dvd_gcd (dvd_mul_right xy.1 xy.2) hxy.1.1
          · dsimp only
            apply Nat.dvd_antisymm
            · have hcop2 : Nat.Coprime xy.1 b := hab.coprime_dvd_left hxy.1.1
              have hd1 : Nat.gcd (xy.1 * xy.2) b ∣ xy.1 * xy.2 := Nat.gcd_dvd_left _ _
              have hd2 : Nat.gcd (xy.1 * xy.2) b ∣ b := Nat.gcd_dvd_right _ _
              exact (hcop2.coprime_dvd_right hd2).symm.dvd_of_dvd_mul_left hd1
            · exact Nat.dvd_gcd (dvd_mul_left xy.2 xy.1) hxy.2.1
        · intro d hd
          have hcop_g : Nat.Coprime (Nat.gcd d a) (Nat.gcd d b) :=
            (hab.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
          have hmul_d : d = Nat.gcd d a * Nat.gcd d b := by
            rw [← Nat.Coprime.gcd_mul d hab, Nat.gcd_eq_left (Nat.mem_divisors.mp hd).1]
          conv_lhs => rw [hmul_d]
          exact hmult.map_mul_of_coprime hcop_g
      rw [hmul_div, iha ha1, ihb hb1]; push_cast; ring
  rw [← hconv n hn]
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb0 : b ≠ 0 := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hb).1 (by omega))
  simp [f, hb0]

/-- **Jordan-totient Gram factorization of the GCD correlation matrix:**
`∑_{d, e ≤ H} μ(d) μ(e) gcd(d, e)² / (d e) = ∑_{b ≤ H} J₂(b) (∑_{d ≤ H, b | d} μ(d)/d)²`. -/
theorem gcd_gram_factorization (H : ℕ) :
    ∑ d ∈ Finset.Icc 1 H, ∑ e ∈ Finset.Icc 1 H,
      (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) *
        ((Nat.gcd d e : ℝ) ^ 2) / ((d : ℝ) * (e : ℝ)) =
    ∑ b ∈ Finset.Icc 1 H, jordanJ2 b *
      (∑ d ∈ (Finset.Icc 1 H).filter (fun d => b ∣ d),
        (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) ^ 2 := by
  have hlhs : ∀ d ∈ Finset.Icc 1 H, ∀ e ∈ Finset.Icc 1 H,
      ((Nat.gcd d e : ℝ) ^ 2) =
        ∑ b ∈ Finset.Icc 1 H, if b ∣ d ∧ b ∣ e then jordanJ2 b else 0 := by
    intro d hd e he
    have hgcd1 : 1 ≤ Nat.gcd d e := Nat.gcd_pos_of_pos_left e (Finset.mem_Icc.mp hd).1
    rw [← sum_divisors_jordanJ2 hgcd1, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext b; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, Nat.dvd_gcd_iff]
    constructor
    · rintro ⟨⟨hbd, hbe⟩, _⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hbd (Finset.mem_Icc.mp hd).1,
        (Nat.le_of_dvd (Finset.mem_Icc.mp hd).1 hbd).trans (Finset.mem_Icc.mp hd).2⟩, hbd, hbe⟩
    · rintro ⟨_, hbd, hbe⟩
      exact ⟨⟨hbd, hbe⟩, by omega⟩
  calc ∑ d ∈ Finset.Icc 1 H, ∑ e ∈ Finset.Icc 1 H,
        (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) *
          ((Nat.gcd d e : ℝ) ^ 2) / ((d : ℝ) * (e : ℝ))
      = ∑ d ∈ Finset.Icc 1 H, ∑ e ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
          if b ∣ d ∧ b ∣ e then
            jordanJ2 b * ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) *
              ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ))
          else 0 := by
        refine Finset.sum_congr rfl fun d hd => Finset.sum_congr rfl fun e he => ?_
        rw [hlhs d hd e he, Finset.mul_sum, Finset.sum_div]
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases h : b ∣ d ∧ b ∣ e <;> simp [h]; ring
    _ = ∑ b ∈ Finset.Icc 1 H, ∑ d ∈ Finset.Icc 1 H, ∑ e ∈ Finset.Icc 1 H,
          if b ∣ d ∧ b ∣ e then
            jordanJ2 b * ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) *
              ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ))
          else 0 := by
        trans ∑ d ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H, ∑ e ∈ Finset.Icc 1 H,
          if b ∣ d ∧ b ∣ e then
            jordanJ2 b * ((ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) *
              ((ArithmeticFunction.moebius e : ℝ) / (e : ℝ))
          else 0
        · refine Finset.sum_congr rfl fun d _ => Finset.sum_comm
        · exact Finset.sum_comm
    _ = ∑ b ∈ Finset.Icc 1 H, jordanJ2 b *
          (∑ d ∈ (Finset.Icc 1 H).filter (fun d => b ∣ d),
            (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) ^ 2 := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun d _ => ?_
        by_cases hbd : b ∣ d
        · rw [ite_eq_left hbd, Finset.mul_sum, Finset.sum_filter]
          refine Finset.sum_congr rfl fun e _ => ?_
          by_cases hbe : b ∣ e <;> simp [hbd, hbe]; ring
        · simp [hbd]

/-- **Unconditional sharp `O(H)` upper bound on the global GCD quadratic form (`RMS(K_H') = O(√H)`).** -/
theorem gcd_quadratic_upper (H : ℕ) :
    (1 / 12 : ℝ) * ∑ d ∈ Finset.Icc 1 H, ∑ e ∈ Finset.Icc 1 H,
      (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) *
        ((Nat.gcd d e : ℝ) ^ 2) / ((d : ℝ) * (e : ℝ)) ≤
      (32 / 12 : ℝ) * (H : ℝ) := by
  have hlog_sq : ∀ x : ℝ, 1 ≤ x → (1 + Real.log x) ^ 2 ≤ 16 * Real.sqrt x := by
    intro x hx
    have hx0 : 0 < x := by linarith
    have hy0 : 0 < x ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hx0 _
    have hlog := Real.log_le_sub_one_of_pos hy0
    rw [Real.log_rpow hx0] at hlog
    have h1 : 1 + Real.log x ≤ 4 * x ^ (1 / 4 : ℝ) := by linarith
    have h2 : 0 ≤ 1 + Real.log x := by linarith [Real.log_nonneg hx]
    calc (1 + Real.log x) ^ 2 ≤ (4 * x ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ h2 h1 2
      _ = 16 * (x ^ (1 / 4 : ℝ)) ^ 2 := by ring
      _ = 16 * Real.sqrt x := by
          congr 1
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (x ^ (1 / 4 : ℝ)) 2, ← Real.rpow_mul hx0.le]
          norm_num
  have hsum_inv_sqrt : ∀ m : ℕ, ∑ b ∈ Finset.Icc 1 m, (1 : ℝ) / Real.sqrt (b : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.sum_insert (by simp)]
      have hsq : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (k : ℝ) ^ 2 = 1 := by
        rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
      have hpos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
      have hstep : 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
          2 * (Real.sqrt ((k + 1 : ℕ) : ℝ) - Real.sqrt (k : ℝ)) := by
        rw [div_le_iff₀ hpos]
        have hle : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
        nlinarith [hsq]
      linarith
  have hharm : ∀ m : ℕ, ∑ r ∈ Finset.Icc 1 m, (1 : ℝ) / (r : ℝ) ≤ 1 + Real.log (max 1 (m : ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rcases k with _ | k
      · simp
      · rw [show Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.sum_insert (by simp)]
        have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
        have hk2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        have hlog_step : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤
            Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)) hk2)
          rw [Real.log_div (by linarith) hk2.ne'] at h1
          have : 1 - ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) = 1 / ((k + 2 : ℕ) : ℝ) := by
            push_cast; field_simp [hk2.ne']; ring
          linarith
        have hih := ih
        rw [max_eq_right hk1] at hih
        rw [max_eq_right (by exact_mod_cast (by omega : 1 ≤ k + 2) : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ))]
        linarith
  have hJ_le : ∀ b : ℕ, jordanJ2 b ≤ (b : ℝ) ^ 2 := by
    intro b; unfold jordanJ2
    have hprod : (∏ p ∈ b.primeFactors, (1 - ((p : ℝ) ^ 2)⁻¹)) ≤ 1 := by
      refine (Finset.prod_induction _ (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
        (fun x y hx hy => ⟨mul_nonneg hx.1 hy.1, by simpa only [mul_one] using mul_le_mul hx.2 hy.2 hy.1 zero_le_one⟩)
        ⟨zero_le_one, le_rfl⟩ ?_).2
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      exact ⟨by linarith [inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ (p : ℝ) ^ 2 by nlinarith)],
        by linarith [show (0 : ℝ) ≤ ((p : ℝ) ^ 2)⁻¹ by positivity]⟩
    exact mul_le_of_le_one_right (sq_nonneg _) hprod
  rw [gcd_gram_factorization]
  calc (1 / 12 : ℝ) * ∑ b ∈ Finset.Icc 1 H, jordanJ2 b *
          (∑ d ∈ (Finset.Icc 1 H).filter (fun d => b ∣ d),
            (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) ^ 2
      ≤ (1 / 12 : ℝ) * ∑ b ∈ Finset.Icc 1 H, 16 * Real.sqrt (H : ℝ) / Real.sqrt (b : ℝ) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b hb => ?_) (by norm_num)
        have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
        have hbH : b ≤ H := (Finset.mem_Icc.mp hb).2
        have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
        have hinner : |∑ d ∈ (Finset.Icc 1 H).filter (fun d => b ∣ d),
            (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)| ≤
            (1 / (b : ℝ)) * (1 + Real.log (max 1 ((H / b : ℕ) : ℝ))) := by
          calc |∑ d ∈ (Finset.Icc 1 H).filter (fun d => b ∣ d),
                  (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)|
              ≤ ∑ d ∈ (Finset.Icc 1 H).filter (fun d => b ∣ d), 1 / (d : ℝ) := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => ?_)
                rw [abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)]
                exact div_le_div_of_nonneg_right
                  (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)) (Nat.cast_nonneg d)
            _ = (1 / (b : ℝ)) * ∑ r ∈ Finset.Icc 1 (H / b), 1 / (r : ℝ) := by
                rw [Finset.mul_sum]; symm
                refine Finset.sum_bij (fun r _ => b * r) ?_ ?_ ?_ ?_
                · intro r hr; simp only [Finset.mem_filter, Finset.mem_Icc] at hr ⊢
                  exact ⟨⟨Nat.mul_pos (by omega) (by omega),
                    (Nat.mul_le_mul_left b hr.2).trans (Nat.mul_div_le H b)⟩, dvd_mul_right b r⟩
                · intro r₁ _ r₂ _ h; exact Nat.eq_of_mul_eq_mul_left (by omega) h
                · intro d hd; simp only [Finset.mem_filter, Finset.mem_Icc] at hd
                  obtain ⟨r, rfl⟩ := hd.2
                  refine ⟨r, Finset.mem_Icc.mpr ⟨by
                    by_contra h0; push Not at h0; have : r = 0 := by omega
                    subst this; simp at hd, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith [hd.1.2])⟩, rfl⟩
                · intro r _; push_cast; ring
            _ ≤ (1 / (b : ℝ)) * (1 + Real.log (max 1 ((H / b : ℕ) : ℝ))) :=
                mul_le_mul_of_nonneg_left (hharm (H / b)) (by positivity)
        have hsq : (∑ d ∈ (Finset.Icc 1 H).filter (fun d => b ∣ d),
              (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) ^ 2 ≤
            (1 / (b : ℝ)) ^ 2 * (1 + Real.log (max 1 ((H / b : ℕ) : ℝ))) ^ 2 := by
          rw [← sq_abs, ← mul_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hinner 2
        have hHb1 : (1 : ℝ) ≤ (H : ℝ) / (b : ℝ) := (one_le_div hb0).mpr (by exact_mod_cast hbH)
        have hmax_le : max (1 : ℝ) ((H / b : ℕ) : ℝ) ≤ (H : ℝ) / (b : ℝ) :=
          max_le hHb1 (Nat.cast_div_le (α := ℝ))
        calc jordanJ2 b * (∑ d ∈ (Finset.Icc 1 H).filter (fun d => b ∣ d),
                (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) ^ 2
            ≤ (b : ℝ) ^ 2 * ((1 / (b : ℝ)) ^ 2 * (1 + Real.log (max 1 ((H / b : ℕ) : ℝ))) ^ 2) :=
              mul_le_mul (hJ_le b) hsq (sq_nonneg _) (sq_nonneg _)
          _ = (1 + Real.log (max 1 ((H / b : ℕ) : ℝ))) ^ 2 := by field_simp [hb0.ne']
          _ ≤ (1 + Real.log ((H : ℝ) / (b : ℝ))) ^ 2 :=
              pow_le_pow_left₀ (add_nonneg zero_le_one (Real.log_nonneg (le_max_left (1 : ℝ) _)))
                (by linarith [Real.log_le_log (by positivity : (0 : ℝ) < max 1 ((H / b : ℕ) : ℝ)) hmax_le]) 2
          _ ≤ 16 * Real.sqrt ((H : ℝ) / (b : ℝ)) := hlog_sq _ hHb1
          _ = 16 * Real.sqrt (H : ℝ) / Real.sqrt (b : ℝ) := by rw [Real.sqrt_div (Nat.cast_nonneg H)]; ring
    _ = (1 / 12 : ℝ) * (16 * Real.sqrt (H : ℝ) * ∑ b ∈ Finset.Icc 1 H, (1 : ℝ) / Real.sqrt (b : ℝ)) := by
        congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (1 / 12 : ℝ) * (16 * Real.sqrt (H : ℝ) * (2 * Real.sqrt (H : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsum_inv_sqrt H) (by positivity)) (by norm_num)
    _ = (32 / 12 : ℝ) * (H : ℝ) := by
        have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) H)
        nlinarith

/-- **Sharp lower bound on the global GCD quadratic form: `Ω(H)` (no log factor!).**
Restricting the Gram sum to `b ∈ (H/2, H]` leaves only the single term `d = b`. -/
theorem gcd_quadratic_lower_single_terms (H : ℕ) :
    (1 / 12 : ℝ) * ∑ b ∈ Finset.Icc (H / 2 + 1) H,
      (if Squarefree b then jordanJ2 b / (b : ℝ) ^ 2 else 0) ≤
    (1 / 12 : ℝ) * ∑ d ∈ Finset.Icc 1 H, ∑ e ∈ Finset.Icc 1 H,
      (ArithmeticFunction.moebius d : ℝ) * (ArithmeticFunction.moebius e : ℝ) *
        ((Nat.gcd d e : ℝ) ^ 2) / ((d : ℝ) * (e : ℝ)) := by
  rw [gcd_gram_factorization]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have hsub : Finset.Icc (H / 2 + 1) H ⊆ Finset.Icc 1 H := by
    intro b hb; simp only [Finset.mem_Icc] at hb ⊢; omega
  have hterm_nn : ∀ b ∈ Finset.Icc 1 H,
      0 ≤ jordanJ2 b * (∑ d ∈ (Finset.Icc 1 H).filter (fun d => b ∣ d),
        (ArithmeticFunction.moebius d : ℝ) / (d : ℝ)) ^ 2 := by
    intro b _; refine mul_nonneg ?_ (sq_nonneg _)
    unfold jordanJ2
    refine mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun p hp => ?_)
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    linarith [inv_le_one_of_one_le₀ (show (1 : ℝ) ≤ (p : ℝ) ^ 2 by nlinarith)]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun b hb _ => hterm_nn b hb).trans' ?_
  refine Finset.sum_le_sum fun b hb => ?_
  have hb_lo : H / 2 + 1 ≤ b := (Finset.mem_Icc.mp hb).1
  have hb_hi : b ≤ H := (Finset.mem_Icc.mp hb).2
  have hb_filt : (Finset.Icc 1 H).filter (fun d => b ∣ d) = {b} := by
    ext d; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hd1, hdH⟩, k, rfl⟩
      have hk1 : 1 ≤ k := by
        by_contra h0; push Not at h0; have : k = 0 := by omega
        subst this; simp at hd1
      have hk2 : k < 2 := by
        by_contra hge; push Not at hge
        have : 2 * b ≤ b * k := by nlinarith
        omega
      have : k = 1 := by omega
      simp [this]
    · rintro rfl; exact ⟨⟨by omega, hb_hi⟩, dvd_refl _⟩
  have htnn := hterm_nn b (hsub hb)
  rw [hb_filt, Finset.sum_singleton] at htnn ⊢
  by_cases hsq : Squarefree b
  · rw [ite_eq_left hsq]
    have hμsq : ((ArithmeticFunction.moebius b : ℝ)) ^ 2 = 1 := by
      rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
      push_cast
      rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [div_pow, hμsq, one_div]; ring_nf; exact le_refl _
  · rw [ite_eq_right hsq]; exact htnn

/-- **Non-localization countermodel (Section 22):**
With `λ_d = 1` on `[9H/10, H]` and `u ∈ [6H/5, 5H/4]`, every single term satisfies `k'(u/d) ≥ 1/9`,
so the local integral grows as `Ω(H³)` even though the global mean square is `O(H)`. -/
theorem non_localization_lower_bound {H : ℕ} (_hH : 20 ≤ H) :
    let S := (Finset.Icc 1 H).filter (fun d => 9 * H ≤ 10 * d)
    ∀ u : ℝ, (6 : ℝ) / 5 * (H : ℝ) ≤ u → u ≤ (5 : ℝ) / 4 * (H : ℝ) →
      (S.card : ℝ) / 9 ≤ ∑ d ∈ S, kDeriv (u / (d : ℝ)) := by
  intro S u hu1 hu2
  calc (S.card : ℝ) / 9 = ∑ _d ∈ S, (1 / 9 : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ ∑ d ∈ S, kDeriv (u / (d : ℝ)) := by
        refine Finset.sum_le_sum fun d hd => ?_
        simp only [S, Finset.mem_filter, Finset.mem_Icc] at hd
        have hd0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have h9 : (9 : ℝ) * (H : ℝ) ≤ 10 * (d : ℝ) := by exact_mod_cast hd.2
        have hdH : (d : ℝ) ≤ (H : ℝ) := by exact_mod_cast hd.1.2
        have hlo : (1 : ℝ) ≤ u / (d : ℝ) := by rw [le_div_iff₀ hd0]; linarith
        have hhi : u / (d : ℝ) ≤ (25 : ℝ) / 18 := by rw [div_le_iff₀ hd0]; linarith
        have hfl : ⌊u / (d : ℝ)⌋ = 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
        unfold kDeriv Int.fract; rw [hfl]; push_cast; linarith

end GreenV7.Channels
