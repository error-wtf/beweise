import Mathlib

/-!
# Prime Torus Arithmetic Tensor Geometry (PTATG): exakte Tensoridentitäten und ihre Grenzen

Für eine endliche Primzahlmenge `P` (hier: `p : ι → ℕ`) und `s = σ + it` wird der Tensor
`T_P(σ,t) = ⊗_{p∈P} (1, z_p)` mit `z_p = p^{-σ} e^{-it ln p}` betrachtet; die Komponente zur Teilmenge `S ⊆ P`
ist `∏_{p∈S} z_p = (∏_{p∈S} p)^{-s}`.

Bewiesen:
* `‖T_P‖² = Π_{p∈P}(1 + p^{-2σ})` – exakt und **unabhängig von `t`**: Die euklidische Tensornorm ist phasenblind
  und kann keine Zeta-Nullstellen lokalisieren (`primeTensor_phase_blind`).
* Die phasensensitive Kontraktion (Summe aller Komponenten) ist `Π(1 + p^{-s})`; über alle Primzahlen
  `ζ(s)/ζ(2s)` für `Re s > 1`.
* Trichotomie der Norm: Konvergenz für `σ > 1/2`, Divergenz für `σ ≤ 1/2` – die kritische Gerade ist
  Konvergenzgrenze; das ist die Polstelle von `ζ(2σ)` bei `2σ = 1`, keine Aussage über Nullstellen.
* Umformulierung (kein Beweis): `RiemannHypothesis` gilt genau dann, wenn `ζ(s)/ζ(2s)` in `Re s > 1/2`
  keine Nullstelle hat (`ptatg_RH_reformulation`).

Nicht formalisiert: die Mertens-Asymptotik `Π_{p≤x}(1+1/p) ~ (6e^γ/π²) ln x` (numerisch geprüft).
Dieses Modul ist kein Beweis der Riemannschen Vermutung.
-/

open Filter
open scoped Real

namespace PTATG

open scoped Topology

/-- Primzahlkomponente `z_p = p^{-σ} e^{-i t ln p}`. -/
noncomputable def primeComponent (σ t : ℝ) (p : ℕ) : ℂ :=
  ((Real.rpow (p : ℝ) (-σ) : ℂ)) * Complex.exp (-(t * Real.log p) * Complex.I)

/-- Tensorprodukt `⊗_{p∈P}(1, z_p)`: Komponente zur Teilmenge `S` ist `∏_{p∈S} z_p`. -/
noncomputable def primeTensor (σ t : ℝ) {ι : Type*} (p : ι → ℕ) (S : Finset ι) : ℂ :=
  ∏ i ∈ S, primeComponent σ t (p i)

/-- Hilfslemma: Norm der Primzahlkomponente, ohne Positivitätsvoraussetzung. -/
theorem prime_component_norm_uncond (σ t : ℝ) (p : ℕ) :
    ‖primeComponent σ t p‖ = (p : ℝ) ^ (-σ) := by
  have h0 : 0 ≤ (p : ℝ) := by exact_mod_cast Nat.zero_le p
  have hB : (-(t * Real.log p) * Complex.I).re = 0 := by
    simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  unfold primeComponent
  rw [norm_mul, Complex.norm_exp, hB, Real.exp_zero, mul_one]
  refine Eq.trans (RCLike.norm_ofReal (Real.rpow (p : ℝ) (-σ))) ?_
  exact abs_of_nonneg (Real.rpow_nonneg h0 _)

/-- Hilfslemma: die Primzahlkomponente als komplexe Potenz. -/
theorem primeComponent_cpow (σ t : ℝ) {p : ℕ} (hp : 0 < p) :
    primeComponent σ t p = (p : ℂ) ^ (-(σ + t * Complex.I)) := by
  have hpos : 0 < (p : ℝ) := by exact_mod_cast hp
  have hn : Complex.ofReal ((p : ℝ)) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp))
  show (((p : ℝ) ^ (-σ) : ℝ) : ℂ) * Complex.exp (-(t * Real.log p) * Complex.I)
      = Complex.ofReal ((p : ℝ)) ^ (-(σ + t * Complex.I))
  rw [Real.rpow_def_of_pos hpos (-σ), Complex.ofReal_exp,
    Complex.cpow_def_of_ne_zero hn, ← Complex.ofReal_log (by exact_mod_cast le_of_lt hp),
    ← Complex.exp_add]
  push_cast
  ring

theorem primeComponent_norm (σ t : ℝ) {p : ℕ} (hp : 0 < p) : ‖primeComponent σ t p‖ = (p : ℝ) ^ (-σ) := by
  rcases Nat.eq_zero_or_pos p with hp0 | hp0
  · exact absurd hp0 (Nat.ne_of_gt hp)
  · exact prime_component_norm_uncond σ t p

/-- Hilfslemma: `(x : ℂ) ^ (-(2 * s)) = ((x : ℂ) ^ (-s)) ^ 2` für reelles `x > 0`. -/
theorem real_cast_cpow_sq {x : ℝ} (hx : 0 < x) (s : ℂ) :
    (x : ℂ) ^ (-(2 * s)) = ((x : ℂ) ^ (-s)) ^ 2 := by
  have hn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  rw [Complex.cpow_def_of_ne_zero hn, Complex.cpow_def_of_ne_zero hn,
    ← Complex.ofReal_log (by exact_mod_cast le_of_lt hx), pow_two, ← Complex.exp_add]
  congr 1
  ring

/-- Hilfslemma: `(p : ℂ) ^ (-(2 * s)) = ((p : ℂ) ^ (-s)) ^ 2` für `p > 0`. -/
theorem nat_prime_cpow_sq {p : ℕ} (hp : 0 < p) (s : ℂ) :
    (p : ℂ) ^ (-(2 * s)) = ((p : ℂ) ^ (-s)) ^ 2 :=
  real_cast_cpow_sq (show (0:ℝ) < p by exact_mod_cast hp) s

/-- Hilfslemma: `‖(x : ℂ) ^ (-s)‖ = (x : ℝ) ^ (-(re s))` für reelles `x > 0`. -/
theorem real_cast_cpow_norm {x : ℝ} (hx : 0 < x) (s : ℂ) :
    ‖(x : ℂ) ^ (-s)‖ = (x : ℝ) ^ (-(s.re)) := by
  have hn : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hx)
  rw [Complex.cpow_def_of_ne_zero hn, ← Complex.ofReal_log (by exact_mod_cast le_of_lt hx),
    Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
    zero_mul, sub_zero, Real.rpow_def_of_pos hx (-(s.re))]

/-- Hilfslemma: `(x : ℂ) ^ (-s) ≠ 1` für reelles `x > 1` und `1 < re s`. -/
theorem real_cast_cpow_ne_one {x : ℝ} (hx : 1 < x) (s : ℂ) (hs : 1 < s.re) :
    (x : ℂ) ^ (-s) ≠ 1 := by
  have hx0 : 0 < x := lt_trans zero_lt_one hx
  have hlog : 0 < Real.log x := Real.log_pos hx
  have hkey : (0:ℝ) < Real.log x * s.re := mul_pos hlog (zero_lt_one.trans hs)
  have hnorm : ‖(x : ℂ) ^ (-s)‖ < 1 := by
    rw [real_cast_cpow_norm hx0 s, Real.rpow_def_of_pos hx0 (-(s.re)),
      Real.exp_lt_one_iff, mul_neg]
    exact neg_lt_zero.mpr hkey
  intro hEq
  rw [hEq, norm_one] at hnorm
  exact lt_irrefl 1 hnorm

/-- Hilfslemma: das Quadrat eines endlichen Produkts ist das Produkt der Quadrate. -/
theorem prod_sq_eq_prod_sq {ι : Type*} {M : Type*} [CommMonoid M] (f : ι → M) (S : Finset ι) :
    (∏ i ∈ S, f i) ^ 2 = ∏ i ∈ S, (f i) ^ 2 := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert x S hx ih =>
    have hmul : (f x * ∏ i ∈ S, f i) ^ 2 = (f x) ^ 2 * (∏ i ∈ S, f i) ^ 2 := by
      rw [pow_two, pow_two, pow_two, mul_mul_mul_comm]
    rw [Finset.prod_insert hx, hmul, ih, Finset.prod_insert hx (f := fun i => f i ^ 2)]

/-- Hilfslemma: Euler-Produktentwicklung über eine endliche Menge. -/
theorem prod_one_add_eq_sum_powerset {ι : Type*} {R : Type*} [CommSemiring R] (a : ι → R)
    (s : Finset ι) : ∏ i ∈ s, (1 + a i) = ∑ t ∈ s.powerset, ∏ i ∈ t, a i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    have hx' : x ∉ s := hx
    have hdisj : Disjoint s.powerset (s.powerset.image (insert x)) := by
      rw [Finset.disjoint_iff_ne]
      intro t ht t' ht' heq
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp ht'
      have him : x ∈ insert x u := Finset.mem_insert_self x u
      rw [← heq] at him
      exact hx ((Finset.mem_powerset.mp ht) him)
    have hinj : Set.InjOn (insert x) ((s.powerset : Finset (Finset ι)) : Set (Finset ι)) := by
      intro u hu v hv heq
      have hsub : u ⊆ v := by
        intro y hy
        have h1 : y ∈ insert x v :=
          (heq : insert x u = insert x v) ▸ Finset.mem_insert_of_mem hy
        rcases Finset.mem_insert.mp h1 with hyx | hyv
        · exact absurd (Finset.mem_powerset.mp hu (hyx ▸ hy)) hx'
        · exact hyv
      have hsub2 : v ⊆ u := by
        intro y hy
        have h1 : y ∈ insert x u :=
          (heq.symm : insert x v = insert x u) ▸ Finset.mem_insert_of_mem hy
        rcases Finset.mem_insert.mp h1 with hyx | hyu
        · exact absurd (Finset.mem_powerset.mp hv (hyx ▸ hy)) hx'
        · exact hyu
      exact Finset.Subset.antisymm hsub hsub2
    have hins : ∀ t ∈ s.powerset, x ∉ t := fun t ht hmem =>
      hx' ((Finset.mem_powerset.mp ht) hmem)
    rw [Finset.prod_insert hx, Finset.powerset_insert, Finset.sum_union hdisj,
      Finset.sum_image hinj, ih, Finset.mul_sum,
      Finset.sum_congr rfl fun t ht => Finset.prod_insert (hins t ht),
      Finset.sum_congr rfl fun t _ => by rw [add_mul, one_mul]]
    exact Finset.sum_add_distrib

/-- Hilfslemma: Euler-Produktentwicklung über einen `Fintype`. -/
theorem prod_univ_one_add_eq_sum {ι : Type*} [Fintype ι] {R : Type*} [CommSemiring R] (a : ι → R) :
    ∏ i, (1 + a i) = ∑ S : Finset ι, ∏ i ∈ S, a i := by
  classical
  rw [prod_one_add_eq_sum_powerset a (Finset.univ : Finset ι)]
  exact Finset.sum_subset (fun S _ => Finset.mem_powerset.mpr (Finset.subset_univ S))
    (fun S _ hS => absurd (Finset.mem_powerset.mpr (Finset.subset_univ S)) hS)

/-- Hilfslemma: das cpow-Produkt über endliche positive natürliche Zahlen. -/
theorem finset_prod_cpow {ι : Type*} (p : ι → ℕ) (S : Finset ι) (w : ℂ) (hp : ∀ i ∈ S, 0 < p i) :
    ∏ i ∈ S, (p i : ℂ) ^ w = ((S.prod p : ℕ) : ℂ) ^ w := by
  show ∏ i ∈ S, Complex.ofReal ((p i : ℝ)) ^ w =
      Complex.ofReal (((S.prod p : ℕ) : ℝ)) ^ w
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert x S hx ih =>
    have hx' : ∀ i ∈ S, 0 < p i := fun i hi => hp i (Finset.mem_insert_of_mem hi)
    have hpx : 0 ≤ ((p x : ℝ)) := by exact_mod_cast le_of_lt (hp x (Finset.mem_insert_self x S))
    have hS0 : 0 ≤ (((S.prod p : ℕ) : ℝ)) := by exact_mod_cast Nat.zero_le _
    rw [Finset.prod_insert hx, ih hx', ← Complex.mul_cpow_ofReal_nonneg hpx hS0,
      ← Complex.ofReal_mul, Finset.prod_insert hx, Nat.cast_mul]

/-- Hilfslemma: Normenquadratsumme des Tensors. -/
theorem prime_tensor_norm_sq_aux (σ t : ℝ) {ι : Type*} [Fintype ι] (p : ι → ℕ) :
    ∑ S : Finset ι, ‖primeTensor σ t p S‖ ^ 2 = ∏ i, (1 + ((p i : ℝ) ^ (-σ)) ^ 2) := by
  have hS : ∀ S : Finset ι, ‖primeTensor σ t p S‖ ^ 2 = ∏ i ∈ S, ((p i : ℝ) ^ (-σ)) ^ 2 := by
    intro S
    show ‖∏ i ∈ S, primeComponent σ t (p i)‖ ^ 2 = ∏ i ∈ S, ((p i : ℝ) ^ (-σ)) ^ 2
    rw [Complex.norm_prod, prod_sq_eq_prod_sq]
    exact Finset.prod_congr rfl fun i _ => by rw [prime_component_norm_uncond σ t (p i)]
  rw [Finset.sum_congr rfl fun S _ => hS S]
  exact (prod_univ_one_add_eq_sum fun i => ((p i : ℝ) ^ (-σ)) ^ 2).symm

/-- `‖T‖² = Π(1 + p^{-2σ})`: exakt. -/
theorem primeTensor_norm_sq (σ t : ℝ) {ι : Type*} [Fintype ι] (p : ι → ℕ) (hp : ∀ i, 0 < p i) :
    ∑ S : Finset ι, ‖primeTensor σ t p S‖ ^ 2 = ∏ i, (1 + (p i : ℝ) ^ (-2 * σ)) := by
  rw [prime_tensor_norm_sq_aux]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hexp : (-σ) + (-σ) = (-2:ℝ) * σ := by ring
  rw [pow_two, ← Real.rpow_add (by exact_mod_cast hp i), hexp]

/-- Phasenblindheit der euklidischen Tensornorm. -/
theorem primeTensor_phase_blind (σ t₁ t₂ : ℝ) {ι : Type*} [Fintype ι] (p : ι → ℕ) :
    ∑ S : Finset ι, ‖primeTensor σ t₁ p S‖ ^ 2 = ∑ S : Finset ι, ‖primeTensor σ t₂ p S‖ ^ 2 := by
  rw [prime_tensor_norm_sq_aux σ t₁ p, prime_tensor_norm_sq_aux σ t₂ p]

/-- Auf der kritischen Geraden: `‖T‖² = Π(1 + 1/p)`. -/
theorem primeTensor_norm_sq_critical (t : ℝ) {ι : Type*} [Fintype ι] (p : ι → ℕ) (hp : ∀ i, 0 < p i) :
    ∑ S : Finset ι, ‖primeTensor (1 / 2) t p S‖ ^ 2 = ∏ i, (1 + 1 / (p i : ℝ)) := by
  rw [prime_tensor_norm_sq_aux (1 / 2) t p]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [pow_two, ← Real.rpow_add (by exact_mod_cast hp i)]
  norm_num
  rw [Real.rpow_neg_one]

/-- Phasensensitive Kontraktion: Summe aller Komponenten `= Π(1 + p^{-s})`. -/
theorem primeTensor_sum (σ t : ℝ) {ι : Type*} [Fintype ι] (p : ι → ℕ) :
    ∑ S : Finset ι, primeTensor σ t p S = ∏ i, (1 + primeComponent σ t (p i)) := by
  rw [prod_univ_one_add_eq_sum (fun i => primeComponent σ t (p i))]
  exact Finset.sum_congr rfl fun S _ => rfl

/-- Die Komponenten sind die Potenzen quadratfreier Zahlen: `T_S = (∏_{p∈S} p)^{-s}`. -/
theorem primeTensor_cpow (σ t : ℝ) {ι : Type*} (p : ι → ℕ) (S : Finset ι) (hp : ∀ i, 0 < p i) :
    primeTensor σ t p S = ((S.prod p : ℕ) : ℂ) ^ (-(σ + t * Complex.I)) := by
  show (∏ i ∈ S, primeComponent σ t (p i)) = ((S.prod p : ℕ) : ℂ) ^ (-(σ + t * Complex.I))
  rw [Finset.prod_congr rfl fun i _ => primeComponent_cpow σ t (hp i)]
  exact finset_prod_cpow p S (-(σ + t * Complex.I)) (fun i _ => hp i)

/-- Grenzprodukt über alle Primzahlen: `Π_p (1 + p^{-s}) = ζ(s)/ζ(2s)` für `Re s > 1`. -/
theorem prime_tprod (s : ℂ) (hs : 1 < s.re) :
    ∏' p : Nat.Primes, (1 + (p : ℂ) ^ (-s)) = riemannZeta s / riemannZeta (2 * s) := by
  have hs2 : 1 < (2 * s).re := by
    rw [two_mul, Complex.add_re]
    linarith
  have h1 := riemannZeta_eulerProduct_hasProd hs
  have h2 := riemannZeta_eulerProduct_hasProd hs2
  have hz2 : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs2
  have hpt : ∀ p : Nat.Primes, 1 + (p : ℂ) ^ (-s) =
      (1 - (p : ℂ) ^ (-s))⁻¹ / (1 - (p : ℂ) ^ (-(2 * s)))⁻¹ := by
    intro p
    have hp0 : 0 < (p : ℕ) := Nat.Prime.pos p.2
    have hne : ((p : ℕ) : ℂ) ^ (-s) ≠ 1 :=
      real_cast_cpow_ne_one (show (1:ℝ) < ((p : ℕ) : ℝ) by exact_mod_cast p.2.one_lt) s hs
    have hz1 : (1:ℂ) - ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hkey : 1 - (((p : ℕ) : ℂ) ^ (-s)) ^ 2 = (1 - ((p : ℕ) : ℂ) ^ (-s)) * (1 + ((p : ℕ) : ℂ) ^ (-s)) := by
      ring
    have hpts : ((p : ℕ) : ℂ) ^ (-(2 * s)) = (((p : ℕ) : ℂ) ^ (-s)) ^ 2 :=
      nat_prime_cpow_sq p.2.pos s
    rw [hpts, div_eq_mul_inv, inv_inv, hkey, ← mul_assoc, inv_mul_cancel₀ hz1, one_mul]
  exact ((h1.div₀ h2 hz2).congr_fun hpt).tprod_eq

/-- Hilfslemma: `log(1+x) ≥ x/2` für `0 ≤ x ≤ 1`. -/
theorem log_ge_half (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x / 2 ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hlog
  have hkey : (1:ℝ) - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
  have hA : x / 2 ≤ (1:ℝ) - (1 + x)⁻¹ := by
    rw [hkey, div_le_div_iff₀ (by norm_num) (by linarith)]
    nlinarith
  linarith

/-- Konvergenz der Norm für `σ > 1/2`: die Teilprodukte sind beschränkt. -/
theorem prod_primesBelow_converges (σ : ℝ) (hσ : 1 / 2 < σ) :
    ∃ B : ℝ, ∀ n : ℕ, ∏ p ∈ Nat.primesBelow n, (1 + (p : ℝ) ^ (-2 * σ)) ≤ B := by
  have hr : (-2 : ℝ) * σ < -1 := by linarith
  have hsumm : Summable (Set.indicator {p | Nat.Prime p}
      (fun m : ℕ => (m : ℝ) ^ ((-2 : ℝ) * σ))) :=
    (summable_subtype_iff_indicator (s := {p | Nat.Prime p})
      (f := fun m : ℕ => (m : ℝ) ^ ((-2 : ℝ) * σ))).mp (Nat.Primes.summable_rpow.mpr hr)
  refine ⟨Real.exp (∑' n : ℕ, Set.indicator {p | Nat.Prime p}
    (fun m : ℕ => (m : ℝ) ^ ((-2 : ℝ) * σ)) n), fun n => ?_⟩
  calc ∏ p ∈ Nat.primesBelow n, (1 + (p : ℝ) ^ (-2 * σ))
      ≤ Real.exp (∑ p ∈ Nat.primesBelow n, (p : ℝ) ^ (-2 * σ)) :=
        Real.prod_one_add_le_exp_sum _ (fun p => Real.rpow_nonneg (Nat.cast_nonneg p) _)
    _ = Real.exp (∑ p ∈ Nat.primesBelow n,
          Set.indicator {p | Nat.Prime p} (fun m : ℕ => (m : ℝ) ^ ((-2 : ℝ) * σ)) p) := by
        congr 1
        exact Finset.sum_congr rfl fun p hp => by
          simp [Nat.prime_of_mem_primesBelow hp]
    _ ≤ Real.exp (∑' m : ℕ, Set.indicator {p | Nat.Prime p}
          (fun m : ℕ => (m : ℝ) ^ ((-2 : ℝ) * σ)) m) :=
        Real.exp_le_exp.mpr (Summable.sum_le_tsum (Nat.primesBelow n)
          (fun m _ => Set.indicator_nonneg
            (fun a _ => Real.rpow_nonneg (Nat.cast_nonneg a) _) m) hsumm)

/-- Monotonie in `σ`. -/
theorem prod_primesBelow_mono (σ₁ σ₂ : ℝ) (h : σ₂ ≤ σ₁) (n : ℕ) :
    ∏ p ∈ Nat.primesBelow n, (1 + (p : ℝ) ^ (-2 * σ₁)) ≤
      ∏ p ∈ Nat.primesBelow n, (1 + (p : ℝ) ^ (-2 * σ₂)) := by
  refine Finset.prod_le_prod₀ (fun p _ => add_nonneg zero_le_one
    (Real.rpow_nonneg (Nat.cast_nonneg p) _)) fun p hp => ?_
  have hprime : p.Prime := Nat.prime_of_mem_primesBelow hp
  have hp1 : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast hprime.one_lt.le
  have hb : (p:ℝ) ^ (-2 * σ₁) ≤ (p:ℝ) ^ (-2 * σ₂) := by
    refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
    linarith
  linarith

/-- Hilfslemma: für eine nicht-summierbare Folge nichtnegativer reeller Zahlen divergieren die
Anfangsstück-Summen gegen plus unendlich. -/
theorem not_summable_tendsto_sum_range {f : ℕ → ℝ} (h0 : ∀ n, 0 ≤ f n) (hns : ¬ Summable f) :
    Tendsto (fun n : ℕ => ∑ k ∈ Finset.range n, f k) atTop atTop := by
  set S : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, f k with hSdef
  have hmono : Monotone S := fun a b hab => Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_subset.mpr (fun x hx => Finset.mem_range.mpr (Nat.lt_of_lt_of_le hx hab)))
    (fun k _ _ => h0 k)
  have hunb : ∀ c : ℝ, ∃ n, c ≤ S n := by
    intro c
    by_contra hcon
    refine hns (summable_of_sum_range_le (c := c) h0 ?_)
    intro n
    by_contra hle
    exact absurd (le_of_lt (not_le.mp hle)) (fun h => hcon ⟨n, h⟩)
  refine Filter.tendsto_atTop.mpr fun b => ?_
  obtain ⟨n₀, hn₀⟩ := hunb b
  exact Filter.eventually_atTop.mpr ⟨n₀, fun n hn => le_trans hn₀ (hmono hn)⟩

/-- Hilfslemma: `cos(π * m)` verschwindet nie für natürliche Zahlen `m`. -/
theorem cos_nat_pi_mul_ne_zero (m : ℕ) : Complex.cos (Complex.ofReal π * ((m : ℕ) : ℂ)) ≠ 0 := by
  rcases Nat.mod_two_eq_zero_or_one m with he | ho
  · have hmi : m = 2 * (m / 2) := by omega
    have hmix : ((m:ℕ):ℂ) = ((2:ℂ)) * (((m / 2 : ℕ) : ℂ)) := by
      norm_cast
    rw [hmix, mul_comm, mul_assoc, mul_left_comm, Complex.cos_nat_mul_two_pi]
    exact one_ne_zero
  · have hmo : m = 2 * (m / 2) + 1 := by omega
    have hmix : ((m:ℕ):ℂ) = (((2:ℂ)) * (((m / 2 : ℕ) : ℂ)) + (1:ℂ)) := by
      norm_cast
    rw [hmix, mul_add, mul_one, mul_comm, mul_assoc, mul_left_comm,
      Complex.cos_nat_mul_two_pi_add_pi]
    exact (by norm_num : (-1 : ℂ) ≠ 0)

/-- Divergenz der Norm für `σ ≤ 1/2`. -/
theorem prod_primesBelow_diverges (σ : ℝ) (hσ : σ ≤ 1 / 2) :
    Tendsto (fun n : ℕ => ∏ p ∈ Nat.primesBelow n, (1 + (p : ℝ) ^ (-2 * σ))) atTop atTop := by
  classical
  -- Reduktion auf σ = 1/2
  have hge : ∀ n : ℕ, ∏ p ∈ Nat.primesBelow n, (1 + 1 / (p : ℝ)) ≤
      ∏ p ∈ Nat.primesBelow n, (1 + (p : ℝ) ^ (-2 * σ)) := by
    intro n
    refine Finset.prod_le_prod₀
      (fun p _ => add_nonneg zero_le_one
        (div_nonneg zero_le_one (Nat.cast_nonneg p)))
      (fun p hp => ?_)
    have hprime : p.Prime := Nat.prime_of_mem_primesBelow hp
    have hp1 : (1:ℝ) ≤ (p:ℝ) := by exact_mod_cast hprime.one_lt.le
    have hb : (p:ℝ) ^ (-(1:ℝ)) ≤ (p:ℝ) ^ (-2 * σ) := by
      refine Real.rpow_le_rpow_of_exponent_le hp1 ?_
      linarith
    rw [Real.rpow_neg_one] at hb
    rw [one_div]
    linarith
  -- Kern: das Produkt bei σ = 1/2 divergiert
  have hf0 : ∀ n : ℕ, 0 ≤ {p | Nat.Prime p}.indicator (fun m : ℕ => (1:ℝ) / m) n :=
    Set.indicator_nonneg (fun a _ => div_nonneg zero_le_one (Nat.cast_nonneg a))
  have hcore := not_summable_tendsto_sum_range hf0 not_summable_one_div_on_primes
  have hfeq : ∀ n : ℕ,
      ∑ k ∈ Finset.range n, {p | Nat.Prime p}.indicator (fun m : ℕ => (1:ℝ) / m) k
      = ∑ p ∈ Nat.primesBelow n, (1 / (p : ℝ)) := by
    intro n
    rw [Nat.primesBelow_eq_filter_range, Finset.sum_filter Nat.Prime (fun m : ℕ => (1:ℝ)/m)]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases h : Nat.Prime k <;> simp [h]
  have hS : Tendsto (fun n : ℕ => ∑ p ∈ Nat.primesBelow n, (1 / (p : ℝ))) atTop atTop := by
    have hfun : (fun n : ℕ => ∑ k ∈ Finset.range n,
          {p | Nat.Prime p}.indicator (fun m : ℕ => (1:ℝ) / m) k)
        = (fun n : ℕ => ∑ p ∈ Nat.primesBelow n, (1 / (p : ℝ))) := funext hfeq
    rw [← hfun]
    exact hcore
  have hShalf : Tendsto (fun n : ℕ => (1:ℝ) / 2 * ∑ p ∈ Nat.primesBelow n, (1 / (p : ℝ))) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (by norm_num) hS
  have hexpS : Tendsto
      (Real.exp ∘ (fun n : ℕ => (1:ℝ) / 2 * ∑ p ∈ Nat.primesBelow n, (1 / (p : ℝ)))) atTop atTop :=
    Real.tendsto_exp_atTop.comp hShalf
  have hlogge : ∀ n : ℕ, Real.exp ((1:ℝ) / 2 * ∑ p ∈ Nat.primesBelow n, (1 / (p : ℝ)))
      ≤ ∏ p ∈ Nat.primesBelow n, (1 + 1 / (p : ℝ)) := by
    intro n
    have hprodpos : 0 < ∏ p ∈ Nat.primesBelow n, (1 + 1 / (p : ℝ)) :=
      Finset.prod_pos (fun p hp => add_pos zero_lt_one (div_pos one_pos
        (Nat.cast_pos.mpr (Nat.Prime.pos (Nat.prime_of_mem_primesBelow hp)))))
    rw [← Real.exp_log hprodpos, Real.exp_le_exp,
      Real.log_prod (fun p hp => ne_of_gt (add_pos zero_lt_one (div_pos one_pos
        (Nat.cast_pos.mpr (Nat.Prime.pos (Nat.prime_of_mem_primesBelow hp))))))]
    calc (1:ℝ) / 2 * ∑ p ∈ Nat.primesBelow n, (1 / (p : ℝ))
        = ∑ p ∈ Nat.primesBelow n, ((1:ℝ) / 2 * (1 / (p : ℝ))) := by rw [Finset.mul_sum]
      _ ≤ ∑ p ∈ Nat.primesBelow n, Real.log (1 + 1 / (p : ℝ)) :=
          Finset.sum_le_sum (fun p hp => by
            have hpr := Nat.prime_of_mem_primesBelow hp
            have hx1 : (1:ℝ) / (p:ℝ) ≤ 1 :=
              (div_le_one (Nat.cast_pos.mpr hpr.pos)).mpr (by exact_mod_cast hpr.one_lt.le)
            have heq : (1:ℝ) / 2 * (1 / (p:ℝ)) = ((1:ℝ) / (p:ℝ)) / 2 := by ring
            rw [heq]
            exact log_ge_half _ (div_nonneg zero_le_one (Nat.cast_nonneg p)) hx1)
  refine Filter.tendsto_atTop_mono (fun n => le_trans (hlogge n) (hge n)) hexpS

/-- Hilfslemma: Brücke `↑(n-1) + 1 = ↑n` in ℂ für `n ≥ 1`. -/
theorem cast_pred_add_one {n : ℕ} (hn : 1 ≤ n) :
    (((n - 1 : ℕ) : ℂ)) + 1 = ((n : ℕ) : ℂ) := by
  norm_cast
  omega

/-- Umformulierung (kein Beweis der RH): `RiemannHypothesis` gilt genau dann, wenn die phasensensitive
Kontraktion `ζ(s)/ζ(2s)` in der Halbebene `Re s > 1/2` nicht verschwindet. -/
theorem ptatg_RH_reformulation :
    RiemannHypothesis ↔ ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s / riemannZeta (2 * s) ≠ 0 := by
  constructor
  · -- ⇒
    intro hRH s hsha hs1
    have hzs : riemannZeta s ≠ 0 := by
      by_cases hlt : (1:ℝ) < s.re
      · exact riemannZeta_ne_zero_of_one_lt_re hlt
      · by_contra h0
        have hle : (1:ℝ) ≥ s.re := le_of_not_gt hlt
        have hnot : ¬ ∃ n : ℕ, s = -2 * (n + 1) := by
          rintro ⟨n, hn⟩
          have hre : s.re = (-2:ℝ) * ((n:ℝ) + 1) := by
            rw [hn]; norm_num
          linarith
        have := hRH s h0 hnot hs1
        linarith
    have hz2 : riemannZeta (2 * s) ≠ 0 :=
      riemannZeta_ne_zero_of_one_lt_re (by rw [two_mul, Complex.add_re]; linarith)
    by_contra hdiv
    rcases (div_eq_zero_iff.mp hdiv) with h1 | h2
    · exact hzs h1
    · exact hz2 h2
  · -- ⇐
    intro H s hz ht hs1
    rcases lt_trichotomy s.re (1 / 2) with hlt | heq | hgt
    · -- re s < 1/2
      have hs0 : s ≠ 0 := by
        intro h0
        rw [h0, riemannZeta_zero] at hz
        norm_num at hz
      have hnsneg : ∀ j : ℕ, s ≠ -(j : ℂ) := by
        intro j hj
        rcases Nat.eq_zero_or_pos j with hj0 | hj0
        · exact hs0 (by rw [hj, hj0]; simp)
        · have h1 : 1 ≤ j := by omega
          have hpar := Nat.mod_two_eq_zero_or_one j
          rcases hpar with he0 | ho1
          · -- j gerade ≥ 2: s = -j ist eine triviale Nullstelle, Widerspruch zu ht
            have hj2 : 2 ≤ j := by omega
            have hm : j = 2 * (j / 2) := by omega
            refine ht ⟨j / 2 - 1, ?_⟩
            have hmain : s = -↑(2 * (j / 2)) := by
              rw [hj]
              conv_lhs => rw [hm]
            rw [hmain, cast_pred_add_one (Nat.div_pos hj2 (by norm_num))]
            simp only [Nat.cast_mul, Nat.cast_ofNat]
            ring
          · -- j ungerade ≥ 1: ζ(-j) ≠ 0 via Funktionalgleichung bei (j+1)
            have hcos : Complex.cos (Complex.ofReal π * ((j + 1 : ℕ) : ℂ) / (2:ℂ)) ≠ 0 := by
              have hne2 : ((2:ℂ)) ≠ 0 := by norm_num
              have hm : j + 1 = 2 * ((j + 1) / 2) := by omega
              have hbin : ((j + 1 : ℕ) : ℂ) = ((2:ℂ)) * ((((j + 1) / 2 : ℕ) : ℂ)) := by
                norm_cast
              have hdiv : Complex.ofReal π * (((2:ℂ)) * (((j + 1) / 2 : ℕ) : ℂ)) / (2:ℂ)
                  = Complex.ofReal π * (((j + 1) / 2 : ℕ) : ℂ) := by
                field_simp [hne2]
              rw [hbin, hdiv]
              exact cos_nat_pi_mul_ne_zero ((j + 1) / 2)
            have hbase : ((2:ℂ) * Complex.ofReal π) ≠ 0 :=
              mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
            have hcpown : ((2:ℂ) * Complex.ofReal π) ^ (-((j + 1 : ℕ) : ℂ)) ≠ 0 := by
              rw [Complex.cpow_neg, Complex.cpow_natCast]
              exact inv_ne_zero (pow_ne_zero _ hbase)
            have hzeta : riemannZeta (((j + 1 : ℕ) : ℂ)) ≠ 0 := by
              refine riemannZeta_ne_zero_of_one_lt_re ?_
              rw [Complex.natCast_re]
              exact_mod_cast (show (1:ℕ) < j + 1 by omega)
            have hh1 : ∀ m : ℕ, ((j + 1 : ℕ) : ℂ) ≠ -((m : ℕ) : ℂ) := by
              intro m hme
              have hre := congrArg Complex.re hme
              rw [Complex.natCast_re, Complex.neg_re, Complex.natCast_re] at hre
              have hnn : (0:ℝ) < ((j + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos j)
              linarith [(show (0:ℝ) ≤ ((m:ℕ):ℝ) from Nat.cast_nonneg m)]
            have hh2 : ((j + 1 : ℕ) : ℂ) ≠ 1 := by
              intro hme
              have hre := congrArg Complex.re hme
              rw [Complex.natCast_re, Complex.one_re] at hre
              have h2 : (1:ℕ) < j + 1 := by omega
              have h3 : (1:ℝ) < ((j + 1 : ℕ) : ℝ) := by exact_mod_cast h2
              linarith
            have hrel : ((1:ℂ) - ((j + 1 : ℕ) : ℂ)) = -((j : ℕ) : ℂ) := by
              push_cast
              ring
            have hzn : riemannZeta (-((j : ℕ) : ℂ)) ≠ 0 := by
              rw [← hrel, riemannZeta_one_sub hh1 hh2]
              refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hcpown)
                (Complex.Gamma_ne_zero hh1)) hcos) hzeta
            rw [hj] at hz
            exact hzn hz
      -- Fall B: Funktionalgleichung liefert ζ(1-s) = 0, Widerspruch zu H
      have hfe := riemannZeta_one_sub (s := s) hnsneg hs1
      have hz1s : riemannZeta (1 - s) = 0 := by
        rw [hfe, hz, mul_zero]
      exact absurd (div_eq_zero_iff.mpr (Or.inl hz1s))
        (H (1 - s) (by rw [Complex.sub_re, Complex.one_re]; linarith)
          (fun h1 => by
            have h2 : (1:ℂ) + s = (1:ℂ) + 0 := by
              rw [add_zero, ← eq_sub_iff_add_eq, h1]
            exact hs0 (add_left_cancel h2)))
    · exact heq
    · exact ((H s hgt hs1) (div_eq_zero_iff.mpr (Or.inl hz))).elim

end PTATG
