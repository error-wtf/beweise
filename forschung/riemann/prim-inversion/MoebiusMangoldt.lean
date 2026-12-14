import Mathlib
import TorusMoebiusMellin

/-!
# Exakte Möbius–Mangoldt-Faltung und Torus–Fourier-Brücke

Dieses Modul verbindet die Primzahlarithmetik (`Λ`) mit der Möbius-Forschung (`μ`)
und der Torus–Möbius–Mellin-Fourier-Darstellung:
1. `moebius_convolve_vonMangoldt`: Für alle `n : ℕ` gilt exakt
   $$(\mu * \Lambda)(n) = \sum_{d \mid n} \mu(d)\Lambda(n/d) = -\mu(n)\log n.$$
2. `moebius_mangoldt_weighted_sum`: Gewichtete bilineare Identität für beliebige
   Fensterkerne `W`:
   $$\sum_{n=1}^{N} \frac{\mu(n)\log n}{n} W\!\left(\frac{n}{X}\right) =
     -\sum_{n=1}^{N} \sum_{d \mid n} \frac{\mu(d)\Lambda(n/d)}{n} W\!\left(\frac{n}{X}\right).$$
3. `bilinear_mu_Lambda_eq_fourier`: Exakte Fourier-Darstellung der gemischten
   Möbius–Mangoldt-Korrelation auf dem Torus:
   $$\sum_{1 \le a,b \le H} \frac{\mu(a)\Lambda(b)}{ab} K\!\left(\frac{ab}{X}\right) =
     \frac{1}{2\pi\sqrt{X}} \int_{\mathbb{R}} \widehat{k}(t)\,e^{-it\log X}\,M_H(t)\,\Lambda_H(t)\,dt.$$
-/

noncomputable section
namespace RH.MoebiusMangoldt

open Complex MeasureTheory Filter Set
open scoped BigOperators
open RH.TorusMoebiusMellin

/-! ### 1. Exakte Faltungsidentität `μ * Λ = -μ · log` -/

private lemma sum_divisors_moebius_eq_ite (m : ℕ) :
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) = if m = 1 then 1 else 0 := by
  have h := ArithmeticFunction.ext_iff.mp ArithmeticFunction.moebius_mul_coe_zeta m
  have h1 : ((ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) m) =
      ∑ d ∈ m.divisors, ArithmeticFunction.moebius d := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (f := fun d e =>
      ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)]
    refine Finset.sum_congr rfl fun d hd => ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp at hd
    · have hpos : m / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd))
        (Nat.pos_of_mem_divisors hd)).ne'
      simp [ArithmeticFunction.zeta_apply, hpos]
  have h2 : (1 : ArithmeticFunction ℤ) m = if m = 1 then 1 else 0 := by
    simp [ArithmeticFunction.one_apply]
  have hsum : (∑ d ∈ m.divisors, ArithmeticFunction.moebius d) = if m = 1 then 1 else 0 := by
    rw [← h1, h, h2]
  have hcast : (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) =
      ((∑ d ∈ m.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) := by
    push_cast; rfl
  rw [hcast, hsum]
  split_ifs <;> simp

private lemma divisor_double_sum_swap (n : ℕ) (hn : 1 ≤ n) (g : ℕ → ℕ → ℝ) :
    (∑ d ∈ n.divisors, ∑ c ∈ (n / d).divisors, g d c) =
      ∑ c ∈ n.divisors, ∑ d ∈ (n / c).divisors, g d c := by
  have hL : (∑ d ∈ n.divisors, ∑ c ∈ (n / d).divisors, g d c) =
      ∑ p ∈ n.divisors.sigma (fun d => (n / d).divisors), g p.1 p.2 := by
    rw [Finset.sum_sigma']
  have hR : (∑ c ∈ n.divisors, ∑ d ∈ (n / c).divisors, g d c) =
      ∑ p ∈ n.divisors.sigma (fun c => (n / c).divisors), g p.2 p.1 := by
    rw [Finset.sum_sigma']
  rw [hL, hR]
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨d, c⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
    have hmul : d * c ∣ n := (Nat.dvd_div_iff_mul_dvd hp.1.1).mp hp.2.1
    have hc_dvd : c ∣ n := dvd_trans (dvd_mul_left c d) hmul
    have hmul' : c * d ∣ n := by rw [mul_comm]; exact hmul
    exact ⟨⟨hc_dvd, by omega⟩, ⟨(Nat.dvd_div_iff_mul_dvd hc_dvd).mpr hmul',
      (Nat.div_pos (Nat.le_of_dvd hn hc_dvd) (Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hc_dvd, by omega⟩))).ne'⟩⟩
  · rintro ⟨d₁, c₁⟩ _ ⟨d₂, c₂⟩ _ h
    cases h; rfl
  · rintro ⟨c, d⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    have hmul : c * d ∣ n := (Nat.dvd_div_iff_mul_dvd hp.1.1).mp hp.2.1
    have hmul' : d * c ∣ n := by rw [mul_comm]; exact hmul
    have hd_dvd : d ∣ n := dvd_trans (dvd_mul_right d c) hmul'
    refine ⟨⟨d, c⟩, Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩,
      Nat.mem_divisors.mpr ⟨(Nat.dvd_div_iff_mul_dvd hd_dvd).mpr hmul',
        (Nat.div_pos (Nat.le_of_dvd hn hd_dvd) (Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr ⟨hd_dvd, by omega⟩))).ne'⟩⟩, rfl⟩
  · rintro ⟨d, c⟩ _; rfl

private lemma sum_moebius_mul_log_divisors {n : ℕ} (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (n / d : ℝ)) =
      ArithmeticFunction.vonMangoldt n := by
  have h1 : ∀ d ∈ n.divisors,
      (ArithmeticFunction.moebius d : ℝ) * Real.log (n / d : ℝ) =
        ∑ c ∈ (n / d).divisors, (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt c := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
    have hlog : Real.log ((n : ℝ) / d) = Real.log ((n / d : ℕ) : ℝ) := by
      congr 1
      rw [Nat.cast_div hd_dvd (Nat.cast_ne_zero.mpr hd_pos.ne')]
    rw [hlog, ← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum]
  rw [Finset.sum_congr rfl h1, divisor_double_sum_swap n hn]
  have hinner : ∀ c ∈ n.divisors,
      (∑ d ∈ (n / c).divisors, (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt c) =
        if c = n then ArithmeticFunction.vonMangoldt n else 0 := by
    intro c hc
    rw [← Finset.sum_mul, sum_divisors_moebius_eq_ite (n / c)]
    have hc_dvd : c ∣ n := Nat.dvd_of_mem_divisors hc
    have hc_pos : 0 < c := Nat.pos_of_mem_divisors hc
    have hiff : n / c = 1 ↔ c = n := by
      constructor
      · intro h
        have := congr_arg (· * c) h
        rw [Nat.div_mul_cancel hc_dvd, one_mul] at this
        exact this.symm
      · intro h; subst h; exact Nat.div_self hc_pos
    simp only [hiff]
    split_ifs with h
    · subst h; ring
    · simp
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp [Nat.mem_divisors.mpr ⟨dvd_refl n, by omega⟩]

/-- Exakte Faltungsidentität `1 * (-μ · log) = Λ` für alle `n : ℕ`. -/
theorem sum_neg_moebius_mul_log_divisors (n : ℕ) :
    (∑ d ∈ n.divisors, -(ArithmeticFunction.moebius d : ℝ) * Real.log d) =
      ArithmeticFunction.vonMangoldt n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · by_cases hn1 : n = 1
    · subst hn1; simp
    · have hsum_mu : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) = 0 := by
        rw [sum_divisors_moebius_eq_ite n]
        simp [hn1]
      have hlog : ∀ d ∈ n.divisors,
          -(ArithmeticFunction.moebius d : ℝ) * Real.log d =
            (ArithmeticFunction.moebius d : ℝ) * Real.log (n / d : ℝ) -
              (ArithmeticFunction.moebius d : ℝ) * Real.log n := by
        intro d hd
        have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd)
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
        rw [Real.log_div hn_pos.ne' hd_pos.ne']
        ring
      rw [Finset.sum_congr rfl hlog, Finset.sum_sub_distrib, sum_moebius_mul_log_divisors hn,
        ← Finset.sum_mul, hsum_mu, zero_mul, sub_zero]

/-- **Exakte Möbius–Mangoldt-Faltungsidentität:**
Für alle `n : ℕ` gilt `(μ * Λ)(n) = -μ(n) log n`. -/
theorem moebius_convolve_vonMangoldt (n : ℕ) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (n / d)) =
      -(ArithmeticFunction.moebius n : ℝ) * Real.log n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)
      (f := fun k => -(ArithmeticFunction.moebius k : ℝ) * Real.log k)
      (g := fun m => ArithmeticFunction.vonMangoldt m)
    have h' := h.mp (fun k _ => by simpa using sum_neg_moebius_mul_log_divisors k) n hn
    rw [Nat.sum_divisorsAntidiagonal (f := fun d e =>
      (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt e)] at h'
    exact h'

/-! ### 2. Gewichtete Möbius–Mangoldt-Korrelation & Torus–Fourier-Brücke -/

/-- Gewichtete Identität:
`∑_{1 ≤ n ≤ N} (μ(n) log n / n) W(n/X) = - ∑_{1 ≤ n ≤ N} ∑_{d | n} (μ(d) Λ(n/d) / n) W(n/X)`. -/
theorem moebius_mangoldt_weighted_sum (N : ℕ) (X : ℝ) (W : ℝ → ℂ) :
    (∑ n ∈ Finset.Icc 1 N,
      ((ArithmeticFunction.moebius n : ℂ) * (Real.log n : ℂ) / (n : ℂ)) * W ((n : ℝ) / X)) =
    -(∑ n ∈ Finset.Icc 1 N, ∑ d ∈ n.divisors,
      ((ArithmeticFunction.moebius d : ℂ) * (ArithmeticFunction.vonMangoldt (n / d) : ℂ) / (n : ℂ)) *
        W ((n : ℝ) / X)) := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hconv : ((∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.vonMangoldt (n / d)) : ℂ) =
      (-(ArithmeticFunction.moebius n : ℝ) * Real.log n : ℂ) := by
    exact_mod_cast moebius_convolve_vonMangoldt n
  rw [← Finset.sum_mul, ← Finset.sum_div]
  have hsum_cast : (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ) * (ArithmeticFunction.vonMangoldt (n / d) : ℂ)) =
      -((ArithmeticFunction.moebius n : ℂ) * (Real.log n : ℂ)) := by
    simpa [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg] using hconv
  rw [hsum_cast]
  ring

/-- Kritisches von-Mangoldt-Phasenpolynom `Λ_H(t) = ∑_{1 ≤ b ≤ H} (Λ(b)/√b) e^{it log b}`. -/
def Lambda_poly (H : ℕ) (t : ℝ) : ℂ :=
  ∑ b ∈ Finset.Icc 1 H,
    ((ArithmeticFunction.vonMangoldt b : ℂ) / (Real.sqrt b : ℂ)) *
      Complex.exp (Complex.I * t * Real.log b)

private lemma kernel_ab_div_X_mu_Lambda {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {X : ℝ} (hX : 0 < X)
    (k khat : ℝ → ℂ)
    (hinv : ∀ v : ℝ, k v = (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, khat t * Complex.exp (Complex.I * t * v)) :
    let K : ℝ → ℂ := fun y => (Real.sqrt y : ℂ) * k (Real.log y)
    ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.vonMangoldt b : ℂ) / ((a : ℂ) * (b : ℂ))) *
      K ((a * b : ℝ) / X) =
    (1 / (2 * Real.pi * Real.sqrt X : ℂ)) *
      ∫ t : ℝ, khat t * Complex.exp (-Complex.I * t * Real.log X) *
        (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
        (((ArithmeticFunction.vonMangoldt b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b)) := by
  intro K
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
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
    rw [Real.log_div (mul_ne_zero ha_pos.ne' hb_pos.ne') hX.ne', Real.log_mul ha_pos.ne' hb_pos.ne']
  have hleft :
      ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.vonMangoldt b : ℂ) / ((a : ℂ) * (b : ℂ))) *
        K ((a * b : ℝ) / X) =
      (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) *
          ((ArithmeticFunction.vonMangoldt b : ℂ) / (Real.sqrt b : ℂ)) / (Real.sqrt X : ℂ)) *
        k (Real.log a + Real.log b - Real.log X) := by
    dsimp [K]
    rw [hsqrt, hlog]
    push_cast
    rw [← ha_sq, ← hb_sq]
    field_simp [ha_ne, hb_ne, hX_ne]
  rw [hleft, hinv (Real.log a + Real.log b - Real.log X)]
  have hexp_eq : ∀ t : ℝ,
      khat t * Complex.exp (Complex.I * t * ((Real.log a + Real.log b - Real.log X : ℝ) : ℂ)) =
        khat t * Complex.exp (-Complex.I * t * Real.log X) *
          Complex.exp (Complex.I * t * Real.log a) * Complex.exp (Complex.I * t * Real.log b) := by
    intro t
    have h1 : Complex.exp (Complex.I * t * ((Real.log a + Real.log b - Real.log X : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * t * Real.log X) *
          Complex.exp (Complex.I * t * Real.log a) * Complex.exp (Complex.I * t * Real.log b) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [h1]; ring
  have hconst :
      (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) *
          ((ArithmeticFunction.vonMangoldt b : ℂ) / (Real.sqrt b : ℂ)) / (Real.sqrt X : ℂ)) *
        (1 / (2 * Real.pi : ℂ)) =
      (1 / (2 * Real.pi * Real.sqrt X : ℂ)) *
        (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) *
          ((ArithmeticFunction.vonMangoldt b : ℂ) / (Real.sqrt b : ℂ))) := by
    field_simp [ha_ne, hb_ne, hX_ne, hpi_ne]
  rw [← mul_assoc, hconst, mul_assoc]
  congr 1
  rw [← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  rw [hexp_eq t]
  ring

private lemma integrable_khat_phase_ml {khat : ℝ → ℂ} (hkhat : Integrable khat)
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

/-- **Torus–Möbius–Mangoldt-Fourier-Identität:**
Für zulässige logarithmische Kerne `K(y) = √y k(log y)` gilt exakt
`∑_{1 ≤ a,b ≤ H} (μ(a)Λ(b)/(ab)) K(ab/X) = (1/(2π√X)) ∫ khat(t) e^{-it log X} M_H(t) Λ_H(t) dt`. -/
theorem bilinear_mu_Lambda_eq_fourier (H : ℕ) {X : ℝ} (hX : 0 < X)
    (k khat : ℝ → ℂ) (hkhat : Integrable khat)
    (hinv : ∀ v : ℝ, k v = (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, khat t * Complex.exp (Complex.I * t * v)) :
    let K : ℝ → ℂ := fun y => (Real.sqrt y : ℂ) * k (Real.log y)
    (∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
      ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.vonMangoldt b : ℂ) / ((a : ℂ) * (b : ℂ))) *
        K ((a * b : ℝ) / X)) =
    (1 / (2 * Real.pi * Real.sqrt X : ℂ)) *
      ∫ t : ℝ, khat t * Complex.exp (-Complex.I * t * Real.log X) * M_poly H t * Lambda_poly H t := by
  intro K
  have hterm : ∀ a ∈ Finset.Icc 1 H, ∀ b ∈ Finset.Icc 1 H,
      ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.vonMangoldt b : ℂ) / ((a : ℂ) * (b : ℂ))) *
        K ((a * b : ℝ) / X) =
      (1 / (2 * Real.pi * Real.sqrt X : ℂ)) *
        ∫ t : ℝ, khat t * Complex.exp (-Complex.I * t * Real.log X) *
          (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
          (((ArithmeticFunction.vonMangoldt b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b)) :=
    fun a ha b hb =>
      kernel_ab_div_X_mu_Lambda (Finset.mem_Icc.mp ha).1 (Finset.mem_Icc.mp hb).1 hX k khat hinv
  have hsum_congr :
      (∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
        ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.vonMangoldt b : ℂ) / ((a : ℂ) * (b : ℂ))) *
          K ((a * b : ℝ) / X)) =
      (1 / (2 * Real.pi * Real.sqrt X : ℂ)) *
        ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
          ∫ t : ℝ, khat t * Complex.exp (-Complex.I * t * Real.log X) *
            (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
            (((ArithmeticFunction.vonMangoldt b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b)) := by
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
          (((ArithmeticFunction.vonMangoldt b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b))) := by
    intro a _ b _
    let c : ℂ := ((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) *
      ((ArithmeticFunction.vonMangoldt b : ℂ) / (Real.sqrt b : ℂ))
    have h := integrable_khat_phase_ml hkhat c (Real.log a + Real.log b - Real.log X)
    refine h.congr (Filter.Eventually.of_forall fun t => ?_)
    have hexp : Complex.exp (Complex.I * ((Real.log a + Real.log b - Real.log X : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp (-Complex.I * t * Real.log X) *
          Complex.exp (Complex.I * t * Real.log a) * Complex.exp (Complex.I * t * Real.log b) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    dsimp [c]
    rw [hexp]
    ring
  have hswap1 : ∀ a ∈ Finset.Icc 1 H,
      (∑ b ∈ Finset.Icc 1 H,
        ∫ t : ℝ, khat t * Complex.exp (-Complex.I * t * Real.log X) *
          (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
          (((ArithmeticFunction.vonMangoldt b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b))) =
      ∫ t : ℝ, ∑ b ∈ Finset.Icc 1 H,
        khat t * Complex.exp (-Complex.I * t * Real.log X) *
          (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
          (((ArithmeticFunction.vonMangoldt b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b)) := by
    intro a ha
    exact (MeasureTheory.integral_finsetSum _ (fun b hb => hint a ha b hb)).symm
  rw [Finset.sum_congr rfl hswap1]
  have hint_a : ∀ a ∈ Finset.Icc 1 H,
      Integrable (fun t : ℝ => ∑ b ∈ Finset.Icc 1 H,
        khat t * Complex.exp (-Complex.I * t * Real.log X) *
          (((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ)) * Complex.exp (Complex.I * t * Real.log a)) *
          (((ArithmeticFunction.vonMangoldt b : ℂ) / (Real.sqrt b : ℂ)) * Complex.exp (Complex.I * t * Real.log b))) := by
    intro a ha
    exact integrable_finsetSum _ (fun b hb => hint a ha b hb)
  rw [← MeasureTheory.integral_finsetSum _ hint_a]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  dsimp only
  unfold M_poly Lambda_poly
  conv_rhs =>
    lhs
    rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]

end RH.MoebiusMangoldt

#print axioms RH.MoebiusMangoldt.sum_neg_moebius_mul_log_divisors
#print axioms RH.MoebiusMangoldt.moebius_convolve_vonMangoldt
#print axioms RH.MoebiusMangoldt.moebius_mangoldt_weighted_sum
#print axioms RH.MoebiusMangoldt.bilinear_mu_Lambda_eq_fourier
