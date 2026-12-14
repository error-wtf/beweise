import Mathlib
import TorusMoebiusMellin
import DirectedCorrelationAndTorus
import NearFrequencyAndEulerGap

/-!
# RH Phase III — Parametrisierter signierter Nahfrequenz-Producer (P6)

Dieses Modul formalisiert die Phase-III-Architektur gemäß P5/P6:
1. **Endliche Randbedingungen der Faltungskoeffizienten `c_H(n)`:**
   `c_H H n = ∑_{1 ≤ a, b ≤ H, a * b = n} μ(a) * μ(b)` mit exakter Trunkierung
   für `n > H^2`, `c_H H 1 = 1` (`1 ≤ H`) und `c_H H p = -2` für `p ≤ H` prim
   sowie `c_H H p = 0` für `p > H` prim.
2. **Vorzeichenkonvention `-B = S = I` (P5):**
   `S_signed H X K = ∑_{1 ≤ a, b ≤ H} (μ(a)μ(b)/(ab)) K(ab/X) = ∑_{1 ≤ n ≤ H^2} (c_H(n)/n) K(n/X)`
   und `B_signed H X K = - S_signed H X K`.
3. **Einzelfrequenzen `log(ab/X)` vs. paarweise Frequenzabstände `log(a/b)`:**
   Exakte Trennung der Phasen `exp(i t log(ab/X))` im gerichteten Integral
   `I(H, X, khat)` von den paarweisen Abständen `exp(i t log(a/b))` des zweiten
   Moments `‖M_H(t)‖^2`, samt explizitem Gegenbeispiel für `H = 2` gegen
   unbesehene Ersetzung von `M_H(t)^2` durch `‖M_H(t)‖^2`.
4. **Vollständig parametrisierter Phase-III-Producer (`SignedPhaseIIIProducerTarget`):**
   Mit expliziten Parametern `(H, X, R, K, k, khat, ε)` und der bewiesenen
   Brücke zur einseitigen Fourier-Schranke für `-B = S = I`.
-/

noncomputable section
namespace RH.SignedNearFrequencyProducer

open Complex MeasureTheory Filter Set
open scoped BigOperators
open RH.TorusMoebiusMellin

/-! ### 1. Abgeschnittene Möbius-Faltungskoeffizienten `c_H(n)` mit endlichem Rand -/

/-- Abgeschnittener Möbius-Faltungskoeffizient `c_H(n) = ∑_{1 ≤ a, b ≤ H, a*b = n} μ(a)μ(b)`. -/
def c_H (H n : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
    if a * b = n then ArithmeticFunction.moebius a * ArithmeticFunction.moebius b else 0

/-- Für `n > H^2` verschwindet `c_H H n` exakt (endliche Randbedingung). -/
theorem c_H_eq_zero_of_gt_sq {H n : ℕ} (hn : H ^ 2 < n) : c_H H n = 0 := by
  unfold c_H
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  have haH : a ≤ H := (Finset.mem_Icc.mp ha).2
  have hbH : b ≤ H := (Finset.mem_Icc.mp hb).2
  have hab : a * b ≤ H ^ 2 := by
    calc a * b ≤ H * H := Nat.mul_le_mul haH hbH
      _ = H ^ 2 := (sq H).symm
  have hne : a * b ≠ n := by omega
  simp [hne]

/-- Für `n = 0` verschwindet `c_H H 0`. -/
theorem c_H_zero (H : ℕ) : c_H H 0 = 0 := by
  unfold c_H
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
  have hne : a * b ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  simp [hne]

/-- Für `1 ≤ H` gilt `c_H H 1 = 1`. -/
theorem c_H_one {H : ℕ} (hH : 1 ≤ H) : c_H H 1 = 1 := by
  unfold c_H
  rw [Finset.sum_eq_single 1]
  · rw [Finset.sum_eq_single 1]
    · simp
    · intro b hb hb1
      simp [hb1]
    · intro h1; exact False.elim (h1 (Finset.mem_Icc.mpr ⟨le_rfl, hH⟩))
  · intro a ha ha1
    refine Finset.sum_eq_zero fun b hb => ?_
    have hne : a * b ≠ 1 := fun h => ha1 (Nat.eq_one_of_mul_eq_one_right h)
    simp [hne]
  · intro h1; exact False.elim (h1 (Finset.mem_Icc.mpr ⟨le_rfl, hH⟩))

/-- Für eine Primzahl `p ≤ H` gilt `c_H H p = -2` (exakte Randbedingung: beide Paare
`(1, p)` und `(p, 1)` liegen in `[1, H]^2`). -/
theorem c_H_prime_le {H p : ℕ} (hp : Nat.Prime p) (hpH : p ≤ H) : c_H H p = -2 := by
  unfold c_H
  have h1H : 1 ∈ Finset.Icc 1 H := Finset.mem_Icc.mpr ⟨le_rfl, hp.one_lt.le.trans hpH⟩
  have hp_mem : p ∈ Finset.Icc 1 H := Finset.mem_Icc.mpr ⟨hp.one_lt.le, hpH⟩
  have hp_ne1 : p ≠ 1 := hp.ne_one
  have hsum_a : ∀ a ∈ Finset.Icc 1 H, a ≠ 1 → a ≠ p →
      (∑ b ∈ Finset.Icc 1 H,
        if a * b = p then ArithmeticFunction.moebius a * ArithmeticFunction.moebius b else 0) = 0 := by
    intro a ha ha1 hap
    refine Finset.sum_eq_zero fun b hb => ?_
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
    have hne : a * b ≠ p := by
      intro hab
      have hdvd : a ∣ p := ⟨b, hab.symm⟩
      rcases hp.eq_one_or_self_of_dvd a hdvd with rfl | rfl
      · exact ha1 rfl
      · exact hap rfl
    simp [hne]
  rw [Finset.sum_eq_add 1 p hp_ne1.symm (fun a ha ⟨ha1, hap⟩ => hsum_a a ha ha1 hap)
    (fun h => False.elim (h h1H)) (fun h => False.elim (h hp_mem))]
  have h1 : (∑ b ∈ Finset.Icc 1 H,
      if 1 * b = p then ArithmeticFunction.moebius 1 * ArithmeticFunction.moebius b else 0) = -1 := by
    rw [Finset.sum_eq_single p]
    · simp [ArithmeticFunction.moebius_apply_prime hp]
    · intro b _ hbp; simp [hbp]
    · intro h; exact False.elim (h hp_mem)
  have h2 : (∑ b ∈ Finset.Icc 1 H,
      if p * b = p then ArithmeticFunction.moebius p * ArithmeticFunction.moebius b else 0) = -1 := by
    rw [Finset.sum_eq_single 1]
    · simp [ArithmeticFunction.moebius_apply_prime hp]
    · intro b hb hb1
      have : p * b ≠ p := by
        intro h
        have := mul_left_cancel₀ hp.ne_zero (by simpa using h : p * b = p * 1)
        exact hb1 this
      simp [this]
    · intro h; exact False.elim (h h1H)
  rw [h1, h2]
  ring

/-- Für eine Primzahl `p > H` gilt `c_H H p = 0`. -/
theorem c_H_prime_gt {H p : ℕ} (hp : Nat.Prime p) (hpH : H < p) : c_H H p = 0 := by
  unfold c_H
  refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
  have haH : a ≤ H := (Finset.mem_Icc.mp ha).2
  have hbH : b ≤ H := (Finset.mem_Icc.mp hb).2
  have hne : a * b ≠ p := by
    intro hab
    have hdvd : a ∣ p := ⟨b, hab.symm⟩
    rcases hp.eq_one_or_self_of_dvd a hdvd with rfl | rfl
    · simp only [one_mul] at hab; omega
    · omega
  simp [hne]

/-! ### 2. Vorzeichenkonvention `-B = S = I` und Reduktion auf `c_H(n)` -/

/-- Signierte bilineare Summe `S(H, X, K) = ∑_{1 ≤ a, b ≤ H} (μ(a)μ(b)/(ab)) K(ab/X)`. -/
def S_signed (H : ℕ) (X : ℝ) (K : ℝ → ℂ) : ℂ :=
  ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
    ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) /
      ((a : ℂ) * (b : ℂ))) * K ((a * b : ℝ) / X)

/-- Korrigierte Vorzeichenkonvention (P5): `B_signed = -S_signed`, also `-B = S = I`. -/
def B_signed (H : ℕ) (X : ℝ) (K : ℝ → ℂ) : ℂ := - S_signed H X K

/-- Fourier-Integral `I(H, X, khat)` im logarithmischen Koordinatensystem. -/
def I_fourier (H : ℕ) (X : ℝ) (khat : ℝ → ℂ) : ℂ :=
  (1 / (2 * Real.pi * Real.sqrt X : ℂ)) *
    ∫ t : ℝ, khat t * Complex.exp (-Complex.I * t * Real.log X) * (M_poly H t) ^ 2

/-- Exakte Identität `-B_signed = S_signed`. -/
theorem neg_B_signed_eq_S_signed (H : ℕ) (X : ℝ) (K : ℝ → ℂ) :
    -B_signed H X K = S_signed H X K := by
  simp [B_signed]

/-- Exakte Reduktion von `S_signed` auf die abgeschnittene Dirichlet-Faltung `c_H(n)`. -/
theorem S_signed_eq_c_H_sum (H : ℕ) (X : ℝ) (K : ℝ → ℂ) :
    S_signed H X K =
      ∑ n ∈ Finset.Icc 1 (H ^ 2),
        ((c_H H n : ℂ) / (n : ℂ)) * K ((n : ℝ) / X) := by
  unfold S_signed c_H
  have hswap :
      (∑ n ∈ Finset.Icc 1 (H ^ 2),
        ((∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
          if a * b = n then ArithmeticFunction.moebius a * ArithmeticFunction.moebius b else 0 : ℤ) : ℂ) /
          (n : ℂ) * K ((n : ℝ) / X)) =
      ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
        ∑ n ∈ Finset.Icc 1 (H ^ 2),
          if a * b = n then
            ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) /
              ((n : ℂ))) * K ((n : ℝ) / X)
          else 0 := by
    have h1 : ∀ n ∈ Finset.Icc 1 (H ^ 2),
        ((∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
          if a * b = n then ArithmeticFunction.moebius a * ArithmeticFunction.moebius b else 0 : ℤ) : ℂ) /
          (n : ℂ) * K ((n : ℝ) / X) =
        ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
          if a * b = n then
            ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) /
              ((n : ℂ))) * K ((n : ℝ) / X)
          else 0 := by
      intro n _
      push_cast
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp
    rw [Finset.sum_congr rfl h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
  have haH : a ≤ H := (Finset.mem_Icc.mp ha).2
  have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
  have hbH : b ≤ H := (Finset.mem_Icc.mp hb).2
  have hab_mem : a * b ∈ Finset.Icc 1 (H ^ 2) := by
    refine Finset.mem_Icc.mpr ⟨Nat.mul_pos ha1 hb1, ?_⟩
    calc a * b ≤ H * H := Nat.mul_le_mul haH hbH
      _ = H ^ 2 := (sq H).symm
  rw [Finset.sum_eq_single (a * b)]
  · simp [Nat.cast_mul]
  · intro n _ hne; simp [hne.symm]
  · intro h; exact False.elim (h hab_mem)

/-- Exakte Identität `-B_signed = S_signed = I_fourier` für zulässige logarithmische Kerne. -/
theorem neg_B_eq_S_eq_I (H : ℕ) {X : ℝ} (hX : 0 < X)
    (k khat : ℝ → ℂ) (hkhat : Integrable khat)
    (hinv : ∀ v : ℝ, k v = (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, khat t * Complex.exp (Complex.I * t * v)) :
    -(B_signed H X (fun y => (Real.sqrt y : ℂ) * k (Real.log y))) =
        S_signed H X (fun y => (Real.sqrt y : ℂ) * k (Real.log y)) ∧
      S_signed H X (fun y => (Real.sqrt y : ℂ) * k (Real.log y)) = I_fourier H X khat := by
  refine ⟨neg_B_signed_eq_S_signed H X _, ?_⟩
  unfold S_signed I_fourier
  exact bilinear_B_eq_fourier_M_sq H hX k khat hkhat hinv

/-! ### 3. Einzelfrequenzen `log(ab/X)` vs. paarweise Frequenzabstände `log(a/b)` -/

/-- Exakte Phasenzerlegung des gerichteten Integranden `exp(-it log X) M_H(t)^2`:
die auftretenden Frequenzen sind ausschließlich Einzelfrequenzen `log((a*b : ℝ)/X)`. -/
theorem directed_integrand_single_frequencies (H : ℕ) {X : ℝ} (hX : 0 < X) (t : ℝ) :
    Complex.exp (-Complex.I * t * Real.log X) * (M_poly H t) ^ 2 =
      ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
        ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) /
          (Real.sqrt (a * b : ℕ) : ℂ)) *
          Complex.exp (Complex.I * t * Real.log ((a * b : ℝ) / X)) := by
  unfold M_poly
  rw [sq, Finset.sum_mul]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (Finset.mem_Icc.mp hb).1
  have hlog : Real.log ((a * b : ℝ) / X) = Real.log a + Real.log b - Real.log X := by
    rw [Real.log_div (mul_ne_zero ha_pos.ne' hb_pos.ne') hX.ne',
      Real.log_mul ha_pos.ne' hb_pos.ne']
  have hsqrt : (Real.sqrt (a * b : ℕ) : ℂ) = (Real.sqrt a : ℂ) * (Real.sqrt b : ℂ) := by
    push_cast
    rw [Real.sqrt_mul ha_pos.le]
    push_cast; rfl
  rw [hlog, hsqrt]
  have hexp : Complex.exp (Complex.I * t * ((Real.log a + Real.log b - Real.log X : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * t * Real.log X) *
        Complex.exp (Complex.I * t * Real.log a) * Complex.exp (Complex.I * t * Real.log b) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring

/-- Resonanzbedingung: Einzelfrequenz `log((a*b)/X) = 0` genau dann, wenn `a*b = X`,
während die zweite-Moment-Differenzfrequenz `log(a/b) = 0` genau dann gilt, wenn `a = b`. -/
theorem single_freq_resonance_iff {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) {X : ℝ} (hX : 0 < X) :
    (Real.log ((a * b : ℝ) / X) = 0 ↔ (a * b : ℝ) = X) ∧
      (Real.log ((a : ℝ) / b) = 0 ↔ a = b) := by
  have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  constructor
  · rw [Real.log_eq_zero]
    have hpos : 0 < (a * b : ℝ) / X := div_pos (mul_pos ha_pos hb_pos) hX
    constructor
    · intro h
      rcases h with h1 | h2 | h3
      · linarith
      · exact (div_eq_one_iff_eq hX.ne').mp h2
      · linarith
    · intro h
      right; left
      exact (div_eq_one_iff_eq hX.ne').mpr h
  · rw [Real.log_eq_zero]
    have hpos : 0 < (a : ℝ) / b := div_pos ha_pos hb_pos
    constructor
    · intro h
      rcases h with h1 | h2 | h3
      · linarith
      · have : (a : ℝ) = (b : ℝ) := (div_eq_one_iff_eq hb_pos.ne').mp h2
        exact Nat.cast_injective this
      · linarith
    · intro h
      subst h
      right; left
      exact div_self ha_pos.ne'

/-- Explizites Gegenbeispiel (`H = 2`, `t = π / (2 log 2)`):
`Re(M_2(t)^2) = 1/2 ≠ 3/2 = ‖M_2(t)‖^2`.
Die gerichtete Phase von `M_H(t)^2` darf daher nicht ungeprüft durch `‖M_H(t)‖^2` ersetzt werden. -/
theorem M_poly_sq_ne_normSq_counterexample :
    let t := Real.pi / (2 * Real.log 2)
    (M_poly 2 t ^ 2).re = (1 / 2 : ℝ) ∧ ‖M_poly 2 t‖ ^ 2 = (3 / 2 : ℝ) := by
  intro t
  have hlog2_ne : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  have ht_mul : t * Real.log 2 = Real.pi / 2 := by
    dsimp [t]
    field_simp [hlog2_ne]
  have hM : M_poly 2 t = 1 - Complex.I / (Real.sqrt 2 : ℂ) := by
    unfold M_poly
    have h12 : Finset.Icc 1 2 = {1, 2} := by decide
    rw [h12, Finset.sum_pair (by decide)]
    have hmu1 : ArithmeticFunction.moebius 1 = 1 := by simp
    have hmu2 : ArithmeticFunction.moebius 2 = -1 :=
      ArithmeticFunction.moebius_apply_prime Nat.prime_two
    have hexp1 : Complex.exp (Complex.I * t * Real.log (1 : ℕ)) = 1 := by simp
    have hexp2 : Complex.exp (Complex.I * t * Real.log (2 : ℕ)) = Complex.I := by
      have harg : Complex.I * (t : ℂ) * (Real.log (2 : ℕ) : ℂ) =
          (((Real.pi / 2 : ℝ) : ℂ)) * Complex.I := by
        push_cast
        rw [mul_assoc, ← Complex.ofReal_mul, ht_mul]
        push_cast
        ring
      rw [harg, Complex.exp_mul_I]
      simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
    rw [hmu1, hmu2, hexp1, hexp2]
    norm_num
    ring
  rw [hM]
  have hsq2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  constructor
  · have hsq2c : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by exact_mod_cast hsq2
    have hpow : (1 - Complex.I / (Real.sqrt 2 : ℂ)) ^ 2 =
        1 - 2 * (Complex.I / (Real.sqrt 2 : ℂ)) - (1 / (Real.sqrt 2 : ℂ)) ^ 2 := by
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hpow]
    have hdiv : (1 / (Real.sqrt 2 : ℂ)) ^ 2 = (1 / 2 : ℂ) := by
      rw [div_pow, one_pow, hsq2c]
    rw [hdiv]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      zero_mul, sub_zero, Complex.div_ofReal_re, Complex.I_re, zero_div, mul_zero]
    norm_num
  · have hnormSq : ‖1 - Complex.I / (Real.sqrt 2 : ℂ)‖ ^ 2 =
        Complex.normSq (1 - Complex.I / (Real.sqrt 2 : ℂ)) := by
      rw [Complex.normSq_eq_norm_sq]
    rw [hnormSq]
    have h1 : (1 - Complex.I / (Real.sqrt 2 : ℂ)) =
        ((1 : ℝ) : ℂ) + ((-(1 / Real.sqrt 2) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, Complex.normSq_add_mul_I]
    rw [one_pow, neg_sq, div_pow, one_pow, hsq2]
    norm_num

/-! ### 4. Vollständig parametrisierter Phase-III-Producer (`SignedPhaseIIIProducerTarget`) -/

/-- Zulässiger logarithmischer Fourier-Kern `(K, k, khat)`. -/
structure AdmissibleLogKernel (K k khat : ℝ → ℂ) : Prop where
  integrable_khat : Integrable khat
  kernel_eq : ∀ y > 0, K y = (Real.sqrt y : ℂ) * k (Real.log y)
  fourier_inv : ∀ v : ℝ, k v = (1 / (2 * Real.pi : ℂ)) *
    ∫ t : ℝ, khat t * Complex.exp (Complex.I * t * v)

/-- Parametrisiertes Phase-III-Producer-Ziel mit expliziten Parametern `(H, X, R, K, k, khat, ε)`
und einseitiger Schranke in der Vorzeichenkonvention `-B = S = I`. -/
def SignedPhaseIIIProducerTarget (R ε : ℝ) (K k khat : ℝ → ℂ) : Prop :=
  0 < R ∧ 0 < ε ∧ AdmissibleLogKernel K k khat ∧
    ∃ C > 0, ∀ (H : ℕ) (X : ℝ), 1 ≤ X → (H : ℝ) ^ 2 ≤ R * X →
      (S_signed H X K).re ≤ C * X ^ (-(1 / 2 : ℝ) + ε)

/-- Bedingte Brücke: Aus `SignedPhaseIIIProducerTarget R ε K k khat` folgt unmittelbar
die einseitige Schranke für `-B_signed` und für das Fourier-Integral `(I_fourier H X khat).re`. -/
theorem signed_phaseIII_producer_implies_fourier_bound
    {R ε : ℝ} {K k khat : ℝ → ℂ}
    (hprod : SignedPhaseIIIProducerTarget R ε K k khat) :
    ∃ C > 0, ∀ (H : ℕ) (X : ℝ), 1 ≤ X → (H : ℝ) ^ 2 ≤ R * X →
      (-B_signed H X K).re ≤ C * X ^ (-(1 / 2 : ℝ) + ε) ∧
      (I_fourier H X khat).re ≤ C * X ^ (-(1 / 2 : ℝ) + ε) := by
  obtain ⟨_, _, hadm, C, hC, hbound⟩ := hprod
  refine ⟨C, hC, fun H X hX1 hHR => ?_⟩
  have hX : 0 < X := by linarith
  have hS := hbound H X hX1 hHR
  have heq := neg_B_eq_S_eq_I H hX k khat hadm.integrable_khat hadm.fourier_inv
  have hK_eq : S_signed H X K = S_signed H X (fun y => (Real.sqrt y : ℂ) * k (Real.log y)) := by
    unfold S_signed
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr (Finset.mem_Icc.mp hb).1
    have hy : 0 < (a * b : ℝ) / X := div_pos (mul_pos ha_pos hb_pos) hX
    rw [hadm.kernel_eq _ hy]
  refine ⟨?_, ?_⟩
  · rw [neg_B_signed_eq_S_signed]
    exact hS
  · rw [← heq.2, ← hK_eq]
    exact hS

end RH.SignedNearFrequencyProducer

#print axioms RH.SignedNearFrequencyProducer.c_H_eq_zero_of_gt_sq
#print axioms RH.SignedNearFrequencyProducer.c_H_one
#print axioms RH.SignedNearFrequencyProducer.c_H_prime_le
#print axioms RH.SignedNearFrequencyProducer.c_H_prime_gt
#print axioms RH.SignedNearFrequencyProducer.S_signed_eq_c_H_sum
#print axioms RH.SignedNearFrequencyProducer.neg_B_eq_S_eq_I
#print axioms RH.SignedNearFrequencyProducer.directed_integrand_single_frequencies
#print axioms RH.SignedNearFrequencyProducer.single_freq_resonance_iff
#print axioms RH.SignedNearFrequencyProducer.M_poly_sq_ne_normSq_counterexample
#print axioms RH.SignedNearFrequencyProducer.signed_phaseIII_producer_implies_fourier_bound
