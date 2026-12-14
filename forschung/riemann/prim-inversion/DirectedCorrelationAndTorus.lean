import Mathlib
import TorusMoebiusMellin
import LandauMellinBridge

/-!
Phase II — Directed vs. Undirected Correlation, Torus Haar Averages,
Truncated `c_H(n)` Grouping, Complex Volterra Split & Exponential Off-Axis Detector:

1. Direction reversal `t ↦ -t` and polarization (§6, §13):
   - `M_poly_neg_eq_star`: `star (M_poly H t) = M_poly H (-t)`
   - `M_poly_mul_neg_eq_normSq`: `M_poly H t * M_poly H (-t) = (‖M_poly H t‖ ^ 2 : ℂ)`
   - `M_poly_mul_neg_eq_quotient_sum`: quotient-frequency expansion `exp(i t log(a/b))`
   - `M_poly_sq_eq_product_sum`: product-frequency expansion `exp(i t log(ab))`
   - `normSq_sub_re_sq` & `normSq_add_re_sq`:
     `‖M_poly H t‖^2 - (M_poly H t ^ 2).re = 2 * (M_poly H t).im^2`
     `‖M_poly H t‖^2 + (M_poly H t ^ 2).re = 2 * (M_poly H t).re^2`
   - `M_poly_sq_even_part` & `M_poly_sq_odd_part`: symmetric / antisymmetric split under `t ↦ -t`.
2. Truncated product-convolution grouping `c_H(n)` (§10):
   - `cH_eq_mumu_of_le`: `cH H n = (μ ∗ μ) n` for `1 ≤ n ≤ H`
   - `cH_eq_zero_of_prime_cube_dvd`: `p^3 ∣ n → cH H n = 0` for all `H`
   - `M_poly_sq_eq_sum_cH`: `M_poly H t ^ 2 = ∑_{1 ≤ n ≤ H^2} (cH H n / √n) exp(i t log n)`.
3. Exact torus Haar orthogonality (§8):
   - `circle_phase_integral`: `(1/(2π)) ∫₀^{2π} exp(i k θ) dθ = 1_{k=0}` for `k : ℤ`
   - `torusAvg_sq_eq_one`: `∫_{T^d} P_H(θ)^2 dθ = 1` (`H ≥ 1`)
   - `torusAvg_normSq_eq`: `∫_{T^d} |P_H(θ)|^2 dθ = ∑_{1 ≤ n ≤ H} μ(n)^2 / n`.
4. Complex Volterra off-axis decomposition (§12):
   - `cos_complex_split`: `cos((η + iβ)x) = cos(ηx)cosh(βx) - i sin(ηx)sinh(βx)`
   - `volterra_off_axis_re_im`: exact real/imaginary integral split for real even kernels.
5. Closed-form exponential off-axis energy lower bound (§14):
   - `offAxisEnergy_off_axis_closed`: exact closed form for `2 ∫₀^U exp(2δu)(1 + cos(2γu)) du`
   - `offAxisEnergy_exp_lower`: exponential growth lower bound for `δ > 0, γ > 0`
     (contrasting with linear `8U + O(1/γ)` on-axis `δ = 0`).
-/

noncomputable section
namespace RH.DirectedCorrelationAndTorus

open Complex MeasureTheory Filter Set
open scoped BigOperators
open RH.TorusMoebiusMellin
open RH.LandauMellinBridge

/-! ### 1. Direction Reversal & Polarization (`M_H(t)^2` vs `|M_H(t)|^2`) -/

/-- Complex conjugation of `M_poly H t` equals direction reversal `M_poly H (-t)`. -/
theorem M_poly_neg_eq_star (H : ℕ) (t : ℝ) :
    star (M_poly H t) = M_poly H (-t) := by
  unfold M_poly
  rw [Complex.star_def, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [map_mul, map_div₀, Complex.conj_ofReal, map_intCast, ← Complex.exp_conj]
  congr 1
  rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
  push_cast
  ring

/-- `M_H(t) * M_H(-t) = ‖M_H(t)‖^2` (as complex numbers). -/
theorem M_poly_mul_neg_eq_normSq (H : ℕ) (t : ℝ) :
    M_poly H t * M_poly H (-t) = ((‖M_poly H t‖ ^ 2 : ℝ) : ℂ) := by
  rw [← M_poly_neg_eq_star, Complex.star_def, Complex.mul_conj']
  norm_cast

/-- Quotient-frequency expansion of `M_H(t) * M_H(-t)` over `1 ≤ a, b ≤ H`. -/
theorem M_poly_mul_neg_eq_quotient_sum (H : ℕ) (t : ℝ) :
    M_poly H t * M_poly H (-t) =
      ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
        (((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ)) /
          ((Real.sqrt a : ℂ) * (Real.sqrt b : ℂ))) *
          Complex.exp (Complex.I * t * (Real.log a - Real.log b)) := by
  unfold M_poly
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hexp : Complex.exp (Complex.I * (t : ℂ) * (Real.log a : ℂ)) *
      Complex.exp (Complex.I * ((-t : ℝ) : ℂ) * (Real.log b : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ) * ((Real.log a : ℂ) - (Real.log b : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    ((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ) * Complex.exp (Complex.I * t * Real.log a)) *
        ((ArithmeticFunction.moebius b : ℂ) / (Real.sqrt b : ℂ) * Complex.exp (Complex.I * (-t : ℝ) * Real.log b))
      = (((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ)) /
          ((Real.sqrt a : ℂ) * (Real.sqrt b : ℂ))) *
          (Complex.exp (Complex.I * t * Real.log a) * Complex.exp (Complex.I * (-t : ℝ) * Real.log b)) := by
        ring
    _ = _ := by rw [hexp]

/-- Product-frequency expansion of `M_H(t)^2` over `1 ≤ a, b ≤ H`. -/
theorem M_poly_sq_eq_product_sum (H : ℕ) (t : ℝ) :
    M_poly H t ^ 2 =
      ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
        (((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ)) /
          ((Real.sqrt a : ℂ) * (Real.sqrt b : ℂ))) *
          Complex.exp (Complex.I * t * (Real.log a + Real.log b)) := by
  rw [sq]
  unfold M_poly
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hexp : Complex.exp (Complex.I * (t : ℂ) * (Real.log a : ℂ)) *
      Complex.exp (Complex.I * (t : ℂ) * (Real.log b : ℂ)) =
      Complex.exp (Complex.I * (t : ℂ) * ((Real.log a : ℂ) + (Real.log b : ℂ))) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    ((ArithmeticFunction.moebius a : ℂ) / (Real.sqrt a : ℂ) * Complex.exp (Complex.I * t * Real.log a)) *
        ((ArithmeticFunction.moebius b : ℂ) / (Real.sqrt b : ℂ) * Complex.exp (Complex.I * t * Real.log b))
      = (((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ)) /
          ((Real.sqrt a : ℂ) * (Real.sqrt b : ℂ))) *
          (Complex.exp (Complex.I * t * Real.log a) * Complex.exp (Complex.I * t * Real.log b)) := by
        ring
    _ = _ := by rw [hexp]

/-- Exact polarization identity: `‖M_H(t)‖^2 - Re(M_H(t)^2) = 2 * Im(M_H(t))^2`. -/
theorem normSq_sub_re_sq (H : ℕ) (t : ℝ) :
    ‖M_poly H t‖ ^ 2 - (M_poly H t ^ 2).re = 2 * (M_poly H t).im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, Complex.mul_re]
  ring

/-- Exact polarization identity: `‖M_H(t)‖^2 + Re(M_H(t)^2) = 2 * Re(M_H(t))^2`. -/
theorem normSq_add_re_sq (H : ℕ) (t : ℝ) :
    ‖M_poly H t‖ ^ 2 + (M_poly H t ^ 2).re = 2 * (M_poly H t).re ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, Complex.mul_re]
  ring

/-- Symmetric part of `M_H(t)^2` under direction reversal `t ↦ -t`. -/
theorem M_poly_sq_even_part (H : ℕ) (t : ℝ) :
    M_poly H t ^ 2 + M_poly H (-t) ^ 2 = 2 * ((M_poly H t ^ 2).re : ℂ) := by
  rw [← M_poly_neg_eq_star, ← star_pow, Complex.star_def, Complex.add_conj]
  push_cast; ring

/-- Antisymmetric part of `M_H(t)^2` under direction reversal `t ↦ -t`. -/
theorem M_poly_sq_odd_part (H : ℕ) (t : ℝ) :
    M_poly H t ^ 2 - M_poly H (-t) ^ 2 = 2 * ((M_poly H t ^ 2).im : ℂ) * Complex.I := by
  rw [← M_poly_neg_eq_star, ← star_pow, Complex.star_def, Complex.sub_conj]
  push_cast; ring

/-! ### 2. Exact Truncated Product-Convolution Grouping `c_H(n)` (§10) -/

/-- Truncated bilinear Möbius coefficient `c_H(n) = ∑_{ab = n, 1 ≤ a, b ≤ H} μ(a)μ(b)`. -/
def cH (H n : ℕ) : ℤ :=
  ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
    if a * b = n then ArithmeticFunction.moebius a * ArithmeticFunction.moebius b else 0

/-- Below the cutoff (`1 ≤ n ≤ H`), `c_H(n)` coincides with the untruncated Dirichlet convolution `(μ ∗ μ)(n)`. -/
theorem cH_eq_mumu_of_le {H n : ℕ} (hn1 : 1 ≤ n) (hnH : n ≤ H) :
    cH H n = (ArithmeticFunction.moebius * ArithmeticFunction.moebius) n := by
  unfold cH
  rw [ArithmeticFunction.mul_apply, ← Finset.sum_product', ← Finset.sum_filter]
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext x
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Nat.mem_divisorsAntidiagonal]
  constructor
  · rintro ⟨⟨_, _⟩, hmul⟩
    exact ⟨hmul, by omega⟩
  · rintro ⟨hmul, _⟩
    have hne : x.1 * x.2 ≠ 0 := hmul ▸ (by omega : n ≠ 0)
    have hx1_pos : 0 < x.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul hne)
    have hx2_pos : 0 < x.2 := Nat.pos_of_ne_zero (right_ne_zero_of_mul hne)
    have hx1_le : x.1 ≤ n := Nat.le_of_dvd (by omega) ⟨x.2, hmul.symm⟩
    have hx2_le : x.2 ≤ n := Nat.le_of_dvd (by omega) ⟨x.1, by rw [mul_comm]; exact hmul.symm⟩
    exact ⟨⟨⟨hx1_pos, hx1_le.trans hnH⟩, ⟨hx2_pos, hx2_le.trans hnH⟩⟩, hmul⟩

/-- Even with finite cutoff `H`, `p^3 ∣ n` forces `c_H(n) = 0`. -/
theorem cH_eq_zero_of_prime_cube_dvd {H n p : ℕ} (hp : Nat.Prime p) (hdvd : p ^ 3 ∣ n) :
    cH H n = 0 := by
  unfold cH
  refine Finset.sum_eq_zero fun a ha_mem => Finset.sum_eq_zero fun b hb_mem => ?_
  rw [Finset.mem_Icc] at ha_mem hb_mem
  split_ifs with hab
  · subst hab
    by_cases ha : p ^ 2 ∣ a
    · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree
        (fun hsq => hp.not_isUnit (hsq p (by simpa [sq] using ha)))]
    · by_cases hb : p ^ 2 ∣ b
      · simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree
          (fun hsq => hp.not_isUnit (hsq p (by simpa [sq] using hb)))]
      · exfalso
        have ha_nz : a ≠ 0 := by omega
        have hb_nz : b ≠ 0 := by omega
        have hab_nz : a * b ≠ 0 := mul_ne_zero ha_nz hb_nz
        have hpa : a.factorization p ≤ 1 := by
          by_contra hgt
          push Not at hgt
          exact ha ((hp.pow_dvd_iff_le_factorization ha_nz).mpr hgt)
        have hpb : b.factorization p ≤ 1 := by
          by_contra hgt
          push Not at hgt
          exact hb ((hp.pow_dvd_iff_le_factorization hb_nz).mpr hgt)
        have hle : (a * b).factorization p ≤ 2 := by
          rw [Nat.factorization_mul ha_nz hb_nz, Finsupp.add_apply]
          omega
        have hge : 3 ≤ (a * b).factorization p :=
          (hp.pow_dvd_iff_le_factorization hab_nz).mp hdvd
        omega
  · rfl

/-- Exact grouping of `M_H(t)^2` by `n = ab` using `c_H(n)`. -/
theorem M_poly_sq_eq_sum_cH (H : ℕ) (t : ℝ) :
    M_poly H t ^ 2 =
      ∑ n ∈ Finset.Icc 1 (H * H),
        ((cH H n : ℂ) / (Real.sqrt n : ℂ)) * Complex.exp (Complex.I * t * Real.log n) := by
  rw [M_poly_sq_eq_product_sum]
  have hterm : ∀ a ∈ Finset.Icc 1 H, ∀ b ∈ Finset.Icc 1 H,
      (((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ)) /
        ((Real.sqrt a : ℂ) * (Real.sqrt b : ℂ))) *
        Complex.exp (Complex.I * t * (Real.log a + Real.log b)) =
      ∑ n ∈ Finset.Icc 1 (H * H),
        (if a * b = n then
          (((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ)) /
            (Real.sqrt n : ℂ)) * Complex.exp (Complex.I * t * Real.log n)
        else 0) := by
    intro a ha b hb
    rw [Finset.mem_Icc] at ha hb
    have hab_mem : a * b ∈ Finset.Icc 1 (H * H) :=
      Finset.mem_Icc.mpr ⟨Nat.mul_pos ha.1 hb.1, Nat.mul_le_mul ha.2 hb.2⟩
    simp_rw [@eq_comm _ (a * b)]
    rw [Finset.sum_ite_eq' (Finset.Icc 1 (H * H)) (a * b)]
    simp only [hab_mem, ↓reduceIte]
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha.1
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb.1
    have hsqrt : (Real.sqrt (a * b : ℕ) : ℂ) = (Real.sqrt a : ℂ) * (Real.sqrt b : ℂ) := by
      push_cast
      rw [Real.sqrt_mul ha_pos.le]
      push_cast; rfl
    have hlog : Real.log (a * b : ℕ) = Real.log a + Real.log b := by
      push_cast
      exact Real.log_mul ha_pos.ne' hb_pos.ne'
    rw [hsqrt, hlog]
    push_cast; rfl
  calc
    ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
        (((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ)) /
          ((Real.sqrt a : ℂ) * (Real.sqrt b : ℂ))) *
          Complex.exp (Complex.I * t * (Real.log a + Real.log b))
      = ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H, ∑ n ∈ Finset.Icc 1 (H * H),
          (if a * b = n then
            (((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ)) /
              (Real.sqrt n : ℂ)) * Complex.exp (Complex.I * t * Real.log n)
          else 0) :=
        Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hterm a ha b hb
    _ = ∑ n ∈ Finset.Icc 1 (H * H), ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
          (if a * b = n then
            (((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ)) /
              (Real.sqrt n : ℂ)) * Complex.exp (Complex.I * t * Real.log n)
          else 0) := by
        simp_rw [Finset.sum_comm (s := Finset.Icc 1 H) (t := Finset.Icc 1 (H * H))]
    _ = ∑ n ∈ Finset.Icc 1 (H * H),
          ((cH H n : ℂ) / (Real.sqrt n : ℂ)) * Complex.exp (Complex.I * t * Real.log n) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        simp only [cH, Int.cast_sum, Int.cast_mul, Int.cast_ite, Int.cast_zero,
          Finset.sum_div, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        split_ifs <;> simp

/-! ### 3. Exact Torus Haar Orthogonality (`∫ P_H^2 = 1` vs `∫ |P_H|^2 = ∑ μ(n)^2 / n`) (§8) -/

/-- Normalized 1D Fourier orthogonality on `[0, 2π]`: `(1/(2π)) ∫₀^{2π} exp(i k θ) dθ = 1_{k=0}`. -/
theorem circle_phase_integral (k : ℤ) :
    (1 / (2 * Real.pi : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, sub_zero, mul_one, ↓reduceIte]
    push_cast
    field_simp [Real.pi_ne_zero]
  · simp only [hk, ↓reduceIte]
    have hne : Complex.I * (k : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hint := integral_exp_mul_complex hne (a := (0 : ℝ)) (b := 2 * Real.pi)
    have h2pi : Complex.exp (Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have harg : Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          ↑k * (2 * ↑Real.pi * Complex.I) := by push_cast; ring
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    have h0 : Complex.exp (Complex.I * (k : ℂ) * ((0 : ℝ) : ℂ)) = 1 := by simp
    push_cast at h2pi
    have hzero : ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) = 0 := by
      simpa [h2pi, h0] using hint
    rw [hzero, mul_zero]

/-- Iterated normalized Haar average over a finite list of prime-angle coordinates `ps`. -/
def torusAvg : List ℕ → ((ℕ → ℝ) → ℂ) → ℂ
  | [], f => f (fun _ => 0)
  | p :: ps, f =>
      (1 / (2 * Real.pi : ℂ)) *
        ∫ θp in (0 : ℝ)..(2 * Real.pi), torusAvg ps (fun θ => f (Function.update θ p θp))

/-- Torus phase polynomial `P_H(θ) = ∑_{1 ≤ n ≤ H} (μ(n)/√n) ∏_{p ∈ n.primeFactors} exp(i * v_p(n) * θ_p)`. -/
def evalTorus (H : ℕ) (θ : ℕ → ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 H,
    ((ArithmeticFunction.moebius n : ℂ) / (Real.sqrt n : ℂ)) *
      ∏ p ∈ n.primeFactors, Complex.exp (Complex.I * (n.factorization p : ℂ) * (θ p : ℂ))

private def torusMonom (c : ℂ) (k : ℕ → ℤ) (F : Finset ℕ) (θ : ℕ → ℝ) : ℂ :=
  c * ∏ q ∈ F, Complex.exp (Complex.I * (k q : ℂ) * (θ q : ℂ))

private lemma torusMonom_update_eq (c : ℂ) (k : ℕ → ℤ) (F : Finset ℕ) (p : ℕ) (θp : ℝ)
    (θ : ℕ → ℝ) :
    torusMonom c k F (Function.update θ p θp) =
      torusMonom (c * (if p ∈ F then Complex.exp (Complex.I * (k p : ℂ) * (θp : ℂ)) else 1))
        k (F.erase p) θ := by
  unfold torusMonom
  by_cases hp : p ∈ F
  · simp only [hp, ↓reduceIte]
    rw [← Finset.mul_prod_erase F _ hp, Function.update_self]
    have hprod : ∏ q ∈ F.erase p, Complex.exp (Complex.I * (k q : ℂ) * (Function.update θ p θp q : ℂ)) =
        ∏ q ∈ F.erase p, Complex.exp (Complex.I * (k q : ℂ) * (θ q : ℂ)) := by
      refine Finset.prod_congr rfl fun q hq => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
    rw [hprod]
    ring
  · simp only [hp, ↓reduceIte, Finset.erase_eq_of_notMem hp, mul_one]
    congr 1
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [Function.update_of_ne (fun h => hp (by rw [← h]; exact hq))]

private lemma torusAvg_sum_monom {α : Type*} (ps : List ℕ) (hnd : ps.Nodup)
    (s : Finset α) (c : α → ℂ) (k : α → ℕ → ℤ) (F : α → Finset ℕ)
    (hcov : ∀ a ∈ s, F a ⊆ ps.toFinset) :
    torusAvg ps (fun θ => ∑ a ∈ s, torusMonom (c a) (k a) (F a) θ) =
      ∑ a ∈ s, c a * (if ∀ q ∈ F a, k a q = 0 then 1 else 0) := by
  induction ps generalizing c F with
  | nil =>
    simp only [torusAvg, List.toFinset_nil, Finset.subset_empty] at hcov ⊢
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [hcov a ha]
    simp [torusMonom]
  | cons p ps ih =>
    rw [List.nodup_cons] at hnd
    have hsub : ∀ a ∈ s, F a \ {p} ⊆ ps.toFinset := by
      intro a ha q hq
      have h1 := hcov a ha (Finset.mem_sdiff.mp hq).1
      have h2 := (Finset.mem_sdiff.mp hq).2
      rw [List.toFinset_cons, Finset.mem_insert] at h1
      rcases h1 with rfl | hmem
      · exact absurd (Finset.mem_singleton_self _) h2
      · exact hmem
    have hinner : ∀ θp : ℝ,
        torusAvg ps (fun θ => ∑ a ∈ s, torusMonom (c a) (k a) (F a) (Function.update θ p θp)) =
          ∑ a ∈ s, (c a * (if ∀ q ∈ (F a).erase p, k a q = 0 then 1 else 0)) *
            (if p ∈ F a then Complex.exp (Complex.I * (k a p : ℂ) * (θp : ℂ)) else 1) := by
      intro θp
      have heq : (fun θ => ∑ a ∈ s, torusMonom (c a) (k a) (F a) (Function.update θ p θp)) =
          (fun θ => ∑ a ∈ s, torusMonom
            (c a * (if p ∈ F a then Complex.exp (Complex.I * (k a p : ℂ) * (θp : ℂ)) else 1))
            (k a) ((F a).erase p) θ) := by
        ext θ
        exact Finset.sum_congr rfl fun a _ => torusMonom_update_eq (c a) (k a) (F a) p θp θ
      rw [heq, ih hnd.2 _ _ (fun a ha => by simpa [Finset.sdiff_singleton_eq_erase] using hsub a ha)]
      refine Finset.sum_congr rfl fun a _ => by ring
    unfold torusAvg
    simp_rw [hinner]
    have hint : ∀ a ∈ s, IntervalIntegrable
        (fun θp : ℝ => (c a * (if ∀ q ∈ (F a).erase p, k a q = 0 then 1 else 0)) *
          (if p ∈ F a then Complex.exp (Complex.I * (k a p : ℂ) * (θp : ℂ)) else 1))
        volume 0 (2 * Real.pi) := by
      intro a _
      by_cases hp : p ∈ F a
      · simp only [hp, ↓reduceIte]
        exact (Continuous.const_mul (by fun_prop) _).intervalIntegrable _ _
      · simp only [hp, ↓reduceIte, mul_one]
        exact intervalIntegrable_const
    rw [intervalIntegral.integral_finsetSum hint, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [intervalIntegral.integral_const_mul]
    by_cases hp : p ∈ F a
    · simp only [hp, ↓reduceIte]
      have hcirc := circle_phase_integral (k a p)
      calc
        (1 / (2 * Real.pi : ℂ)) *
            ((c a * (if ∀ q ∈ (F a).erase p, k a q = 0 then 1 else 0)) *
              ∫ θp in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k a p : ℂ) * (θp : ℂ)))
          = (c a * (if ∀ q ∈ (F a).erase p, k a q = 0 then 1 else 0)) *
              ((1 / (2 * Real.pi : ℂ)) *
                ∫ θp in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k a p : ℂ) * (θp : ℂ))) := by ring
        _ = (c a * (if ∀ q ∈ (F a).erase p, k a q = 0 then 1 else 0)) *
              (if k a p = 0 then 1 else 0) := by rw [hcirc]
        _ = c a * (if ∀ q ∈ F a, k a q = 0 then 1 else 0) := by
            by_cases hkp : k a p = 0
            · by_cases hrest : ∀ q ∈ (F a).erase p, k a q = 0
              · have hall : ∀ q ∈ F a, k a q = 0 := fun q hq =>
                  if hqp : q = p then hqp ▸ hkp else hrest q (Finset.mem_erase.mpr ⟨hqp, hq⟩)
                split_ifs; simp_all
              · have hnall : ¬ ∀ q ∈ F a, k a q = 0 := fun h => hrest (fun q hq => h q (Finset.erase_subset _ _ hq))
                split_ifs; simp_all
            · have hnall : ¬ ∀ q ∈ F a, k a q = 0 := fun h => hkp (h p hp)
              split_ifs <;> simp_all
    · simp only [hp, ↓reduceIte, intervalIntegral.integral_const, Complex.real_smul, sub_zero,
        Finset.erase_eq_of_notMem hp]
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      push_cast
      field_simp [hpi]

private lemma factorization_eq_zero_of_not_mem_pf {n p : ℕ} (hp : p ∉ n.primeFactors) :
    n.factorization p = 0 := by
  by_cases hn : n = 0
  · subst hn; simp
  · exact Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp)

/-- Exact Haar expectation of `P_H(θ)^2` on the prime-phase torus: `∫_{T^d} P_H(θ)^2 dθ = 1` for `H ≥ 1`. -/
theorem torusAvg_sq_eq_one {H : ℕ} (hH : 1 ≤ H) (ps : List ℕ) (hnd : ps.Nodup)
    (hcov : ∀ n ∈ Finset.Icc 1 H, n.primeFactors ⊆ ps.toFinset) :
    torusAvg ps (fun θ => evalTorus H θ ^ 2) = 1 := by
  have heq : (fun θ => evalTorus H θ ^ 2) =
      (fun θ => ∑ x ∈ Finset.Icc 1 H ×ˢ Finset.Icc 1 H,
        torusMonom
          (((ArithmeticFunction.moebius x.1 : ℂ) / (Real.sqrt x.1 : ℂ)) *
           ((ArithmeticFunction.moebius x.2 : ℂ) / (Real.sqrt x.2 : ℂ)))
          (fun p => (x.1.factorization p : ℤ) + (x.2.factorization p : ℤ))
          (x.1.primeFactors ∪ x.2.primeFactors) θ) := by
    ext θ
    rw [sq, evalTorus, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold torusMonom
    have hprod1 : (∏ p ∈ x.1.primeFactors, Complex.exp (Complex.I * (x.1.factorization p : ℂ) * (θ p : ℂ))) =
        ∏ p ∈ x.1.primeFactors ∪ x.2.primeFactors, Complex.exp (Complex.I * (x.1.factorization p : ℂ) * (θ p : ℂ)) := by
      refine Finset.prod_subset Finset.subset_union_left fun p _ hnot => ?_
      simp [factorization_eq_zero_of_not_mem_pf hnot]
    have hprod2 : (∏ p ∈ x.2.primeFactors, Complex.exp (Complex.I * (x.2.factorization p : ℂ) * (θ p : ℂ))) =
        ∏ p ∈ x.1.primeFactors ∪ x.2.primeFactors, Complex.exp (Complex.I * (x.2.factorization p : ℂ) * (θ p : ℂ)) := by
      refine Finset.prod_subset Finset.subset_union_right fun p _ hnot => ?_
      simp [factorization_eq_zero_of_not_mem_pf hnot]
    rw [hprod1, hprod2]
    calc
      ((ArithmeticFunction.moebius x.1 : ℂ) / (Real.sqrt x.1 : ℂ) *
          ∏ p ∈ x.1.primeFactors ∪ x.2.primeFactors, Complex.exp (Complex.I * (x.1.factorization p : ℂ) * (θ p : ℂ))) *
          ((ArithmeticFunction.moebius x.2 : ℂ) / (Real.sqrt x.2 : ℂ) *
          ∏ p ∈ x.1.primeFactors ∪ x.2.primeFactors, Complex.exp (Complex.I * (x.2.factorization p : ℂ) * (θ p : ℂ)))
        = (((ArithmeticFunction.moebius x.1 : ℂ) / (Real.sqrt x.1 : ℂ)) *
           ((ArithmeticFunction.moebius x.2 : ℂ) / (Real.sqrt x.2 : ℂ))) *
          ∏ p ∈ x.1.primeFactors ∪ x.2.primeFactors,
            (Complex.exp (Complex.I * (x.1.factorization p : ℂ) * (θ p : ℂ)) *
             Complex.exp (Complex.I * (x.2.factorization p : ℂ) * (θ p : ℂ))) := by
          rw [Finset.prod_mul_distrib]; ring
      _ = _ := by
          congr 1
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [← Complex.exp_add]
          congr 1
          push_cast; ring
  rw [heq, torusAvg_sum_monom ps hnd _ _ _ _ (fun x hx => by
    rw [Finset.mem_product] at hx
    exact Finset.union_subset (hcov x.1 hx.1) (hcov x.2 hx.2))]
  have h11 : (1, 1) ∈ Finset.Icc 1 H ×ˢ Finset.Icc 1 H :=
    Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hH⟩, Finset.mem_Icc.mpr ⟨le_rfl, hH⟩⟩
  rw [Finset.sum_eq_single (1, 1)]
  · simp
  · intro x hx hne
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hx
    have hnot : ¬ ∀ p ∈ x.1.primeFactors ∪ x.2.primeFactors,
        (x.1.factorization p : ℤ) + (x.2.factorization p : ℤ) = 0 := by
      intro hall
      have hx1_eq : x.1 = 1 := by
        by_contra h1
        obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd (by omega : x.1 ≠ 1)
        have hpmem : p ∈ x.1.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, by omega⟩
        have hz := hall p (Finset.mem_union_left _ hpmem)
        have hpos : 0 < x.1.factorization p := hp.1.factorization_pos_of_dvd (by omega) hp.2
        omega
      have hx2_eq : x.2 = 1 := by
        by_contra h1
        obtain ⟨p, hp⟩ := Nat.exists_prime_and_dvd (by omega : x.2 ≠ 1)
        have hpmem : p ∈ x.2.primeFactors := Nat.mem_primeFactors.mpr ⟨hp.1, hp.2, by omega⟩
        have hz := hall p (Finset.mem_union_right _ hpmem)
        have hpos : 0 < x.2.factorization p := hp.1.factorization_pos_of_dvd (by omega) hp.2
        omega
      exact hne (Prod.ext hx1_eq hx2_eq)
    simp only [hnot, ↓reduceIte, mul_zero]
  · intro h; exact absurd h11 h

/-- Exact Haar expectation of `‖P_H(θ)‖^2` on the prime-phase torus: `∫_{T^d} |P_H(θ)|^2 dθ = ∑_{1 ≤ n ≤ H} μ(n)^2 / n`. -/
theorem torusAvg_normSq_eq (H : ℕ) (ps : List ℕ) (hnd : ps.Nodup)
    (hcov : ∀ n ∈ Finset.Icc 1 H, n.primeFactors ⊆ ps.toFinset) :
    torusAvg ps (fun θ => ((‖evalTorus H θ‖ ^ 2 : ℝ) : ℂ)) =
      ∑ n ∈ Finset.Icc 1 H, (((ArithmeticFunction.moebius n : ℝ) ^ 2 / (n : ℝ) : ℝ) : ℂ) := by
  have heq : (fun θ => ((‖evalTorus H θ‖ ^ 2 : ℝ) : ℂ)) =
      (fun θ => ∑ x ∈ Finset.Icc 1 H ×ˢ Finset.Icc 1 H,
        torusMonom
          (((ArithmeticFunction.moebius x.1 : ℂ) / (Real.sqrt x.1 : ℂ)) *
           ((ArithmeticFunction.moebius x.2 : ℂ) / (Real.sqrt x.2 : ℂ)))
          (fun p => (x.1.factorization p : ℤ) - (x.2.factorization p : ℤ))
          (x.1.primeFactors ∪ x.2.primeFactors) θ) := by
    ext θ
    have hns : ((‖evalTorus H θ‖ ^ 2 : ℝ) : ℂ) = evalTorus H θ * (starRingEnd ℂ) (evalTorus H θ) := by
      rw [Complex.mul_conj']
      norm_cast
    rw [hns]
    have hconj : (starRingEnd ℂ) (evalTorus H θ) =
        ∑ n ∈ Finset.Icc 1 H,
          ((ArithmeticFunction.moebius n : ℂ) / (Real.sqrt n : ℂ)) *
            ∏ p ∈ n.primeFactors, Complex.exp (-Complex.I * (n.factorization p : ℂ) * (θ p : ℂ)) := by
      unfold evalTorus
      rw [map_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [map_mul, map_div₀, Complex.conj_ofReal, map_intCast, map_prod]
      congr 1
      refine Finset.prod_congr rfl fun p _ => ?_
      rw [← Complex.exp_conj]
      congr 1
      rw [map_mul, map_mul, Complex.conj_I, Complex.conj_ofReal, map_natCast]
    rw [hconj, evalTorus, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    refine Finset.sum_congr rfl fun x _ => ?_
    unfold torusMonom
    have hprod1 : (∏ p ∈ x.1.primeFactors, Complex.exp (Complex.I * (x.1.factorization p : ℂ) * (θ p : ℂ))) =
        ∏ p ∈ x.1.primeFactors ∪ x.2.primeFactors, Complex.exp (Complex.I * (x.1.factorization p : ℂ) * (θ p : ℂ)) := by
      refine Finset.prod_subset Finset.subset_union_left fun p _ hnot => ?_
      simp [factorization_eq_zero_of_not_mem_pf hnot]
    have hprod2 : (∏ p ∈ x.2.primeFactors, Complex.exp (-Complex.I * (x.2.factorization p : ℂ) * (θ p : ℂ))) =
        ∏ p ∈ x.1.primeFactors ∪ x.2.primeFactors, Complex.exp (-Complex.I * (x.2.factorization p : ℂ) * (θ p : ℂ)) := by
      refine Finset.prod_subset Finset.subset_union_right fun p _ hnot => ?_
      simp [factorization_eq_zero_of_not_mem_pf hnot]
    rw [hprod1, hprod2]
    calc
      ((ArithmeticFunction.moebius x.1 : ℂ) / (Real.sqrt x.1 : ℂ) *
          ∏ p ∈ x.1.primeFactors ∪ x.2.primeFactors, Complex.exp (Complex.I * (x.1.factorization p : ℂ) * (θ p : ℂ))) *
          ((ArithmeticFunction.moebius x.2 : ℂ) / (Real.sqrt x.2 : ℂ) *
          ∏ p ∈ x.1.primeFactors ∪ x.2.primeFactors, Complex.exp (-Complex.I * (x.2.factorization p : ℂ) * (θ p : ℂ)))
        = (((ArithmeticFunction.moebius x.1 : ℂ) / (Real.sqrt x.1 : ℂ)) *
           ((ArithmeticFunction.moebius x.2 : ℂ) / (Real.sqrt x.2 : ℂ))) *
          ∏ p ∈ x.1.primeFactors ∪ x.2.primeFactors,
            (Complex.exp (Complex.I * (x.1.factorization p : ℂ) * (θ p : ℂ)) *
             Complex.exp (-Complex.I * (x.2.factorization p : ℂ) * (θ p : ℂ))) := by
          rw [Finset.prod_mul_distrib]; ring
      _ = _ := by
          congr 1
          refine Finset.prod_congr rfl fun p _ => ?_
          rw [← Complex.exp_add]
          congr 1
          push_cast; ring
  rw [heq, torusAvg_sum_monom ps hnd _ _ _ _ (fun x hx => by
    rw [Finset.mem_product] at hx
    exact Finset.union_subset (hcov x.1 hx.1) (hcov x.2 hx.2))]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.mem_Icc] at ha
  rw [Finset.sum_eq_single a]
  · simp only [sub_self, implies_true, ↓reduceIte, mul_one]
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr ha.1
    have hsq : (Real.sqrt a : ℂ) * (Real.sqrt a : ℂ) = (a : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha_pos.le]
      norm_cast
    push_cast
    rw [div_mul_div_comm, hsq]
    ring
  · intro b hb hne
    rw [Finset.mem_Icc] at hb
    have hnot : ¬ ∀ p ∈ a.primeFactors ∪ b.primeFactors,
        (a.factorization p : ℤ) - (b.factorization p : ℤ) = 0 := by
      intro hall
      apply hne
      apply Nat.eq_of_factorization_eq (by omega) (by omega)
      intro p
      by_cases hp : p ∈ a.primeFactors ∪ b.primeFactors
      · have := hall p hp; omega
      · have hpa : p ∉ a.primeFactors := fun h => hp (Finset.mem_union_left _ h)
        have hpb : p ∉ b.primeFactors := fun h => hp (Finset.mem_union_right _ h)
        rw [factorization_eq_zero_of_not_mem_pf hpa, factorization_eq_zero_of_not_mem_pf hpb]
    simp only [hnot, ↓reduceIte, mul_zero]
  · intro h; exact absurd (Finset.mem_Icc.mpr ha) h

/-! ### 4. Complex Volterra Off-Axis Decomposition (§12) -/

/-- Exact real/imaginary split of `cos((η + iβ)x)` for real `η, β, x`. -/
theorem cos_complex_split (η β x : ℝ) :
    Complex.cos (((η : ℂ) + Complex.I * (β : ℂ)) * (x : ℂ)) =
      (Real.cos (η * x) * Real.cosh (β * x) : ℝ) -
        Complex.I * (Real.sin (η * x) * Real.sinh (β * x) : ℝ) := by
  have harg : ((η : ℂ) + Complex.I * (β : ℂ)) * (x : ℂ) = (η * x : ℝ) + (β * x : ℝ) * Complex.I := by
    push_cast; ring
  rw [harg, Complex.cos_add]
  have hcosI : Complex.cos ((β * x : ℝ) * Complex.I) = (Real.cosh (β * x) : ℝ) := by
    rw [Complex.cos_mul_I, Complex.ofReal_cosh]
  have hsinI : Complex.sin ((β * x : ℝ) * Complex.I) = Complex.I * (Real.sinh (β * x) : ℝ) := by
    rw [Complex.sin_mul_I, Complex.ofReal_sinh, mul_comm]
  rw [hcosI, hsinI]
  push_cast
  ring

/-- Complex Volterra separation integral: simultaneous vanishing of `D(η + iβ)` requires
both real cosine-cosh and sine-sinh integrals of `K_Ξ` to vanish. -/
theorem volterra_off_axis_re_im (K : ℝ → ℝ) (η β : ℝ)
    (hre : IntegrableOn (fun x => K x * Real.cos (η * x) * Real.cosh (β * x)) (Set.Ioi 0))
    (him : IntegrableOn (fun x => K x * Real.sin (η * x) * Real.sinh (β * x)) (Set.Ioi 0)) :
    ∫ x in Set.Ioi 0, (K x : ℂ) * Complex.cos (((η : ℂ) + Complex.I * (β : ℂ)) * (x : ℂ)) =
      ((∫ x in Set.Ioi 0, K x * Real.cos (η * x) * Real.cosh (β * x) : ℝ) : ℂ) -
        Complex.I * ((∫ x in Set.Ioi 0, K x * Real.sin (η * x) * Real.sinh (β * x) : ℝ) : ℂ) := by
  have hpoint : ∀ x : ℝ,
      (K x : ℂ) * Complex.cos (((η : ℂ) + Complex.I * (β : ℂ)) * (x : ℂ)) =
        ((K x * Real.cos (η * x) * Real.cosh (β * x) : ℝ) : ℂ) -
          Complex.I * ((K x * Real.sin (η * x) * Real.sinh (β * x) : ℝ) : ℂ) := by
    intro x
    rw [cos_complex_split]
    push_cast; ring
  simp_rw [hpoint]
  have hreC : IntegrableOn (fun x => ((K x * Real.cos (η * x) * Real.cosh (β * x) : ℝ) : ℂ)) (Set.Ioi 0) :=
    hre.ofReal
  have himC : IntegrableOn (fun x => Complex.I * ((K x * Real.sin (η * x) * Real.sinh (β * x) : ℝ) : ℂ)) (Set.Ioi 0) :=
    him.ofReal.const_mul Complex.I
  rw [integral_sub hreC himC, integral_complex_ofReal, integral_const_mul, integral_complex_ofReal]

/-! ### 5. Closed-Form Exponential Off-Axis Energy Detector (§14) -/

/-- Exact closed-form evaluation of the exponential off-axis lower-bound integral
from `LandauMellinBridge.offAxisEnergy_off_axis_lower`. -/
theorem offAxisEnergy_off_axis_closed {δ γ U : ℝ} (hδ : δ ≠ 0) (hγ : γ ≠ 0) :
    2 * ∫ u in (0 : ℝ)..U, Real.exp (2 * δ * u) * (1 + Real.cos (2 * γ * u)) =
      (Real.exp (2 * δ * U) - 1) / δ +
        (Real.exp (2 * δ * U) * (δ * Real.cos (2 * γ * U) + γ * Real.sin (2 * γ * U)) - δ) /
          (δ ^ 2 + γ ^ 2) := by
  let F : ℝ → ℝ := fun u =>
    Real.exp (2 * δ * u) / (2 * δ) +
      Real.exp (2 * δ * u) * (δ * Real.cos (2 * γ * u) + γ * Real.sin (2 * γ * u)) /
        (2 * (δ ^ 2 + γ ^ 2))
  have hden : δ ^ 2 + γ ^ 2 ≠ 0 := by positivity
  have hderiv : ∀ u ∈ Set.uIcc 0 U,
      HasDerivAt F (Real.exp (2 * δ * u) * (1 + Real.cos (2 * γ * u))) u := by
    intro u _
    have h1 : HasDerivAt (fun t => Real.exp (2 * δ * t) / (2 * δ)) (Real.exp (2 * δ * u)) u := by
      have hd := (hasDerivAt_id u).const_mul (2 * δ)
      simpa [mul_comm, hδ] using ((hd.exp).div_const (2 * δ))
    have h2 : HasDerivAt
        (fun t => Real.exp (2 * δ * t) * (δ * Real.cos (2 * γ * t) + γ * Real.sin (2 * γ * t)) /
          (2 * (δ ^ 2 + γ ^ 2)))
        (Real.exp (2 * δ * u) * Real.cos (2 * γ * u)) u := by
      have he : HasDerivAt (fun t => Real.exp (2 * δ * t)) (2 * δ * Real.exp (2 * δ * u)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul (2 * δ)).exp
      have hc : HasDerivAt (fun t => Real.cos (2 * γ * t)) (-(2 * γ) * Real.sin (2 * γ * u)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul (2 * γ)).cos
      have hs : HasDerivAt (fun t => Real.sin (2 * γ * t)) (2 * γ * Real.cos (2 * γ * u)) u := by
        simpa [mul_comm] using ((hasDerivAt_id u).const_mul (2 * γ)).sin
      have hlin := (hc.const_mul δ).add (hs.const_mul γ)
      have hprod := (he.mul hlin).div_const (2 * (δ ^ 2 + γ ^ 2))
      convert hprod using 1
      simp only [Pi.add_apply]
      field_simp [hden]
      ring
    convert h1.add h2 using 1
    ring
  have hint : IntervalIntegrable (fun u => Real.exp (2 * δ * u) * (1 + Real.cos (2 * γ * u))) volume 0 U :=
    (by fun_prop : Continuous fun u => Real.exp (2 * δ * u) * (1 + Real.cos (2 * γ * u))).intervalIntegrable 0 U
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [F, mul_zero, Real.exp_zero, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero]
  field_simp [hδ, hden]
  ring

/-- Exponential lower bound for `offAxisEnergy δ γ U` when `δ > 0, γ > 0, U ≥ 0`,
showing genuine exponential growth (coefficient `1/δ - 1/√(δ^2+γ^2) > 0`) vs. linear `8U + O(1/γ)` on the critical line (`δ = 0`). -/
theorem offAxisEnergy_exp_lower {δ γ U : ℝ} (hδ : 0 < δ) (_hγ : 0 < γ) (hU : 0 ≤ U) :
    (1 / δ - 1 / Real.sqrt (δ ^ 2 + γ ^ 2)) * Real.exp (2 * δ * U) - (1 / δ + δ / (δ ^ 2 + γ ^ 2)) ≤
      offAxisEnergy δ γ U := by
  have h1 := offAxisEnergy_off_axis_lower (δ := δ) (γ := γ) hU
  rw [offAxisEnergy_off_axis_closed hδ.ne' _hγ.ne'] at h1
  have hden : 0 < δ ^ 2 + γ ^ 2 := by positivity
  have hsq_le : (δ * Real.cos (2 * γ * U) + γ * Real.sin (2 * γ * U)) ^ 2 ≤
      (Real.sqrt (δ ^ 2 + γ ^ 2)) ^ 2 := by
    rw [Real.sq_sqrt hden.le]
    have hid : (δ * Real.cos (2 * γ * U) + γ * Real.sin (2 * γ * U)) ^ 2 +
        (δ * Real.sin (2 * γ * U) - γ * Real.cos (2 * γ * U)) ^ 2 =
        (δ ^ 2 + γ ^ 2) * (Real.cos (2 * γ * U) ^ 2 + Real.sin (2 * γ * U) ^ 2) := by ring
    rw [Real.cos_sq_add_sin_sq, mul_one] at hid
    nlinarith [sq_nonneg (δ * Real.sin (2 * γ * U) - γ * Real.cos (2 * γ * U))]
  have hcs : -Real.sqrt (δ ^ 2 + γ ^ 2) ≤ δ * Real.cos (2 * γ * U) + γ * Real.sin (2 * γ * U) := by
    have habs := abs_le_of_sq_le_sq' hsq_le (Real.sqrt_nonneg _)
    exact habs.1
  have hexp_pos : 0 < Real.exp (2 * δ * U) := Real.exp_pos _
  have hsqrt_pos : 0 < Real.sqrt (δ ^ 2 + γ ^ 2) := Real.sqrt_pos.mpr hden
  have hdiv_eq : Real.sqrt (δ ^ 2 + γ ^ 2) / (δ ^ 2 + γ ^ 2) = 1 / Real.sqrt (δ ^ 2 + γ ^ 2) := by
    rw [div_eq_div_iff hden.ne' hsqrt_pos.ne', one_mul, Real.mul_self_sqrt hden.le]
  have hstep : (Real.exp (2 * δ * U) * (-Real.sqrt (δ ^ 2 + γ ^ 2)) - δ) / (δ ^ 2 + γ ^ 2) ≤
      (Real.exp (2 * δ * U) * (δ * Real.cos (2 * γ * U) + γ * Real.sin (2 * γ * U)) - δ) / (δ ^ 2 + γ ^ 2) := by
    gcongr
  have hrew : (Real.exp (2 * δ * U) * (-Real.sqrt (δ ^ 2 + γ ^ 2)) - δ) / (δ ^ 2 + γ ^ 2) =
      -(1 / Real.sqrt (δ ^ 2 + γ ^ 2)) * Real.exp (2 * δ * U) - δ / (δ ^ 2 + γ ^ 2) := by
    rw [← hdiv_eq]; ring
  rw [hrew] at hstep
  linarith [h1, hstep,
    show (Real.exp (2 * δ * U) - 1) / δ = (1 / δ) * Real.exp (2 * δ * U) - 1 / δ by ring]

end RH.DirectedCorrelationAndTorus

#print axioms RH.DirectedCorrelationAndTorus.M_poly_neg_eq_star
#print axioms RH.DirectedCorrelationAndTorus.M_poly_mul_neg_eq_normSq
#print axioms RH.DirectedCorrelationAndTorus.M_poly_mul_neg_eq_quotient_sum
#print axioms RH.DirectedCorrelationAndTorus.M_poly_sq_eq_product_sum
#print axioms RH.DirectedCorrelationAndTorus.normSq_sub_re_sq
#print axioms RH.DirectedCorrelationAndTorus.normSq_add_re_sq
#print axioms RH.DirectedCorrelationAndTorus.cH_eq_mumu_of_le
#print axioms RH.DirectedCorrelationAndTorus.cH_eq_zero_of_prime_cube_dvd
#print axioms RH.DirectedCorrelationAndTorus.M_poly_sq_eq_sum_cH
#print axioms RH.DirectedCorrelationAndTorus.circle_phase_integral
#print axioms RH.DirectedCorrelationAndTorus.torusAvg_sq_eq_one
#print axioms RH.DirectedCorrelationAndTorus.torusAvg_normSq_eq
#print axioms RH.DirectedCorrelationAndTorus.cos_complex_split
#print axioms RH.DirectedCorrelationAndTorus.volterra_off_axis_re_im
#print axioms RH.DirectedCorrelationAndTorus.offAxisEnergy_off_axis_closed
#print axioms RH.DirectedCorrelationAndTorus.offAxisEnergy_exp_lower


