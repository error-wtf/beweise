import Mathlib

open Real

namespace InnerSegmentation

/-! # Exact Sagnac Factorization and Galilean Counter-Control

For an ideal guided ring of laboratory circumference `L > 0` and wave speed `c > 0`,
a detector moving at speed `v` (`|v| < c`) meets the co- and counter-propagating
signals at laboratory times `T_+ = L / (c - v)` and `T_- = L / (c + v)`.

This module formalizes:
1. Exact isolation of the Lorentz factor via the geometric mean `√(T_+ T_-) / T_0 = γ`
   and arithmetic mean `(T_+ + T_-) / (2 T_0) = γ²`.
2. Exact rapidity factorization `T_± = T_0 cosh η exp(±η)` separating the
   direction-symmetric factor `cosh η` from the directional factor `exp(±η)`.
3. The **Galilean acoustic counterexample**: the exact same factorization holds for
   any wave speed `c_s > 0` (e.g. sound in a resting medium) with trivial Galilean
   clock rate `D = 1`, proving that Sagnac factorization alone does NOT imply
   physical time dilation.
4. Under the clock assignment `D_in = 1 / cosh η`, the simultaneous proper-time
   identities `τ_+ τ_- = T_0²`, `τ_+ + τ_- = 2 T_0 γ` (radar circumference `γ L`),
   and `τ_+ - τ_- = 2 T_0 γ β`.
-/

/-- Co-propagating laboratory round-trip time on a guided ring. -/
noncomputable def Tplus (L c v : ℝ) : ℝ := L / (c - v)

/-- Counter-propagating laboratory round-trip time on a guided ring. -/
noncomputable def Tminus (L c v : ℝ) : ℝ := L / (c + v)

/-- Rest round-trip time `T_0 = L / c`. -/
noncomputable def T0 (L c : ℝ) : ℝ := L / c

/-- Lorentz factor `γ(β) = 1 / √(1 - β²)`. -/
noncomputable def gamma (β : ℝ) : ℝ := 1 / √(1 - β ^ 2)

/-- Rapidity `η(β) = artanh(β) = (1 / 2) log ((1 + β) / (1 - β))`. -/
noncomputable def rapidity (β : ℝ) : ℝ := (1 / 2) * Real.log ((1 + β) / (1 - β))

private lemma one_sub_sq_pos {β : ℝ} (hβ : |β| < 1) : 0 < 1 - β ^ 2 := by
  have h1 : -1 < β := (abs_lt.mp hβ).1
  have h2 : β < 1 := (abs_lt.mp hβ).2
  nlinarith

lemma Tplus_eq_T0_div {L c v : ℝ} (hc : 0 < c) :
    Tplus L c v = T0 L c / (1 - v / c) := by
  unfold Tplus T0
  have hc0 : c ≠ 0 := hc.ne'
  field_simp [hc0]

lemma Tminus_eq_T0_div {L c v : ℝ} (hc : 0 < c) :
    Tminus L c v = T0 L c / (1 + v / c) := by
  unfold Tminus T0
  have hc0 : c ≠ 0 := hc.ne'
  field_simp [hc0]

/-- Geometric mean isolates `γ` purely from laboratory return times. -/
theorem sagnac_geom_mean {L c v : ℝ} (hL : 0 < L) (hc : 0 < c) (hv : |v| < c) :
    √(Tplus L c v * Tminus L c v) / T0 L c = gamma (v / c) := by
  have hβ : |v / c| < 1 := by
    rw [abs_div, abs_of_pos hc, div_lt_one hc]
    exact hv
  have hsq : 0 < 1 - (v / c) ^ 2 := one_sub_sq_pos hβ
  have hT0 : 0 < T0 L c := div_pos hL hc
  have hprod : Tplus L c v * Tminus L c v = (T0 L c) ^ 2 / (1 - (v / c) ^ 2) := by
    rw [Tplus_eq_T0_div hc, Tminus_eq_T0_div hc]
    have h1 : 1 - v / c ≠ 0 := by linarith [(abs_lt.mp hβ).2]
    have h2 : 1 + v / c ≠ 0 := by linarith [(abs_lt.mp hβ).1]
    field_simp [h1, h2]
    ring
  rw [hprod, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hT0.le]
  unfold gamma
  have hT0ne : T0 L c ≠ 0 := hT0.ne'
  field_simp [hT0ne]

/-- Arithmetic mean isolates `γ²` purely from laboratory return times. -/
theorem sagnac_arith_mean {L c v : ℝ} (hL : 0 < L) (hc : 0 < c) (hv : |v| < c) :
    (Tplus L c v + Tminus L c v) / (2 * T0 L c) = (gamma (v / c)) ^ 2 := by
  have hβ : |v / c| < 1 := by
    rw [abs_div, abs_of_pos hc, div_lt_one hc]
    exact hv
  have hT0 : T0 L c ≠ 0 := (div_pos hL hc).ne'
  rw [Tplus_eq_T0_div hc, Tminus_eq_T0_div hc]
  set β : ℝ := v / c
  have hsq : 0 < 1 - β ^ 2 := one_sub_sq_pos hβ
  have h1 : 1 - β ≠ 0 := by linarith [(abs_lt.mp hβ).2]
  have h2 : 1 + β ≠ 0 := by linarith [(abs_lt.mp hβ).1]
  unfold gamma
  rw [div_pow, one_pow, Real.sq_sqrt hsq.le]
  field_simp [hT0, h1, h2, hsq.ne']
  ring

/-- `exp(rapidity β) = √((1 + β) / (1 - β))`. -/
theorem exp_rapidity {β : ℝ} (hβ : |β| < 1) :
    Real.exp (rapidity β) = √((1 + β) / (1 - β)) := by
  have h1 : 0 < 1 + β := by linarith [(abs_lt.mp hβ).1]
  have h2 : 0 < 1 - β := by linarith [(abs_lt.mp hβ).2]
  have hpos : 0 < (1 + β) / (1 - β) := div_pos h1 h2
  have hsq : (Real.exp (rapidity β)) ^ 2 = (1 + β) / (1 - β) := by
    rw [← Real.exp_nat_mul]
    unfold rapidity
    rw [show (2 : ℕ) * (1 / 2 * Real.log ((1 + β) / (1 - β))) = Real.log ((1 + β) / (1 - β)) by
      push_cast; ring]
    exact Real.exp_log hpos
  rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]

/-- `exp(-rapidity β) = √((1 - β) / (1 + β))`. -/
theorem exp_neg_rapidity {β : ℝ} (hβ : |β| < 1) :
    Real.exp (-rapidity β) = √((1 - β) / (1 + β)) := by
  have h1 : 0 < 1 + β := by linarith [(abs_lt.mp hβ).1]
  have h2 : 0 < 1 - β := by linarith [(abs_lt.mp hβ).2]
  rw [Real.exp_neg, exp_rapidity hβ, Real.sqrt_div h1.le, Real.sqrt_div h2.le, inv_div]

/-- `cosh(rapidity β) = γ(β) = 1 / √(1 - β²)`. -/
theorem cosh_rapidity {β : ℝ} (hβ : |β| < 1) :
    Real.cosh (rapidity β) = gamma β := by
  have h1 : 0 < 1 + β := by linarith [(abs_lt.mp hβ).1]
  have h2 : 0 < 1 - β := by linarith [(abs_lt.mp hβ).2]
  rw [Real.cosh_eq, exp_rapidity hβ, exp_neg_rapidity hβ,
      Real.sqrt_div h1.le, Real.sqrt_div h2.le]
  unfold gamma
  have hmul : √(1 + β) * √(1 - β) = √(1 - β ^ 2) := by
    rw [← Real.sqrt_mul h1.le]
    congr 1
    ring
  have hs1 : √(1 + β) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hs2 : √(1 - β) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  rw [← hmul]
  field_simp [hs1, hs2]
  rw [Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
  ring

/-- `sinh(rapidity β) = β * γ(β)`. -/
theorem sinh_rapidity {β : ℝ} (hβ : |β| < 1) :
    Real.sinh (rapidity β) = β * gamma β := by
  have h1 : 0 < 1 + β := by linarith [(abs_lt.mp hβ).1]
  have h2 : 0 < 1 - β := by linarith [(abs_lt.mp hβ).2]
  rw [Real.sinh_eq, exp_rapidity hβ, exp_neg_rapidity hβ,
      Real.sqrt_div h1.le, Real.sqrt_div h2.le]
  unfold gamma
  have hmul : √(1 + β) * √(1 - β) = √(1 - β ^ 2) := by
    rw [← Real.sqrt_mul h1.le]
    congr 1
    ring
  have hs1 : √(1 + β) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hs2 : √(1 - β) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  rw [← hmul]
  field_simp [hs1, hs2]
  rw [Real.sq_sqrt h1.le, Real.sq_sqrt h2.le]
  ring

/-- `tanh(rapidity β) = β`. -/
theorem tanh_rapidity {β : ℝ} (hβ : |β| < 1) :
    Real.tanh (rapidity β) = β := by
  have hsq : 0 < 1 - β ^ 2 := one_sub_sq_pos hβ
  rw [Real.tanh_eq_sinh_div_cosh, sinh_rapidity hβ, cosh_rapidity hβ]
  have hg : gamma β ≠ 0 := by
    unfold gamma
    exact (div_pos one_pos (Real.sqrt_pos.mpr hsq)).ne'
  field_simp [hg]

/-- Exact rapidity factorization separating symmetric (`cosh η`) and directional (`exp ±η`) parts. -/
theorem sagnac_rapidity_factorization {L c v : ℝ} (hc : 0 < c) (hv : |v| < c) :
    Tplus L c v = T0 L c * Real.cosh (rapidity (v / c)) * Real.exp (rapidity (v / c)) ∧
    Tminus L c v = T0 L c * Real.cosh (rapidity (v / c)) * Real.exp (-rapidity (v / c)) := by
  have hβ : |v / c| < 1 := by
    rw [abs_div, abs_of_pos hc, div_lt_one hc]
    exact hv
  rw [Tplus_eq_T0_div hc, Tminus_eq_T0_div hc]
  set β : ℝ := v / c
  have h1 : 0 < 1 + β := by linarith [(abs_lt.mp hβ).1]
  have h2 : 0 < 1 - β := by linarith [(abs_lt.mp hβ).2]
  have hmul : √(1 + β) * √(1 - β) = √(1 - β ^ 2) := by
    rw [← Real.sqrt_mul h1.le]
    congr 1
    ring
  have hs1 : √(1 + β) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  have hs2 : √(1 - β) ≠ 0 := (Real.sqrt_pos.mpr h2).ne'
  constructor
  · rw [cosh_rapidity hβ, exp_rapidity hβ, Real.sqrt_div h1.le]
    unfold gamma
    rw [← hmul]
    field_simp [hs1, hs2, h2.ne']
    rw [Real.sq_sqrt h2.le]
  · rw [cosh_rapidity hβ, exp_neg_rapidity hβ, Real.sqrt_div h2.le]
    unfold gamma
    rw [← hmul]
    field_simp [hs1, hs2, h1.ne']
    rw [Real.sq_sqrt h1.le]

/-- **Galilean acoustic counter-control:** For any wave speed `c_s > 0` (e.g. sound in air)
with trivial Galilean clock rate `D_gal = 1`, the exact same geometric mean and rapidity
factorization hold while proper times remain `τ_± = T_±` (no time dilation). -/
theorem galilean_acoustic_counterexample {L c_s v : ℝ} (hL : 0 < L) (hcs : 0 < c_s)
    (hv : |v| < c_s) :
    let D_gal : ℝ := 1
    let τp := D_gal * Tplus L c_s v
    let τm := D_gal * Tminus L c_s v
    √(Tplus L c_s v * Tminus L c_s v) / T0 L c_s = gamma (v / c_s) ∧
    τp = T0 L c_s * Real.cosh (rapidity (v / c_s)) * Real.exp (rapidity (v / c_s)) ∧
    τm = T0 L c_s * Real.cosh (rapidity (v / c_s)) * Real.exp (-rapidity (v / c_s)) ∧
    τp * τm = (T0 L c_s) ^ 2 * (gamma (v / c_s)) ^ 2 := by
  dsimp only
  have hβ : |v / c_s| < 1 := by
    rw [abs_div, abs_of_pos hcs, div_lt_one hcs]
    exact hv
  have hfac := sagnac_rapidity_factorization (L := L) hcs hv
  refine ⟨sagnac_geom_mean hL hcs hv, by simpa using hfac.1, by simpa using hfac.2, ?_⟩
  rw [one_mul, one_mul, hfac.1, hfac.2, cosh_rapidity hβ]
  have hexp : Real.exp (rapidity (v / c_s)) * Real.exp (-rapidity (v / c_s)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  calc
    T0 L c_s * gamma (v / c_s) * Real.exp (rapidity (v / c_s)) *
        (T0 L c_s * gamma (v / c_s) * Real.exp (-rapidity (v / c_s)))
      = (T0 L c_s) ^ 2 * (gamma (v / c_s)) ^ 2 *
          (Real.exp (rapidity (v / c_s)) * Real.exp (-rapidity (v / c_s))) := by ring
    _ = (T0 L c_s) ^ 2 * (gamma (v / c_s)) ^ 2 := by rw [hexp, mul_one]

/-- Under the clock assignment `D_in = 1 / cosh η`, all four proper-time and radar-circumference
identities follow simultaneously without any extra coupling constant. -/
theorem proper_time_identities {L c v : ℝ} (hc : 0 < c) (hv : |v| < c) :
    let β := v / c
    let η := rapidity β
    let D_in := 1 / Real.cosh η
    let τp := D_in * Tplus L c v
    let τm := D_in * Tminus L c v
    τp = T0 L c * Real.exp η ∧
    τm = T0 L c * Real.exp (-η) ∧
    τp * τm = (T0 L c) ^ 2 ∧
    τp + τm = 2 * T0 L c * gamma β ∧
    τp - τm = 2 * T0 L c * gamma β * β ∧
    c * (τp + τm) / 2 = gamma β * L := by
  dsimp only
  have hβ : |v / c| < 1 := by
    rw [abs_div, abs_of_pos hc, div_lt_one hc]
    exact hv
  have hfac := sagnac_rapidity_factorization (L := L) hc hv
  have hcosh_ne : Real.cosh (rapidity (v / c)) ≠ 0 := (Real.cosh_pos _).ne'
  have htp : 1 / Real.cosh (rapidity (v / c)) * Tplus L c v =
      T0 L c * Real.exp (rapidity (v / c)) := by
    rw [hfac.1]
    field_simp [hcosh_ne]
  have htm : 1 / Real.cosh (rapidity (v / c)) * Tminus L c v =
      T0 L c * Real.exp (-rapidity (v / c)) := by
    rw [hfac.2]
    field_simp [hcosh_ne]
  have hsum : T0 L c * Real.exp (rapidity (v / c)) + T0 L c * Real.exp (-rapidity (v / c)) =
      2 * T0 L c * gamma (v / c) := by
    rw [← cosh_rapidity hβ, Real.cosh_eq]
    ring
  refine ⟨htp, htm, ?_, ?_, ?_, ?_⟩
  · rw [htp, htm]
    have hexp : Real.exp (rapidity (v / c)) * Real.exp (-rapidity (v / c)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc
      T0 L c * Real.exp (rapidity (v / c)) * (T0 L c * Real.exp (-rapidity (v / c)))
        = (T0 L c) ^ 2 * (Real.exp (rapidity (v / c)) * Real.exp (-rapidity (v / c))) := by ring
      _ = (T0 L c) ^ 2 := by rw [hexp, mul_one]
  · rw [htp, htm, hsum]
  · rw [htp, htm]
    have hsh := sinh_rapidity hβ
    rw [Real.sinh_eq] at hsh
    linear_combination 2 * T0 L c * hsh
  · rw [htp, htm, hsum]
    unfold T0
    field_simp [hc.ne']

end InnerSegmentation

#print axioms InnerSegmentation.sagnac_geom_mean
#print axioms InnerSegmentation.sagnac_arith_mean
#print axioms InnerSegmentation.cosh_rapidity
#print axioms InnerSegmentation.sinh_rapidity
#print axioms InnerSegmentation.tanh_rapidity
#print axioms InnerSegmentation.sagnac_rapidity_factorization
#print axioms InnerSegmentation.galilean_acoustic_counterexample
#print axioms InnerSegmentation.proper_time_identities
