import Mathlib
import DoubleExponentialCountermodel
import GreenOrientationNoGo

/-!
# CountermodelSchurPositivity — Unconditional Local Green Matrix Positivity for `θ_{b,δ}`

Combines `DoubleExponentialCountermodel` (`T_{b,δ}(t) > 27t`, `P_{b,δ}(t) < 22` on `[0, 1/2]`),
exact 56-coefficient rational Bernstein certification of the `A = 10, L = 1` Schur polynomial
`H(x, 1/4)`, and `GreenOrientationNoGo` to prove unconditionally that BOTH 2×2 Hermitian
matrices `H₊(t)` and `H₋(t)` are **strictly positive definite for ALL `t > 0`**,
for every `b : ℝ`, `0 ≤ δ ≤ 1/4`, and `0 < β ≤ 1/2`.

No claim of a formal proof of the Riemann Hypothesis is made.
-/

namespace GreenV5.Schur

open Real GreenV5.DoubleExp GreenV5.Orientation

noncomputable section

/-- Original Revision 3/4 correction profile `f(x) = 10 x (1 - x)²`. -/
def corrF (x : ℝ) : ℝ := 10 * x * (1 - x) ^ 2

/-- Derivative `f'(x) = 10 (1 - x) (1 - 3x)`. -/
def corrF' (x : ℝ) : ℝ := 10 * (1 - x) * (1 - 3 * x)

/-- Left-half-line correction `k_β(t) = β² f(t/β)` for `t ≤ β`, `0` for `t > β`. -/
def corrK (β t : ℝ) : ℝ :=
  if t ≤ β then β ^ 2 * corrF (t / β) else 0

/-- Derivative `k_β'(t) = β f'(t/β)` for `t < β`, `0` for `t ≥ β`. -/
def corrK' (β t : ℝ) : ℝ :=
  if t < β then β * corrF' (t / β) else 0

theorem hasDerivAt_corrF (x : ℝ) : HasDerivAt corrF (corrF' x) x := by
  unfold corrF corrF'
  have h1 : HasDerivAt (fun s : ℝ => 10 * s) 10 x := by
    simpa only [mul_one, id_eq] using (hasDerivAt_id x).const_mul (10 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => (1 - s) ^ 2) (-2 * (1 - x)) x := by
    have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) x := by
      have := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      simpa only [Pi.sub_def, id_eq, zero_sub] using this
    convert hsub.pow 2 using 1; ring
  convert h1.mul h2 using 1; ring

theorem hasDerivAt_corrK_interior {β t : ℝ} (hβ : 0 < β) (ht : t < β) :
    HasDerivAt (corrK β) (corrK' β t) t := by
  have heq : corrK β =ᶠ[nhds t] fun s => β ^ 2 * corrF (s / β) := by
    filter_upwards [isOpen_Iio.mem_nhds ht] with s hs
    have hs' : s ≤ β := le_of_lt hs
    simp [corrK, hs']
  have hd : HasDerivAt (fun s => β ^ 2 * corrF (s / β)) (β * corrF' (t / β)) t := by
    have hdiv : HasDerivAt (fun s : ℝ => s / β) (1 / β) t := by
      simpa only [one_div, id_eq] using (hasDerivAt_id t).div_const β
    have hc : HasDerivAt (corrF ∘ fun s : ℝ => s / β) (corrF' (t / β) * (1 / β)) t :=
      HasDerivAt.comp t (hasDerivAt_corrF (t / β)) hdiv
    have hc' : HasDerivAt (fun s : ℝ => corrF (s / β)) (corrF' (t / β) * (1 / β)) t := hc
    convert hc'.const_mul (β ^ 2) using 1
    field_simp [hβ.ne']
  rw [show corrK' β t = β * corrF' (t / β) by simp [corrK', ht]]
  exact hd.congr_of_eventuallyEq heq

/-- Schur-complement polynomial `H(x, u) = (1 + u f(x))(27x - 4) + f'(x) - 11 u f(x)²`. -/
def schurPoly (x u : ℝ) : ℝ :=
  (1 + u * corrF x) * (27 * x - 4) + corrF' x - 11 * u * (corrF x) ^ 2

/-- Exact 56-coefficient rational Bernstein proof that `H(x, 1/4) > 0` for all `x ∈ [0, 1]`. -/
theorem schurPoly_quarter_pos (x : ℝ) (hx : 0 ≤ x) (hy : x ≤ 1) :
    0 < schurPoly x (1 / 4) := by
  by_cases upper0 : 8 * x ≤ 1
  · have ha : 0 ≤ 8 * x - 0 := by linarith
    have hc : 0 ≤ 1 - 8 * x := by linarith
    have eq : schurPoly x (1 / 4) =
        (6) * 1 * (8 * x - 0) ^ 0 * (1 - 8 * x) ^ 6 +
        (265 / 48) * 6 * (8 * x - 0) ^ 1 * (1 - 8 * x) ^ 5 +
        (1873 / 384) * 15 * (8 * x - 0) ^ 2 * (1 - 8 * x) ^ 4 +
        (8527 / 2048) * 20 * (8 * x - 0) ^ 3 * (1 - 8 * x) ^ 3 +
        (84695 / 24576) * 15 * (8 * x - 0) ^ 4 * (1 - 8 * x) ^ 2 +
        (136297 / 49152) * 6 * (8 * x - 0) ^ 5 * (1 - 8 * x) ^ 1 +
        (570285 / 262144) * 1 * (8 * x - 0) ^ 6 * (1 - 8 * x) ^ 0 := by
      unfold schurPoly corrF corrF'; ring
    rw [eq]
    by_cases h : 0 < 8 * x - 0
    · positivity
    · have h' : 0 < 1 - 8 * x := by linarith
      positivity
  by_cases upper1 : 8 * x ≤ 2
  · have ha : 0 ≤ 8 * x - 1 := by linarith
    have hc : 0 ≤ 2 - 8 * x := by linarith
    have eq : schurPoly x (1 / 4) =
        (570285 / 262144) * 1 * (8 * x - 1) ^ 0 * (2 - 8 * x) ^ 6 +
        (620479 / 393216) * 6 * (8 * x - 1) ^ 1 * (2 - 8 * x) ^ 5 +
        (69221 / 65536) * 15 * (8 * x - 1) ^ 2 * (2 - 8 * x) ^ 4 +
        (21037 / 32768) * 20 * (8 * x - 1) ^ 3 * (2 - 8 * x) ^ 3 +
        (5757 / 16384) * 15 * (8 * x - 1) ^ 4 * (2 - 8 * x) ^ 2 +
        (4655 / 24576) * 6 * (8 * x - 1) ^ 5 * (2 - 8 * x) ^ 1 +
        (629 / 4096) * 1 * (8 * x - 1) ^ 6 * (2 - 8 * x) ^ 0 := by
      unfold schurPoly corrF corrF'; ring
    rw [eq]
    by_cases h : 0 < 8 * x - 1
    · positivity
    · have h' : 0 < 2 - 8 * x := by linarith
      positivity
  by_cases upper2 : 8 * x ≤ 3
  · have ha : 0 ≤ 8 * x - 2 := by linarith
    have hc : 0 ≤ 3 - 8 * x := by linarith
    have eq : schurPoly x (1 / 4) =
        (629 / 4096) * 1 * (8 * x - 2) ^ 0 * (3 - 8 * x) ^ 6 +
        (2893 / 24576) * 6 * (8 * x - 2) ^ 1 * (3 - 8 * x) ^ 5 +
        (10223 / 49152) * 15 * (8 * x - 2) ^ 2 * (3 - 8 * x) ^ 4 +
        (13823 / 32768) * 20 * (8 * x - 2) ^ 3 * (3 - 8 * x) ^ 3 +
        (147295 / 196608) * 15 * (8 * x - 2) ^ 4 * (3 - 8 * x) ^ 2 +
        (462349 / 393216) * 6 * (8 * x - 2) ^ 5 * (3 - 8 * x) ^ 1 +
        (441957 / 262144) * 1 * (8 * x - 2) ^ 6 * (3 - 8 * x) ^ 0 := by
      unfold schurPoly corrF corrF'; ring
    rw [eq]
    by_cases h : 0 < 8 * x - 2
    · positivity
    · have h' : 0 < 3 - 8 * x := by linarith
      positivity
  by_cases upper3 : 8 * x ≤ 4
  · have ha : 0 ≤ 8 * x - 3 := by linarith
    have hc : 0 ≤ 4 - 8 * x := by linarith
    have eq : schurPoly x (1 / 4) =
        (441957 / 262144) * 1 * (8 * x - 3) ^ 0 * (4 - 8 * x) ^ 6 +
        (431761 / 196608) * 6 * (8 * x - 3) ^ 1 * (4 - 8 * x) ^ 5 +
        (137117 / 49152) * 15 * (8 * x - 3) ^ 2 * (4 - 8 * x) ^ 4 +
        (14135 / 4096) * 20 * (8 * x - 3) ^ 3 * (4 - 8 * x) ^ 3 +
        (12787 / 3072) * 15 * (8 * x - 3) ^ 4 * (4 - 8 * x) ^ 2 +
        (3769 / 768) * 6 * (8 * x - 3) ^ 5 * (4 - 8 * x) ^ 1 +
        (363 / 64) * 1 * (8 * x - 3) ^ 6 * (4 - 8 * x) ^ 0 := by
      unfold schurPoly corrF corrF'; ring
    rw [eq]
    by_cases h : 0 < 8 * x - 3
    · positivity
    · have h' : 0 < 4 - 8 * x := by linarith
      positivity
  by_cases upper4 : 8 * x ≤ 5
  · have ha : 0 ≤ 8 * x - 4 := by linarith
    have hc : 0 ≤ 5 - 8 * x := by linarith
    have eq : schurPoly x (1 / 4) =
        (363 / 64) * 1 * (8 * x - 4) ^ 0 * (5 - 8 * x) ^ 6 +
        (4943 / 768) * 6 * (8 * x - 4) ^ 1 * (5 - 8 * x) ^ 5 +
        (7393 / 1024) * 15 * (8 * x - 4) ^ 2 * (5 - 8 * x) ^ 4 +
        (32801 / 4096) * 20 * (8 * x - 4) ^ 3 * (5 - 8 * x) ^ 3 +
        (143999 / 16384) * 15 * (8 * x - 4) ^ 4 * (5 - 8 * x) ^ 2 +
        (1878391 / 196608) * 6 * (8 * x - 4) ^ 5 * (5 - 8 * x) ^ 1 +
        (2699669 / 262144) * 1 * (8 * x - 4) ^ 6 * (5 - 8 * x) ^ 0 := by
      unfold schurPoly corrF corrF'; ring
    rw [eq]
    by_cases h : 0 < 8 * x - 4
    · positivity
    · have h' : 0 < 5 - 8 * x := by linarith
      positivity
  by_cases upper5 : 8 * x ≤ 6
  · have ha : 0 ≤ 8 * x - 5 := by linarith
    have hc : 0 ≤ 6 - 8 * x := by linarith
    have eq : schurPoly x (1 / 4) =
        (2699669 / 262144) * 1 * (8 * x - 5) ^ 0 * (6 - 8 * x) ^ 6 +
        (4342225 / 393216) * 6 * (8 * x - 5) ^ 1 * (6 - 8 * x) ^ 5 +
        (2313431 / 196608) * 15 * (8 * x - 5) ^ 2 * (6 - 8 * x) ^ 4 +
        (408467 / 32768) * 20 * (8 * x - 5) ^ 3 * (6 - 8 * x) ^ 3 +
        (645775 / 49152) * 15 * (8 * x - 5) ^ 4 * (6 - 8 * x) ^ 2 +
        (338881 / 24576) * 6 * (8 * x - 5) ^ 5 * (6 - 8 * x) ^ 1 +
        (59085 / 4096) * 1 * (8 * x - 5) ^ 6 * (6 - 8 * x) ^ 0 := by
      unfold schurPoly corrF corrF'; ring
    rw [eq]
    by_cases h : 0 < 8 * x - 5
    · positivity
    · have h' : 0 < 6 - 8 * x := by linarith
      positivity
  by_cases upper6 : 8 * x ≤ 7
  · have ha : 0 ≤ 8 * x - 6 := by linarith
    have hc : 0 ≤ 7 - 8 * x := by linarith
    have eq : schurPoly x (1 / 4) =
        (59085 / 4096) * 1 * (8 * x - 6) ^ 0 * (7 - 8 * x) ^ 6 +
        (370139 / 24576) * 6 * (8 * x - 6) ^ 1 * (7 - 8 * x) ^ 5 +
        (770807 / 49152) * 15 * (8 * x - 6) ^ 2 * (7 - 8 * x) ^ 4 +
        (533977 / 32768) * 20 * (8 * x - 6) ^ 3 * (7 - 8 * x) ^ 3 +
        (3325159 / 196608) * 15 * (8 * x - 6) ^ 4 * (7 - 8 * x) ^ 2 +
        (6899675 / 393216) * 6 * (8 * x - 6) ^ 5 * (7 - 8 * x) ^ 1 +
        (4774461 / 262144) * 1 * (8 * x - 6) ^ 6 * (7 - 8 * x) ^ 0 := by
      unfold schurPoly corrF corrF'; ring
    rw [eq]
    by_cases h : 0 < 8 * x - 6
    · positivity
    · have h' : 0 < 7 - 8 * x := by linarith
      positivity
  · have ha : 0 ≤ 8 * x - 7 := by linarith
    have hc : 0 ≤ 8 - 8 * x := by linarith
    have eq : schurPoly x (1 / 4) =
        (4774461 / 262144) * 1 * (8 * x - 7) ^ 0 * (8 - 8 * x) ^ 6 +
        (1855927 / 98304) * 6 * (8 * x - 7) ^ 1 * (8 - 8 * x) ^ 5 +
        (160383 / 8192) * 15 * (8 * x - 7) ^ 2 * (8 - 8 * x) ^ 4 +
        (41623 / 2048) * 20 * (8 * x - 7) ^ 3 * (8 - 8 * x) ^ 3 +
        (2705 / 128) * 15 * (8 * x - 7) ^ 4 * (8 - 8 * x) ^ 2 +
        (1057 / 48) * 6 * (8 * x - 7) ^ 5 * (8 - 8 * x) ^ 1 +
        (23) * 1 * (8 * x - 7) ^ 6 * (8 - 8 * x) ^ 0 := by
      unfold schurPoly corrF corrF'; ring
    rw [eq]
    by_cases h : 0 < 8 * x - 7
    · positivity
    · have h' : 0 < 8 - 8 * x := by linarith
      positivity

/-- Positivity of `H(x, u)` on the entire rectangle `[0, 1] × [0, 1/4]`. -/
theorem schurPoly_pos {x u : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 4) :
    0 < schurPoly x u := by
  have hq := schurPoly_quarter_pos x hx0 hx1
  have h0 : 0 < schurPoly x 0 := by
    unfold schurPoly corrF corrF'
    nlinarith [sq_nonneg (60 * x - 13)]
  have he : schurPoly x u = (1 - 4 * u) * schurPoly x 0 + (4 * u) * schurPoly x (1 / 4) := by
    unfold schurPoly; ring
  rw [he]
  by_cases hz : u = 0
  · simpa [hz] using h0
  have h1 : 0 ≤ 1 - 4 * u := by linarith
  have h2 : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hz)
  positivity

/-- The actual left-half-line Schur complement `G_β(t)` evaluated on `θ_{b,δ}`. -/
def G_beta (b d β t : ℝ) : ℝ :=
  (1 + corrK β t) * (T_fn b d t - 4 * β) + corrK' β t -
    P_fn b d t * (corrK β t) ^ 2 / (2 * β)

/-- **Unconditional positivity of `G_β(t)` for ALL `t > 0`, `0 ≤ δ ≤ 1/4`, `0 < β ≤ 1/2`.**
Uses `DoubleExponentialCountermodel.T_fn_gt_27`, `P_fn_lt_22`, and `schurPoly_pos` —
zero external interval oracle and zero undischarged hypotheses! -/
theorem G_beta_pos_all {b d β t : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 4) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (ht : 0 < t) :
    0 < G_beta b d β t := by
  have hT := T_fn_gt_27 hd0 ht (b := b)
  by_cases hle : t ≤ β
  · have hx0 : 0 ≤ t / β := div_nonneg ht.le hβ0.le
    have hx1 : t / β ≤ 1 := (div_le_one hβ0).mpr hle
    have hf_nn : 0 ≤ corrF (t / β) := by unfold corrF; positivity
    have hk_eq : corrK β t = β ^ 2 * corrF (t / β) := by simp [corrK, hle]
    have hP22 : P_fn b d t ≤ 22 := (P_fn_lt_22 hd1 ht.le (by linarith)).le
    have hschur := schurPoly_pos hx0 hx1 (sq_nonneg β) (by nlinarith)
    have hmul : β * schurPoly (t / β) (β ^ 2) > 0 := mul_pos hβ0 hschur
    have hk'_ge : β * corrF' (t / β) ≤ corrK' β t := by
      unfold corrK'
      split_ifs with hlt
      · exact le_rfl
      · have hxeq : t / β = 1 := by
          have heq : t = β := le_antisymm hle (not_lt.mp hlt)
          rw [heq, div_self hβ0.ne']
        rw [hxeq]; unfold corrF'; norm_num
    have h1k : 0 < 1 + corrK β t := by rw [hk_eq]; positivity
    have hterm1 : (1 + corrK β t) * (27 * t - 4 * β) ≤ (1 + corrK β t) * (T_fn b d t - 4 * β) :=
      mul_le_mul_of_nonneg_left (by linarith) h1k.le
    have hterm3 : P_fn b d t * (corrK β t) ^ 2 / (2 * β) ≤
        22 * (corrK β t) ^ 2 / (2 * β) :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hP22 (sq_nonneg _)) (by positivity)
    have hred : β * schurPoly (t / β) (β ^ 2) =
        (1 + β ^ 2 * corrF (t / β)) * (27 * t - 4 * β) + β * corrF' (t / β) -
          22 * (β ^ 2 * corrF (t / β)) ^ 2 / (2 * β) := by
      unfold schurPoly
      field_simp [hβ0.ne']
      ring
    unfold G_beta
    rw [hk_eq] at hterm1 hterm3 ⊢
    linarith
  · have hlt : β < t := not_le.mp hle
    have hk0 : corrK β t = 0 := by simp [corrK, hle]
    have hk'0 : corrK' β t = 0 := by simp [corrK', not_lt.mpr hlt.le]
    unfold G_beta
    rw [hk0, hk'0]
    simp only [add_zero, one_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_div, sub_zero]
    linarith

/-- **Both 2×2 Hermitian local Green matrices `H₊(t)` and `H₋(t)` are strictly positive definite**
for ALL `t > 0`, `0 ≤ δ ≤ 1/4`, `0 < β ≤ 1/2`, and `b : ℝ`. -/
theorem H_plus_and_H_minus_posDef {b d β t : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1 / 4) (hβ0 : 0 < β) (hβ1 : β ≤ 1 / 2) (ht : 0 < t) :
    let q := Real.exp (2 * Phi b d t - 2 * β * t)
    let P := P_fn b d t
    let T := T_fn b d t
    let k := corrK β t
    let k' := corrK' β t
    (∀ v₁ v₂ : ℂ, (v₁ ≠ 0 ∨ v₂ ≠ 0) →
      0 < hermForm (q * (2 * β)) (q * (T / P)) 0 v₁ v₂) ∧
    (∀ v₁ v₂ : ℂ, (v₁ ≠ 0 ∨ v₂ ≠ 0) →
      0 < hermForm (q * (2 * β)) (q * (((1 + k) * (T - 4 * β) + k') / P))
        (Complex.I * ((q * k : ℝ) : ℂ)) v₁ v₂) := by
  dsimp only
  have hq : 0 < Real.exp (2 * Phi b d t - 2 * β * t) := Real.exp_pos _
  have hP : 0 < P_fn b d t := lt_of_lt_of_le (by norm_num) (P_fn_ge_19 hd0 t)
  have hT : 0 < T_fn b d t := lt_trans (by positivity) (T_fn_gt_27 hd0 ht)
  have hG : 0 < G_beta b d β t := G_beta_pos_all hd0 hd1 hβ0 hβ1 ht
  exact ⟨right_matrix_posDef hq hβ0 hT hP, left_matrix_posDef hq hβ0 hP hG⟩

end
end GreenV5.Schur
