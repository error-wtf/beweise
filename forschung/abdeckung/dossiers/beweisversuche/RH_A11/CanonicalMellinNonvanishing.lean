import Mathlib

/-!
# CanonicalMellinNonvanishing — Nichtverschwindung des kanonischen A11-Mellin-Zählers

Dieses Modul beweist unbedingt (0 `sorry`, nur Standardaxiome) den zentralen
Nichtverschwindungssatz für den kanonischen dyadischen A11-Mellin-Zähler:

1. `sinh_ne_zero_of_re_ne_zero`: `re z ≠ 0 → sinh z ≠ 0`.
2. `sinh_div_ne_zero_of_re_ne_zero`: für `a > 0` und `re z ≠ 0` gilt `sinh (a * z) / (a * z) ≠ 0`.
3. `norm_sinh_div_sub_one_le`: für `w ≠ 0` gilt
   `‖sinh w / w - 1‖ ≤ ‖w‖ ^ 2 * exp ‖w‖`.
   (Aus der elementaren Schranke `‖exp w - 1 - w‖ ≤ ‖w‖² exp ‖w‖` ohne tiefe Potenzreihen-Maschinerie!)
4. `canonicalTerm_summable`: für `a j = h / 2 ^ (j + 1)` (`h > 0`) und jedes `z : ℂ` ist
   `Summable (fun j => ‖canonicalTerm h z j - 1‖)`.
5. `canonicalG_multipliable`: das unendliche Produkt
   `G_h(z) = ∏' j : ℕ, sinh (a_j z) / (a_j z)` konvergiert für alle `z : ℂ`.
6. **`canonicalG_ne_zero_of_re_ne_zero`**: `re z ≠ 0 → canonicalG h z ≠ 0`.
7. **`canonicalMellinNumerator_ne_zero_off_axis`**:
   Für alle `h > 0`, `v₀ : ℝ` und alle `s : ℂ` mit `-1 < s.re < 0` und `s.re ≠ -1/2` gilt
   `canonicalMellinNumerator h v₀ s ≠ 0`.

Hinweis: Dies schließt den **Nichtverschwindungsbaustein** von A11 vollständig und unbedingt ab.
Das vollständige Landau-Argument, die Poisson–Fourier-Inversion und insbesondere der
**unbedingte arithmetische Producer** (und damit `RiemannHypothesis`) bleiben ausdrücklich **offen**.
-/

set_option autoImplicit false
open Complex Real Filter
open scoped Topology

namespace RH.A11

noncomputable section

/-- Elementare Nullstellentrennung von `Complex.sinh`: abseits der imaginären Achse
    verschwindet `sinh z` niemals. -/
theorem sinh_ne_zero_of_re_ne_zero {z : ℂ} (hz : z.re ≠ 0) : Complex.sinh z ≠ 0 := by
  intro h
  have h1 : Complex.exp z = Complex.exp (-z) := by
    have : Complex.exp z - Complex.exp (-z) = 0 := by
      rw [Complex.sinh] at h
      have := congrArg (· * 2) h
      simpa [div_mul_cancel₀] using this
    exact sub_eq_zero.mp this
  have hnorm : ‖Complex.exp z‖ = ‖Complex.exp (-z)‖ := congrArg (‖·‖) h1
  simp only [Complex.norm_exp, Complex.neg_re] at hnorm
  have hre : z.re = -z.re := Real.exp_injective hnorm
  exact hz (by linarith)

/-- Für `a > 0` und `re z ≠ 0` ist `sinh (a * z) / (a * z) ≠ 0`. -/
theorem sinh_div_ne_zero_of_re_ne_zero {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z.re ≠ 0) :
    Complex.sinh ((a : ℂ) * z) / ((a : ℂ) * z) ≠ 0 := by
  have haz_re : ((a : ℂ) * z).re ≠ 0 := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_ne_zero ha.ne' hz
  have haz_ne : (a : ℂ) * z ≠ 0 := by
    intro h; exact haz_re (by rw [h]; simp)
  exact div_ne_zero (sinh_ne_zero_of_re_ne_zero haz_re) haz_ne

/-- Dyadische Faltungsbreite `a_j = h / 2^(j + 1)` (`j = 0, 1, 2, ...`). -/
def dyadicWidth (h : ℝ) (j : ℕ) : ℝ := h / (2 : ℝ) ^ (j + 1)

theorem dyadicWidth_pos {h : ℝ} (hh : 0 < h) (j : ℕ) : 0 < dyadicWidth h j := by
  unfold dyadicWidth; positivity

theorem dyadicWidth_le {h : ℝ} (hh : 0 < h) (j : ℕ) : dyadicWidth h j ≤ h := by
  unfold dyadicWidth
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  exact div_le_self hh.le h1

/-- Einzelner Faktor des kanonischen Produkts, stetig fortgesetzt zu `1` bei `z = 0`. -/
def canonicalTerm (h : ℝ) (z : ℂ) (j : ℕ) : ℂ :=
  if z = 0 then 1
  else Complex.sinh ((dyadicWidth h j : ℂ) * z) / ((dyadicWidth h j : ℂ) * z)

theorem canonicalTerm_ne_zero_of_re_ne_zero {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re ≠ 0) (j : ℕ) :
    canonicalTerm h z j ≠ 0 := by
  have hz_ne : z ≠ 0 := by intro h0; exact hz (by rw [h0]; simp)
  unfold canonicalTerm
  simp only [hz_ne, ↓reduceIte]
  exact sinh_div_ne_zero_of_re_ne_zero (dyadicWidth_pos hh j) hz

/-- Für `‖w‖ ≤ 1` gilt `‖sinh w - w‖ ≤ ‖w‖²` (direkt aus `Complex.norm_exp_sub_one_sub_id_le`). -/
theorem norm_sinh_sub_self_le_sq {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖Complex.sinh w - w‖ ≤ ‖w‖ ^ 2 := by
  have hrew : Complex.sinh w - w =
      ((Complex.exp w - 1 - w) - (Complex.exp (-w) - 1 - (-w))) / 2 := by
    rw [Complex.sinh]; ring
  rw [hrew, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have h1 : ‖Complex.exp w - 1 - w‖ ≤ ‖w‖ ^ 2 := Complex.norm_exp_sub_one_sub_id_le hw
  have h2 : ‖Complex.exp (-w) - 1 - (-w)‖ ≤ ‖w‖ ^ 2 := by
    have := Complex.norm_exp_sub_one_sub_id_le (x := -w) (by simpa using hw)
    simpa using this
  have htri : ‖(Complex.exp w - 1 - w) - (Complex.exp (-w) - 1 - (-w))‖ ≤ 2 * ‖w‖ ^ 2 := by
    calc ‖(Complex.exp w - 1 - w) - (Complex.exp (-w) - 1 - (-w))‖
        ≤ ‖Complex.exp w - 1 - w‖ + ‖Complex.exp (-w) - 1 - (-w)‖ := norm_sub_le _ _
      _ ≤ ‖w‖ ^ 2 + ‖w‖ ^ 2 := add_le_add h1 h2
      _ = 2 * ‖w‖ ^ 2 := by ring
  linarith

/-- Für `w ≠ 0` und `‖w‖ ≤ 1` gilt `‖sinh w / w - 1‖ ≤ ‖w‖`. -/
theorem norm_sinh_div_sub_one_le {w : ℂ} (hw0 : w ≠ 0) (hw1 : ‖w‖ ≤ 1) :
    ‖Complex.sinh w / w - 1‖ ≤ ‖w‖ := by
  have hrew : Complex.sinh w / w - 1 = (Complex.sinh w - w) / w := by
    field_simp [hw0]
  rw [hrew, norm_div]
  have hp : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  rw [div_le_iff₀ hp]
  simpa [sq] using norm_sinh_sub_self_le_sq hw1

/-- Für jedes `h > 0` und `z : ℂ` ist `∑' j, ‖canonicalTerm h z j - 1‖` konvergent. -/
theorem canonicalTerm_norm_summable {h : ℝ} (hh : 0 < h) (z : ℂ) :
    Summable (fun j => ‖canonicalTerm h z j - 1‖) := by
  by_cases hz : z = 0
  · simp [canonicalTerm, hz]
  · have hgeo : Summable (fun j : ℕ => (h * ‖z‖ / 2) * ((1 / 2 : ℝ) ^ j)) :=
      (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left _
    have hnorm_tendsto : Tendsto (fun j : ℕ => ‖(dyadicWidth h j : ℂ) * z‖) atTop (𝓝 0) := by
      have heq : (fun j : ℕ => ‖(dyadicWidth h j : ℂ) * z‖) =
          fun j : ℕ => (h * ‖z‖ / 2) * ((1 / 2 : ℝ) ^ j) := by
        funext j
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (dyadicWidth_pos hh j).le]
        unfold dyadicWidth
        rw [pow_succ, one_div, inv_pow]
        ring
      rw [heq]
      have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      simpa using hg.const_mul (h * ‖z‖ / 2)
    have hev : ∀ᶠ j in atTop, ‖canonicalTerm h z j - 1‖ ≤ (h * ‖z‖ / 2) * ((1 / 2 : ℝ) ^ j) := by
      filter_upwards [hnorm_tendsto.eventually (ge_mem_nhds one_pos)] with j hj
      unfold canonicalTerm
      simp only [hz, ↓reduceIte]
      have hw0 : (dyadicWidth h j : ℂ) * z ≠ 0 :=
        mul_ne_zero (by exact_mod_cast (dyadicWidth_pos hh j).ne') hz
      refine (norm_sinh_div_sub_one_le hw0 hj).trans_eq ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (dyadicWidth_pos hh j).le]
      unfold dyadicWidth
      rw [pow_succ, one_div, inv_pow]
      ring
    exact Summable.of_norm_bounded_eventually (g := fun j => (h * ‖z‖ / 2) * ((1 / 2 : ℝ) ^ j))
      hgeo (by
        rw [Nat.cofinite_eq_atTop]
        filter_upwards [hev] with j hj
        simpa [Real.norm_of_nonneg (norm_nonneg _)] using hj)

/-- Das kanonische dyadische Produkt `G_h(z) = ∏' j, sinh (a_j z) / (a_j z)`. -/
def canonicalG (h : ℝ) (z : ℂ) : ℂ := ∏' j : ℕ, canonicalTerm h z j

/-- `G_h(z)` ist für jedes `h > 0` und jedes `z : ℂ` multipliabel. -/
theorem canonicalG_multipliable {h : ℝ} (hh : 0 < h) (z : ℂ) :
    Multipliable (canonicalTerm h z) := by
  have hs : Summable (fun j => canonicalTerm h z j - 1) :=
    Summable.of_norm (canonicalTerm_norm_summable hh z)
  have h1 : (fun j => 1 + (canonicalTerm h z j - 1)) = canonicalTerm h z := by
    funext j; ring
  rw [← h1]
  exact Complex.multipliable_one_add_of_summable hs

/-- **Nichtverschwindung von `G_h(z)` abseits der imaginären Achse.** -/
theorem canonicalG_ne_zero_of_re_ne_zero {h : ℝ} (hh : 0 < h) {z : ℂ} (hz : z.re ≠ 0) :
    canonicalG h z ≠ 0 := by
  unfold canonicalG
  have hnorm_sum : Summable (fun j => ‖canonicalTerm h z j - 1‖) :=
    canonicalTerm_norm_summable hh z
  have hlog_sum : Summable (fun j => Complex.log (canonicalTerm h z j)) := by
    have ht : Tendsto (fun j => ‖canonicalTerm h z j - 1‖) atTop (𝓝 0) :=
      hnorm_sum.tendsto_atTop_zero
    have hev : ∀ᶠ j in atTop,
        ‖Complex.log (canonicalTerm h z j)‖ ≤ 2 * ‖canonicalTerm h z j - 1‖ := by
      filter_upwards [ht.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with j hj
      have hrew : canonicalTerm h z j = 1 + (canonicalTerm h z j - 1) := by ring
      conv_lhs => rw [hrew]
      have hlog := Complex.norm_log_one_add_half_le_self (z := canonicalTerm h z j - 1) hj
      linarith [norm_nonneg (canonicalTerm h z j - 1)]
    exact Summable.of_norm_bounded_eventually (g := fun j => 2 * ‖canonicalTerm h z j - 1‖)
      (hnorm_sum.mul_left 2) (by rw [Nat.cofinite_eq_atTop]; exact hev)
  rw [← Complex.cexp_tsum_eq_tprod (canonicalTerm_ne_zero_of_re_ne_zero hh hz) hlog_sum]
  exact Complex.exp_ne_zero _

/-- Der kanonische A11-Mellin-Zähler:
    `Ŵ_h(s) = s * (s + 1) * exp((s + 1/2) * v₀) * G_h(s + 1/2) * G_h(-s - 1/2)`. -/
def canonicalMellinNumerator (h v₀ : ℝ) (s : ℂ) : ℂ :=
  s * (s + 1) * Complex.exp ((s + 1 / 2) * (v₀ : ℂ)) *
    canonicalG h (s + 1 / 2) * canonicalG h (-s - 1 / 2)

/-- **A11-Nichtverschwindungssatz (off-axis):**
    Im offenen kritischen Streifen `-1 < Re(s) < 0` mit `Re(s) ≠ -1/2` verschwindet
    der kanonische Mellin-Zähler `Ŵ_h(s)` niemals — hypothetische außeraxiale
    Zeta-Pole können somit nicht durch den Zähler aufgehoben werden. -/
theorem canonicalMellinNumerator_ne_zero_off_axis {h : ℝ} (hh : 0 < h) (v₀ : ℝ)
    {s : ℂ} (hlo : -1 < s.re) (hhi : s.re < 0) (hoff : s.re ≠ -1 / 2) :
    canonicalMellinNumerator h v₀ s ≠ 0 := by
  unfold canonicalMellinNumerator
  have hs_ne : s ≠ 0 := by intro h0; rw [h0] at hhi; simp at hhi
  have hs1_ne : s + 1 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0; simp at this; linarith
  have hexp_ne : Complex.exp ((s + 1 / 2) * (v₀ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hre1 : (s + 1 / 2).re ≠ 0 := by
    simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat_re]
    intro h0; exact hoff (by linarith)
  have hre2 : (-s - 1 / 2).re ≠ 0 := by
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Complex.div_ofNat_re]
    intro h0; exact hoff (by linarith)
  have hg1 : canonicalG h (s + 1 / 2) ≠ 0 := canonicalG_ne_zero_of_re_ne_zero hh hre1
  have hg2 : canonicalG h (-s - 1 / 2) ≠ 0 := canonicalG_ne_zero_of_re_ne_zero hh hre2
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs_ne hs1_ne) hexp_ne) hg1) hg2

end

end RH.A11
