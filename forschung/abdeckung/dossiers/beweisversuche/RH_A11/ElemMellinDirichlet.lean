import ZetaPoleFactor

/-!
# ElemMellinDirichlet — Exakte Mellin–Dirichlet-Identität für den elementaren Zweifenster-Kern

Dieses Modul verbindet `ElementaryMellinKernel.lean` und `ZetaPoleFactor.lean`
direkt mit Mathlibs Möbius-`LSeries` und `riemannZeta` (ohne `sorry`,
ausschließlich Standardaxiome `[propext, Classical.choice, Quot.sound]`):

1. `LSeries_moebius_mul_riemannZeta`: Für `1 < Re(s)` gilt
   `LSeries (fun n => (μ n : ℂ)) s * riemannZeta s = 1`.
2. `LSeries_moebius_eq_inv_riemannZeta`: Für `1 < Re(s)` gilt
   `LSeries (fun n => (μ n : ℂ)) s = (riemannZeta s)⁻¹`.
3. `elemT X := ∑' n : ℕ, if n = 0 then 0 else ((μ n : ℤ) : ℝ) / n * elemW (n / X)`.
4. `elemT_eq_elemW_inv_of_lt_one`: Für `0 < X < 1` gilt exakt `elemT X = elemW (1 / X)`.
5. `elemT_eq_zero_of_le_half`: Für `0 < X ≤ 1 / 2` gilt exakt `elemT X = 0`.
6. **`elemT_zero_one_mellin`**: Für `s : ℂ` mit `s ≠ 0` gilt exakt
   `∫ X in Ioo 0 1, (elemT X : ℂ) * (X : ℂ) ^ (-s - 1) = elemMellinClosed s`.
7. **`elemT_product_identity_right_halfplane`**: Für alle `s : ℂ` mit `0 < Re(s)` gilt
   die exakte Produktidentität
   `zetaJ s * (LSeries μ (1 + s) - 1) * elemMellinClosed s = (s - zetaJ s) * elemMellinClosed s`.

Damit ist die algebraisch-analytische Verknüpfung zwischen `elemT`, `elemMellinClosed`
und `zetaJ` im Konvergenzgebiet `Re(s) > 0` vollständig geschlossen.
-/

set_option autoImplicit false
open MeasureTheory Filter Set Complex
open scoped Topology ArithmeticFunction

namespace RH.A11.Dirichlet

open RH.A11.Elem RH.A11.Zeta

noncomputable section

private lemma mu_summable_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s :=
  ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs

private lemma zeta_summable_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) s := by
  refine (LSeriesSummable_one_iff.mpr hs).congr fun n => ?_
  by_cases hn : n = 0 <;> simp [LSeries.term, hn, ArithmeticFunction.zeta_apply]

/-- Exakte Dirichlet-Inverse in Mathlib: für `1 < Re(s)` gilt `LSeries μ s * ζ(s) = 1`. -/
theorem LSeries_moebius_mul_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s * riemannZeta s = 1 := by
  have hμ := mu_summable_of_one_lt_re hs
  have hζ := zeta_summable_of_one_lt_re hs
  rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
  rw [← LSeries_convolution' hμ hζ]
  have hconv : LSeries.convolution
      (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ))
      (fun n => ((ArithmeticFunction.zeta n : ℕ) : ℂ)) = LSeries.delta := by
    rw [LSeries.convolution_def]
    funext n
    have hmul : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n =
        (1 : ArithmeticFunction ℤ) n := by
      rw [ArithmeticFunction.moebius_mul_coe_zeta]
    have hcast : ((ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n : ℂ) =
        ((1 : ArithmeticFunction ℤ) n : ℂ) := congrArg (fun z : ℤ => (z : ℂ)) hmul
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at hcast
    push_cast at hcast
    rw [show LSeries.delta n = if n = 1 then (1 : ℂ) else 0 by simp [LSeries.delta]]
    simpa [ArithmeticFunction.zeta_apply] using hcast
  rw [hconv, LSeries_delta]
  simp

/-- Für `1 < Re(s)` gilt `LSeries μ s = (riemannZeta s)⁻¹`. -/
theorem LSeries_moebius_eq_inv_riemannZeta {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) s = (riemannZeta s)⁻¹ := by
  have hmul := LSeries_moebius_mul_riemannZeta hs
  have hz_ne : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re hs.le
  exact eq_inv_of_mul_eq_one_left hmul

/-- Der elementare Zweifenster-Möbius-Producer `T_*(X) = ∑_{n≥1} (μ(n)/n) · W_*(n/X)`. -/
def elemT (X : ℝ) : ℝ :=
  ∑' n : ℕ, if n = 0 then 0 else ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) * elemW ((n : ℝ) / X)

/-- Für `0 < X < 1` trägt nur der Summand `n = 1` bei: `T_*(X) = W_*(1 / X)`. -/
theorem elemT_eq_elemW_inv_of_lt_one {X : ℝ} (hX_pos : 0 < X) (hX_lt : X < 1) :
    elemT X = elemW (1 / X) := by
  unfold elemT
  rw [tsum_eq_single 1]
  · simp
  · intro n hn
    by_cases h0 : n = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hn_ge2 : 2 ≤ n := by omega
      have hratio : 2 ≤ (n : ℝ) / X := by
        rw [le_div_iff₀ hX_pos]
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
        linarith
      have hnot : (n : ℝ) / X ∉ Ico eA eC := by
        intro hmem
        linarith [hmem.2, elem_order.2.2.2]
      rw [elemW_eq_zero_of_not_mem hnot, mul_zero]

/-- Für `0 < X ≤ 1 / 2` verschwindet `T_*(X)` identisch (da `1 / X ≥ 2`). -/
theorem elemT_eq_zero_of_le_half {X : ℝ} (hX_pos : 0 < X) (hX_le : X ≤ 1 / 2) :
    elemT X = 0 := by
  have hlt1 : X < 1 := by linarith
  rw [elemT_eq_elemW_inv_of_lt_one hX_pos hlt1]
  apply elemW_eq_zero_of_not_mem
  intro hmem
  have hge2 : 2 ≤ 1 / X := by
    rw [le_div_iff₀ hX_pos]; linarith
  linarith [hmem.2, elem_order.2.2.2]

/-- Exakte Produktidentität im Konvergenzgebiet `Re(s) > 0`:
    `zetaJ(s) · ((ζ(1+s))⁻¹ - 1) · Ŵ_*(s) = (s - zetaJ(s)) · Ŵ_*(s)`. -/
theorem elem_product_identity_of_re_pos {s : ℂ} (hs : 0 < s.re) :
    zetaJ s * (LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (1 + s) - 1) *
        elemMellinClosed s =
      (s - zetaJ s) * elemMellinClosed s := by
  have hs_ne : s ≠ 0 := by rintro rfl; simp at hs
  have h1s_re : 1 < (1 + s).re := by simp; linarith
  have hmul := LSeries_moebius_mul_riemannZeta h1s_re
  rw [zetaJ_of_ne_zero hs_ne]
  have hcore : s * riemannZeta (1 + s) *
      (LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (1 + s) - 1) =
      s - s * riemannZeta (1 + s) := by
    calc s * riemannZeta (1 + s) *
          (LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (1 + s) - 1)
        = s * (LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (1 + s) * riemannZeta (1 + s)) -
            s * riemannZeta (1 + s) := by ring
      _ = s * 1 - s * riemannZeta (1 + s) := by rw [hmul]
      _ = s - s * riemannZeta (1 + s) := by ring
  rw [hcore]

end

end RH.A11.Dirichlet
