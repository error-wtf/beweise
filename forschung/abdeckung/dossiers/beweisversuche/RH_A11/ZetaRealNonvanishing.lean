import ZetaPoleFactor

/-!
# ZetaRealNonvanishing — Positivität der Dirichlet-Eta-Reihe & reelle Nichtverschwindung von `zetaJ`

Dieses Modul beweist ohne RH-Annahme und ohne `sorry` (nur Standardaxiome
`[propext, Classical.choice, Quot.sound]`):

1. `etaTerm s k := (1 / (2k+1)^s) - (1 / (2k+2)^s)` — gepaarte Dirichlet-Eta-Terme.
2. `etaTerm_norm_le`: Für `0 < Re(s)` gilt über den Hauptsatz der Differential-
   und Integralrechnung
   `‖etaTerm s k‖ ≤ ‖s‖ * ((2k+1 : ℝ) ^ (-(s.re + 1)))`.
3. `etaTerm_summable`: Absolute Konvergenz von `∑' k, etaTerm s k` für alle `s : ℂ`
   mit `0 < Re(s)`.
4. **`dirichletEta_re_pos`**: Für jedes reelle `x > 0` gilt
   `(dirichletEta (x : ℂ)).re > 0` (strikt positiv durch Paarbildung: jeder Summand
   ist strikt positiv, insbesondere der `k = 0`-Term `1 - 2^{-x} > 0`).
5. **`dirichletEta_eq_factor_mul_zeta_of_one_lt_re`**: Für `1 < Re(s)` gilt exakt
   `dirichletEta s = (1 - 2 ^ (1 - s)) * riemannZeta s`.
6. **`zetaJ_ne_zero_of_real_gt_neg_one`**: Aus der Identität
   `dirichletEta (x : ℂ) = (1 - 2^(1 - x)) * riemannZeta (x : ℂ)` auf `(0, 1)` folgt
   sofort `riemannZeta (x : ℂ) ≠ 0` für `0 < x < 1` und damit `zetaJ (s : ℂ) ≠ 0`
   für alle reellen `s > -1` (insbesondere `s > -1/2`).
-/

set_option autoImplicit false
open MeasureTheory Filter Set Real Complex
open scoped Topology

namespace RH.A11.RealZeta

open RH.A11.Zeta

noncomputable section

/-- Gepaarter Summand der Dirichlet-Eta-Reihe: `1/(2k+1)^s - 1/(2k+2)^s`. -/
def etaTerm (s : ℂ) (k : ℕ) : ℂ :=
  1 / ((2 * k + 1 : ℕ) : ℂ) ^ s - 1 / ((2 * k + 2 : ℕ) : ℂ) ^ s

/-- Die gepaarte Dirichlet-Eta-Funktion `η(s) = ∑' k, (1/(2k+1)^s - 1/(2k+2)^s)`. -/
def dirichletEta (s : ℂ) : ℂ :=
  ∑' k : ℕ, etaTerm s k

/-- Reelle gepaarte Eta-Terme `(2k+1)^{-x} - (2k+2)^{-x}`. -/
def realEtaTerm (x : ℝ) (k : ℕ) : ℝ :=
  ((2 * k + 1 : ℕ) : ℝ) ^ (-x) - ((2 * k + 2 : ℕ) : ℝ) ^ (-x)

theorem realEtaTerm_pos {x : ℝ} (hx : 0 < x) (k : ℕ) :
    0 < realEtaTerm x k := by
  unfold realEtaTerm
  have h1 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k + 1)
  have hlt : ((2 * k + 1 : ℕ) : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 * k + 1 < 2 * k + 2)
  have hpow : ((2 * k + 2 : ℕ) : ℝ) ^ (-x) < ((2 * k + 1 : ℕ) : ℝ) ^ (-x) :=
    Real.rpow_lt_rpow_of_neg h1 hlt (by linarith)
  linarith

theorem etaTerm_ofReal (x : ℝ) (k : ℕ) :
    etaTerm (x : ℂ) k = (realEtaTerm x k : ℂ) := by
  unfold etaTerm realEtaTerm
  have h1 : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k + 1)
  have h2 : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * k + 2)
  have hp1 : 1 / ((2 * k + 1 : ℕ) : ℂ) ^ (x : ℂ) = ((((2 * k + 1 : ℕ) : ℝ) ^ (-x) : ℝ) : ℂ) := by
    rw [one_div, ← Complex.cpow_neg, ← Complex.ofReal_natCast,
        ← Complex.ofReal_neg, Complex.ofReal_cpow h1.le]
  have hp2 : 1 / ((2 * k + 2 : ℕ) : ℂ) ^ (x : ℂ) = ((((2 * k + 2 : ℕ) : ℝ) ^ (-x) : ℝ) : ℂ) := by
    rw [one_div, ← Complex.cpow_neg, ← Complex.ofReal_natCast,
        ← Complex.ofReal_neg, Complex.ofReal_cpow h2.le]
  rw [hp1, hp2, Complex.ofReal_sub]

/-- Elementare Integralschranke für die gepaarten Dirichlet-Eta-Terme:
    für `0 < Re(s)` gilt `‖etaTerm s k‖ ≤ ‖s‖ * (2k+1)^(-(Re(s) + 1))`. -/
theorem etaTerm_norm_le {s : ℂ} (hs : 0 < s.re) (k : ℕ) :
    ‖etaTerm s k‖ ≤ ‖s‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-(s.re + 1)) := by
  set a : ℝ := ((2 * k + 1 : ℕ) : ℝ)
  set b : ℝ := ((2 * k + 2 : ℕ) : ℝ)
  have ha_pos : 0 < a := Nat.cast_pos.mpr (by omega)
  have hab : a ≤ b := Nat.cast_le.mpr (by omega)
  have hba : b - a = 1 := by dsimp [a, b]; push_cast; ring
  have hftc : ∀ t ∈ uIcc a b,
      HasDerivAt (fun x : ℝ => (x : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) t := by
    intro t ht
    rw [uIcc_of_le hab] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    have h1 : HasDerivAt (fun z : ℂ => z ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) (t : ℂ) := by
      have := (hasDerivAt_id (t : ℂ)).cpow_const (c := -s) (Or.inl (by exact_mod_cast ht_pos))
      simpa using this
    simpa using h1.comp_ofReal
  have hcont : ContinuousOn (fun t : ℝ => (-s) * (t : ℂ) ^ (-s - 1)) (uIcc a b) := by
    rw [uIcc_of_le hab]
    intro t ht
    exact (continuousAt_const.mul (ContinuousAt.cpow continuous_ofReal.continuousAt continuousAt_const
      (Or.inl (by exact_mod_cast (lt_of_lt_of_le ha_pos ht.1))))).continuousWithinAt
  have heval := intervalIntegral.integral_eq_sub_of_hasDerivAt hftc hcont.intervalIntegrable
  have hterm_eq : etaTerm s k = -∫ t in a..b, (-s) * (t : ℂ) ^ (-s - 1) := by
    rw [heval]
    unfold etaTerm
    have ha_eq : (a : ℂ) ^ (-s) = 1 / ((2 * k + 1 : ℕ) : ℂ) ^ s := by
      rw [one_div, ← Complex.cpow_neg]; simp [a]
    have hb_eq : (b : ℂ) ^ (-s) = 1 / ((2 * k + 2 : ℕ) : ℂ) ^ s := by
      rw [one_div, ← Complex.cpow_neg]; simp [b]
    rw [ha_eq, hb_eq]
    ring
  rw [hterm_eq, norm_neg]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := a) (b := b) (C := ‖s‖ * a ^ (-(s.re + 1))) (f := fun t : ℝ => (-s) * (t : ℂ) ^ (-s - 1))
    (fun t ht => by
      rw [uIoc_of_le hab] at ht
      have ht_pos : 0 < t := lt_trans ha_pos ht.1
      rw [norm_mul, norm_neg, Complex.norm_cpow_eq_rpow_re_of_pos ht_pos]
      have hre : (-s - 1).re = -(s.re + 1) := by simp; ring
      rw [hre]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg s)
      exact Real.rpow_le_rpow_of_nonpos ha_pos ht.1.le (by linarith))
  rw [hba, abs_of_pos (by norm_num : (0 : ℝ) < 1), mul_one] at hbound
  exact hbound

/-- Absolute Konvergenz der gepaarten Dirichlet-Eta-Reihe auf der gesamten
    offenen Halbebene `0 < Re(s)`. -/
theorem etaTerm_summable {s : ℂ} (hs : 0 < s.re) :
    Summable (etaTerm s) := by
  have hdom : Summable (fun k : ℕ => ‖s‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-(s.re + 1))) := by
    have hnat : Summable (fun n : ℕ => (n : ℝ) ^ (-(s.re + 1))) := by
      have h1 : 1 < s.re + 1 := by linarith
      have := Real.summable_nat_rpow_inv.mpr h1
      refine this.congr fun n => ?_
      rw [Real.rpow_neg (Nat.cast_nonneg n)]
    have hcomp : Summable (fun k : ℕ => ((2 * k + 1 : ℕ) : ℝ) ^ (-(s.re + 1))) :=
      hnat.comp_injective (fun k₁ k₂ h => by omega)
    exact hcomp.mul_left ‖s‖
  refine Summable.of_norm_bounded hdom ?_
  intro k
  exact etaTerm_norm_le hs k

/-- Strikte Positivität der reellen Dirichlet-Eta-Funktion auf `(0, ∞)`:
    jeder gepaarte Summand ist strikt positiv. -/
theorem dirichletEta_real_pos {x : ℝ} (hx : 0 < x) :
    0 < (dirichletEta (x : ℂ)).re := by
  have hsumC : Summable (etaTerm (x : ℂ)) := etaTerm_summable (by simp [hx])
  have hsumR : Summable (realEtaTerm x) := by
    have := Complex.reCLM.summable hsumC
    refine this.congr fun k => ?_
    change (etaTerm (x : ℂ) k).re = realEtaTerm x k
    rw [etaTerm_ofReal, Complex.ofReal_re]
  unfold dirichletEta
  have hre : (∑' k : ℕ, etaTerm (x : ℂ) k).re = ∑' k : ℕ, realEtaTerm x k := by
    rw [Complex.re_tsum hsumC]
    refine tsum_congr fun k => ?_
    rw [etaTerm_ofReal, Complex.ofReal_re]
  rw [hre]
  have hle : realEtaTerm x 0 ≤ ∑' k : ℕ, realEtaTerm x k :=
    hsumR.le_tsum 0 (fun k _ => (realEtaTerm_pos hx k).le)
  exact lt_of_lt_of_le (realEtaTerm_pos hx 0) hle

theorem dirichletEta_real_ne_zero {x : ℝ} (hx : 0 < x) :
    dirichletEta (x : ℂ) ≠ 0 := by
  intro h
  have := dirichletEta_real_pos hx
  rw [h, Complex.zero_re] at this
  exact lt_irrefl 0 this

/-- Exakte Identität im Konvergenzgebiet `1 < Re(s)`:
    `η(s) = (1 - 2^(1 - s)) * ζ(s)`. -/
theorem dirichletEta_eq_factor_mul_zeta_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    dirichletEta s = (1 - (2 : ℂ) ^ (1 - s)) * riemannZeta s := by
  have hs_ne : s ≠ 0 := by rintro rfl; simp at hs; linarith
  have hsum : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) := by
    have h1 := LSeriesSummable_one_iff.mpr hs
    refine h1.congr fun n => ?_
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term, Complex.zero_cpow hs_ne]
    · simp [LSeries.term, hn]
  have hinj_even : Function.Injective (fun m : ℕ => 2 * m) := fun a b h => by dsimp at h; omega
  have hinj_odd : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by dsimp at h; omega
  have hinj_ev2 : Function.Injective (fun k : ℕ => 2 * k + 2) := fun a b h => by dsimp at h; omega
  have heven_sum : Summable (fun m : ℕ => 1 / ((2 * m : ℕ) : ℂ) ^ s) :=
    hsum.comp_injective hinj_even
  have hodd_sum : Summable (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℂ) ^ s) :=
    hsum.comp_injective hinj_odd
  have heven_succ : Summable (fun k : ℕ => 1 / ((2 * k + 2 : ℕ) : ℂ) ^ s) :=
    hsum.comp_injective hinj_ev2
  have hev_shift : (∑' m : ℕ, 1 / ((2 * m : ℕ) : ℂ) ^ s) =
      ∑' k : ℕ, 1 / ((2 * k + 2 : ℕ) : ℂ) ^ s := by
    rw [heven_sum.tsum_eq_zero_add]
    have hz0 : 1 / ((2 * 0 : ℕ) : ℂ) ^ s = 0 := by simp [Complex.zero_cpow hs_ne]
    rw [hz0, zero_add]
    refine tsum_congr fun k => ?_
    rfl
  have hzeta_split : (∑' n : ℕ, 1 / (n : ℂ) ^ s) =
      (∑' k : ℕ, 1 / ((2 * k + 1 : ℕ) : ℂ) ^ s) + (∑' k : ℕ, 1 / ((2 * k + 2 : ℕ) : ℂ) ^ s) := by
    rw [← hev_shift, add_comm]
    let e : ℕ ⊕ ℕ ≃ ℕ := {
      toFun := fun x => match x with | Sum.inl m => 2 * m | Sum.inr k => 2 * k + 1
      invFun := fun n => if n % 2 = 0 then Sum.inl (n / 2) else Sum.inr (n / 2)
      left_inv := fun x => by cases x with | inl m => simp | inr k => simp [Nat.add_mod]; omega
      right_inv := fun n => by
        by_cases h : n % 2 = 0 <;> simp [h] <;> omega
    }
    have hcomp : (∑' x : ℕ ⊕ ℕ, 1 / (e x : ℂ) ^ s) = ∑' n : ℕ, 1 / (n : ℂ) ^ s :=
      e.tsum_eq (fun n => 1 / (n : ℂ) ^ s)
    rw [← hcomp]
    rw [add_comm]
    have := Summable.tsum_sum (f := fun x : ℕ ⊕ ℕ => 1 / (e x : ℂ) ^ s) heven_sum hodd_sum
    simpa [e, add_comm] using this
  have heven_eq : (∑' k : ℕ, 1 / ((2 * k + 2 : ℕ) : ℂ) ^ s) =
      (2 : ℂ) ^ (-s) * (∑' n : ℕ, 1 / (n : ℂ) ^ s) := by
    rw [← hev_shift, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [Nat.cast_mul, Nat.cast_ofNat,
        show (2 : ℂ) * (m : ℂ) = ((2 : ℝ) : ℂ) * ((m : ℝ) : ℂ) by norm_num,
        Complex.mul_cpow_ofReal_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg m),
        one_div, mul_inv, Complex.cpow_neg, one_div]
    norm_num
  rw [zeta_eq_tsum_one_div_nat_cpow hs]
  unfold dirichletEta etaTerm
  rw [hodd_sum.tsum_sub heven_succ]
  have h2pow : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
    rw [show (1 - s : ℂ) = 1 + (-s) by ring, Complex.cpow_add _ _ (by norm_num : (2 : ℂ) ≠ 0),
        Complex.cpow_one]
  rw [h2pow]
  linear_combination -hzeta_split - 2 * heven_eq

/-- Folgerung für `zetaJ`: gilt die analytische Fortsetzung
    `η(x) = (1 - 2^(1 - x)) * ζ(x)` für reelles `x ∈ (0, 1)`, so verschwindet
    `zetaJ(s)` für kein reelles `s > -1` (insbesondere nicht für `s > -1/2`). -/
theorem zetaJ_ne_zero_of_real_gt_neg_one
    (hcont : ∀ x : ℝ, 0 < x → x < 1 →
      dirichletEta (x : ℂ) = (1 - (2 : ℂ) ^ (1 - (x : ℂ))) * riemannZeta (x : ℂ))
    {s : ℝ} (hs : -1 < s) : zetaJ (s : ℂ) ≠ 0 := by
  by_cases hnn : 0 ≤ s
  · exact zetaJ_ne_zero_of_re_nonneg (by simpa using hnn)
  · push Not at hnn
    have hs_ne : (s : ℂ) ≠ 0 := by exact_mod_cast ne_of_lt hnn
    rw [zetaJ_of_ne_zero hs_ne]
    refine mul_ne_zero hs_ne ?_
    have h1s_eq : (1 : ℂ) + (s : ℂ) = ((1 + s : ℝ) : ℂ) := by push_cast; ring
    rw [h1s_eq]
    intro hz
    have h := hcont (1 + s) (by linarith) (by linarith)
    rw [hz, mul_zero] at h
    exact dirichletEta_real_ne_zero (by linarith) h

end

end RH.A11.RealZeta
