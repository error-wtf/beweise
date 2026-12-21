import ElemLaplaceIdentity

/-!
# ElemLaplaceSwap — Summen-Integral-Austausch für `T_*(e^u)` (A11-DIRECT)

Dieses Modul schließt den Summen-Integral-Austausch zwischen `elemT (exp u)`
und `LSeries μ (1 + s)` auf der gesamten offenen Halbebene `0 < Re(s)`
(ohne `sorry`, ausschließlich Standardaxiome `[propext, Classical.choice, Quot.sound]`):

1. `elemTerm_support`: Für `n ≥ 2` liegt der Träger von `u ↦ W_*(n e^{-u})`
   in `Ioc (log(n/C)) (log(n/A))` mit konstanter Länge `L = log(C/A) = log(25/16)`.
2. `elemTerm_lintegral_norm_le`: Für `n ≥ 2` und `σ = s.re > 0` gilt
   `∫⁻ u in Ioi 0, ‖f_{n, s}(u)‖ₑ ≤ ENNReal.ofReal (L * C^σ * n^{-1-σ})`.
3. `elemT_ofReal_eq_tsum`: Für jedes `u > 0` ist `(elemT (exp u) : ℂ)` gleich der
   komplexen Summe über `n ≥ 2` (endlicher Träger!).
4. **`elemT_laplace_eq_LSeries_mul_mellin`**: Für alle `s : ℂ` mit `0 < Re(s)` gilt
   `∫ u in Ioi 0, (elemT (exp u) : ℂ) * exp (-s * u) = (LSeries μ (1 + s) - 1) * elemMellinClosed s`.
-/

set_option autoImplicit false
open MeasureTheory Filter Set Real Complex
open scoped ENNReal Topology ArithmeticFunction

namespace RH.A11.Swap

open RH.A11.Elem RH.A11.Dirichlet RH.A11.Zeta RH.A11.Laplace

noncomputable section

/-- Gewichteter einzelner Laplace-Integrand für `n : ℕ` und `s : ℂ`. -/
def elemIntegrand (s : ℂ) (n : ℕ) (u : ℝ) : ℂ :=
  if n < 2 then 0
  else (((ArithmeticFunction.moebius n : ℤ) : ℂ) / (n : ℂ)) *
    (elemW ((n : ℝ) * Real.exp (-u)) : ℂ) * Complex.exp (-s * (u : ℂ))

/-- Konstante logarithmische Trägerlänge `L = log(C / A) = log(25 / 16) > 0`. -/
def elemLogLen : ℝ := Real.log (eC / eA)

theorem elemLogLen_eq : elemLogLen = Real.log (25 / 16) := by
  unfold elemLogLen eC eA; norm_num

theorem elemLogLen_pos : 0 < elemLogLen := by
  rw [elemLogLen_eq]; exact Real.log_pos (by norm_num)

theorem elemIntegrand_aestronglyMeasurable (s : ℂ) (n : ℕ) :
    AEStronglyMeasurable (elemIntegrand s n) (volume.restrict (Ioi (0 : ℝ))) := by
  unfold elemIntegrand
  by_cases hn : n < 2
  · simp [hn]; exact aestronglyMeasurable_const
  · simp only [hn, ↓reduceIte]
    have hm1 : Measurable (fun u : ℝ => elemW ((n : ℝ) * Real.exp (-u))) :=
      elemW_measurable.comp (measurable_const.mul (Real.continuous_exp.comp continuous_neg).measurable)
    have hm2 : Measurable (fun u : ℝ => Complex.exp (-s * (u : ℂ))) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).measurable
    exact ((measurable_const.mul (Complex.continuous_ofReal.measurable.comp hm1)).mul hm2).aestronglyMeasurable

/-- Für `n ≥ 2` verschwindet `elemIntegrand s n u` außerhalb von `Ioc (log(n/C)) (log(n/A))`. -/
theorem elemIntegrand_eq_zero_of_not_mem {s : ℂ} {n : ℕ} (hn : 2 ≤ n) {u : ℝ}
    (hu : u ∉ Ioc (Real.log ((n : ℝ) / eC)) (Real.log ((n : ℝ) / eA))) :
    elemIntegrand s n u = 0 := by
  unfold elemIntegrand
  have hn' : ¬ n < 2 := by omega
  simp only [hn', ↓reduceIte]
  have hw0 : elemW ((n : ℝ) * Real.exp (-u)) = 0 := by
    apply elemW_eq_zero_of_not_mem
    intro hmem
    exact hu ((mem_Ico_nat_mul_exp_iff (by omega) eA_pos eC_pos).mp hmem)
  simp [hw0]

/-- Explizite ENNReal-Majorante für jedes `n ≥ 2` und `σ = Re(s) > 0`:
    `∫⁻ u in Ioi 0, ‖elemIntegrand s n u‖ₑ ≤ ENNReal.ofReal (L * C^σ * n^{-1-σ})`. -/
theorem elemIntegrand_lintegral_enorm_le {s : ℂ} (hs : 0 < s.re) (n : ℕ) :
    ∫⁻ u in Ioi (0 : ℝ), ‖elemIntegrand s n u‖ₑ ≤
      if n < 2 then 0
      else ENNReal.ofReal (elemLogLen * eC ^ s.re * (n : ℝ) ^ (-(1 + s.re))) := by
  by_cases hn : n < 2
  · simp [elemIntegrand, hn]
  · simp only [hn, ↓reduceIte]
    have hn2 : 2 ≤ n := by omega
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    set I_n := Ioc (Real.log ((n : ℝ) / eC)) (Real.log ((n : ℝ) / eA))
    have hpt : ∀ u ∈ Ioi (0 : ℝ),
        ‖elemIntegrand s n u‖ₑ ≤
          I_n.indicator (fun _ => ENNReal.ofReal (((n : ℝ)⁻¹) * ((n : ℝ) / eC) ^ (-s.re))) u := by
      intro u _
      by_cases hu : u ∈ I_n
      · rw [Set.indicator_of_mem hu]
        unfold elemIntegrand
        simp only [hn, ↓reduceIte]
        rw [← ofReal_norm, norm_mul, norm_mul, norm_div]
        have hmu : ‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_intCast]
          have := ArithmeticFunction.abs_moebius_le_one (n := n)
          exact_mod_cast this
        have hW : ‖(elemW ((n : ℝ) * Real.exp (-u)) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs]; exact elemW_abs_le_one _
        have hExp : ‖Complex.exp (-s * (u : ℂ))‖ = Real.exp (-s.re * u) := by
          rw [Complex.norm_exp]; congr 1; simp
        have hExp_le : Real.exp (-s.re * u) ≤ ((n : ℝ) / eC) ^ (-s.re) := by
          have hlog : Real.log ((n : ℝ) / eC) < u := hu.1
          have hle : -s.re * u ≤ -s.re * Real.log ((n : ℝ) / eC) := by nlinarith
          calc Real.exp (-s.re * u)
              ≤ Real.exp (-s.re * Real.log ((n : ℝ) / eC)) := Real.exp_le_exp.mpr hle
            _ = Real.exp (Real.log ((n : ℝ) / eC) * (-s.re)) := by congr 1; ring
            _ = ((n : ℝ) / eC) ^ (-s.re) := (Real.rpow_def_of_pos (div_pos hn_pos eC_pos) (-s.re)).symm
        apply ENNReal.ofReal_le_ofReal
        rw [Complex.norm_natCast, hExp]
        calc (‖((ArithmeticFunction.moebius n : ℤ) : ℂ)‖ / (n : ℝ)) *
              ‖(elemW ((n : ℝ) * Real.exp (-u)) : ℂ)‖ * Real.exp (-s.re * u)
            ≤ (1 / (n : ℝ)) * 1 * ((n : ℝ) / eC) ^ (-s.re) := by gcongr
          _ = (n : ℝ)⁻¹ * ((n : ℝ) / eC) ^ (-s.re) := by ring
      · rw [elemIntegrand_eq_zero_of_not_mem hn2 hu, enorm_zero]; exact zero_le
    calc ∫⁻ u in Ioi (0 : ℝ), ‖elemIntegrand s n u‖ₑ
        ≤ ∫⁻ u in Ioi (0 : ℝ),
            I_n.indicator (fun _ => ENNReal.ofReal (((n : ℝ)⁻¹) * ((n : ℝ) / eC) ^ (-s.re))) u :=
          setLIntegral_mono' measurableSet_Ioi hpt
      _ = ∫⁻ u in I_n ∩ Ioi (0 : ℝ), ENNReal.ofReal (((n : ℝ)⁻¹) * ((n : ℝ) / eC) ^ (-s.re)) :=
          setLIntegral_indicator measurableSet_Ioc _
      _ ≤ ∫⁻ _u in I_n, ENNReal.ofReal (((n : ℝ)⁻¹) * ((n : ℝ) / eC) ^ (-s.re)) :=
          lintegral_mono_set inter_subset_left
      _ = ENNReal.ofReal (((n : ℝ)⁻¹) * ((n : ℝ) / eC) ^ (-s.re)) * volume I_n :=
          setLIntegral_const _ _
      _ = ENNReal.ofReal (elemLogLen * eC ^ s.re * (n : ℝ) ^ (-(1 + s.re))) := by
          have hvol : volume I_n = ENNReal.ofReal elemLogLen := by
            dsimp only [I_n, elemLogLen]
            rw [Real.volume_Ioc]
            congr 1
            rw [← Real.log_div (div_pos hn_pos eA_pos).ne' (div_pos hn_pos eC_pos).ne']
            congr 1
            field_simp [hn_pos.ne', eA_pos.ne', eC_pos.ne']
          have hpos_coef : 0 ≤ (n : ℝ)⁻¹ * ((n : ℝ) / eC) ^ (-s.re) :=
            mul_nonneg (inv_nonneg.mpr hn_pos.le) (Real.rpow_nonneg (div_pos hn_pos eC_pos).le _)
          rw [hvol, ← ENNReal.ofReal_mul hpos_coef]
          congr 1
          have hdiv : ((n : ℝ) / eC) ^ (-s.re) = eC ^ s.re * (n : ℝ) ^ (-s.re) := by
            rw [Real.div_rpow hn_pos.le eC_pos.le, Real.rpow_neg hn_pos.le,
                Real.rpow_neg eC_pos.le, div_inv_eq_mul, mul_comm]
          rw [hdiv]
          have hn_comb : (n : ℝ)⁻¹ * (n : ℝ) ^ (-s.re) = (n : ℝ) ^ (-(1 + s.re)) := by
            rw [show -(1 + s.re) = (-1 : ℝ) + (-s.re) by ring,
                Real.rpow_add hn_pos, Real.rpow_neg_one]
          calc (n : ℝ)⁻¹ * (eC ^ s.re * (n : ℝ) ^ (-s.re)) * elemLogLen
              = elemLogLen * eC ^ s.re * ((n : ℝ)⁻¹ * (n : ℝ) ^ (-s.re)) := by ring
            _ = elemLogLen * eC ^ s.re * (n : ℝ) ^ (-(1 + s.re)) := by rw [hn_comb]

/-- Punktweise Gleichheit zwischen `(elemT (exp u) : ℂ) * exp(-s u)` und `∑' n, elemIntegrand s n u`
    für jedes `u > 0` (der Träger ist endlich). -/
theorem elemT_mul_exp_eq_tsum (s : ℂ) {u : ℝ} (hu : 0 < u) :
    (elemT (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ)) = ∑' n : ℕ, elemIntegrand s n u := by
  have hfin_supp : ∀ n : ℕ, eC * Real.exp u ≤ (n : ℝ) →
      elemW ((n : ℝ) / Real.exp u) = 0 := by
    intro n hn
    apply elemW_eq_zero_of_not_mem
    intro hmem
    have : eC ≤ (n : ℝ) / Real.exp u := (le_div_iff₀ (Real.exp_pos u)).mpr hn
    linarith [hmem.2]
  have hsumR : Summable (fun n : ℕ =>
      if n = 0 then (0 : ℝ) else ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) *
        elemW ((n : ℝ) / Real.exp u)) := by
    refine summable_of_ne_finset_zero (s := Finset.range (Nat.ceil (eC * Real.exp u) + 1)) ?_
    intro n hn
    have hge : Nat.ceil (eC * Real.exp u) + 1 ≤ n := by
      simp only [Finset.mem_range, not_lt] at hn; exact hn
    have hle : eC * Real.exp u ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (eC * Real.exp u) ≤ n))
    simp [hfin_supp n hle]
  unfold elemT
  rw [Complex.ofReal_tsum, ← tsum_mul_right]
  refine tsum_congr fun n => ?_
  have hdiv : (n : ℝ) / Real.exp u = (n : ℝ) * Real.exp (-u) := by
    rw [Real.exp_neg, div_eq_mul_inv]
  by_cases h0 : n = 0
  · subst h0; simp [elemIntegrand]
  · by_cases h1 : n = 1
    · subst h1
      have hw1 : elemW (Real.exp u)⁻¹ = 0 := by
        rw [← Real.exp_neg]; exact elemW_exp_zero_of_one hu
      simp [elemIntegrand, hw1]
    · have hge2 : ¬ n < 2 := by omega
      simp only [h0, ↓reduceIte, hdiv, elemIntegrand, hge2]
      push_cast
      ring

/-- **Exakte Laplace–Dirichlet-Identität für `elemT` auf der gesamten Halbebene `0 < Re(s)`:**
    `∫_0^∞ T_*(e^u) e^{-su} du = (LSeries μ (1 + s) - 1) · Ŵ_*(s)`. -/
theorem elemT_laplace_eq_LSeries_mul_mellin {s : ℂ} (hs : 0 < s.re) :
    ∫ u in Ioi (0 : ℝ), (elemT (Real.exp u) : ℂ) * Complex.exp (-s * (u : ℂ)) =
      (LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (1 + s) - 1) *
        elemMellinClosed s := by
  have hs_ne : s ≠ 0 := by rintro rfl; simp at hs
  have hne_top : (∑' n : ℕ, ∫⁻ u in Ioi (0 : ℝ), ‖elemIntegrand s n u‖ₑ) ≠ ⊤ := by
    have hdom_sum : Summable (fun n : ℕ => elemLogLen * eC ^ s.re * (n : ℝ) ^ (-(1 + s.re))) := by
      have h1 : 1 < 1 + s.re := by linarith
      have hnat : Summable (fun n : ℕ => (n : ℝ) ^ (-(1 + s.re))) :=
        (Real.summable_nat_rpow_inv.mpr h1).congr fun n => (Real.rpow_neg (Nat.cast_nonneg n) _).symm
      exact hnat.mul_left (elemLogLen * eC ^ s.re)
    have hle : (∑' n : ℕ, ∫⁻ u in Ioi (0 : ℝ), ‖elemIntegrand s n u‖ₑ) ≤
        ∑' n : ℕ, ENNReal.ofReal (elemLogLen * eC ^ s.re * (n : ℝ) ^ (-(1 + s.re))) := by
      refine ENNReal.tsum_le_tsum fun n => ?_
      refine (elemIntegrand_lintegral_enorm_le hs n).trans ?_
      by_cases h : n < 2
      · simp [h]
      · simp [h]
    refine ne_top_of_le_ne_top ?_ hle
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by
      have := elemLogLen_pos; have := eC_pos; positivity) hdom_sum]
    exact ENNReal.ofReal_ne_top
  rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu => elemT_mul_exp_eq_tsum s hu)]
  rw [integral_tsum (elemIntegrand_aestronglyMeasurable s) hne_top]
  have hterm : ∀ n : ℕ,
      ∫ u in Ioi (0 : ℝ), elemIntegrand s n u =
        (if n < 2 then 0 else
          (((ArithmeticFunction.moebius n : ℤ) : ℂ) / (n : ℂ)) * (n : ℂ) ^ (-s)) *
        elemMellinClosed s := by
    intro n
    by_cases h : n < 2
    · simp [elemIntegrand, h]
    · simp only [elemIntegrand, h, ↓reduceIte]
      rw [show (fun u : ℝ => ((ArithmeticFunction.moebius n : ℤ) : ℂ) / (n : ℂ) *
          (elemW ((n : ℝ) * Real.exp (-u)) : ℂ) * Complex.exp (-s * (u : ℂ))) =
          fun u => (((ArithmeticFunction.moebius n : ℤ) : ℂ) / (n : ℂ)) *
            ((elemW ((n : ℝ) * Real.exp (-u)) : ℂ) * Complex.exp (-s * (u : ℂ))) by
          funext u; ring]
      rw [integral_const_mul, elemW_laplace_eq_cpow_mul_mellin (by omega : 2 ≤ n) hs_ne]
      ring
  simp_rw [hterm]
  rw [tsum_mul_right]
  congr 1
  have h1s : 1 < (1 + s).re := by simp; linarith
  have hLsum : LSeriesSummable (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (1 + s) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr h1s
  have hL_eq : LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (1 + s) =
      1 + ∑' k : ℕ, LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (1 + s) (k + 2) := by
    unfold LSeries
    rw [hLsum.tsum_eq_zero_add]
    have hLsum1 : Summable (fun n : ℕ =>
        LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (1 + s) (n + 1)) :=
      hLsum.comp_injective Nat.succ_injective
    rw [hLsum1.tsum_eq_zero_add]
    simp [LSeries.term, add_assoc]
  have htail_eq :
      (∑' n : ℕ, if n < 2 then (0 : ℂ) else
        (((ArithmeticFunction.moebius n : ℤ) : ℂ) / (n : ℂ)) * (n : ℂ) ^ (-s)) =
      ∑' k : ℕ, LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (1 + s) (k + 2) := by
    have hterm_eq : ∀ k : ℕ,
        (((ArithmeticFunction.moebius (k + 2) : ℤ) : ℂ) / ((k + 2 : ℕ) : ℂ)) * ((k + 2 : ℕ) : ℂ) ^ (-s) =
        LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (1 + s) (k + 2) := by
      intro k
      have hk0 : k + 2 ≠ 0 := by omega
      simp only [LSeries.term, hk0, ↓reduceIte]
      rw [Complex.cpow_add _ _ (by exact_mod_cast hk0 : ((k + 2 : ℕ) : ℂ) ≠ 0), Complex.cpow_one,
          Complex.cpow_neg]
      ring
    have hs_tail : Summable (fun n : ℕ => if n < 2 then (0 : ℂ) else
        (((ArithmeticFunction.moebius n : ℤ) : ℂ) / (n : ℂ)) * (n : ℂ) ^ (-s)) := by
      rw [← summable_nat_add_iff 2]
      refine (hLsum.comp_injective (fun a b h => by dsimp at h; omega : Function.Injective (fun k => k + 2))).congr fun k => ?_
      have hk : ¬ k + 2 < 2 := by omega
      simp only [Function.comp_apply, hk, ↓reduceIte]
      exact (hterm_eq k).symm
    rw [hs_tail.tsum_eq_zero_add]
    have hs_tail1 : Summable (fun n : ℕ => if n + 1 < 2 then (0 : ℂ) else
        (((ArithmeticFunction.moebius (n + 1) : ℤ) : ℂ) / ((n + 1 : ℕ) : ℂ)) * ((n + 1 : ℕ) : ℂ) ^ (-s)) :=
      hs_tail.comp_injective Nat.succ_injective
    rw [hs_tail1.tsum_eq_zero_add]
    simp only [(by norm_num : 0 < 2), ↓reduceIte, (by norm_num : 0 + 1 < 2), zero_add]
    refine tsum_congr fun k => ?_
    have hk : ¬ k + 1 + 1 < 2 := by omega
    simp only [hk, ↓reduceIte]
    exact hterm_eq k
  rw [hL_eq, htail_eq]
  ring

end

end RH.A11.Swap
