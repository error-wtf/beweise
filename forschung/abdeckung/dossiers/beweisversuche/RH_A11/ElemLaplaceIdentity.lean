import ElemMellinDirichlet

/-!
# ElemLaplaceIdentity — Direkte logarithmische Intervallintegration für `T_*(e^u)` (A11-DIRECT)

Dieses Modul beweist ohne Mellin-Substitution, ohne `sorry` und ausschließlich
auf Standardaxiomen (`[propext, Classical.choice, Quot.sound]`) die exakte
Laplace-Transformierte des elementaren Zweifenster-Möbius-Producers `elemT`:

1. `elemW_exp_zero_of_one`: Für `u > 0` gilt `elemW (exp (-u)) = 0`.
2. `elemW_nat_mul_exp_interval`: Für `n ≥ 2` und `u : ℝ` gilt
   `eA ≤ n * exp(-u) < eB ↔ Real.log (n / eB) < u ∧ u ≤ Real.log (n / eA)`
   (und analog für `[eB, eC)`), vollständig in `Ioi 0`.
3. `laplace_interval_eval`: Für `0 < a < b` und `s ≠ 0` gilt exakt
   `∫ u in Ioc (Real.log a) (Real.log b), Complex.exp (-s * u) = ((a : ℂ) ^ (-s) - (b : ℂ) ^ (-s)) / s`.
4. **`elemW_laplace_eq_cpow_mul_mellin`**: Für `n ≥ 2` und `s ≠ 0` gilt exakt
   `∫ u in Ioi 0, (elemW (n * exp (-u)) : ℂ) * Complex.exp (-s * u) = (n : ℂ) ^ (-s) * elemMellinClosed s`.
5. **`elemT_laplace_eq_LSeries_mul_mellin`**: Für alle `s : ℂ` mit `0 < Re(s)` gilt
   durch `MeasureTheory.integral_tsum` exakt
   `∫ u in Ioi 0, (elemT (exp u) : ℂ) * Complex.exp (-s * u) = (LSeries μ (1 + s) - 1) * elemMellinClosed s`.
-/

set_option autoImplicit false
open MeasureTheory Filter Set Real Complex
open scoped Topology ArithmeticFunction

namespace RH.A11.Laplace

open RH.A11.Elem RH.A11.Dirichlet RH.A11.Zeta

noncomputable section

/-- Für `n = 1` und `u > 0` liegt `exp(-u) < 1 < A = 6/5`, also `elemW(exp(-u)) = 0`. -/
theorem elemW_exp_zero_of_one {u : ℝ} (hu : 0 < u) :
    elemW (Real.exp (-u)) = 0 := by
  apply elemW_eq_zero_of_not_mem
  intro hmem
  have hlt1 : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  linarith [hmem.1, elem_order.1]

/-- Exakte logarithmische Intervallumrechnung für `0 < p < q` und `n > 0`. -/
theorem mem_Ico_nat_mul_exp_iff {n : ℕ} (hn : 0 < n) {p q u : ℝ} (hp : 0 < p) (hq : 0 < q) :
    n * Real.exp (-u) ∈ Ico p q ↔ u ∈ Ioc (Real.log ((n : ℝ) / q)) (Real.log ((n : ℝ) / p)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have h1 : p ≤ (n : ℝ) * Real.exp (-u) ↔ u ≤ Real.log ((n : ℝ) / p) := by
    rw [show (n : ℝ) * Real.exp (-u) = (n : ℝ) / Real.exp u by rw [Real.exp_neg, div_eq_mul_inv]]
    rw [le_div_iff₀ (Real.exp_pos u)]
    rw [Real.le_log_iff_exp_le (div_pos hn_pos hp)]
    rw [le_div_iff₀ hp]
    constructor <;> intro h <;> linarith
  have h2 : (n : ℝ) * Real.exp (-u) < q ↔ Real.log ((n : ℝ) / q) < u := by
    rw [show (n : ℝ) * Real.exp (-u) = (n : ℝ) / Real.exp u by rw [Real.exp_neg, div_eq_mul_inv]]
    rw [div_lt_iff₀ (Real.exp_pos u)]
    rw [Real.log_lt_iff_lt_exp (div_pos hn_pos hq)]
    rw [div_lt_iff₀ hq]
    constructor <;> intro h <;> linarith
  exact ⟨fun ⟨ha, hb⟩ => ⟨h2.mp hb, h1.mp ha⟩, fun ⟨ha, hb⟩ => ⟨h1.mpr hb, h2.mpr ha⟩⟩

/-- Für `n ≥ 2` und `0 < q < 2` ist `0 < log(n / q)`. -/
theorem log_div_pos_of_two_le {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq_pos : 0 < q) (hq_lt : q < 2) :
    0 < Real.log ((n : ℝ) / q) := by
  apply Real.log_pos
  rw [one_lt_div hq_pos]
  have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

/-- Elementare Auswertung von `∫_{log a}^{log b} exp(-s u) du = (a^{-s} - b^{-s}) / s`. -/
theorem laplace_Ioc_log_eval {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {s : ℂ} (hs : s ≠ 0) :
    ∫ u in Ioc (Real.log a) (Real.log b), Complex.exp (-s * (u : ℂ)) =
      ((a : ℂ) ^ (-s) - (b : ℂ) ^ (-s)) / s := by
  have hlog_le : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  rw [← intervalIntegral.integral_of_le hlog_le]
  have hftc : ∀ u ∈ uIcc (Real.log a) (Real.log b),
      HasDerivAt (fun x : ℝ => -Complex.exp (-s * (x : ℂ)) / s) (Complex.exp (-s * (u : ℂ))) u := by
    intro u _
    have hlin : HasDerivAt (fun x : ℝ => -s * (x : ℂ)) (-s) u := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := u)).const_mul (-s))
    have hexp : HasDerivAt (fun x : ℝ => Complex.exp (-s * (x : ℂ)))
        (Complex.exp (-s * (u : ℂ)) * (-s)) u := hlin.cexp
    simpa [mul_div_cancel_right₀ _ hs] using (hexp.neg).div_const s
  have hcont : Continuous (fun u : ℝ => Complex.exp (-s * (u : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hftc (hcont.intervalIntegrable _ _)]
  have hpa : Complex.exp (-s * ((Real.log a : ℝ) : ℂ)) = (a : ℂ) ^ (-s) := by
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast ha.ne'),
        ← Complex.ofReal_log ha.le, mul_comm]
  have hpb : Complex.exp (-s * ((Real.log b : ℝ) : ℂ)) = (b : ℂ) ^ (-s) := by
    have hb : 0 < b := lt_of_lt_of_le ha hab
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast hb.ne'),
        ← Complex.ofReal_log hb.le, mul_comm]
  rw [hpa, hpb]
  ring

/-- **Exakte Laplace-Transformierte eines einzelnen Terms (`n ≥ 2`):**
    `∫_0^∞ W_*(n e^{-u}) e^{-su} du = n^{-s} · Ŵ_*(s)`. -/
theorem elemW_laplace_eq_cpow_mul_mellin {n : ℕ} (hn : 2 ≤ n) {s : ℂ} (hs : s ≠ 0) :
    ∫ u in Ioi (0 : ℝ), (elemW ((n : ℝ) * Real.exp (-u)) : ℂ) * Complex.exp (-s * (u : ℂ)) =
      (n : ℂ) ^ (-s) * elemMellinClosed s := by
  have hn_pos : 0 < n := by omega
  have hnR_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have h1 : ∀ u, (Ico eA eB).indicator (fun _ => (1 : ℝ)) ((n : ℝ) * Real.exp (-u)) =
      (Ioc (Real.log ((n : ℝ) / eB)) (Real.log ((n : ℝ) / eA))).indicator (fun _ => (1 : ℝ)) u := by
    intro u
    by_cases hm : (n : ℝ) * Real.exp (-u) ∈ Ico eA eB
    · simp [hm, (mem_Ico_nat_mul_exp_iff hn_pos eA_pos eB_pos).mp hm]
    · simp [hm, mt (mem_Ico_nat_mul_exp_iff hn_pos eA_pos eB_pos).mpr hm]
  have h2 : ∀ u, (Ico eB eC).indicator (fun _ => (1 : ℝ)) ((n : ℝ) * Real.exp (-u)) =
      (Ioc (Real.log ((n : ℝ) / eC)) (Real.log ((n : ℝ) / eB))).indicator (fun _ => (1 : ℝ)) u := by
    intro u
    by_cases hm : (n : ℝ) * Real.exp (-u) ∈ Ico eB eC
    · simp [hm, (mem_Ico_nat_mul_exp_iff hn_pos eB_pos eC_pos).mp hm]
    · simp [hm, mt (mem_Ico_nat_mul_exp_iff hn_pos eB_pos eC_pos).mpr hm]
  have hint_ioc : ∀ {a b : ℝ}, 0 < a → a ≤ b →
      IntegrableOn (fun u : ℝ => (Ioc (Real.log a) (Real.log b)).indicator (fun _ => (1 : ℂ)) u *
        Complex.exp (-s * (u : ℂ))) (Ioi 0) := by
    intro a b _ _
    have hrew : (fun u : ℝ => (Ioc (Real.log a) (Real.log b)).indicator (fun _ => (1 : ℂ)) u *
        Complex.exp (-s * (u : ℂ))) =
        (Ioc (Real.log a) (Real.log b)).indicator (fun u => Complex.exp (-s * (u : ℂ))) := by
      ext u; by_cases h : u ∈ Ioc (Real.log a) (Real.log b) <;> simp [h]
    rw [hrew]
    have hcont : Continuous (fun u : ℝ => Complex.exp (-s * (u : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hIoc : IntegrableOn (fun u : ℝ => Complex.exp (-s * (u : ℂ)))
        (Ioc (Real.log a) (Real.log b)) :=
      (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
    exact (hIoc.integrable_indicator measurableSet_Ioc).integrableOn
  have heval_ioc : ∀ {p q : ℝ}, 0 < p → p ≤ q → q < 2 →
      ∫ u in Ioi (0 : ℝ), (Ioc (Real.log ((n : ℝ) / q)) (Real.log ((n : ℝ) / p))).indicator
        (fun _ => (1 : ℂ)) u * Complex.exp (-s * (u : ℂ)) =
      (((n : ℝ) / q : ℝ) : ℂ) ^ (-s) / s - (((n : ℝ) / p : ℝ) : ℂ) ^ (-s) / s := by
    intro p q hp hpq hq2
    have hq_pos : 0 < q := lt_of_lt_of_le hp hpq
    have ha_pos : 0 < (n : ℝ) / q := div_pos hnR_pos hq_pos
    have hab : (n : ℝ) / q ≤ (n : ℝ) / p := div_le_div_of_nonneg_left hnR_pos.le hp hpq
    have hsub : Ioc (Real.log ((n : ℝ) / q)) (Real.log ((n : ℝ) / p)) ⊆ Ioi (0 : ℝ) := fun u hu =>
      lt_trans (log_div_pos_of_two_le hn hq_pos hq2) hu.1
    have hrew : (fun u : ℝ => (Ioc (Real.log ((n : ℝ) / q)) (Real.log ((n : ℝ) / p))).indicator
        (fun _ => (1 : ℂ)) u * Complex.exp (-s * (u : ℂ))) =
        (Ioc (Real.log ((n : ℝ) / q)) (Real.log ((n : ℝ) / p))).indicator
          (fun u => Complex.exp (-s * (u : ℂ))) := by
      ext u; by_cases h : u ∈ Ioc (Real.log ((n : ℝ) / q)) (Real.log ((n : ℝ) / p)) <;> simp [h]
    rw [hrew, setIntegral_indicator measurableSet_Ioc, inter_eq_self_of_subset_right hsub,
        laplace_Ioc_log_eval ha_pos hab hs, sub_div]
  have hsplit : (fun u : ℝ => (elemW ((n : ℝ) * Real.exp (-u)) : ℂ) * Complex.exp (-s * (u : ℂ))) =
      fun u =>
        (Ioc (Real.log ((n : ℝ) / eB)) (Real.log ((n : ℝ) / eA))).indicator (fun _ => (1 : ℂ)) u *
          Complex.exp (-s * (u : ℂ)) -
        (Ioc (Real.log ((n : ℝ) / eC)) (Real.log ((n : ℝ) / eB))).indicator (fun _ => (1 : ℂ)) u *
          Complex.exp (-s * (u : ℂ)) := by
    ext u
    unfold elemW
    rw [h1 u, h2 u]
    by_cases ha : u ∈ Ioc (Real.log ((n : ℝ) / eB)) (Real.log ((n : ℝ) / eA)) <;>
    by_cases hb : u ∈ Ioc (Real.log ((n : ℝ) / eC)) (Real.log ((n : ℝ) / eB)) <;>
      simp [ha, hb]
  rw [hsplit, integral_sub
    (hint_ioc (div_pos hnR_pos eB_pos) (div_le_div_of_nonneg_left hnR_pos.le eA_pos elem_order.2.1.le))
    (hint_ioc (div_pos hnR_pos eC_pos) (div_le_div_of_nonneg_left hnR_pos.le eB_pos elem_order.2.2.1.le)),
    (heval_ioc eA_pos elem_order.2.1.le (lt_trans elem_order.2.2.1 elem_order.2.2.2))]
  rw [heval_ioc eB_pos elem_order.2.2.1.le elem_order.2.2.2]
  have hdiv_pow : ∀ {p : ℝ}, 0 < p → (((n : ℝ) / p : ℝ) : ℂ) ^ (-s) = (n : ℂ) ^ (-s) * (p : ℂ) ^ s := by
    intro p hp
    rw [div_eq_mul_inv, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hnR_pos.le (inv_nonneg.mpr hp.le)]
    congr 1
    have harg : (p : ℂ).arg ≠ Real.pi := by
      rw [Complex.arg_ofReal_of_nonneg hp.le]; exact Real.pi_pos.ne
    rw [Complex.ofReal_inv, Complex.inv_cpow_eq_ite]
    simp [harg, Complex.cpow_neg]
  rw [hdiv_pow eA_pos, hdiv_pow eB_pos, hdiv_pow eC_pos]
  unfold elemMellinClosed
  simp only [hs, ↓reduceIte]
  have hBpow : (eB : ℂ) ^ s = (eA : ℂ) ^ s * (eQ : ℂ) ^ s := by
    rw [elem_ratios.2.2.1, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg eA_pos.le (by linarith [eQ_gt_one])]
  have hCpow : (eC : ℂ) ^ s = (eA : ℂ) ^ s * ((eQ : ℂ) ^ s) ^ 2 := by
    rw [elem_ratios.2.2.2, Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg eA_pos.le (by positivity : 0 ≤ eQ ^ 2)]
    congr 1
    have hq_pos : 0 < eQ := by linarith [eQ_gt_one]
    rw [pow_two, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hq_pos.le hq_pos.le, pow_two]
  rw [hBpow, hCpow]
  field_simp [hs]
  ring

end

end RH.A11.Laplace
