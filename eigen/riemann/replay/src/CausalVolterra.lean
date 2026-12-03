import LocalVolterra

open Finset Real MeasureTheory
open scoped ArithmeticFunction.Moebius

namespace RHResearch.CausalVolterra

noncomputable def g (v : ℝ) : ℝ := if 0 ≤ v then 1 - v else 0
noncomputable def b (v : ℝ) : ℝ := if 0 ≤ v then exp v else 0

private theorem pair_indicator (t a d c : ℝ) :
    (fun u => g (u-a) * (c * b (t-u-d))) =
      (Set.Icc a (t-d)).indicator (fun u => (1-(u-a)) * (c * exp (t-u-d))) := by
  funext u
  simp only [g, b]
  by_cases ha : a ≤ u <;> by_cases hd : u ≤ t-d
  all_goals
    have ha' : 0 ≤ u-a ↔ a ≤ u := sub_nonneg
    have hd' : 0 ≤ t-u-d ↔ u ≤ t-d := by constructor <;> intro h <;> linarith
    simp [ha', hd', ha, hd, Set.indicator, Set.mem_Icc]

theorem pair_integrable (t a d c : ℝ) :
    IntervalIntegrable (fun u => g (u-a) * (c * b (t-u-d))) volume 0 t := by
  rw [pair_indicator, intervalIntegrable_iff]
  have hc : Continuous (fun u : ℝ => (1-(u-a)) * (c * exp (t-u-d))) := by fun_prop
  exact ((hc.integrableOn_Icc).mono_set Set.uIoc_subset_uIcc).indicator measurableSet_Icc

/-- The nonoverlapping support gives zero, not an integral with reversed bounds. -/
theorem causal_pair (t a d c : ℝ) (ht : 0 ≤ t) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    (∫ u in (0 : ℝ)..t, g (u-a) * (c * b (t-u-d))) = c * max 0 (t-a-d) := by
  rw [pair_indicator, intervalIntegral.integral_of_le ht, ← integral_Icc_eq_integral_Ioc,
    integral_indicator measurableSet_Icc, Measure.restrict_restrict measurableSet_Icc]
  have hs : Set.Icc a (t-d) ∩ Set.Icc 0 t = Set.Icc a (t-d) := by
    apply Set.inter_eq_left.mpr
    intro x hx
    exact ⟨le_trans ha hx.1, by linarith [hx.2]⟩
  rw [hs]
  by_cases h : a ≤ t-d
  · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h,
      LocalVolterra.shifted_pair, max_eq_right (by linarith)]
  · rw [Set.Icc_eq_empty h, max_eq_left (by linarith), mul_zero]
    simp

private theorem log_le_iff_floor {n : ℕ} (hn : 0 < n) (x : ℝ) :
    log (n : ℝ) ≤ x ↔ n ≤ ⌊exp x⌋₊ := by
  have hp : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.exp_le_exp, Real.exp_log hp, Nat.le_floor_iff (exp_pos x).le]

private theorem prefix_sum {K : ℕ} {x : ℝ} (hK : ⌊exp x⌋₊ ≤ K) (F : ℕ → ℝ) :
    (∑ n ∈ Icc 1 K, if log (n : ℝ) ≤ x then F n else 0) = ∑ n ∈ Icc 1 ⌊exp x⌋₊, F n := by
  rw [← sum_filter]
  congr 1
  ext n
  simp only [mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hn, _⟩, h⟩
    exact ⟨hn, (log_le_iff_floor hn x).mp h⟩
  · rintro ⟨hn, h⟩
    exact ⟨⟨hn, h.trans hK⟩, (log_le_iff_floor hn x).mpr h⟩

private theorem floor_mono_exp {x t : ℝ} (h : x ≤ t) : ⌊exp x⌋₊ ≤ ⌊exp t⌋₊ :=
  Nat.floor_mono (Real.exp_le_exp.mpr h)

private theorem sum_range_shift (F : ℕ → ℝ) (K : ℕ) :
    (∑ j ∈ range K, F (j+1)) = ∑ n ∈ Icc 1 K, F n := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hs : insert (k+1) (Icc 1 k) = Icc 1 (k+1) := by
      ext n; simp only [mem_insert, mem_Icc]; omega
    rw [sum_range_succ, ih, ← hs, sum_insert (by simp), add_comm]

theorem kernel_expansion {u t : ℝ} (hu : u ≤ t) :
    FactorialKernel.kernel u = ∑ n ∈ Icc 1 ⌊exp t⌋₊, g (u - log (n : ℝ)) := by
  simp only [g, sub_nonneg]
  rw [prefix_sum (floor_mono_exp hu)]
  unfold FactorialKernel.kernel
  rw [FactorialKernel.cell_eq_sum]
  exact sum_range_shift (fun n => 1 - (u - log (n : ℝ))) _

theorem h_expansion {u t : ℝ} (hu : u ≤ t) :
    LocalArithmetic.hKernel u = ∑ n ∈ Icc 1 ⌊exp t⌋₊, (μ n : ℝ) * b (u - log (n : ℝ)) := by
  simp only [b, mul_ite, mul_zero, sub_nonneg]
  rw [prefix_sum (floor_mono_exp hu)]
  unfold LocalArithmetic.hKernel LocalArithmetic.hCell
  rw [mul_sum]
  apply sum_congr rfl
  intro n hn
  have hp : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
  rw [Real.exp_sub, Real.exp_log hp]
  ring

private theorem prod_log (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    log ((m*n : ℕ) : ℝ) = log (m : ℝ) + log (n : ℝ) := by
  rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hm.ne') (by exact_mod_cast hn.ne')]

private theorem integrate_rectangle (t : ℝ) (ht : 0 ≤ t) (K : ℕ) :
    (∫ u in (0 : ℝ)..t, ∑ p ∈ Icc 1 K ×ˢ Icc 1 K,
      g (u-log (p.1 : ℝ)) * ((μ p.2 : ℝ) * b (t-u-log (p.2 : ℝ)))) =
    ∑ p ∈ Icc 1 K ×ˢ Icc 1 K, (μ p.2 : ℝ) * max 0 (t-log ((p.1*p.2 : ℕ) : ℝ)) := by
  rw [intervalIntegral.integral_finsetSum (fun p _ => pair_integrable t _ _ _)]
  apply sum_congr rfl
  intro p hp
  obtain ⟨hl,hr⟩ := mem_product.mp hp
  have hl' : 0 < p.1 := (mem_Icc.mp hl).1
  have hr' : 0 < p.2 := (mem_Icc.mp hr).1
  rw [causal_pair t _ _ _ ht (log_nonneg (by exact_mod_cast hl')) (log_nonneg (by exact_mod_cast hr')),
    prod_log _ _ hl' hr']
  rw [sub_sub]

private theorem collapse_rectangle (t : ℝ) (ht : 0 ≤ t) :
    (∑ p ∈ Icc 1 ⌊exp t⌋₊ ×ˢ Icc 1 ⌊exp t⌋₊,
      (μ p.2 : ℝ) * max 0 (t-log ((p.1*p.2 : ℕ) : ℝ))) = t := by
  let K := ⌊exp t⌋₊
  let s := Icc 1 K ×ˢ Icc 1 K
  let f : ℕ × ℕ → ℝ := fun p => (μ p.2 : ℝ) * max 0 (t-log ((p.1*p.2 : ℕ) : ℝ))
  let pr : ℕ × ℕ → ℕ := fun p => p.1*p.2
  change ∑ p ∈ s, f p = t
  have hz : ∀ p ∈ s, pr p ∉ Icc 1 K → f p = 0 := by
    intro p hp hout
    obtain ⟨hl,hr⟩ := mem_product.mp hp
    have hpos : 0 < pr p := Nat.mul_pos (mem_Icc.mp hl).1 (mem_Icc.mp hr).1
    have hbig : ¬ pr p ≤ K := fun hh => hout (mem_Icc.mpr ⟨hpos,hh⟩)
    have hlog := lt_of_not_ge (mt (log_le_iff_floor hpos t).mp hbig)
    dsimp [f]
    rw [max_eq_left (by dsimp [pr] at hlog; linarith), mul_zero]
  calc
    _ = ∑ p ∈ s.filter (fun p => pr p ∈ Icc 1 K), f p := (sum_filter_of_ne (by
      intro p hp hne; exact Classical.byContradiction (fun h => hne (hz p hp h)))).symm
    _ = ∑ k ∈ Icc 1 K, ∑ p ∈ k.divisorsAntidiagonal, f p := by
      rw [← sum_fiberwise_eq_sum_filter s (Icc 1 K) pr f]
      apply sum_congr rfl
      intro k hk
      have hk0 := (mem_Icc.mp hk).1
      have hKK := (mem_Icc.mp hk).2
      rw [Nat.divisorsAntidiagonal_eq_prod_filter_of_le (Nat.ne_of_gt hk0) hKK]
      have hset : Icc 1 K = Ioc 0 K := by ext n; simp only [mem_Icc,mem_Ioc]; omega
      rw [show s = Ioc 0 K ×ˢ Ioc 0 K by simp [s,hset]]
    _ = ∑ k ∈ Icc 1 K, (∑ m ∈ k.divisors, (μ m : ℝ)) * (t - log (k : ℝ)) := by
      apply sum_congr rfl
      intro k hk
      have hklog := (log_le_iff_floor (mem_Icc.mp hk).1 t).mpr (mem_Icc.mp hk).2
      rw [sum_mul]
      calc
        _ = ∑ p ∈ k.divisorsAntidiagonal, (μ p.2 : ℝ) * (t-log (k : ℝ)) := by
          apply sum_congr rfl
          intro p hp
          have he := (Nat.mem_divisorsAntidiagonal.mp hp).1
          dsimp [f]
          rw [he, max_eq_right (sub_nonneg.mpr hklog)]
        _ = _ := by rw [← Nat.map_div_left_divisors, sum_map]; rfl
    _ = t := LocalArithmetic.collapsed_finite_convolution t
      (Nat.floor_pos.mpr (by simpa using Real.exp_le_exp.mpr ht))

/-- Concrete causal factorial–Möbius convolution, without a postulated expansion. -/
theorem factorial_moebius_convolution (t : ℝ) (ht : 0 ≤ t) :
    (∫ u in (0 : ℝ)..t, FactorialKernel.kernel u * LocalArithmetic.hKernel (t-u)) = t := by
  calc
    _ = ∫ u in (0 : ℝ)..t, ∑ p ∈ Icc 1 ⌊exp t⌋₊ ×ˢ Icc 1 ⌊exp t⌋₊,
      g (u-log (p.1 : ℝ)) * ((μ p.2 : ℝ) * b (t-u-log (p.2 : ℝ))) := by
        apply intervalIntegral.integral_congr
        intro u hu
        rw [Set.uIcc_of_le ht] at hu
        dsimp only
        rw [kernel_expansion hu.2, h_expansion (by linarith [hu.1]), sum_mul_sum, sum_product]
    _ = _ := (integrate_rectangle t ht _).trans (collapse_rectangle t ht)

#print axioms pair_integrable
#print axioms causal_pair
#print axioms kernel_expansion
#print axioms h_expansion
#print axioms factorial_moebius_convolution

end RHResearch.CausalVolterra
