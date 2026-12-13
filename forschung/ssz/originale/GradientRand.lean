import Gradient

/-! Explicit maximal intervals and all endpoint limits for positive-branch IVPs. -/
noncomputable section
namespace SszItem9
open Set Real Filter Topology
variable {M C r r₀ x : ℝ} {f : ℝ → ℝ}

theorem parameter_unique (hr : r ∈ domain M C) (hx : value M C r = x) :
    C = initialC M r x := by
  subst x
  have he : 1 + value M C r = (√(C - 2*M/r))⁻¹ := by unfold value; ring
  rw [initialC, he, inv_inv, Real.sq_sqrt hr.2.le, sub_add_cancel]

theorem positive_domain (hm : 0 < M) (hc : 0 < C) :
    domain M C = Ioi (2*M/C) := by
  ext s
  rw [domain_iff, mem_Ioi, div_lt_iff₀ hc, mul_comm s]
  exact ⟨And.right, fun hs => ⟨pos_of_mul_pos_right (by linarith : 0 < C*s) hc.le, hs⟩⟩

theorem positive_mass_initial (hm : 0 < M) (h₀ : 0 < r₀) (hx : 0 < 1+x) :
    0 < initialC M r₀ x ∧ 0 < 2*M/initialC M r₀ x ∧ 2*M/initialC M r₀ x < r₀ := by
  have hc : 0 < initialC M r₀ x := by unfold initialC; positivity
  have hi : r₀ ∈ domain M (initialC M r₀ x) := initial_mem h₀ hx
  rw [positive_domain hm hc] at hi
  exact ⟨hc, by positivity, hi⟩

theorem no_global_positive_mass (hm : 0 < M) :
    ¬ ∃ f, ∀ s : ℝ, 0 < s → 0 < 1 + f s ∧ sszt_eq 3 M f s := by
  rintro ⟨f, hf⟩
  have h : ClassicalOn 3 M f (Ioi 0) :=
    classical_of_raw hm.ne' fun s hs => ⟨hs, hf s hs⟩
  have h1 : (1:ℝ) ∈ Ioi 0 := Set.mem_Ioi.mpr zero_lt_one
  obtain ⟨hc,hb,_⟩ := positive_mass_initial hm zero_lt_one (hf 1 zero_lt_one).1
  have sub := (classification isPreconnected_Ioi h h1 rfl).1
  rw [positive_domain hm hc] at sub
  exact (lt_irrefl _) (mem_Ioi.mp (sub hb))

theorem nonpositive_mass_domain (hm : M ≤ 0) (hc : 0 ≤ C) (hne : M < 0 ∨ 0 < C) :
    domain M C = Ioi 0 := by
  ext s
  rw [domain_iff, mem_Ioi]
  refine ⟨And.left, fun hs => ⟨hs, ?_⟩⟩
  rcases hne with h|h
  · exact lt_of_lt_of_le (by linarith) (mul_nonneg hc hs.le)
  · exact lt_of_le_of_lt (by linarith) (mul_pos h hs)

theorem negative_parameter_domain (hc : C < 0) :
    domain M C = Ioo 0 (2*M/C) := by
  ext s
  rw [domain_iff, mem_Ioo, lt_div_iff_of_neg hc, mul_comm s]

theorem nonpositive_initial_cases (hm : M ≤ 0) (h₀ : 0 < r₀) (hx : 0 < 1+x) :
    (0 ≤ initialC M r₀ x ∧ domain M (initialC M r₀ x) = Ioi 0) ∨
    (M < 0 ∧ initialC M r₀ x < 0 ∧ r₀ < 2*M/initialC M r₀ x ∧
      domain M (initialC M r₀ x) = Ioo 0 (2*M/initialC M r₀ x)) := by
  have hn : M < 0 ∨ 0 < initialC M r₀ x := by
    rcases hm.eq_or_lt with he|hl
    · subst M
      right
      simp only [initialC, mul_zero, zero_div, add_zero]
      exact sq_pos_of_pos (inv_pos.mpr hx)
    · exact Or.inl hl
  rcases le_or_gt 0 (initialC M r₀ x) with hc|hc
  · exact Or.inl ⟨hc, nonpositive_mass_domain hm hc hn⟩
  · have hi : r₀ ∈ domain M (initialC M r₀ x) := initial_mem h₀ hx
    rw [negative_parameter_domain hc] at hi
    exact Or.inr ⟨hn.resolve_right hc.not_gt, hc, hi.2, negative_parameter_domain hc⟩

theorem shift_quarter_mass (M C r : ℝ) :
    sol_p3 (4*M) (-2*C) r = value M C r := by
  have he : -2 / (4*M/r + -2*C) = (C-2*M/r)⁻¹ := by
    rw [show 4*M/r + -2*C = -2*(C-2*M/r) by ring, div_mul_eq_div_div]
    norm_num [one_div]
  rw [sol_p3, he, ← Real.sqrt_eq_rpow, Real.sqrt_inv, value]

theorem blowup_aux {l : Filter ℝ}
    (ht : Tendsto (fun s => C - 2*M/s) l (𝓝 0)) (hd : ∀ᶠ s in l, s ∈ domain M C) :
    Tendsto (value M C) l atTop := by
  have h : Tendsto (fun s => √(C - 2*M/s)) l (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa only [Real.sqrt_zero] using ht.sqrt, ?_⟩
    exact hd.mono fun s hs => Real.sqrt_pos.mpr hs.2
  exact tendsto_atTop_add_const_right l (-1) (tendsto_inv_nhdsGT_zero.comp h)

theorem endpoint_zero (hm : M ≠ 0) (hc : C ≠ 0) :
    Tendsto (fun s => C - 2*M/s) (𝓝 (2*M/C)) (𝓝 0) := by
  have hp : 2*M/C ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hm) hc
  have he : C - 2*M/(2*M/C) = 0 := by field_simp; ring
  have h : ContinuousAt (fun s => C - 2*M/s) (2*M/C) :=
    continuousAt_const.sub (continuousAt_const.div continuousAt_id hp)
  simpa only [he] using h.tendsto

theorem left_blowup (hm : 0 < M) (hc : 0 < C) :
    Tendsto (value M C) (𝓝[>] (2*M/C)) atTop := by
  apply blowup_aux (tendsto_nhdsWithin_of_tendsto_nhds (endpoint_zero hm.ne' hc.ne'))
  rw [positive_domain hm hc]
  exact self_mem_nhdsWithin

theorem right_blowup (hm : M < 0) (hc : C < 0) :
    Tendsto (value M C) (𝓝[<] (2*M/C)) atTop := by
  apply blowup_aux (tendsto_nhdsWithin_of_tendsto_nhds (endpoint_zero hm.ne hc.ne))
  rw [negative_parameter_domain hc]
  have hp : 0 < 2*M/C := div_pos_of_neg_of_neg (by linarith) hc
  exact inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hp)) self_mem_nhdsWithin

theorem far_limit (M : ℝ) (hc : 0 < C) :
    Tendsto (value M C) atTop (𝓝 ((√C)⁻¹-1)) := by
  have h : Tendsto (fun s => C - 2*M/s) atTop (𝓝 C) := by
    simpa only [sub_zero, id_eq] using (tendsto_const_nhds (x:=C)).sub
      ((tendsto_const_nhds (x:=2*M)).div_atTop (tendsto_id : Tendsto (fun s : ℝ => s) atTop atTop))
  exact (h.sqrt.inv₀ (Real.sqrt_pos.mpr hc).ne').sub tendsto_const_nhds

theorem far_blowup (hm : M < 0) : Tendsto (value M 0) atTop atTop := by
  apply blowup_aux
  · simpa only [sub_zero, id_eq] using (tendsto_const_nhds (x:=(0:ℝ))).sub
      ((tendsto_const_nhds (x:=2*M)).div_atTop (tendsto_id : Tendsto (fun s : ℝ => s) atTop atTop))
  · rw [nonpositive_mass_domain hm.le le_rfl (Or.inl hm)]
    exact eventually_gt_atTop 0

theorem central_limit (hm : M < 0) (C : ℝ) :
    Tendsto (value M C) (𝓝[>] 0) (𝓝 (-1)) := by
  have ht : Tendsto (fun s => C - 2*M/s) (𝓝[>] 0) atTop := by
    have h := tendsto_atTop_add_const_left (𝓝[>] (0:ℝ)) C
      (tendsto_inv_nhdsGT_zero.const_mul_atTop (show 0 < -(2*M) by linarith))
    simpa only [neg_mul, neg_div, ← sub_eq_add_neg, ← div_eq_mul_inv] using h
  have h := (Real.tendsto_sqrt_atTop.comp ht).inv_tendsto_atTop
  have he := h.sub (tendsto_const_nhds (x:=(1:ℝ)))
  rw [zero_sub] at he
  exact he

end SszItem9

#print axioms SszItem9.parameter_unique
#print axioms SszItem9.positive_domain
#print axioms SszItem9.positive_mass_initial
#print axioms SszItem9.no_global_positive_mass
#print axioms SszItem9.nonpositive_mass_domain
#print axioms SszItem9.negative_parameter_domain
#print axioms SszItem9.nonpositive_initial_cases
#print axioms SszItem9.shift_quarter_mass
#print axioms SszItem9.blowup_aux
#print axioms SszItem9.endpoint_zero
#print axioms SszItem9.left_blowup
#print axioms SszItem9.right_blowup
#print axioms SszItem9.far_limit
#print axioms SszItem9.far_blowup
#print axioms SszItem9.central_limit
