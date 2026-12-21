import ZetaRealNonvanishing

/-!
# EtaHolomorphicExtension — Holomorphe Fortsetzung von `η` und unbedingte reelle Nichtverschwindung von `zetaJ`

Dieses Modul entlädt die Fortsetzungsvoraussetzung `hcont` in
`ZetaRealNonvanishing.zetaJ_ne_zero_of_real_gt_neg_one` vollständig (ohne `sorry`,
nur Standardaxiome `[propext, Classical.choice, Quot.sound]`):

1. `etaTerm_differentiableAt`: Jeder gepaarte Summand `etaTerm · k` ist auf ganz `ℂ`
   komplex differenzierbar.
2. `dirichletEta_differentiableAt`: Über eine gleichmäßige Majorante auf den offenen
   Bereichen `{s : ℂ | δ < s.re ∧ ‖s‖ < M}` folgt mit `etaTerm_norm_le`, dass
   `dirichletEta` auf der gesamten rechten Halbebene `{s : ℂ | 0 < s.re}` holomorph ist.
3. **`eta_mul_sub_one_eq_factor_mul_zetaJ`**: Auf `{s : ℂ | 0 < s.re}` gilt ohne
   Polstellenbehandlung bei `s = 1` die exakte holomorphe Produktidentität
   `(s - 1) * dirichletEta s = (1 - (2 : ℂ) ^ (1 - s)) * zetaJ (s - 1)`
   (Identitätssatz ausgehend von `1 < s.re`).
4. `dirichletEta_eq_factor_mul_zeta_of_real_Ioo`: Für jedes reelle `x ∈ (0, 1)` gilt
   `dirichletEta (x : ℂ) = (1 - 2 ^ (1 - x)) * riemannZeta (x : ℂ)`.
5. **`zetaJ_ne_zero_of_real_gt_neg_one_uncond`**: Unbedingt gilt `zetaJ (s : ℂ) ≠ 0`
   für alle reellen `s > -1` (insbesondere für alle `s > -1/2`).
-/

set_option autoImplicit false
open Filter Set Complex
open scoped Topology

namespace RH.A11.EtaExt

open RH.A11.Zeta RH.A11.RealZeta

noncomputable section

/-- Jeder gepaarte Dirichlet-Eta-Summand ist auf ganz `ℂ` holomorph. -/
theorem etaTerm_differentiableAt (k : ℕ) (s : ℂ) :
    DifferentiableAt ℂ (fun w : ℂ => etaTerm w k) s := by
  unfold etaTerm
  have h1_ne : ((2 * k + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 1 ≠ 0)
  have h2_ne : ((2 * k + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (by omega : 2 * k + 2 ≠ 0)
  have h1_pos : (0 : ℝ) < ((2 * k + 1 : ℕ) : ℂ).re := by simp; positivity
  have h2_pos : (0 : ℝ) < ((2 * k + 2 : ℕ) : ℂ).re := by simp; positivity
  have hd1 : DifferentiableAt ℂ (fun w : ℂ => ((2 * k + 1 : ℕ) : ℂ) ^ w) s :=
    (differentiableAt_const _).cpow differentiableAt_id (Or.inl h1_pos)
  have hd2 : DifferentiableAt ℂ (fun w : ℂ => ((2 * k + 2 : ℕ) : ℂ) ^ w) s :=
    (differentiableAt_const _).cpow differentiableAt_id (Or.inl h2_pos)
  have hpow1_ne : ((2 * k + 1 : ℕ) : ℂ) ^ s ≠ 0 := by
    rw [cpow_def_of_ne_zero h1_ne]; exact exp_ne_zero _
  have hpow2_ne : ((2 * k + 2 : ℕ) : ℂ) ^ s ≠ 0 := by
    rw [cpow_def_of_ne_zero h2_ne]; exact exp_ne_zero _
  exact ((differentiableAt_const (1 : ℂ)).div hd1 hpow1_ne).sub
    ((differentiableAt_const (1 : ℂ)).div hd2 hpow2_ne)

/-- `dirichletEta` ist auf der gesamten offenen Halbebene `{s : ℂ | 0 < s.re}`
    komplex differenzierbar. -/
theorem dirichletEta_differentiableAt {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ dirichletEta s := by
  set δ : ℝ := s.re / 2
  set M : ℝ := ‖s‖ + 1
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let U : Set ℂ := {w : ℂ | δ < w.re ∧ ‖w‖ < M}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt continuous_norm continuous_const)
  have hsU : s ∈ U := by
    refine ⟨by dsimp [δ]; linarith, by dsimp [M]; linarith⟩
  let u : ℕ → ℝ := fun k => M * ((2 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1))
  have hu_sum : Summable u := by
    have hnat : Summable (fun n : ℕ => (n : ℝ) ^ (-(δ + 1))) := by
      have h1 : 1 < δ + 1 := by linarith
      refine (Real.summable_nat_rpow_inv.mpr h1).congr fun n => ?_
      rw [Real.rpow_neg (Nat.cast_nonneg n)]
    exact (hnat.comp_injective (fun k₁ k₂ h => by omega)).mul_left M
  have hbound : ∀ k : ℕ, ∀ w ∈ U, ‖etaTerm w k‖ ≤ u k := by
    intro k w hw
    have hw_re : 0 < w.re := lt_trans hδ_pos hw.1
    have h1 := etaTerm_norm_le hw_re k
    have hbase : (1 : ℝ) ≤ ((2 * k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * k + 1)
    have hpow : ((2 * k + 1 : ℕ) : ℝ) ^ (-(w.re + 1)) ≤
        ((2 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1)) :=
      Real.rpow_le_rpow_of_exponent_le hbase (by linarith [hw.1])
    calc ‖etaTerm w k‖
        ≤ ‖w‖ * ((2 * k + 1 : ℕ) : ℝ) ^ (-(w.re + 1)) := h1
      _ ≤ M * ((2 * k + 1 : ℕ) : ℝ) ^ (-(δ + 1)) :=
          mul_le_mul hw.2.le hpow (Real.rpow_nonneg (by positivity) _) (by positivity)
  have hdiffU : DifferentiableOn ℂ dirichletEta U :=
    differentiableOn_tsum_of_summable_norm hu_sum
      (fun k w _ => (etaTerm_differentiableAt k w).differentiableWithinAt)
      hU_open hbound
  exact hdiffU.differentiableAt (hU_open.mem_nhds hsU)

theorem dirichletEta_differentiableOn :
    DifferentiableOn ℂ dirichletEta {s : ℂ | 0 < s.re} :=
  fun _ hs => (dirichletEta_differentiableAt hs).differentiableWithinAt

/-- Holomorphe Produktidentität ohne Singularitätsbehandlung bei `s = 1`:
    `(s - 1) * η(s) = (1 - 2^(1 - s)) * J(s - 1)` für alle `s : ℂ` mit `0 < Re(s)`. -/
theorem eta_mul_sub_one_eq_factor_mul_zetaJ {s : ℂ} (hs : 0 < s.re) :
    (s - 1) * dirichletEta s = (1 - (2 : ℂ) ^ (1 - s)) * zetaJ (s - 1) := by
  let H : Set ℂ := {w : ℂ | 0 < w.re}
  let lhs : ℂ → ℂ := fun w => (w - 1) * dirichletEta w
  let rhs : ℂ → ℂ := fun w => (1 - (2 : ℂ) ^ (1 - w)) * zetaJ (w - 1)
  have hH_open : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hH_conn : IsPreconnected H := by
    refine Convex.isPreconnected ?_
    intro x hx y hy a b ha hb hab
    have hx' : 0 < x.re := hx
    have hy' : 0 < y.re := hy
    have hre : (a • x + b • y).re = a * x.re + b * y.re := by simp
    change 0 < (a • x + b • y).re
    rw [hre]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy'
    · nlinarith [hx', hy']
  have hlhs_diff : DifferentiableOn ℂ lhs H :=
    (differentiableOn_id.sub (differentiableOn_const 1)).mul dirichletEta_differentiableOn
  have hrhs_diff : DifferentiableOn ℂ rhs H := by
    intro w _
    have hpow : DifferentiableAt ℂ (fun z : ℂ => (2 : ℂ) ^ (1 - z)) w :=
      (differentiableAt_const (2 : ℂ)).cpow
        ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id)
        (Or.inl (by norm_num : (0 : ℝ) < (2 : ℂ).re))
    have hfac : DifferentiableAt ℂ (fun z : ℂ => 1 - (2 : ℂ) ^ (1 - z)) w :=
      (differentiableAt_const (1 : ℂ)).sub hpow
    have hJ : DifferentiableAt ℂ (fun z : ℂ => zetaJ (z - 1)) w :=
      (zetaJ_differentiable (w - 1)).comp w (differentiableAt_id.sub (differentiableAt_const 1))
    exact (hfac.mul hJ).differentiableWithinAt
  have hlhs_ana : AnalyticOnNhd ℂ lhs H := hlhs_diff.analyticOnNhd hH_open
  have hrhs_ana : AnalyticOnNhd ℂ rhs H := hrhs_diff.analyticOnNhd hH_open
  have h2_mem : (2 : ℂ) ∈ H := by change 0 < (2 : ℂ).re; norm_num
  have heq_ev : lhs =ᶠ[nhds (2 : ℂ)] rhs := by
    have hopen : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : 1 < (2 : ℂ).re)] with w hw
    change (w - 1) * dirichletEta w = (1 - (2 : ℂ) ^ (1 - w)) * zetaJ (w - 1)
    have hw_ne1 : w - 1 ≠ 0 := by
      intro h
      have : w = 1 := sub_eq_zero.mp h
      rw [this] at hw; norm_num at hw
    rw [dirichletEta_eq_factor_mul_zeta_of_one_lt_re hw, zetaJ_of_ne_zero hw_ne1]
    have hadd : 1 + (w - 1) = w := by ring
    rw [hadd]; ring
  have hfreq : ∃ᶠ w in nhdsWithin (2 : ℂ) {2}ᶜ, lhs w = rhs w := by
    exact (heq_ev.filter_mono nhdsWithin_le_nhds).frequently
  exact hlhs_ana.eqOn_of_preconnected_of_frequently_eq hrhs_ana hH_conn h2_mem hfreq hs

/-- Für jedes reelle `x ∈ (0, 1)` gilt `η(x) = (1 - 2^(1 - x)) * ζ(x)`. -/
theorem dirichletEta_eq_factor_mul_zeta_of_real_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    dirichletEta (x : ℂ) = (1 - (2 : ℂ) ^ (1 - (x : ℂ))) * riemannZeta (x : ℂ) := by
  have hx_re : 0 < (x : ℂ).re := by simpa using hx0
  have hid := eta_mul_sub_one_eq_factor_mul_zetaJ hx_re
  have hne : (x : ℂ) - 1 ≠ 0 := by
    intro h
    have : (x : ℂ) = 1 := sub_eq_zero.mp h
    have : x = 1 := by exact_mod_cast this
    linarith
  rw [zetaJ_of_ne_zero hne] at hid
  have hadd : 1 + ((x : ℂ) - 1) = (x : ℂ) := by ring
  rw [hadd] at hid
  have hmul : ((x : ℂ) - 1) * dirichletEta (x : ℂ) =
      ((x : ℂ) - 1) * ((1 - (2 : ℂ) ^ (1 - (x : ℂ))) * riemannZeta (x : ℂ)) := by
    linear_combination hid
  exact mul_left_cancel₀ hne hmul

/-- **Unbedingte reelle Nichtverschwindung von `zetaJ` auf `(-1, ∞)`:**
    Ohne jede Fortsetzungshypothese und ohne RH-Annahme gilt `zetaJ (s : ℂ) ≠ 0`
    für alle reellen `s > -1` (insbesondere für alle `s > -1/2`). -/
theorem zetaJ_ne_zero_of_real_gt_neg_one_uncond {s : ℝ} (hs : -1 < s) :
    zetaJ (s : ℂ) ≠ 0 :=
  zetaJ_ne_zero_of_real_gt_neg_one
    (fun _ hx0 hx1 => dirichletEta_eq_factor_mul_zeta_of_real_Ioo hx0 hx1) hs

end

end RH.A11.EtaExt
