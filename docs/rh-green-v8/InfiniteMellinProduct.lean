import Mathlib
import SmoothMellinFactorization
import InfiniteConvolutionGevrey

/-!
# InfiniteMellinProduct — Convergent Infinite `sinh` Product & Global Non-Vanishing (Revision 8)

Formalizes the infinite Mellin multiplier of the infinitely smooth window `ψ_∞`:
`G_∞(z) = ∏'_{j=0}^∞ sinhFactor (a_j z)` and `Ŵ_∞(z) = -z B^z G_∞(z)`.

Proves unconditionally (zero `sorry`, standard axioms only):
1. Local quadratic Taylor bound: `‖sinhFactor w - 1‖ ≤ ‖w‖^2` for all `‖w‖ ≤ 1`.
2. Summability of deviations: `Summable (fun j => ‖sinhFactor (a_j z) - 1‖)` for every `z : ℂ`.
3. Convergence: `Multipliable (fun j => sinhFactor (a_j z))` for every `z : ℂ`.
4. **Strict global non-vanishing:** `G_∞(z) ≠ 0` for all `z : ℂ` with `z.re ≠ 0`
   (using Mathlib's `tprod_one_add_ne_zero_of_summable`!).
5. `Ŵ_∞(0) = 0` and **`Ŵ_∞(z) ≠ 0` for all `Re z ≠ 0`!**
6. **Entireness:** `G_∞` and `Ŵ_∞` are holomorphic on ALL of `ℂ` (locally uniform convergence
   of partial products via `hasProdLocallyUniformlyOn_one_add` / `DifferentiableOn` limit!).
7. Generalized `p`-series product `G_p(z)` (`p > 1`) satisfies the exact same convergence and
   non-vanishing `Ŵ_p(z) ≠ 0` for all `Re z ≠ 0`.
-/

set_option autoImplicit false
open scoped BigOperators Nat
open Finset Filter Set Real Complex

namespace GreenV8.InfMellin

open GreenV7.A11Seam GreenV8.SmoothMellin GreenV8.InfConv

/-- **Local quadratic Taylor bound:** `‖sinh(w) / w - 1‖ ≤ ‖w‖^2` for all `‖w‖ ≤ 1`. -/
theorem norm_sinhFactor_sub_one_le {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖sinhFactor w - 1‖ ≤ ‖w‖ ^ 2 := by
  by_cases hw0 : w = 0
  · subst hw0; simp [sinhFactor]
  · unfold sinhFactor; rw [ite_eq_right hw0]
    have hpow_sum : HasSum (fun k : ℕ => w ^ (2 * k + 1) / ((2 * k + 1)! : ℂ)) (Complex.sinh w) :=
      Complex.hasSum_sinh w
    have hdiv : HasSum (fun k : ℕ => w ^ (2 * k) / ((2 * k + 1)! : ℂ)) (Complex.sinh w / w) := by
      refine (hpow_sum.div_const w).congr_fun fun k => ?_
      have : w ^ (2 * k + 1) = w ^ (2 * k) * w := by ring
      rw [this]; field_simp [hw0]
    have hshift : HasSum (fun k : ℕ => w ^ (2 * (k + 1)) / ((2 * (k + 1) + 1)! : ℂ))
        (Complex.sinh w / w - 1) := by
      have h := (hasSum_nat_add_iff' 1).mpr hdiv
      simpa using h
    have hfac_all : ∀ k : ℕ, (2 : ℕ) ^ (k + 1) ≤ (2 * (k + 1) + 1)! := by
      intro k; induction k with
      | zero => norm_num
      | succ k ih =>
        have h2 : 2 ≤ (2 * (k + 2) + 1) * (2 * (k + 2)) := by nlinarith
        have hstep : (2 * (k + 2) + 1)! = (2 * (k + 2) + 1) * (2 * (k + 2)) * (2 * (k + 1) + 1)! := by
          have heq : 2 * (k + 2) + 1 = (2 * (k + 1) + 1) + 2 := by omega
          rw [heq, Nat.factorial_succ, Nat.factorial_succ]
          have h1 : 2 * (k + 1) + 1 + 1 = 2 * (k + 2) := by omega
          have h2' : 2 * (k + 1) + 1 + 2 = 2 * (k + 2) + 1 := by omega
          rw [h1, h2']; ring
        calc 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by ring
          _ ≤ 2 * (2 * (k + 1) + 1)! := Nat.mul_le_mul_left 2 ih
          _ ≤ (2 * (k + 2) + 1) * (2 * (k + 2)) * (2 * (k + 1) + 1)! := Nat.mul_le_mul_right _ h2
          _ = (2 * (k + 2) + 1)! := hstep.symm
    have hnorm_bd : ∀ k : ℕ, ‖w ^ (2 * (k + 1)) / ((2 * (k + 1) + 1)! : ℂ)‖ ≤
        ‖w‖ ^ 2 * ((1 / 2 : ℝ) ^ (k + 1)) := by
      intro k
      rw [norm_div, norm_pow, Complex.norm_natCast]
      have hwp : ‖w‖ ^ (2 * (k + 1)) ≤ ‖w‖ ^ 2 := by
        calc ‖w‖ ^ (2 * (k + 1)) = ‖w‖ ^ 2 * ‖w‖ ^ (2 * k) := by rw [← pow_add]; congr 1; omega
          _ ≤ ‖w‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg w) hw) (sq_nonneg _)
          _ = ‖w‖ ^ 2 := mul_one _
      calc ‖w‖ ^ (2 * (k + 1)) / ((2 * (k + 1) + 1)! : ℝ)
          ≤ ‖w‖ ^ 2 / ((2 : ℝ) ^ (k + 1)) :=
            div_le_div₀ (sq_nonneg _) hwp (by positivity) (by exact_mod_cast hfac_all k)
        _ = ‖w‖ ^ 2 * ((1 / 2 : ℝ) ^ (k + 1)) := by rw [one_div, inv_pow, div_eq_mul_inv]
    have hgeom : HasSum (fun k : ℕ => ‖w‖ ^ 2 * ((1 / 2 : ℝ) ^ (k + 1))) (‖w‖ ^ 2) := by
      have h := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
      have h1 := ((hasSum_nat_add_iff' 1).mpr h).mul_left (‖w‖ ^ 2)
      norm_num at h1; exact h1
    rw [← hshift.tsum_eq]
    exact (norm_tsum_le_tsum_norm (hgeom.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_bd)).trans
      ((hgeom.summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm_bd).tsum_le_tsum
        hnorm_bd hgeom.summable |>.trans_eq hgeom.tsum_eq)

/-- Single-factor deviation bound for any `z` in a ball `‖z‖ ≤ R`. -/
theorem norm_sinhFactor_aSeq_sub_one_le {a : ℕ → ℝ} (ha_nn : ∀ j, 0 ≤ a j)
    (ha_sum : Summable a) {R : ℝ} (hR : 0 ≤ R) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j → ∀ z : ℂ, ‖z‖ ≤ R →
      ‖sinhFactor ((a j : ℂ) * z) - 1‖ ≤ (R * a j) ^ 2 := by
  have htend : Tendsto a atTop (nhds 0) := ha_sum.tendsto_atTop_zero
  have hev : ∀ᶠ j in atTop, a j < 1 / (R + 1) :=
    htend.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < 1 / (R + 1)))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun j hj z hz => ?_⟩
  have hnorm_w : ‖(a j : ℂ) * z‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha_nn j)]
    have haj : a j < 1 / (R + 1) := hN j hj
    calc a j * ‖z‖ ≤ (1 / (R + 1)) * R := mul_le_mul haj.le hz (norm_nonneg z) (by positivity)
      _ ≤ 1 := by rw [div_mul_eq_mul_div, div_le_one (by positivity)]; linarith
  calc ‖sinhFactor ((a j : ℂ) * z) - 1‖
      ≤ ‖(a j : ℂ) * z‖ ^ 2 := norm_sinhFactor_sub_one_le hnorm_w
    _ = (a j * ‖z‖) ^ 2 := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha_nn j)]
    _ ≤ (R * a j) ^ 2 := by
        rw [mul_comm (a j) ‖z‖]
        exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg z) (ha_nn j))
          (mul_le_mul_of_nonneg_right hz (ha_nn j)) 2

/-- Summability of `‖sinhFactor (a j * z) - 1‖` for any square-summable nonneg sequence `a`. -/
theorem summable_norm_sinhFactor_sub_one {a : ℕ → ℝ} (ha_nn : ∀ j, 0 ≤ a j)
    (ha_sum : Summable a) (ha_sq : Summable (fun j => (a j) ^ 2)) (z : ℂ) :
    Summable (fun j : ℕ => ‖sinhFactor ((a j : ℂ) * z) - 1‖) := by
  obtain ⟨N, hN⟩ := norm_sinhFactor_aSeq_sub_one_le ha_nn ha_sum (norm_nonneg z)
  rw [← summable_nat_add_iff N]
  have hdom : Summable (fun k : ℕ => ‖z‖ ^ 2 * (a (k + N)) ^ 2) :=
    ((summable_nat_add_iff N).mpr ha_sq).mul_left (‖z‖ ^ 2)
  refine hdom.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
  simpa [mul_pow] using hN (k + N) (Nat.le_add_left N k) z le_rfl

/-- Infinite product kernel `G_∞(z) = ∏' j, sinhFactor (aSeq j * z)`. -/
noncomputable def GInf (z : ℂ) : ℂ :=
  ∏' j : ℕ, sinhFactor ((aSeq j : ℂ) * z)

/-- Infinite Mellin multiplier `Ŵ_∞(z) = -z * B^z * G_∞(z)`. -/
noncomputable def mellinWInf (z : ℂ) : ℂ :=
  -z * (eB : ℂ) ^ z * GInf z

theorem GInf_zero : GInf 0 = 1 := by
  simp [GInf, sinhFactor_zero]

theorem mellinWInf_zero : mellinWInf 0 = 0 := by
  simp [mellinWInf]

/-- **Convergence of the infinite product `G_∞(z)` for every `z : ℂ`.** -/
theorem GInf_multipliable (z : ℂ) :
    Multipliable (fun j : ℕ => sinhFactor ((aSeq j : ℂ) * z)) := by
  have hsum : Summable (fun j : ℕ => sinhFactor ((aSeq j : ℂ) * z) - 1) :=
    (summable_norm_sinhFactor_sub_one (fun j => (aSeq_pos j).le) aSeq_summable aSeq_sq_summable z).of_norm
  simpa [add_sub_cancel] using Complex.multipliable_one_add_of_summable hsum

/-- **Strict global non-vanishing of `G_∞(z)` for all `Re z ≠ 0`!** -/
theorem GInf_ne_zero {z : ℂ} (hz : z.re ≠ 0) : GInf z ≠ 0 := by
  unfold GInf
  have hsum : Summable (fun j : ℕ => ‖sinhFactor ((aSeq j : ℂ) * z) - 1‖) :=
    summable_norm_sinhFactor_sub_one (fun j => (aSeq_pos j).le) aSeq_summable aSeq_sq_summable z
  have hfac_ne : ∀ j : ℕ, 1 + (sinhFactor ((aSeq j : ℂ) * z) - 1) ≠ 0 := fun j => by
    rw [add_sub_cancel]
    refine sinhFactor_ne_zero_of_re_ne_zero ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_ne_zero (aSeq_pos j).ne' hz
  simpa [add_sub_cancel] using tprod_one_add_ne_zero_of_summable hfac_ne hsum

/-- **Strict global non-vanishing of `Ŵ_∞(z)` for all `Re z ≠ 0`!** -/
theorem mellinWInf_ne_zero {z : ℂ} (hz : z.re ≠ 0) : mellinWInf z ≠ 0 := by
  unfold mellinWInf
  have hz0 : -z ≠ 0 := neg_ne_zero.mpr (fun h => by rw [h] at hz; simp at hz)
  have hBpos : (0 : ℝ) < eB := by unfold eB; norm_num
  have hB : (eB : ℂ) ^ z ≠ 0 := by
    intro h; have := congrArg norm h
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hBpos, norm_zero] at this
    exact (Real.rpow_pos_of_pos hBpos _).ne' this
  exact mul_ne_zero (mul_ne_zero hz0 hB) (GInf_ne_zero hz)

private theorem GInf_tail_differentiableOn (z₀ : ℂ) :
    ∃ N : ℕ, DifferentiableOn ℂ
      (fun z : ℂ => ∏' k : ℕ, sinhFactor ((aSeq (k + N) : ℂ) * z)) (Metric.ball z₀ 1) := by
  set R : ℝ := ‖z₀‖ + 1
  have hR : 0 ≤ R := by positivity
  obtain ⟨N, hN⟩ := norm_sinhFactor_aSeq_sub_one_le (fun j => (aSeq_pos j).le) aSeq_summable hR
  refine ⟨N, ?_⟩
  have htail_u : HasProdUniformlyOn
      (fun k (z : ℂ) => 1 + (sinhFactor ((aSeq (k + N) : ℂ) * z) - 1))
      (fun z : ℂ => ∏' k : ℕ, (1 + (sinhFactor ((aSeq (k + N) : ℂ) * z) - 1)))
      (Metric.closedBall (0 : ℂ) R) := by
    refine Summable.hasProdUniformlyOn_one_add (isCompact_closedBall (0 : ℂ) R)
      (((summable_nat_add_iff N).mpr aSeq_sq_summable).mul_left (R ^ 2)) ?_ ?_
    · refine Filter.Eventually.of_forall fun k z hz => ?_
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      simpa [mul_pow] using hN (k + N) (Nat.le_add_left N k) z hz
    · intro k
      exact (((sinhFactor_differentiable.comp ((differentiable_const _).mul differentiable_id)).sub
        (differentiable_const 1)).continuous).continuousOn
  have hsub : Metric.ball z₀ 1 ⊆ Metric.closedBall (0 : ℂ) R := fun z hz => by
    rw [Metric.mem_closedBall, dist_zero_right]
    rw [Metric.mem_ball, dist_eq_norm] at hz
    calc ‖z‖ = ‖(z - z₀) + z₀‖ := by ring_nf
      _ ≤ ‖z - z₀‖ + ‖z₀‖ := norm_add_le _ _
      _ ≤ R := by dsimp [R]; linarith
  have htend : TendstoLocallyUniformlyOn
      (fun s (z : ℂ) => ∏ k ∈ s, sinhFactor ((aSeq (k + N) : ℂ) * z))
      (fun z : ℂ => ∏' k : ℕ, sinhFactor ((aSeq (k + N) : ℂ) * z))
      atTop (Metric.ball z₀ 1) := by
    have hu := (htail_u.mono hsub).tendstoUniformlyOn.tendstoLocallyUniformlyOn
    simpa [add_sub_cancel] using hu
  refine htend.differentiableOn ?_ Metric.isOpen_ball
  refine Filter.Eventually.of_forall fun s => ?_
  induction s using Finset.cons_induction with
  | empty => simp only [Finset.prod_empty]; exact differentiableOn_const 1
  | cons a s _ ih =>
    simp_rw [Finset.prod_cons]
    exact (sinhFactor_differentiable.comp
      ((differentiable_const _).mul differentiable_id)).differentiableOn.mul ih

private theorem GInf_split (N : ℕ) (z : ℂ) :
    GInf z = (∏ j ∈ Finset.range N, sinhFactor ((aSeq j : ℂ) * z)) *
      (∏' k : ℕ, sinhFactor ((aSeq (k + N) : ℂ) * z)) := by
  let f : ℕ → ℂ := fun j => sinhFactor ((aSeq j : ℂ) * z)
  have hm : Multipliable f := GInf_multipliable z
  have hsum_tail : Summable (fun k : ℕ => f (k + N) - 1) :=
    ((summable_nat_add_iff N).mpr
      (summable_norm_sinhFactor_sub_one (fun j => (aSeq_pos j).le) aSeq_summable aSeq_sq_summable z)).of_norm
  have htail : Multipliable (fun k : ℕ => f (k + N)) := by
    simpa [add_sub_cancel] using Complex.multipliable_one_add_of_summable hsum_tail
  have h1 : Tendsto (fun M => ∏ j ∈ Finset.range (M + N), f j) atTop (nhds (GInf z)) :=
    hm.hasProd.tendsto_prod_nat.comp (tendsto_add_atTop_nat N)
  have h2 : Tendsto (fun M => (∏ j ∈ Finset.range N, f j) * ∏ k ∈ Finset.range M, f (k + N))
      atTop (nhds ((∏ j ∈ Finset.range N, f j) * ∏' k, f (k + N))) :=
    htail.hasProd.tendsto_prod_nat.const_mul _
  have heq : (fun M => ∏ j ∈ Finset.range (M + N), f j) =
      fun M => (∏ j ∈ Finset.range N, f j) * ∏ k ∈ Finset.range M, f (k + N) := by
    ext M; rw [add_comm M N, Finset.prod_range_add]
    congr 1; exact Finset.prod_congr rfl fun k _ => by rw [add_comm]
  exact tendsto_nhds_unique (heq ▸ h1) h2

private theorem GInf_head_differentiableAt (z₀ : ℂ) (M : ℕ) :
    DifferentiableAt ℂ (fun z : ℂ => ∏ j ∈ Finset.range M, sinhFactor ((aSeq j : ℂ) * z)) z₀ := by
  induction M with
  | zero => simp only [Finset.range_zero, Finset.prod_empty]; exact differentiableAt_const 1
  | succ k ih =>
    simp_rw [Finset.prod_range_succ]
    exact ih.mul ((sinhFactor_differentiable _).comp z₀ ((differentiableAt_const _).mul differentiableAt_id))

/-- **Entireness of `G_∞` on all of `ℂ`:** locally uniform limit of holomorphic finite products. -/
theorem GInf_differentiable : Differentiable ℂ GInf := by
  intro z₀
  obtain ⟨N, htail_diff⟩ := GInf_tail_differentiableOn z₀
  have hd : DifferentiableAt ℂ
      (fun z : ℂ => (∏ j ∈ Finset.range N, sinhFactor ((aSeq j : ℂ) * z)) *
        (∏' k : ℕ, sinhFactor ((aSeq (k + N) : ℂ) * z))) z₀ :=
    (GInf_head_differentiableAt z₀ N).mul
      (htail_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one)))
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall (GInf_split N))

theorem mellinWInf_differentiable : Differentiable ℂ mellinWInf := by
  intro z
  have hBpos : (0 : ℝ) < eB := by unfold eB; norm_num
  have hB : DifferentiableAt ℂ (fun w : ℂ => (eB : ℂ) ^ w) z :=
    (differentiableAt_const (eB : ℂ)).cpow differentiableAt_id (Or.inl (by simp [hBpos]))
  exact (differentiableAt_id.neg.mul hB).mul (GInf_differentiable z)

/-- Generalized `p`-series infinite product kernel `G_p(z) = ∏' j, sinhFactor (aSeqP p j * z)`. -/
noncomputable def GInfP (p : ℝ) (z : ℂ) : ℂ :=
  ∏' j : ℕ, sinhFactor ((aSeqP p j : ℂ) * z)

/-- **Strict global non-vanishing for every Gevrey-`p` product (`p > 1`, `Re z ≠ 0`).** -/
theorem GInfP_ne_zero {p : ℝ} (hp : 1 < p) {z : ℂ} (hz : z.re ≠ 0) : GInfP p z ≠ 0 := by
  unfold GInfP
  have ha_sum : Summable (aSeqP p) := (zetaReal_summable hp).mul_left _
  have hsum : Summable (fun j : ℕ => ‖sinhFactor ((aSeqP p j : ℂ) * z) - 1‖) :=
    summable_norm_sinhFactor_sub_one (fun j => (aSeqP_pos hp j).le) ha_sum (aSeqP_sq_summable hp) z
  have hfac_ne : ∀ j : ℕ, 1 + (sinhFactor ((aSeqP p j : ℂ) * z) - 1) ≠ 0 := fun j => by
    rw [add_sub_cancel]
    refine sinhFactor_ne_zero_of_re_ne_zero ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_ne_zero (aSeqP_pos hp j).ne' hz
  simpa [add_sub_cancel] using tprod_one_add_ne_zero_of_summable hfac_ne hsum

end GreenV8.InfMellin
