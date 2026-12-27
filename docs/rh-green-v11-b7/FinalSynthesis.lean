import Mathlib

/-!
# Revision 11 (B7) — Final Algebraic & Analytic Synthesis Audit (`GreenV11.B7`)

Standalone Mathlib-only Lean 4 formalization (`v4.35.0-rc4`, zero dependency on
`GreenV5..V10`, `RH_A11`, or `grh-lean`) verifying and perfecting the exact synthesis
connecting our Revision 11 modules (`B1`–`B6`) to the final endgame chain:

1. Concrete `Q = 18480`, `φ(18480) = 3840`, `9239² ≡ 1 [MOD 18480]`, `9239 ≡ 7 [MOD 8]`,
   and divisibility conditions (`parameters18480_arith`).
2. Exact Mellin transforms of the sieve kernel `(1/n - 1/X) 1_{X ≥ n}` and tail
   `X^{β-1} 1_{X ≥ Y}` (restoring the `Y^{β-s}` factor omitted in informal prose),
   entireness of `(Y^{β-s} - 1)/(s - β)` via `dslope`, and Landau negative residue sign.
3. Multiplicative pigeonhole (`exists_factorisation_le`, `exists_factorisation_three_le`)
   and ultrametric Fourier character selection (`exists_fourier_coeff_ge`, valid even
   when `p ∣ |G|`).
4. Inequality `(A)` with exact `≥` (since `ratio = Cψ / C₀`, dividing cancels `Cψ`
   and `t` against `κ₀^12 / t`), rank-one projection cancellation (`N⁴ / N = N³`),
   and the `6 B₀ - U` height budget combination.
5. Exact `integral_forms_long_cancel` and `star_inequality_exact` WITHOUT the unstated
   `h_main ≥ 0` assumption, alongside the conditional `mr ≤ 7 E + 4δ/D` lemma AND an
   explicit counterexample showing why dropping `0 ≤ h_main` breaks `mr ≤ 7 E + 4δ/D`.

Zero `sorry`, zero extra axioms, zero external RH imports.
This module does NOT claim a standalone proof of `RiemannHypothesis`; the completed
formal `RiemannHypothesis` in this repo is the strictly separated hybrid closure
(`HybridB4.hybrid_riemannHypothesis` at commit `55e7c15`, built on `grh-compact@72fead1`).
-/

set_option autoImplicit false
open scoped BigOperators
open Real Complex Filter MeasureTheory Set Finset

namespace GreenV11.B7

/-! ### Part 1: Concrete Modulus `Q = 18480`, `d ≡ 9239 [MOD 18480]` -/

/-- Exact arithmetic checks for `Q = 18480`, `φ(18480) = 3840`, and residue `9239`. -/
theorem parameters18480_arith :
    Nat.totient 18480 = 3840 ∧
    (9239 * 9239) % 18480 = 1 ∧
    18480 ∣ 2 * (9239 + 1) ∧
    ¬ (18480 ∣ 9239 + 1) ∧
    9239 % 8 = 7 ∧
    Nat.Coprime 18480 9239 := by
  have hfac : 18480 = 2 ^ 4 * (3 * (5 * (7 * 11))) := by norm_num
  have htot : Nat.totient 18480 = 3840 := by
    rw [hfac]
    rw [Nat.totient_mul (by norm_num : Nat.Coprime (2 ^ 4) (3 * (5 * (7 * 11))))]
    rw [Nat.totient_mul (by norm_num : Nat.Coprime 3 (5 * (7 * 11)))]
    rw [Nat.totient_mul (by norm_num : Nat.Coprime 5 (7 * 11))]
    rw [Nat.totient_mul (by norm_num : Nat.Coprime 7 11)]
    rw [Nat.totient_prime_pow Nat.prime_two (by norm_num : 0 < 4)]
    rw [Nat.totient_prime (by norm_num : Nat.Prime 3)]
    rw [Nat.totient_prime (by norm_num : Nat.Prime 5)]
    rw [Nat.totient_prime (by norm_num : Nat.Prime 7)]
    rw [Nat.totient_prime (by norm_num : Nat.Prime 11)]
    norm_num
  refine ⟨htot, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-! ### Part 2: Exact Mellin Transforms & Landau Residue Sign -/

/-- Exact complex power integral on `(a, ∞)`: for `a > 0` and `z.re < -1`,
`∫ x in Ioi a, (x : ℂ) ^ z = -(a : ℂ) ^ (z + 1) / (z + 1)`. -/
theorem mellin_cpow_Ioi_eq {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z.re < -1) :
    ∫ x in Ioi a, (x : ℂ) ^ z = -((a : ℂ) ^ (z + 1)) / (z + 1) := by
  have hz1_ne : z + 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h
    simp at this
    linarith
  have hre_neg : (z + 1).re < 0 := by simp; linarith
  let F : ℝ → ℂ := fun x => Complex.exp ((z + 1) * (Real.log x : ℂ)) / (z + 1)
  have hF_eq : ∀ x : ℝ, 0 < x → F x = (x : ℂ) ^ (z + 1) / (z + 1) := fun x hx => by
    dsimp only [F]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
        ← Complex.ofReal_log hx.le, mul_comm]
  have hderiv : ∀ x ∈ Ioi a, HasDerivAt F ((x : ℂ) ^ z) x := fun x hx => by
    have hx_pos : 0 < x := lt_trans ha hx
    have hlog : HasDerivAt (fun t : ℝ => (Real.log t : ℂ)) (((x⁻¹ : ℝ) : ℂ)) x :=
      (Real.hasDerivAt_log hx_pos.ne').ofReal_comp
    have hmul : HasDerivAt (fun t : ℝ => (z + 1) * (Real.log t : ℂ))
        ((z + 1) * ((x⁻¹ : ℝ) : ℂ)) x := hlog.const_mul (z + 1)
    have hexp : HasDerivAt (fun t : ℝ => Complex.exp ((z + 1) * (Real.log t : ℂ)))
        (Complex.exp ((z + 1) * (Real.log x : ℂ)) * ((z + 1) * ((x⁻¹ : ℝ) : ℂ))) x :=
      hmul.cexp
    have hdiv := hexp.div_const (z + 1)
    refine hdiv.congr_deriv ?_
    have hval : Complex.exp ((z + 1) * (Real.log x : ℂ)) * ((x⁻¹ : ℝ) : ℂ) = (x : ℂ) ^ z := by
      have h1 : Complex.exp ((z + 1) * (Real.log x : ℂ)) = (x : ℂ) ^ (z + 1) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne'),
            ← Complex.ofReal_log hx_pos.le, mul_comm]
      have h2 : ((x⁻¹ : ℝ) : ℂ) = (x : ℂ) ^ (-1 : ℂ) := by
        simp [Complex.cpow_neg_one]
      rw [h1, h2, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx_pos.ne')]
      congr 1; ring
    rw [show Complex.exp ((z + 1) * (Real.log x : ℂ)) * ((z + 1) * ((x⁻¹ : ℝ) : ℂ)) / (z + 1) =
        Complex.exp ((z + 1) * (Real.log x : ℂ)) * ((x⁻¹ : ℝ) : ℂ) by field_simp [hz1_ne]]
    exact hval
  have hint_norm : IntegrableOn (fun x : ℝ => x ^ z.re) (Ioi a) volume :=
    integrableOn_Ioi_rpow_of_lt hz ha
  have hint : IntegrableOn (fun x : ℝ => (x : ℂ) ^ z) (Ioi a) volume := by
    refine hint_norm.mono' ?_ ?_
    · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
      intro x hx
      have hx_pos : 0 < x := lt_trans ha hx
      exact (ContinuousAt.continuousWithinAt (by
        exact (Complex.continuousAt_ofReal_cpow_const x z (Or.inr hx_pos.ne'))))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
      have hx_pos : 0 < x := lt_trans ha hx
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]
  have htend : Tendsto F atTop (nhds 0) := by
    have hnorm_t : Tendsto (fun x : ℝ => x ^ (z + 1).re / ‖z + 1‖) atTop (nhds 0) := by
      have ht := (tendsto_rpow_neg_atTop (by linarith : 0 < -(z + 1).re)).div_const ‖z + 1‖
      simpa only [neg_neg, zero_div] using ht
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ hnorm_t)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [hF_eq x hx, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx]
  have hcont_a : ContinuousWithinAt F (Ici a) a := by
    have hlog_c : ContinuousAt (fun t : ℝ => (Real.log t : ℂ)) a :=
      Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log ha.ne')
    exact (((hlog_c.const_mul (z + 1)).cexp).div_const (z + 1)).continuousWithinAt
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont_a hderiv hint htend
  rw [hftc, zero_sub, hF_eq a ha]
  ring

/-- Exact Mellin transform of the sieve kernel `(1/n - 1/x) 1_{x ≥ n}` for `n ≥ 1`, `Re s > 1`:
`∫ x in Ioi n, (1/n - 1/x) * x^{-s} = n^{-s} / (s * (s - 1))`. -/
theorem mellin_kernel_eq {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : 1 < s.re) :
    ∫ x in Ioi (n : ℝ), (((1 : ℂ) / (n : ℂ) - 1 / (x : ℂ)) * (x : ℂ) ^ (-s)) =
      (n : ℂ) ^ (-s) / (s * (s - 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn_ne : (n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn_pos.ne'
  have hs_ne : s ≠ 0 := fun h => by simp [h] at hs; linarith
  have hs1_ne : s - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hint_fn : ∀ z : ℂ, z.re < -1 → IntegrableOn (fun x : ℝ => (x : ℂ) ^ z) (Ioi (n : ℝ)) volume :=
    fun z hz => (integrableOn_Ioi_rpow_of_lt hz hn_pos).mono'
      (ContinuousOn.aestronglyMeasurable
        (fun x hx => (Complex.continuousAt_ofReal_cpow_const x z
          (Or.inr (lt_trans hn_pos hx).ne')).continuousWithinAt) measurableSet_Ioi)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans hn_pos hx)])
  have hz1 : (-s).re < -1 := by simp; linarith
  have hz2 : (-s - 1).re < -1 := by simp; linarith
  have hcongr : ∫ x in Ioi (n : ℝ), (((1 : ℂ) / (n : ℂ) - 1 / (x : ℂ)) * (x : ℂ) ^ (-s)) =
      ∫ x in Ioi (n : ℝ), ((1 : ℂ) / (n : ℂ) * (x : ℂ) ^ (-s) - (x : ℂ) ^ (-s - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    have hx_ne : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (lt_trans hn_pos hx).ne'
    have hpow : (1 / (x : ℂ)) * (x : ℂ) ^ (-s) = (x : ℂ) ^ (-s - 1) := by
      rw [one_div, ← Complex.cpow_neg_one (x : ℂ), ← Complex.cpow_add _ _ hx_ne]
      congr 1; ring
    rw [sub_mul, hpow]
  rw [hcongr, integral_sub ((hint_fn (-s) hz1).const_mul _) (hint_fn (-s - 1) hz2),
      integral_const_mul, mellin_cpow_Ioi_eq hn_pos hz1, mellin_cpow_Ioi_eq hn_pos hz2]
  have hpow1 : (n : ℂ) ^ (-s + 1) = (n : ℂ) ^ (-s) * (n : ℂ) := by
    rw [Complex.cpow_add _ _ hn_ne, Complex.cpow_one]
  have hpow2 : (-s - 1 + 1 : ℂ) = -s := by ring
  have h1s_ne : 1 - s ≠ 0 := fun h => hs1_ne (by linear_combination -h)
  simp only [Complex.ofReal_natCast, hpow2, hpow1]
  field_simp [hn_ne, hs_ne, hs1_ne]
  have hfrac : s * (1 - s)⁻¹ - s ^ 2 * (1 - s)⁻¹ = s := by
    rw [← sub_mul, show s - s ^ 2 = s * (1 - s) by ring, mul_inv_cancel_right₀ h1s_ne]
  linear_combination hfrac

/-- Exact tail Mellin transform: for `Y > 0` and `Re s > β`,
`∫ x in Ioi Y, x^{β - 1 - s} = Y^{β - s} / (s - β)`
(restoring the exact `Y^{β - s}` factor missing when equation (4) writes `1 / (s - β)`). -/
theorem mellin_tail_eq {Y β : ℝ} (hY : 0 < Y) {s : ℂ} (hs : β < s.re) :
    ∫ x in Ioi Y, (x : ℂ) ^ ((β : ℂ) - 1 - s) = (Y : ℂ) ^ ((β : ℂ) - s) / (s - β) := by
  have hz : ((β : ℂ) - 1 - s).re < -1 := by simp; linarith
  have h := mellin_cpow_Ioi_eq hY hz
  have h1 : (β : ℂ) - 1 - s + 1 = (β : ℂ) - s := by ring
  rw [h, h1]
  have hne : s - (β : ℂ) ≠ 0 := fun heq => by
    have := congrArg Complex.re heq; simp at this; linarith
  have hneg : (β : ℂ) - s = -(s - (β : ℂ)) := by ring
  rw [hneg, div_neg, neg_div, neg_neg]

/-- The difference between `Y^{β - s} / (s - β)` and `1 / (s - β)` extends to an entire
function (realized explicitly via `dslope`), so absorbing it into `E_Y(s)` validates (4). -/
theorem mellin_tail_sub_pole_entire {Y β : ℝ} (hY : 0 < Y) :
    Differentiable ℂ (dslope (fun s : ℂ => (Y : ℂ) ^ ((β : ℂ) - s)) (β : ℂ)) ∧
    ∀ s : ℂ, s ≠ (β : ℂ) →
      dslope (fun s : ℂ => (Y : ℂ) ^ ((β : ℂ) - s)) (β : ℂ) s =
        (Y : ℂ) ^ ((β : ℂ) - s) / (s - (β : ℂ)) - 1 / (s - (β : ℂ)) := by
  let f : ℂ → ℂ := fun s => (Y : ℂ) ^ ((β : ℂ) - s)
  have hf_eq : ∀ s : ℂ, f s = Complex.exp (((β : ℂ) - s) * (Real.log Y : ℂ)) := fun s => by
    dsimp only [f]
    rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hY.ne'),
        ← Complex.ofReal_log hY.le, mul_comm]
  have hf_diff : Differentiable ℂ f := fun s => by
    have hlin : DifferentiableAt ℂ (fun t : ℂ => ((β : ℂ) - t) * (Real.log Y : ℂ)) s :=
      ((differentiableAt_const _).sub differentiableAt_id).mul_const _
    exact (hlin.cexp).congr_of_eventuallyEq (Eventually.of_forall hf_eq)
  have hdiff_dslope : Differentiable ℂ (dslope f (β : ℂ)) :=
    differentiableOn_univ.mp <|
      (Complex.differentiableOn_dslope (s := Set.univ) (c := (β : ℂ))
        Filter.univ_mem).mpr hf_diff.differentiableOn
  refine ⟨hdiff_dslope, fun s hs => ?_⟩
  change dslope f (β : ℂ) s = f s / (s - (β : ℂ)) - 1 / (s - (β : ℂ))
  rw [dslope_of_ne _ hs, slope_def_field]
  have hfβ : f (β : ℂ) = 1 := by simp [f]
  rw [hfβ, sub_div]

/-- Exact Landau residue sign check: at any real zero `σ ∈ (β, 1)` (`0 < β`) with total
multiplicity `N ≥ 1` and `φ ≥ 1`, `-N / (φ * σ * (1 - σ)) < 0`. -/
theorem landau_residue_neg {β σ : ℝ} (hβ : 0 < β) (hβσ : β < σ) (hσ1 : σ < 1)
    {N φ : ℕ} (hN : 1 ≤ N) (hφ : 1 ≤ φ) :
    -((N : ℝ) / ((φ : ℝ) * σ * (1 - σ))) < 0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hφpos : (0 : ℝ) < (φ : ℝ) := by exact_mod_cast (by omega : 0 < φ)
  have hσpos : 0 < σ := lt_trans hβ hβσ
  have h1σ : 0 < 1 - σ := sub_pos.mpr hσ1
  have hpos : 0 < (N : ℝ) / ((φ : ℝ) * σ * (1 - σ)) := by positivity
  linarith

/-! ### Part 3: Multiplicative Pigeonhole & Ultrametric Fourier Selection -/

/-- Two-factor multiplicative pigeonhole (`HeckeValueHeight.lean:52-56`):
if `V ^ |G| = ∏ χ, a χ * b χ`, then every `ψ : G` admits `φ * χ = ψ` with
`‖ι V‖ ≤ ‖ι (a φ * b χ)‖`. -/
theorem exists_factorisation_le {G K F : Type*} [Group G] [Fintype G]
    [CommRing K] [NormedField F] (ι : K →+* F) {a b : G → K} {V : K}
    (heq : V ^ Fintype.card G = ∏ χ : G, a χ * b χ) (ψ : G) :
    ∃ φ χ : G, φ * χ = ψ ∧ ‖ι V‖ ≤ ‖ι (a φ * b χ)‖ := by
  obtain ⟨χ, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset G)
    (fun c => ‖ι (a (ψ / c) * b c)‖) Finset.univ_nonempty
  refine ⟨ψ / χ, χ, div_mul_cancel ψ χ, ?_⟩
  have hpow : ‖ι V‖ ^ Fintype.card G ≤ ‖ι (a (ψ / χ) * b χ)‖ ^ Fintype.card G := by
    calc ‖ι V‖ ^ Fintype.card G
        = ‖ι (V ^ Fintype.card G)‖ := by rw [map_pow, norm_pow]
      _ = ‖ι (∏ c : G, a c * b c)‖ := by rw [heq]
      _ = ‖ι (∏ c : G, a (ψ / c) * b c)‖ := by
            congr 2
            rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
            congr 1
            exact ((Equiv.divLeft ψ).prod_comp a).symm
      _ = ∏ c : G, ‖ι (a (ψ / c) * b c)‖ := by rw [map_prod, norm_prod]
      _ ≤ ∏ _c : G, ‖ι (a (ψ / χ) * b χ)‖ :=
            Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun c _ => hmax c (Finset.mem_univ c))
      _ = ‖ι (a (ψ / χ) * b χ)‖ ^ Fintype.card G := by
            rw [Finset.prod_const, Finset.card_univ]
  exact le_of_pow_le_pow_left₀ Fintype.card_ne_zero (norm_nonneg _) hpow

/-- Three-factor multiplicative pigeonhole matching `HeckeValueHeight.lean:165-166`:
`V ^ |G| = ∏ χ, A χ * B χ * (t * C₀)` yields `φ * χ = ψ` with
`‖ι V‖ ≤ ‖ι (A φ * B χ * (t * C₀))‖` (fixing the omitted `t * C₀` factor). -/
theorem exists_factorisation_three_le {G K F : Type*} [Group G] [Fintype G]
    [CommRing K] [NormedField F] (ι : K →+* F) {A B : G → K} {t C₀ V : K}
    (heq : V ^ Fintype.card G = ∏ χ : G, A χ * (B χ * (t * C₀))) (ψ : G) :
    ∃ φ χ : G, φ * χ = ψ ∧ ‖ι V‖ ≤ ‖ι (A φ * (B χ * (t * C₀)))‖ :=
  exists_factorisation_le ι (a := A) (b := fun χ => B χ * (t * C₀)) heq ψ

/-- Exact ultrametric Fourier character selection on ANY finite abelian group `G`:
defining `ŝ(χ) = (1 / |G|) ∑ g, s(g) * χ(g⁻¹)`, exact inversion gives `s(1) = ∑ χ, ŝ(χ)`,
so `∃ χ, ‖ι (s 1)‖ ≤ ‖ι (ŝ χ)‖` — valid even when `p ∣ |G|`. -/
theorem exists_fourier_coeff_ge {G F : Type*} [CommGroup G] [Fintype G]
    [NormedField F] [IsUltrametricDist F] (ι : ℂ →+* F) (s : G → ℂ) :
    let sHat (χ : AddChar (Additive G) ℂ) : ℂ :=
      (∑ g : G, s g * χ (Additive.ofMul g⁻¹)) / (Fintype.card G : ℂ)
    ∃ χ : AddChar (Additive G) ℂ, ‖ι (s 1)‖ ≤ ‖ι (sHat χ)‖ := by
  classical
  intro sHat
  have hcard_ne : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have horth : ∀ x : G, ∑ χ : AddChar (Additive G) ℂ, χ (Additive.ofMul x) =
      if x = 1 then (Fintype.card G : ℂ) else 0 := fun x => by
    rw [AddChar.sum_apply_eq_ite]
    change (if Additive.ofMul x = 0 then (Fintype.card (Additive G) : ℂ) else 0) = _
    have hiff : Additive.ofMul x = 0 ↔ x = 1 := Additive.ofMul.injective.eq_iff
    rw [Fintype.card_congr Additive.ofMul.symm]; simp [hiff]
  have hinv : s 1 = ∑ χ : AddChar (Additive G) ℂ, sHat χ := by
    have hsum : ∑ χ : AddChar (Additive G) ℂ, sHat χ =
        (∑ g : G, s g * ∑ χ : AddChar (Additive G) ℂ, χ (Additive.ofMul g⁻¹)) /
          (Fintype.card G : ℂ) := by
      dsimp only [sHat]
      rw [← Finset.sum_div, Finset.sum_comm]
      congr 1
      exact Finset.sum_congr rfl fun g _ => (Finset.mul_sum ..).symm
    rw [hsum]
    have hinner : ∑ g : G, s g * ∑ χ : AddChar (Additive G) ℂ, χ (Additive.ofMul g⁻¹) =
        s 1 * (Fintype.card G : ℂ) := by
      have hterm : ∀ g : G, s g * ∑ χ : AddChar (Additive G) ℂ, χ (Additive.ofMul g⁻¹) =
          if g = 1 then s 1 * (Fintype.card G : ℂ) else 0 := fun g => by
        rw [horth g⁻¹]
        have hiff : g⁻¹ = 1 ↔ g = 1 := inv_eq_one
        by_cases hg : g = 1
        · simp [hg]
        · simp [hg, mt hiff.mp hg]
      simp_rw [hterm]; simp
    rw [hinner, mul_div_cancel_right₀ _ hcard_ne]
  have hultra : ∀ (S : Finset (AddChar (Additive G) ℂ)), S.Nonempty →
      ∃ χ ∈ S, ‖∑ c ∈ S, ι (sHat c)‖ ≤ ‖ι (sHat χ)‖ := by
    intro S hS
    induction S using Finset.induction_on with
    | empty => exact absurd hS Finset.not_nonempty_empty
    | @insert a S ha ih =>
      by_cases hSne : S.Nonempty
      · obtain ⟨χ, hχS, hχ⟩ := ih hSne
        rw [Finset.sum_insert ha]
        have hmax := IsUltrametricDist.norm_add_le_max (ι (sHat a)) (∑ c ∈ S, ι (sHat c))
        rcases le_total ‖ι (sHat a)‖ ‖ι (sHat χ)‖ with hle | hle
        · exact ⟨χ, Finset.mem_insert_of_mem hχS, hmax.trans (max_le hle hχ)⟩
        · exact ⟨a, Finset.mem_insert_self a S, hmax.trans (max_le le_rfl (hχ.trans hle))⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hSne]
        exact ⟨a, Finset.mem_insert_self a ∅, by simp⟩
  obtain ⟨χ, _, hχ⟩ := hultra Finset.univ ⟨0, Finset.mem_univ _⟩
  exact ⟨χ, by rwa [hinv, map_sum]⟩

/-! ### Part 4: Test-Form Inequality `(A)`, Rank-1 Projection & `6 B₀ - U` Budget -/

/-- Exact derivation of inequality `(A)` matching `HeckeValueHeight.lean:211-215`:
since `r = q₂.ratio ϑ = Cψ / C₀` (`ratio_eq_intAlgPart_div`), dividing `N² * innerVal`
(which carries `Aφ * Bχ * Cψ * (t * sHat)`) by `r` cancels `Cψ` and introduces `C₀`,
while `t` cancels against `κ₀^12 / t` inside `s1`. The inequality is `≥` (not `=`)
because `hs1`, `hfourier`, and `hpigeon` are inequalities. -/
theorem test_form_ineq_A {F : Type*} [NormedField F] (ι : ℂ →+* F)
    {p Fp : ℝ} (hp : 0 < p)
    {V Aφ Bχ t C₀ s1 sHat innerVal Cψ : ℂ} {N : ℕ}
    (ht_ne : t ≠ 0) (hC₀_ne : C₀ ≠ 0) (hCψ_ne : Cψ ≠ 0)
    (hs1 : p ^ (-Fp) ≤ ‖ι s1‖)
    (hfourier : ‖ι s1‖ ≤ ‖ι sHat‖)
    (hpigeon : ‖ι V‖ ≤ ‖ι (Aφ * Bχ * (t * C₀))‖)
    (hid : (N : ℂ) ^ 2 * innerVal = Aφ * Bχ * Cψ * (t * sHat)) :
    ‖ι V‖ * p ^ (-Fp) ≤ ‖ι ((N : ℂ) ^ 2 * innerVal / (Cψ / C₀))‖ := by
  have _ := ht_ne
  have hdiv : (N : ℂ) ^ 2 * innerVal / (Cψ / C₀) =
      Aφ * Bχ * (t * C₀) * sHat := by
    rw [hid]
    field_simp [hCψ_ne, hC₀_ne]
  have hpos_pow : 0 ≤ p ^ (-Fp) := (Real.rpow_pos_of_pos hp _).le
  rw [hdiv, map_mul, norm_mul]
  exact mul_le_mul hpigeon (hs1.trans hfourier) hpos_pow (norm_nonneg _)

/-- Exact rank-1 projection cancellation (`HeckeValueHeight.lean:181-187`):
multiplying `(A)` at `ι` and `ι ∘ conj` yields `N⁴` in the numerator; dividing by
the rank-1 bound `‖ι (N * ⟨Ξ, u⟩ ⟨u, Ξ'⟩ / ‖u‖²)‖ ≤ e^{γ_p}` leaves `N³` cleanly. -/
theorem rank_one_projection_height_step {F : Type*} [NormedField F] (ι : ℂ →+* F)
    {p Fp γp : ℝ} (hp : 0 < p)
    {V r uNormSq inner1 inner2 : ℂ} {N : ℕ}
    (hN_ne : (N : ℂ) ≠ 0) (hr_ne : r ≠ 0) (hu_ne : uNormSq ≠ 0)
    (hA1 : ‖ι V‖ * p ^ (-Fp) ≤ ‖ι ((N : ℂ) ^ 2 * inner1 / r)‖)
    (hA2 : ‖ι (star V)‖ * p ^ (-Fp) ≤ ‖ι ((N : ℂ) ^ 2 * inner2 / r)‖)
    (hrank1 : ‖ι ((N : ℂ) * (inner1 * inner2) / uNormSq)‖ ≤ Real.exp γp) :
    ‖ι (V * star V * (r ^ 2 / ((N : ℂ) ^ 3 * uNormSq)))‖ ≤
      Real.exp (γp + 2 * (Fp * Real.log p)) := by
  have hpos_pow : 0 < p ^ (-Fp) := Real.rpow_pos_of_pos hp _
  have hmul : (‖ι V‖ * p ^ (-Fp)) * (‖ι (star V)‖ * p ^ (-Fp)) ≤
      ‖ι ((N : ℂ) ^ 2 * inner1 / r)‖ * ‖ι ((N : ℂ) ^ 2 * inner2 / r)‖ :=
    mul_le_mul hA1 hA2 (mul_nonneg (norm_nonneg _) hpos_pow.le) (norm_nonneg _)
  have hLHS : (‖ι V‖ * p ^ (-Fp)) * (‖ι (star V)‖ * p ^ (-Fp)) =
      ‖ι (V * star V)‖ * (p ^ (-Fp)) ^ 2 := by
    rw [map_mul, norm_mul]; ring
  have hRHS : ‖ι ((N : ℂ) ^ 2 * inner1 / r)‖ * ‖ι ((N : ℂ) ^ 2 * inner2 / r)‖ =
      ‖ι ((N : ℂ) * (inner1 * inner2) / uNormSq)‖ *
      ‖ι ((N : ℂ) ^ 3 * uNormSq / r ^ 2)‖ := by
    rw [← norm_mul, ← map_mul, ← norm_mul, ← map_mul]
    congr 2
    field_simp [hN_ne, hr_ne, hu_ne]
  have hstep : ‖ι (V * star V)‖ * (p ^ (-Fp)) ^ 2 ≤
      Real.exp γp * ‖ι ((N : ℂ) ^ 3 * uNormSq / r ^ 2)‖ := by
    calc ‖ι (V * star V)‖ * (p ^ (-Fp)) ^ 2
        = (‖ι V‖ * p ^ (-Fp)) * (‖ι (star V)‖ * p ^ (-Fp)) := hLHS.symm
      _ ≤ ‖ι ((N : ℂ) ^ 2 * inner1 / r)‖ * ‖ι ((N : ℂ) ^ 2 * inner2 / r)‖ := hmul
      _ = ‖ι ((N : ℂ) * (inner1 * inner2) / uNormSq)‖ *
          ‖ι ((N : ℂ) ^ 3 * uNormSq / r ^ 2)‖ := hRHS
      _ ≤ Real.exp γp * ‖ι ((N : ℂ) ^ 3 * uNormSq / r ^ 2)‖ :=
          mul_le_mul_of_nonneg_right hrank1 (norm_nonneg _)
  have hfac_pos : 0 < ‖ι ((N : ℂ) ^ 3 * uNormSq / r ^ 2)‖ := by
    rw [norm_pos_iff, ne_eq, map_eq_zero]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero 3 hN_ne) hu_ne) (pow_ne_zero 2 hr_ne)
  have hprod_eq : ‖ι (V * star V * (r ^ 2 / ((N : ℂ) ^ 3 * uNormSq)))‖ =
      ‖ι (V * star V)‖ / ‖ι ((N : ℂ) ^ 3 * uNormSq / r ^ 2)‖ := by
    rw [map_mul, norm_mul,
        show r ^ 2 / ((N : ℂ) ^ 3 * uNormSq) = ((N : ℂ) ^ 3 * uNormSq / r ^ 2)⁻¹ by
          rw [inv_div],
        map_inv₀, norm_inv, ← div_eq_mul_inv]
  have hexp_eq : Real.exp (γp + 2 * (Fp * Real.log p)) =
      Real.exp γp / (p ^ (-Fp)) ^ 2 := by
    rw [Real.exp_add, show (p ^ (-Fp)) ^ 2 = Real.exp (-(2 * (Fp * Real.log p))) by
      rw [Real.rpow_def_of_pos hp, ← Real.exp_nat_mul]; congr 1; push_cast; ring,
      Real.exp_neg, div_inv_eq_mul]
  rw [hprod_eq, hexp_eq, div_le_div_iff₀ hfac_pos (pow_pos hpos_pow 2)]
  exact hstep

/-- Exact `6 B₀ - U` height budget combination (`HeckeValueHeight.lean:175-191`):
combining `B₀ - J` (`heightLe_norm_trivialLift_sq`), `2 * x⁹⁹⁹` (`(o.3 j q₂).pow 2`),
and `2 B₀ + γSum + 2 P` (`V * star V` factor) with `γSum ≤ B₀` and `x⁹⁹⁹ ≤ B₀`. -/
theorem hecke_height_combine_6B0 {B₀ J P γSum x999 : ℝ}
    (hγ : γSum ≤ B₀) (hx : x999 ≤ B₀) :
    (B₀ - J) + 2 * x999 + (2 * B₀ + γSum + 2 * P) ≤ 6 * B₀ - (J - 2 * P) := by
  linarith

/-! ### Part 5: Exact Final Closure (`LongForms.lean` & `Main.lean`) and `7 E` Counterexample -/

/-- Exact cancellation of `h_main` (`LongForms.lean:63-71`):
from `0 ≤ 2 (V + 2 δ + D b) + 2 D (2 L - h_main)` and `b ≤ L` (`D ≥ 0`),
conclude `D (h_main - 3 L) ≤ V + 2 δ`. -/
theorem integral_forms_long_cancel {D V δ b L h_main : ℝ}
    (hD : 0 ≤ D) (hbL : b ≤ L)
    (hprod : 0 ≤ 2 * (V + 2 * δ + D * b) + 2 * D * (2 * L - h_main)) :
    D * (h_main - 3 * L) ≤ V + 2 * δ := by
  nlinarith

/-- Exact `star_inequality` deduction (`Main.lean:121-145`) WITHOUT assuming `h_main ≥ 0`:
uses `1 - 4 / b² ≤ n / D ≤ 1`, the crude bound `-h ≤ b² * x99` (where
`h = h_main - m * rem + L`, `0 ≤ x99`), and `δ ≤ 5 * D * log (1 + b²) * budget`. -/
theorem star_inequality_exact {D n m rem h_main L b x99 δ budget : ℝ}
    (hD_pos : 0 < D) (hb_pos : 0 < b) (hx99_nn : 0 ≤ x99)
    (hn_lo : (1 - 4 / b ^ 2) * D ≤ n) (hn_hi : n ≤ D)
    (hcrude : -(h_main - m * rem + L) ≤ b ^ 2 * x99)
    (hidx : δ ≤ 5 * D * Real.log (1 + b ^ 2) * budget)
    (hlong : D * (h_main - 3 * L) ≤ n * (h_main - m * rem + L) + 2 * δ) :
    m * rem ≤ 4 * L + 4 * x99 + 10 * Real.log (1 + b ^ 2) * budget := by
  set h := h_main - m * rem + L with hdef
  have hdn_nn : 0 ≤ D - n := sub_nonneg.mpr hn_hi
  have hdn_le : D - n ≤ 4 / b ^ 2 * D := by linarith
  have hterm : (D - n) * (-h) ≤ 4 * D * x99 := by
    calc (D - n) * (-h)
        ≤ (D - n) * (b ^ 2 * x99) := mul_le_mul_of_nonneg_left hcrude hdn_nn
      _ ≤ (4 / b ^ 2 * D) * (b ^ 2 * x99) :=
            mul_le_mul_of_nonneg_right hdn_le (mul_nonneg (sq_nonneg b) hx99_nn)
      _ = 4 * D * x99 := by field_simp [hb_pos.ne']
  have hboth : D * (h_main - 3 * L) ≤
      D * (h_main - m * rem + L + 4 * x99 + 10 * Real.log (1 + b ^ 2) * budget) := by
    have : n * h = D * h + (D - n) * (-h) := by ring
    linarith
  have hdiv := le_of_mul_le_mul_left hboth hD_pos
  linarith [hdef]

/-- Conditional `mr ≤ 7 E + 4 δ / D` lemma: holds IF `0 ≤ h_main` AND `D / 2 ≤ n ≤ D`
are explicitly assumed (in addition to `0 ≤ E`, `0 ≤ δ`). -/
theorem star_inequality_conditional_7E {D n m r h_main E δ c : ℝ}
    (hD_pos : 0 < D) (hn_lo : D / 2 ≤ n) (hn_hi : n ≤ D)
    (hh_nn : 0 ≤ h_main) (hE_nn : 0 ≤ E) (hδ_nn : 0 ≤ δ)
    (hlow : D * (h_main - 3 * E) ≤ c + 2 * δ)
    (hup : c ≤ n * (h_main - m * r + E)) :
    m * r ≤ 7 * E + 4 * δ / D := by
  have hn_pos : 0 < n := lt_of_lt_of_le (by linarith) hn_lo
  have h1 : n * (m * r) ≤ (n - D) * h_main + (3 * D + n) * E + 2 * δ := by linarith
  have h2 : (n - D) * h_main ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hh_nn
  have h3 : (3 * D + n) * E ≤ 7 * n * E := by nlinarith
  have h4 : 2 * δ ≤ n * (4 * δ / D) := by
    rw [show n * (4 * δ / D) = (4 * n / D) * δ by ring]
    have h4n : (2 : ℝ) ≤ 4 * n / D := by
      rw [le_div_iff₀ hD_pos]; linarith
    exact mul_le_mul_of_nonneg_right h4n hδ_nn
  have h5 : n * (m * r) ≤ n * (7 * E + 4 * δ / D) := by linarith
  exact le_of_mul_le_mul_left h5 hn_pos

/-- Counterexample showing `0 ≤ h_main` cannot be dropped from `star_inequality_conditional_7E`:
with `D = 2, n = 1, h_main = -10, E = 1, δ = 0, m = 1, r = 10, c = -19`, all remaining
hypotheses hold (`D/2 ≤ n ≤ D`, `D(h_main - 3E) ≤ c + 2δ`, `c ≤ n(h_main - mr + E)`),
yet `mr = 10 > 7 = 7 E + 4 δ / D`. -/
theorem star_inequality_7E_counterexample :
    ∃ D n m r h_main E δ c : ℝ,
      0 < D ∧ D / 2 ≤ n ∧ n ≤ D ∧ 0 ≤ E ∧ 0 ≤ δ ∧
      D * (h_main - 3 * E) ≤ c + 2 * δ ∧
      c ≤ n * (h_main - m * r + E) ∧
      7 * E + 4 * δ / D < m * r :=
  ⟨2, 1, 1, 10, -10, 1, 0, -19, by norm_num⟩

end GreenV11.B7
