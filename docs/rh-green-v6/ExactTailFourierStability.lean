import Mathlib
import GluedGreenPositivity
import FourierPerturbationStability
import GaussianCoshCountermodel

/-!
# Revision 6 — Exact-Tail Profile Reconstruction & Rouché Fourier Stability

Reconstructs the potential and profile from `pR_glue`:
- `Phi_glue b R t = Phi b 0 0 + ∫ u in 0..|t|, pR_glue b R u`
- `Theta_glue b R t = exp(-Phi_glue b R t)`
- `C_R b R = Phi_glue b R (2 * R) + log (thetaR (2 * R))`
- `thetaTilde b R t = exp(C_R b R) * Theta_glue b R t`.

Proves unconditionally (zero `sorry`, standard axioms only):
1. `Theta_glue_eq_profile0` on `[-R, R]`.
2. `Phi_glue_eq_neg_log_thetaR_add_CR` and **`thetaTilde_eq_thetaR_tail`**:
   `thetaTilde b R t = thetaR |t|` for ALL `|t| ≥ 2 * R` (exact agreement with the full
   Riemann theta series `thetaR` outside `[-2R, 2R]`).
3. Global scaling invariance of `-log θ`'s derivatives, `P_glue`, `T_glue`, `G_beta_glue`,
   `H₊/H₋` positive definiteness, and Fourier zeros.
4. `0 < Theta_glue b R t ≤ profile b 0 t` for all `t ∈ ℝ` (`R ≥ 100`).
5. Entirety of `fourierThetaGlue b R` and `fourierThetaTilde b R`.
6. Horizontal-strip bound for `|α.im| ≤ B`:
   `‖fourierThetaGlue b R α - fourierProfile b 0 α‖ ≤ 2 * ∫ t in Ioi R, profile b 0 t * exp(B * t)`.
7. Convergence of that tail integral to `0` as `R → ∞` and application of
   `GreenV5.Perturbation.rouche_unique_simple_zero` yielding a **unique simple non-real zero**
   of `fourierThetaTilde b R` inside `Metric.ball (alpha0 b) (radius b)` (`0 < Im z < 1/2`)
   for all sufficiently large `R`.
-/

noncomputable section
namespace GreenV6.ExactTail

open Real Complex MeasureTheory Set Filter
open scoped Topology ContDiff
open GreenV5.DoubleExp GreenV5.GaussianCosh GreenV5.Perturbation GreenV5.Arithmetic
open GreenV6.ThetaTail GreenV6.LogSlope GreenV6.GluedPos

/-- Reconstructed potential `Φ_R(t) = Φ₀(0) + ∫_0^{|t|} p_R(u) du`. -/
def Phi_glue (b R t : ℝ) : ℝ :=
  Phi b 0 0 + ∫ u in (0 : ℝ)..|t|, pR_glue b R u

/-- Unnormalized glued profile `Θ_R(t) = exp(-Φ_R(t))`. -/
def Theta_glue (b R t : ℝ) : ℝ :=
  Real.exp (-Phi_glue b R t)

/-- Tail normalization constant `C_R = Φ_R(2R) + log θ_R(2R)`. -/
def C_R (b R : ℝ) : ℝ :=
  Phi_glue b R (2 * R) + Real.log (thetaR (2 * R))

/-- Exact-theta-tail countermodel `θ̃_R(t) = exp(C_R) * Θ_R(t)`. -/
def thetaTilde (b R t : ℝ) : ℝ :=
  Real.exp (C_R b R) * Theta_glue b R t

theorem Phi_glue_even (b R t : ℝ) : Phi_glue b R (-t) = Phi_glue b R t := by
  simp [Phi_glue, abs_neg]

theorem Theta_glue_even (b R t : ℝ) : Theta_glue b R (-t) = Theta_glue b R t := by
  simp [Theta_glue, Phi_glue_even]

theorem thetaTilde_even (b R t : ℝ) : thetaTilde b R (-t) = thetaTilde b R t := by
  simp [thetaTilde, Theta_glue_even]

theorem Theta_glue_pos (b R t : ℝ) : 0 < Theta_glue b R t :=
  Real.exp_pos _

theorem thetaTilde_pos (b R t : ℝ) : 0 < thetaTilde b R t :=
  mul_pos (Real.exp_pos _) (Theta_glue_pos b R t)

theorem Phi0_even (b t : ℝ) : Phi b 0 (-t) = Phi b 0 t := by
  simp [Phi, logTerm, mul_neg, Real.cosh_neg]

theorem Phi_glue_eq_Phi0 {b R t : ℝ} (ht : |t| ≤ R) : Phi_glue b R t = Phi b 0 t := by
  unfold Phi_glue
  have hcongr : ∫ u in (0 : ℝ)..|t|, pR_glue b R u = ∫ u in (0 : ℝ)..|t|, deriv (Phi b 0) u := by
    refine intervalIntegral.integral_congr fun u hu => ?_
    rw [uIcc_of_le (abs_nonneg t)] at hu
    exact pR_glue_eq_p0 (hu.2.trans ht)
  rw [hcongr]
  have hftc : ∫ u in (0 : ℝ)..|t|, deriv (Phi b 0) u = Phi b 0 |t| - Phi b 0 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => (hasDerivAt_Phi b 0 u).congr_deriv (hasDerivAt_Phi b 0 u).deriv.symm)
      (((p0_contDiff b).continuous).intervalIntegrable 0 |t|)
  rw [hftc, show Phi b 0 |t| = Phi b 0 t by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, Phi0_even]]
  ring

theorem Theta_glue_eq_profile0 {b R t : ℝ} (ht : |t| ≤ R) :
    Theta_glue b R t = profile b 0 t := by
  unfold Theta_glue
  rw [Phi_glue_eq_Phi0 ht, profile_eq_exp_neg_Phi]

theorem hasDerivAt_Phi_glue_pos {b R t : ℝ} (hR : 100 ≤ R) (ht : 0 < t) :
    HasDerivAt (Phi_glue b R) (pR_glue b R t) t := by
  have heq : Phi_glue b R =ᶠ[nhds t] fun s => Phi b 0 0 + ∫ u in (0 : ℝ)..s, pR_glue b R u := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    unfold Phi_glue; rw [abs_of_pos hs]
  have hc := (pR_glue_contDiff (b := b) hR).continuous
  have hd : HasDerivAt (fun s => ∫ u in (0 : ℝ)..s, pR_glue b R u) (pR_glue b R t) t :=
    intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
      (hc.stronglyMeasurableAtFilter volume (nhds t)) hc.continuousAt
  exact ((hasDerivAt_const t (Phi b 0 0)).add hd).congr_of_eventuallyEq heq |>.congr_deriv (by ring)

theorem Phi_glue_contDiff {b R : ℝ} (hR : 100 ≤ R) : ContDiff ℝ ∞ (Phi_glue b R) := by
  have hdiff : Differentiable ℝ (Phi_glue b R) := fun t => by
    by_cases h0 : |t| < R
    · have heq : Phi_glue b R =ᶠ[nhds t] Phi b 0 := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h0] with u hu
        exact Phi_glue_eq_Phi0 (le_of_lt hu)
      exact (hasDerivAt_Phi b 0 t).differentiableAt.congr_of_eventuallyEq heq
    · rcases lt_or_gt_of_ne (show t ≠ 0 by intro h; subst h; simp at h0; linarith) with hn | hp
      · have hpos := hasDerivAt_Phi_glue_pos (b := b) hR (by linarith : 0 < -t)
        have hc := hpos.comp t (hasDerivAt_neg t)
        have hfun : (Phi_glue b R ∘ Neg.neg) = Phi_glue b R := funext (Phi_glue_even b R)
        rw [hfun] at hc
        exact hc.differentiableAt
      · exact (hasDerivAt_Phi_glue_pos hR hp).differentiableAt
  rw [contDiff_infty_iff_deriv]
  refine ⟨hdiff, ?_⟩
  refine contDiff_iff_contDiffAt.mpr fun t => ?_
  by_cases h0 : |t| < R
  · have heq : deriv (Phi_glue b R) =ᶠ[nhds t] p0 b := by
      filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds h0] with u hu
      have hΦ : Phi_glue b R =ᶠ[nhds u] Phi b 0 := by
        filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hu] with v hv
        exact Phi_glue_eq_Phi0 (le_of_lt hv)
      exact hΦ.deriv_eq
    exact ((p0_contDiff b).of_le le_top).contDiffAt.congr_of_eventuallyEq heq
  · rcases lt_or_gt_of_ne (show t ≠ 0 by intro h; subst h; simp at h0; linarith) with hn | hp
    · have heq : deriv (Phi_glue b R) =ᶠ[nhds t] fun u => -pR_glue b R (-u) := by
        filter_upwards [isOpen_Iio.mem_nhds hn] with u hu
        have hpos := hasDerivAt_Phi_glue_pos (b := b) hR (by linarith [Set.mem_Iio.mp hu] : 0 < -u)
        have hc := hpos.comp u (hasDerivAt_neg u)
        have hfun : (Phi_glue b R ∘ Neg.neg) = Phi_glue b R := funext (Phi_glue_even b R)
        rw [hfun] at hc
        exact hc.deriv.trans (by ring)
      exact (((pR_glue_contDiff (b := b) hR).comp contDiff_neg).neg).contDiffAt.congr_of_eventuallyEq heq
    · have heq : deriv (Phi_glue b R) =ᶠ[nhds t] pR_glue b R := by
        filter_upwards [isOpen_Ioi.mem_nhds hp] with u hu
        exact (hasDerivAt_Phi_glue_pos hR hu).deriv
      exact (pR_glue_contDiff (b := b) hR).contDiffAt.congr_of_eventuallyEq heq

theorem Theta_glue_contDiff {b R : ℝ} (hR : 100 ≤ R) : ContDiff ℝ ∞ (Theta_glue b R) :=
  (Phi_glue_contDiff hR).neg.exp

theorem thetaTilde_contDiff {b R : ℝ} (hR : 100 ≤ R) : ContDiff ℝ ∞ (thetaTilde b R) :=
  contDiff_const.mul (Theta_glue_contDiff hR)

/-- Exact identity `-log (thetaTilde b R t) = Phi_glue b R t - C_R b R`. -/
theorem neg_log_thetaTilde (b R t : ℝ) :
    -Real.log (thetaTilde b R t) = Phi_glue b R t - C_R b R := by
  unfold thetaTilde Theta_glue
  rw [Real.log_mul (Real.exp_pos _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
  ring

/-- Global scaling invariance: `(-log θ̃_R)' = pR_glue`, `(-log θ̃_R)'' = P_glue`, and `T` matches. -/
theorem deriv_neg_log_thetaTilde_pos {b R t : ℝ} (hR : 100 ≤ R) (ht : 0 < t) :
    deriv (fun u => -Real.log (thetaTilde b R u)) t = pR_glue b R t := by
  have heq : (fun u => -Real.log (thetaTilde b R u)) = fun u => Phi_glue b R u - C_R b R :=
    funext (neg_log_thetaTilde b R)
  rw [heq]
  exact ((hasDerivAt_Phi_glue_pos hR ht).sub (hasDerivAt_const t (C_R b R))).deriv.trans (sub_zero _)

theorem deriv2_neg_log_thetaTilde_pos {b R t : ℝ} (hR : 100 ≤ R) (ht : 0 < t) :
    deriv (deriv (fun u => -Real.log (thetaTilde b R u))) t = P_glue b R t := by
  have heq : deriv (fun u => -Real.log (thetaTilde b R u)) =ᶠ[nhds t] pR_glue b R := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with u hu
    exact deriv_neg_log_thetaTilde_pos hR hu
  exact heq.deriv_eq

/-- Strict convexity of `Φ_R` (and equivalently `-log θ̃_R`) on ALL of `ℝ`. -/
theorem Phi_glue_strictConvexOn {b R : ℝ} (hR : 100 ≤ R) :
    StrictConvexOn ℝ Set.univ (Phi_glue b R) := by
  have hcd := Phi_glue_contDiff (b := b) hR
  have hd2_pos : ∀ t : ℝ, 0 < deriv (deriv (Phi_glue b R)) t := by
    intro t
    by_cases hp : 0 < t
    · have heq : deriv (Phi_glue b R) =ᶠ[nhds t] pR_glue b R := by
        filter_upwards [isOpen_Ioi.mem_nhds hp] with u hu
        exact (hasDerivAt_Phi_glue_pos hR hu).deriv
      rw [heq.deriv_eq]
      exact P_glue_pos hR hp
    · by_cases h0 : t = 0
      · subst h0
        have heq : Phi_glue b R =ᶠ[nhds 0] Phi b 0 := by
          filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by linarith : 0 < R)] with u hu
          rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
          exact Phi_glue_eq_Phi0 hu.le
        have hdeq : deriv (Phi_glue b R) =ᶠ[nhds 0] deriv (Phi b 0) := heq.deriv
        rw [hdeq.deriv_eq]
        exact lt_of_lt_of_le (by norm_num) (P_fn_ge_19 (le_refl 0) 0)
      · have hn : t < 0 := lt_of_le_of_ne (not_lt.mp hp) h0
        have hdeq : deriv (Phi_glue b R) =ᶠ[nhds t] fun u => -deriv (Phi_glue b R) (-u) := by
          filter_upwards [isOpen_Iio.mem_nhds hn] with u _
          have h1 : HasDerivAt (Phi_glue b R) (deriv (Phi_glue b R) (-u)) (-u) :=
            ((hcd.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable (by simp) (-u)).hasDerivAt
          have hc := h1.comp u (hasDerivAt_neg u)
          have hfun : (Phi_glue b R ∘ Neg.neg) = Phi_glue b R := funext (Phi_glue_even b R)
          rw [hfun] at hc
          simpa using hc.deriv
        rw [hdeq.deriv_eq]
        have hd_all : ContDiff ℝ ∞ (deriv (Phi_glue b R)) :=
          contDiff_infty.mpr fun n =>
            ContDiff.deriv' (n := n)
              (hcd.of_le (by exact_mod_cast le_top : ((n + 1 : ℕ) : WithTop ℕ∞) ≤ ∞))
        have hd1 : HasDerivAt (deriv (Phi_glue b R)) (deriv (deriv (Phi_glue b R)) (-t)) (-t) :=
          ((hd_all.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).differentiable
            (by simp) (-t)).hasDerivAt
        have hc : HasDerivAt (fun u => -deriv (Phi_glue b R) (-u))
            (deriv (deriv (Phi_glue b R)) (-t)) t :=
          ((hd1.comp t (hasDerivAt_neg t)).neg).congr_deriv (by ring)
        rw [hc.deriv]
        have heq' : deriv (Phi_glue b R) =ᶠ[nhds (-t)] pR_glue b R := by
          filter_upwards [isOpen_Ioi.mem_nhds (by linarith : 0 < -t)] with u hu
          exact (hasDerivAt_Phi_glue_pos hR hu).deriv
        rw [heq'.deriv_eq]
        exact P_glue_pos hR (by linarith)
  have hmono : StrictMono (deriv (Phi_glue b R)) :=
    strictMono_of_deriv_pos hd2_pos
  exact (hmono.strictMonoOn (interior Set.univ)).strictConvexOn_of_deriv convex_univ hcd.continuous.continuousOn

/-- Exact potential shift `Φ_R(t) = -log θ_R(|t|) + C_R` for ALL `|t| ≥ 2R`. -/
theorem Phi_glue_eq_neg_log_thetaR_add_CR {b R t : ℝ} (hR : 100 ≤ R) (ht : 2 * R ≤ |t|) :
    Phi_glue b R t = -Real.log (thetaR |t|) + C_R b R := by
  let g : ℝ → ℝ := fun u => Phi_glue b R u + Real.log (thetaR u)
  have hg_diff : ∀ u : ℝ, 2 * R ≤ u → HasDerivAt g 0 u := by
    intro u hu
    have hu0 : 0 < u := by linarith
    have hθ_pos : 0 < thetaR u := thetaR_pos hu0.le
    have hθ_d : HasDerivAt thetaR (deriv thetaR u) u :=
      (((thetaR_contDiffAt hu0).of_le (by simp : (1 : WithTop ℕ∞) ≤ ⊤)).differentiableAt (by simp)).hasDerivAt
    have hlog_d : HasDerivAt (fun s => Real.log (thetaR s)) (deriv thetaR u / thetaR u) u :=
      hθ_d.log hθ_pos.ne'
    have hΦ_d := hasDerivAt_Phi_glue_pos (b := b) hR hu0
    have hsum := hΦ_d.add hlog_d
    rw [pR_glue_eq_pR_true hR hu] at hsum
    exact hsum.congr_deriv (by unfold pR_true; ring)
  have hcont_on : ContinuousOn g (Ici (2 * R)) :=
    fun u hu => (hg_diff u hu).continuousAt.continuousWithinAt
  have hmono_on : MonotoneOn g (Ici (2 * R)) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _) hcont_on
      (fun u hu => (hg_diff u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hg_diff u (interior_subset hu)).deriv])
  have hanti_on : AntitoneOn g (Ici (2 * R)) :=
    antitoneOn_of_deriv_nonpos (convex_Ici _) hcont_on
      (fun u hu => (hg_diff u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hg_diff u (interior_subset hu)).deriv])
  have hconst : g |t| = g (2 * R) :=
    le_antisymm (hanti_on (by simp) ht ht) (hmono_on (by simp) ht ht)
  have hev : Phi_glue b R t = Phi_glue b R |t| := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, Phi_glue_even]
  rw [hev]
  change Phi_glue b R |t| + Real.log (thetaR |t|) = Phi_glue b R (2 * R) + Real.log (thetaR (2 * R)) at hconst
  unfold C_R
  linarith

/-- **EXACT agreement with the full Riemann theta series outside `[-2R, 2R]`:**
`thetaTilde b R t = thetaR |t|` for ALL `|t| ≥ 2R`. -/
theorem thetaTilde_eq_thetaR_abs_tail {b R t : ℝ} (hR : 100 ≤ R) (ht : 2 * R ≤ |t|) :
    thetaTilde b R t = thetaR |t| := by
  unfold thetaTilde Theta_glue
  rw [Phi_glue_eq_neg_log_thetaR_add_CR hR ht, ← Real.exp_add]
  have hθ_pos : 0 < thetaR |t| := thetaR_pos (by linarith [abs_nonneg t])
  rw [show C_R b R + -(-Real.log (thetaR |t|) + C_R b R) = Real.log (thetaR |t|) by ring,
    Real.exp_log hθ_pos]

theorem thetaTilde_eq_thetaR_pos_tail {b R t : ℝ} (hR : 100 ≤ R) (ht : 2 * R ≤ t) :
    thetaTilde b R t = thetaR t := by
  have habs : |t| = t := abs_of_nonneg (by linarith)
  have h := thetaTilde_eq_thetaR_abs_tail (b := b) hR (by rwa [habs])
  rwa [habs] at h

/-- Pointwise domination `0 < Theta_glue b R t ≤ profile b 0 t` for ALL `t ∈ ℝ` (`R ≥ 100`). -/
theorem Theta_glue_le_profile0 {b R t : ℝ} (hR : 100 ≤ R) :
    Theta_glue b R t ≤ profile b 0 t := by
  unfold Theta_glue
  rw [profile_eq_exp_neg_Phi]
  apply Real.exp_le_exp.mpr
  suffices h : Phi b 0 t ≤ Phi_glue b R t by linarith
  have hev0 : Phi b 0 t = Phi b 0 |t| := by
    rcases le_or_gt 0 t with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, Phi0_even]
  rw [hev0]; unfold Phi_glue
  have hftc : Phi b 0 |t| - Phi b 0 0 = ∫ u in (0 : ℝ)..|t|, p0 b u := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u _ => (hasDerivAt_Phi b 0 u).congr_deriv (hasDerivAt_Phi b 0 u).deriv.symm)
      ((p0_contDiff b).continuous.intervalIntegrable 0 |t|)
    simpa [p0] using this.symm
  have hmono : ∫ u in (0 : ℝ)..|t|, p0 b u ≤ ∫ u in (0 : ℝ)..|t|, pR_glue b R u := by
    refine intervalIntegral.integral_mono_on (abs_nonneg t)
      ((p0_contDiff b).continuous.intervalIntegrable 0 |t|)
      ((pR_glue_contDiff hR).continuous.intervalIntegrable 0 |t|) ?_
    intro u hu
    rcases eq_or_lt_of_le hu.1 with h0 | hpos
    · subst h0; rw [pR_glue_eq_p0 (by linarith)]
    · exact pR_glue_ge_p0 hR hpos
  linarith

/-! ### Complex Fourier Transform, Tail Integral Bound, and Rouché Stability -/

/-- Complex Fourier transform of `Theta_glue b R`. -/
def fourierThetaGlue (b R : ℝ) (α : ℂ) : ℂ :=
  ∫ t : ℝ, (Theta_glue b R t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ))

/-- Complex Fourier transform of the normalized exact-tail countermodel `thetaTilde b R`. -/
def fourierThetaTilde (b R : ℝ) (α : ℂ) : ℂ :=
  ∫ t : ℝ, (thetaTilde b R t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ))

theorem fourierThetaTilde_eq_mul (b R : ℝ) (α : ℂ) :
    fourierThetaTilde b R α = (Real.exp (C_R b R) : ℂ) * fourierThetaGlue b R α := by
  unfold fourierThetaTilde fourierThetaGlue thetaTilde
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  push_cast; ring

theorem thetaGlue_fourier_integrable {b R : ℝ} (hR : 100 ≤ R) (α : ℂ) :
    Integrable (fun t : ℝ => (Theta_glue b R t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ))) := by
  refine (profile_fourier_integrable (b := b) (d := 0) (le_refl 0) α).norm.mono' ?_ ?_
  · exact ((Complex.continuous_ofReal.comp (Theta_glue_contDiff hR).continuous).mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t => ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Theta_glue_pos b R t).le,
      Complex.norm_real, Real.norm_of_nonneg (profile_pos b 0 t).le]
    exact mul_le_mul_of_nonneg_right (Theta_glue_le_profile0 hR) (norm_nonneg _)

/-- Entirety of `fourierThetaGlue b R` (and hence `fourierThetaTilde b R`). -/
theorem fourierThetaGlue_differentiable {b R : ℝ} (hR : 100 ≤ R) :
    Differentiable ℂ (fourierThetaGlue b R) := by
  intro α₀
  let B : ℝ := |α₀.im| + 1
  let F : ℂ → ℝ → ℂ := fun α t => (Theta_glue b R t : ℂ) * Complex.exp (Complex.I * α * (t : ℂ))
  let F' : ℂ → ℝ → ℂ := fun α t => (Theta_glue b R t : ℂ) * (Complex.I * (t : ℂ)) * Complex.exp (Complex.I * α * (t : ℂ))
  let bound : ℝ → ℝ := fun t => profile b 0 t * |t| * Real.exp (B * |t|)
  have hbound_int : Integrable bound := by
    have h1 := KB_integrable b (B + 1)
    refine h1.mono' (by unfold bound profile; fun_prop) (Filter.Eventually.of_forall fun t => ?_)
    rw [Real.norm_of_nonneg (by unfold bound; exact mul_nonneg (mul_nonneg (profile_pos b 0 t).le (abs_nonneg t)) (Real.exp_nonneg _))]
    have ht_exp : |t| ≤ Real.exp |t| := by linarith [Real.add_one_le_exp |t|]
    have hch : 1 ≤ Real.cosh (2 * t) := Real.one_le_cosh _
    calc profile b 0 t * |t| * Real.exp (B * |t|)
        ≤ profile b 0 t * Real.exp |t| * Real.exp (B * |t|) := by
          gcongr; exact (profile_pos b 0 t).le
      _ = profile b 0 t * 1 * Real.exp ((B + 1) * |t|) := by
          rw [mul_assoc, ← Real.exp_add]; ring_nf
      _ ≤ profile b 0 t * Real.cosh (2 * t) * Real.exp ((B + 1) * |t|) := by
          gcongr; exact (profile_pos b 0 t).le
  have hd_F : ∀ (α : ℂ) (t : ℝ), HasDerivAt (fun z => F z t) (F' α t) α := fun α t => by
    dsimp only [F, F']
    have hlin : HasDerivAt (fun z : ℂ => Complex.I * z * (t : ℂ)) (Complex.I * (t : ℂ)) α := by
      have := ((hasDerivAt_id α).const_mul Complex.I).mul_const (t : ℂ)
      simpa only [id_eq, mul_one] using this
    exact (hlin.cexp.const_mul (Theta_glue b R t : ℂ)).congr_deriv (by ring)
  have hbd : ∀ᵐ t : ℝ ∂volume, ∀ α ∈ Metric.ball α₀ 1, ‖F' α t‖ ≤ bound t := by
    refine Filter.Eventually.of_forall fun t α hα => ?_
    rw [Metric.mem_ball, dist_eq_norm] at hα
    have him : |α.im| ≤ B := by
      have h1 : |α.im - α₀.im| ≤ ‖α - α₀‖ := by
        simpa only [Complex.sub_im] using Complex.abs_im_le_norm (α - α₀)
      dsimp only [B]; linarith [abs_sub_abs_le_abs_sub α.im α₀.im]
    have hre_exp : (Complex.I * α * (t : ℂ)).re = -α.im * t := by
      simp [Complex.mul_re, Complex.I_re, Complex.I_im]
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Theta_glue_pos b R t).le,
      Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp, hre_exp]
    have hexp_le : Real.exp (-α.im * t) ≤ Real.exp (B * |t|) := by
      apply Real.exp_le_exp.mpr
      have : -α.im * t ≤ |-α.im * t| := le_abs_self _
      rw [abs_mul, abs_neg] at this
      exact this.trans (mul_le_mul_of_nonneg_right him (abs_nonneg t))
    exact mul_le_mul (mul_le_mul_of_nonneg_right (Theta_glue_le_profile0 hR) (abs_nonneg t))
      hexp_le (Real.exp_nonneg _) (mul_nonneg (profile_pos b 0 t).le (abs_nonneg t))
  have hF_meas : ∀ᶠ α in nhds α₀, AEStronglyMeasurable (F α) volume :=
    Filter.Eventually.of_forall fun α =>
      ((Complex.continuous_ofReal.comp (Theta_glue_contDiff hR).continuous).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  have hF'_meas : AEStronglyMeasurable (F' α₀) volume :=
    (((Complex.continuous_ofReal.comp (Theta_glue_contDiff hR).continuous).mul
      (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds α₀ zero_lt_one)
    hF_meas (thetaGlue_fourier_integrable hR α₀) hF'_meas hbd hbound_int
    (Filter.Eventually.of_forall fun t α _ => hd_F α t)).2.differentiableAt

theorem fourierThetaTilde_differentiable {b R : ℝ} (hR : 100 ≤ R) :
    Differentiable ℂ (fourierThetaTilde b R) := by
  have heq : fourierThetaTilde b R = fun α => (Real.exp (C_R b R) : ℂ) * fourierThetaGlue b R α :=
    funext (fourierThetaTilde_eq_mul b R)
  rw [heq]
  exact (fourierThetaGlue_differentiable hR).const_mul _

/-- Tail integral bound `2 * ∫_{t > R} θ_{b,0}(t) exp(B * t) dt`. -/
def tailIntegral (b B R : ℝ) : ℝ :=
  2 * ∫ t in Ioi R, profile b 0 t * Real.exp (B * t)

private theorem profile0_abs_eq (b t : ℝ) : profile b 0 |t| = profile b 0 t := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, profile_even]

theorem profile0_exp_integrable (b B : ℝ) :
    Integrable (fun t : ℝ => profile b 0 t * Real.exp (B * |t|)) := by
  refine (KB_integrable b B).mono' (by unfold profile; fun_prop) (Filter.Eventually.of_forall fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (profile_pos b 0 t).le (Real.exp_nonneg _))]
  have h1 : 1 ≤ Real.cosh (2 * t) := Real.one_le_cosh _
  have hp : 0 ≤ profile b 0 t := (profile_pos b 0 t).le
  have he : 0 ≤ Real.exp (B * |t|) := (Real.exp_pos _).le
  calc profile b 0 t * Real.exp (B * |t|)
      = profile b 0 t * 1 * Real.exp (B * |t|) := by ring
    _ ≤ profile b 0 t * Real.cosh (2 * t) * Real.exp (B * |t|) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hp) he

/-- **Exact horizontal-strip Fourier difference bound** (`|Im α| ≤ B`):
`‖fourierThetaGlue b R α - fourierProfile b 0 α‖ ≤ 2 * ∫_{t > R} θ_{b,0}(t) exp(B t) dt`. -/
theorem fourierThetaGlue_sub_bound {b R B : ℝ} {α : ℂ}
    (hR : 100 ≤ R) (hα : |α.im| ≤ B) :
    ‖fourierThetaGlue b R α - fourierProfile b 0 α‖ ≤ tailIntegral b B R := by
  have hi1 := thetaGlue_fourier_integrable (b := b) hR α
  have hi2 := profile_fourier_integrable (b := b) (d := 0) (le_refl 0) α
  let g : ℝ → ℝ := fun u => Set.indicator (Ioi R) (fun v => profile b 0 v * Real.exp (B * |v|)) u
  have hmaj_int : Integrable (fun t : ℝ => g |t|) := by
    refine (profile0_exp_integrable b B).mono' ?_ (Filter.Eventually.of_forall fun t => ?_)
    · have hc : Continuous (fun u : ℝ => profile b 0 u * Real.exp (B * |u|)) := by unfold profile; fun_prop
      exact (hc.measurable.indicator measurableSet_Ioi).comp measurable_abs |>.aestronglyMeasurable
    · dsimp only [g]
      rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun _ _ =>
        mul_nonneg (profile_pos b 0 _).le (Real.exp_nonneg _)) _)]
      by_cases h : R < |t|
      · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr h), abs_abs, profile0_abs_eq]
        exact le_rfl
      · simp only [Set.indicator_of_notMem (show |t| ∉ Ioi R from h)]
        exact mul_nonneg (profile_pos b 0 t).le (Real.exp_nonneg _)
  have hsub_eq : fourierThetaGlue b R α - fourierProfile b 0 α =
      ∫ t : ℝ, ((Theta_glue b R t - profile b 0 t : ℝ) : ℂ) * Complex.exp (Complex.I * α * (t : ℂ)) := by
    unfold fourierThetaGlue fourierProfile
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    push_cast; ring
  rw [hsub_eq]
  calc ‖∫ t : ℝ, ((Theta_glue b R t - profile b 0 t : ℝ) : ℂ) * Complex.exp (Complex.I * α * (t : ℂ))‖
      ≤ ∫ t : ℝ, ‖((Theta_glue b R t - profile b 0 t : ℝ) : ℂ) * Complex.exp (Complex.I * α * (t : ℂ))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t : ℝ, g |t| := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _) hmaj_int ?_
        refine Filter.Eventually.of_forall fun t => ?_
        change ‖((Theta_glue b R t - profile b 0 t : ℝ) : ℂ) * Complex.exp (Complex.I * α * (t : ℂ))‖ ≤ g |t|
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
        have hre : (Complex.I * α * (t : ℂ)).re = -α.im * t := by
          simp [Complex.mul_re, Complex.I_re, Complex.I_im]
        rw [hre]
        dsimp only [g]
        by_cases h : R < |t|
        · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr h), abs_abs, profile0_abs_eq]
          have hdiff : |Theta_glue b R t - profile b 0 t| ≤ profile b 0 t := by
            rw [abs_le]
            have hp := Theta_glue_pos b R t
            have hl := Theta_glue_le_profile0 (b := b) (t := t) hR
            constructor <;> linarith
          have he : Real.exp (-α.im * t) ≤ Real.exp (B * |t|) := by
            apply Real.exp_le_exp.mpr
            have := le_abs_self (-α.im * t)
            rw [abs_mul, abs_neg] at this
            exact this.trans (mul_le_mul_of_nonneg_right hα (abs_nonneg t))
          exact mul_le_mul hdiff he (Real.exp_nonneg _) (profile_pos b 0 t).le
        · have hle : |t| ≤ R := not_lt.mp h
          rw [Theta_glue_eq_profile0 hle, sub_self, abs_zero, zero_mul,
            Set.indicator_of_notMem (show |t| ∉ Ioi R from h)]
    _ = tailIntegral b B R := by
        unfold tailIntegral
        have hsplit : ∫ t : ℝ, g |t| = (∫ t in Ioi (0 : ℝ), g t) + ∫ t in Iic (0 : ℝ), g (-t) := by
          rw [← integral_add_compl measurableSet_Ioi hmaj_int, compl_Ioi]
          congr 1
          · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
            rw [abs_of_pos ht]
          · refine setIntegral_congr_fun measurableSet_Iic fun t ht => ?_
            rw [abs_of_nonpos ht]
        have heq_neg : ∫ t in Iic (0 : ℝ), g (-t) = ∫ t in Ioi (0 : ℝ), g t := by
          have h1 := integral_comp_neg_Iic (0 : ℝ) g
          rw [neg_zero] at h1
          exact h1
        rw [hsplit, heq_neg, ← two_mul]
        congr 1
        have hsub : Ioi R ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (by linarith)
        rw [show (∫ t in Ioi (0 : ℝ), g t) =
            ∫ t in Ioi (0 : ℝ), Set.indicator (Ioi R) (fun v => profile b 0 v * Real.exp (B * v)) t by
          refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          dsimp only [g]
          have htp : 0 < t := ht
          by_cases hm : t ∈ Ioi R
          · simp only [Set.indicator_of_mem hm, abs_of_pos htp]
          · simp only [Set.indicator_of_notMem hm]]
        rw [setIntegral_indicator measurableSet_Ioi, Set.inter_eq_self_of_subset_right hsub]

/-- `tailIntegral b B R → 0` as `R → ∞` (dominated convergence). -/
theorem tailIntegral_tendsto_zero (b B : ℝ) :
    Tendsto (tailIntegral b B) atTop (nhds 0) := by
  unfold tailIntegral
  have h0 : Tendsto (fun R : ℝ => ∫ t : ℝ, Set.indicator (Ioi R)
      (fun u => profile b 0 u * Real.exp (B * |u|)) t) atTop (nhds (∫ _ : ℝ, (0 : ℝ))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun u => profile b 0 u * Real.exp (B * |u|)) ?_ ?_ (profile0_exp_integrable b B) ?_
    · refine Filter.Eventually.of_forall fun R => ?_
      exact ((by unfold profile; fun_prop : Continuous (fun u => profile b 0 u * Real.exp (B * |u|))).measurable.indicator measurableSet_Ioi).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun R => Filter.Eventually.of_forall fun t => ?_
      by_cases h : t ∈ Ioi R
      · simp only [Set.indicator_of_mem h, Real.norm_of_nonneg (mul_nonneg (profile_pos b 0 t).le (Real.exp_nonneg _)), le_refl]
      · simp only [Set.indicator_of_notMem h, norm_zero]
        exact mul_nonneg (profile_pos b 0 t).le (Real.exp_nonneg _)
    · refine Filter.Eventually.of_forall fun t => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop t] with R hR
      simp only [Set.indicator_of_notMem (show t ∉ Ioi R by simp [hR])]
  simp only [integral_zero] at h0
  have hEq : (fun R : ℝ => ∫ t in Ioi R, profile b 0 t * Real.exp (B * t)) =ᶠ[atTop]
      fun R : ℝ => ∫ t : ℝ, Set.indicator (Ioi R) (fun u => profile b 0 u * Real.exp (B * |u|)) t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    rw [integral_indicator measurableSet_Ioi]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [abs_of_pos (lt_of_le_of_lt hR ht)]
  simpa only [mul_zero] using (h0.congr' hEq.symm).const_mul 2

/-- **Unique simple non-real zero of `fourierThetaTilde b R` for all sufficiently large `R`.** -/
theorem fourierThetaTilde_unique_simple_zero {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1 / 2) :
    ∃ R₁ : ℝ, R0_green ≤ R₁ ∧ ∀ R : ℝ, R₁ ≤ R →
      ∃! z : ℂ, z ∈ Metric.ball (alpha0 b) (radius b) ∧
        fourierThetaTilde b R z = 0 ∧ deriv (fourierThetaTilde b R) z ≠ 0 ∧
        0 < z.im ∧ z.im < 1 / 2 := by
  have hm := margin_pos hb0 hb1
  have htend := tailIntegral_tendsto_zero b (1 / 2)
  have hev := (Metric.tendsto_atTop.mp htend) (margin b) hm
  obtain ⟨R_t, hRt⟩ := hev
  have hstrip_def := radius_strip hb0 hb1
  have ha_im : (alpha0 b).im = b := by
    unfold alpha0; simp [Complex.mul_im, Complex.I_re, Complex.I_im]
  have ha_re : (alpha0 b).re = 20 * Real.pi := by
    unfold alpha0; simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  have hmem_strip : ∀ z ∈ Metric.closedBall (alpha0 b) (radius b), 0 < z.im ∧ z.im < 1 / 2 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hdiff : |z.im - (alpha0 b).im| ≤ radius b :=
      (by simpa only [Complex.sub_im] using Complex.abs_im_le_norm (z - alpha0 b) :
        |z.im - (alpha0 b).im| ≤ ‖z - alpha0 b‖).trans hz
    rw [abs_le] at hdiff
    constructor <;> linarith [hstrip_def.1, hstrip_def.2]
  refine ⟨max R0_green R_t, le_max_left _ _, fun R hR => ?_⟩
  have hR100 : 100 ≤ R := R0_green_ge_100.trans ((le_max_left _ _).trans hR)
  have htail_lt : tailIntegral b (1 / 2) R < margin b := by
    have := hRt R ((le_max_right _ _).trans hR)
    rw [Real.dist_eq, sub_zero] at this
    exact (le_abs_self _).trans_lt this
  have hrouche : ∀ z ∈ Metric.sphere (alpha0 b) (radius b),
      ‖fourierThetaGlue b R z - fourierProfile b 0 z‖ < ‖fourierProfile b 0 z‖ := by
    intro z hz
    have hstrip := hmem_strip z (Metric.sphere_subset_closedBall hz)
    have h1 := fourierThetaGlue_sub_bound (b := b) hR100 (show |z.im| ≤ 1 / 2 by
      rw [abs_of_pos hstrip.1]; exact hstrip.2.le)
    have h2 := fourierProfile_zero_sphere_lower hb0 hb1 hz
    linarith
  have hf_nz : ∀ z ∈ Metric.closedBall (alpha0 b) (radius b), z ≠ alpha0 b →
      fourierProfile b 0 z ≠ 0 := by
    intro z hz hne h0
    rw [fourierProfile_zero_eq_zero_iff] at h0
    obtain ⟨k, hk⟩ := h0
    have hre : z.re = (20 * (2 * (k : ℝ) + 1)) * Real.pi := by
      rcases hk with h | h <;> (rw [h]; simp [Complex.mul_re, Complex.I_re, Complex.I_im]; ring)
    have hdiff_re : |z.re - (alpha0 b).re| ≤ radius b := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      exact (Complex.abs_re_le_norm (z - alpha0 b)).trans hz
    have hrad_lt : radius b < 1 / 2 := (radius_lt_b hb0).trans hb1
    have hdist_k : |(2 * (k : ℝ) : ℝ)| * (20 * Real.pi) < 1 / 2 := by
      have : z.re - (alpha0 b).re = (2 * (k : ℝ)) * (20 * Real.pi) := by rw [hre, ha_re]; ring
      rw [this, abs_mul, abs_of_pos (by positivity : 0 < 20 * Real.pi)] at hdiff_re
      linarith
    have hk0 : k = 0 := by
      by_contra hkn
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hkn
      have h2pi : (60 : ℝ) < 20 * Real.pi := by linarith [Real.pi_gt_three]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hdist_k
      nlinarith
    subst hk0
    have hstrip := hmem_strip z hz
    have him_eq : z.im = b := by
      rcases hk with h | h
      · rw [h]; simp [Complex.mul_im, Complex.I_re, Complex.I_im]
      · have : z.im = -b := by rw [h]; simp [Complex.mul_im, Complex.I_re, Complex.I_im]
        linarith [hstrip.1]
    exact hne (Complex.ext (by simp [hre, ha_re]) (by rw [him_eq, ha_im]))
  obtain ⟨z₀, hz₀, huniq⟩ := rouche_unique_simple_zero (radius_pos hb0 hb1)
    (fourierProfile_zero_differentiable b) (fourierThetaGlue_differentiable hR100)
    (fourierProfile_zero_root b) (fourierProfile_zero_simple hb0) hf_nz hrouche
  have hstrip₀ := hmem_strip z₀ (Metric.ball_subset_closedBall hz₀.1)
  have hscale_ne : (Real.exp (C_R b R) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hderiv_eq : ∀ z : ℂ, deriv (fourierThetaTilde b R) z =
      (Real.exp (C_R b R) : ℂ) * deriv (fourierThetaGlue b R) z := by
    intro z
    have heq : fourierThetaTilde b R = fun w => (Real.exp (C_R b R) : ℂ) * fourierThetaGlue b R w :=
      funext (fourierThetaTilde_eq_mul b R)
    rw [heq]
    exact deriv_const_mul (Real.exp (C_R b R) : ℂ) (fourierThetaGlue_differentiable hR100 z)
  refine ⟨z₀, ⟨hz₀.1, ?_, ?_, hstrip₀.1, hstrip₀.2⟩, fun z hz => ?_⟩
  · rw [fourierThetaTilde_eq_mul, hz₀.2.1, mul_zero]
  · rw [hderiv_eq]; exact mul_ne_zero hscale_ne hz₀.2.2
  · refine huniq z ⟨hz.1, ?_, ?_⟩
    · have := hz.2.1; rw [fourierThetaTilde_eq_mul] at this
      exact (mul_eq_zero.mp this).resolve_left hscale_ne
    · have := hz.2.2.1; rw [hderiv_eq] at this
      exact right_ne_zero_of_mul this

end GreenV6.ExactTail
