/-
  M1T08Closure.lean — Vollständiger Abschluss von T08 (`QuarticCompactnessTarget`)
  und T07 (`QuarticSmallChargeTarget`) über `NormCompactness` und `compactness_iff_norm`.

  Kombiniert ohne zusätzliche unbelegte Annahmen:
  1. `M1L2Kompaktheit.minimizing_translated_L2_weak_subseq` (Translation, Tightness,
     schwache L²-Konvergenz aller 14 Komponenten, Teilfolgenzeugen der Ursprungsfolge).
  2. `M1H1Compactness.h1_tight_weak_implies_strong_L2` (starke L²-Konvergenz für
     Materiekomponenten `re.f`, `im.f` sowie für die kubische Feldtransformation `z = y³`).
  3. `M1CubicWeakChainRule.cubicField_weakGradient` & `M1CubicFieldCompactness`
     (starke L⁶-Konvergenz des Segmentfeldes `yₙ → y` und `WeakGradient`-Identifikation).
  4. `M1WeightedGradientClosure` & `M1SchwacheKompaktheit` (Grenzzulässigkeit,
     Potential- und Ladungskonvergenz, Energiegleichheit, `GlobalMinimum`, starke L²- und
     L⁴-Gradientenkonvergenz).
  5. `M1Kompaktheitsreduktion.compactness_iff_norm` & `M1Bindung.quartic_small_charge_of_compactness`.
-/

import korrektur.M1L2Kompaktheit
import korrektur.M1H1Compactness
import korrektur.M1CubicWeakChainRule
import korrektur.M1WeightedGradientClosure
import korrektur.M1Kompaktheitsreduktion
import korrektur.M1Bindung

set_option autoImplicit false

namespace SSZ.M1

open SSZPaper.Korrektur.Analytic
open MeasureTheory Filter Set Topology
open scoped BigOperators InnerProductSpace ENNReal

noncomputable section

/-! ### 1. Hilfssatz: f.ü.-konvergente Teilfolge aus `L^p`-Konvergenz (`p = 2` oder `6`) -/

private theorem exists_subseq_ae_of_pow_integral_tendsto
    (g : ℕ → Space → ℝ) (p : ℕ) (hp : 0 < p)
    (hg_meas : ∀ n, AEStronglyMeasurable (g n) volume)
    (hg_int : ∀ n, Integrable (fun x => |g n x| ^ p) volume)
    (htend : Tendsto (fun n => ∫ x, |g n x| ^ p) atTop (𝓝 0)) :
    ∃ χ : ℕ → ℕ, StrictMono χ ∧ ∀ᵐ x ∂volume, Tendsto (fun k => g (χ k) x) atTop (𝓝 0) := by
  have hfreq : ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, ∫ x, |g n x| ^ p < (1 / 2 : ℝ) ^ k := by
    intro k
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) ((1 / 2 : ℝ) ^ k) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => by positivity)] at h1
    exact h1
  choose N_of hN_of using hfreq
  let χ : ℕ → ℕ := Nat.rec (N_of 0) (fun k prev => max (prev + 1) (N_of (k + 1)))
  have hχ_mono : StrictMono χ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self (χ k)) (le_max_left _ _)
  have hχ_bd : ∀ k, ∫ x, |g (χ k) x| ^ p < (1 / 2 : ℝ) ^ k := by
    intro k
    cases k with
    | zero => exact hN_of 0 (N_of 0) le_rfl
    | succ k => exact hN_of (k + 1) _ (le_max_right _ _)
  have htsum_lt : (∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (|g (χ k) x| ^ p)) < ⊤ := by
    have hle : ∀ k : ℕ, ∫⁻ x, ENNReal.ofReal (|g (χ k) x| ^ p) ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := by
      intro k
      rw [← ofReal_integral_eq_lintegral_ofReal (hg_int (χ k)) (Eventually.of_forall fun _ => by positivity)]
      exact ENNReal.ofReal_le_ofReal (hχ_bd k).le
    have hsum_le : (∑' k : ℕ, ∫⁻ x, ENNReal.ofReal (|g (χ k) x| ^ p)) ≤
        ∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k) := ENNReal.tsum_le_tsum hle
    have hgeom : (∑' k : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ k)) < ⊤ := by
      have hsumm : Summable (fun k : ℕ => (1 / 2 : ℝ) ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hsumm]
      exact ENNReal.ofReal_lt_top
    exact lt_of_le_of_lt hsum_le hgeom
  have hf_aem : ∀ k, AEMeasurable (fun x => ENNReal.ofReal (|g (χ k) x| ^ p)) volume := fun k =>
    ENNReal.measurable_ofReal.comp_aemeasurable ((hg_meas (χ k)).aemeasurable.abs.pow_const p)
  have hlint_sum : ∫⁻ x, ∑' k : ℕ, ENNReal.ofReal (|g (χ k) x| ^ p) < ⊤ := by
    rw [lintegral_tsum hf_aem]
    exact htsum_lt
  have hae_fin : ∀ᵐ x ∂volume, (∑' k : ℕ, ENNReal.ofReal (|g (χ k) x| ^ p)) ≠ ⊤ :=
    (ae_lt_top' (AEMeasurable.tsum hf_aem) hlint_sum.ne).mono fun _ h => h.ne
  refine ⟨χ, hχ_mono, ?_⟩
  filter_upwards [hae_fin] with x hx
  have hpow_nn : ∀ k : ℕ, 0 ≤ |g (χ k) x| ^ p := fun k => by positivity
  have hsumm : Summable (fun k : ℕ => |g (χ k) x| ^ p) := by
    have h0 := ENNReal.summable_toReal hx
    simp only [ENNReal.toReal_ofReal (hpow_nn _)] at h0
    exact h0
  have hpow_tend : Tendsto (fun k => |g (χ k) x| ^ p) atTop (𝓝 0) :=
    hsumm.tendsto_atTop_zero
  have habs_tend : Tendsto (fun k => |g (χ k) x|) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => (|g (χ k) x| ^ p) ^ ((1 : ℝ) / p)) atTop (𝓝 ((0 : ℝ) ^ ((1 : ℝ) / p))) :=
      (Real.continuous_rpow_const (by positivity)).continuousAt.tendsto.comp hpow_tend
    have hp0 : (1 : ℝ) / p ≠ 0 := by positivity
    rw [Real.zero_rpow hp0] at h1
    refine h1.congr fun k => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    have hmul : (p : ℝ) * ((1 : ℝ) / p) = 1 := by
      have hpne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
      field_simp
    rw [hmul, Real.rpow_one]
  exact tendsto_zero_iff_norm_tendsto_zero.mpr habs_tend

/-! ### 2. Lipschitz-Schranke für `potential p` und Konvergenz der Materie- und Potentialterme -/

private theorem log_one_add_sub_le (b u₁ u₂ : ℝ) (hb : 0 < b) (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    |Real.log (1 + b * u₁) - Real.log (1 + b * u₂)| ≤ b * |u₁ - u₂| := by
  have h1 : 1 ≤ 1 + b * u₁ := by nlinarith
  have h2 : 1 ≤ 1 + b * u₂ := by nlinarith
  have haux : ∀ a c : ℝ, 1 ≤ a → 1 ≤ c → a ≤ c → Real.log c - Real.log a ≤ c - a := by
    intro a c ha hc hac
    have ha0 : 0 < a := by linarith
    have hc0 : 0 < c := by linarith
    rw [← Real.log_div hc0.ne' ha0.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos hc0 ha0)
    have hdiv : c / a - 1 ≤ c - a := by
      rw [div_sub_one ha0.ne']
      exact div_le_self (by linarith) ha
    exact hlog.trans hdiv
  rcases le_total u₁ u₂ with hle | hle
  · have hsub : 0 ≤ Real.log (1 + b * u₂) - Real.log (1 + b * u₁) :=
      sub_nonneg.mpr (Real.log_le_log (by linarith) (by nlinarith))
    rw [abs_sub_comm (Real.log (1 + b * u₁)) _, abs_of_nonneg hsub,
      abs_sub_comm u₁ u₂, abs_of_nonneg (sub_nonneg.mpr hle)]
    have h := haux (1 + b * u₁) (1 + b * u₂) h1 h2 (by nlinarith)
    linarith
  · have hsub : 0 ≤ Real.log (1 + b * u₁) - Real.log (1 + b * u₂) :=
      sub_nonneg.mpr (Real.log_le_log (by linarith) (by nlinarith))
    rw [abs_of_nonneg hsub, abs_of_nonneg (sub_nonneg.mpr hle)]
    have h := haux (1 + b * u₂) (1 + b * u₁) h2 h1 (by nlinarith)
    linarith

private theorem potential_lipschitz (p : Parameters) {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
    |potential p u₁ - potential p u₂| ≤ (|p.m ^ 2 - p.lam| + p.lam) * |u₁ - u₂| := by
  unfold potential SSZPaper.saturatingPotential
  have h1 : (p.m ^ 2 - p.lam) * u₁ + p.lam / p.b * Real.log (1 + p.b * u₁) -
      ((p.m ^ 2 - p.lam) * u₂ + p.lam / p.b * Real.log (1 + p.b * u₂)) =
      (p.m ^ 2 - p.lam) * (u₁ - u₂) + (p.lam / p.b) * (Real.log (1 + p.b * u₁) - Real.log (1 + p.b * u₂)) := by
    ring
  rw [h1]
  have hlog := log_one_add_sub_le p.b u₁ u₂ p.bPos hu₁ hu₂
  have hlam : 0 ≤ p.lam := p.lamPos.le
  have hb : 0 < p.b := p.bPos
  calc |(p.m ^ 2 - p.lam) * (u₁ - u₂) + p.lam / p.b * (Real.log (1 + p.b * u₁) - Real.log (1 + p.b * u₂))|
      ≤ |(p.m ^ 2 - p.lam) * (u₁ - u₂)| + |p.lam / p.b * (Real.log (1 + p.b * u₁) - Real.log (1 + p.b * u₂))| :=
        abs_add_le _ _
    _ = |p.m ^ 2 - p.lam| * |u₁ - u₂| + (p.lam / p.b) * |Real.log (1 + p.b * u₁) - Real.log (1 + p.b * u₂)| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg hlam hb.le)]
    _ ≤ |p.m ^ 2 - p.lam| * |u₁ - u₂| + (p.lam / p.b) * (p.b * |u₁ - u₂|) := by
        gcongr
    _ = (|p.m ^ 2 - p.lam| + p.lam) * |u₁ - u₂| := by
        have hbne : p.b ≠ 0 := hb.ne'
        field_simp

private theorem density_L1_tendsto_of_L2
    (fn : ℕ → MatterProfile) (f : MatterProfile)
    (hre : Tendsto (fun n => ∫ x, (fn n).re.f x ^ 2 - 2 * (fn n).re.f x * f.re.f x + f.re.f x ^ 2) atTop (𝓝 0))
    (him : Tendsto (fun n => ∫ x, (fn n).im.f x ^ 2 - 2 * (fn n).im.f x * f.im.f x + f.im.f x ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |density (fn n) x - density f x|) atTop (𝓝 0) := by
  have hre' : Tendsto (fun n => ∫ x, ((fn n).re.f x - f.re.f x) ^ 2) atTop (𝓝 0) := by
    refine hre.congr fun n => integral_congr_ae (Eventually.of_forall fun x => by ring)
  have him' : Tendsto (fun n => ∫ x, ((fn n).im.f x - f.im.f x) ^ 2) atTop (𝓝 0) := by
    refine him.congr fun n => integral_congr_ae (Eventually.of_forall fun x => by ring)
  have hcomp : ∀ (un : ℕ → RealProfile) (u : RealProfile),
      Tendsto (fun n => ∫ x, ((un n).f x - u.f x) ^ 2) atTop (𝓝 0) →
      Tendsto (fun n => ∫ x, |((un n).f x) ^ 2 - (u.f x) ^ 2|) atTop (𝓝 0) := by
    intro un u ht
    have hbd_sum : ∀ n, ∫ x, |((un n).f x) ^ 2 - (u.f x) ^ 2| ≤
        Real.sqrt (∫ x, ((un n).f x - u.f x) ^ 2) *
          (Real.sqrt (∫ x, ((un n).f x - u.f x) ^ 2) + 2 * Real.sqrt (∫ x, u.f x ^ 2)) := by
      intro n
      have hdiff_mem : MemLp (fun x => (un n).f x - u.f x) 2 volume := (un n).fL2.sub u.fL2
      have hadd_mem : MemLp (fun x => (un n).f x + u.f x) 2 volume := (un n).fL2.add u.fL2
      have hdiff_abs : MemLp (fun x => |(un n).f x - u.f x|) 2 volume := by
        simpa [Real.norm_eq_abs] using hdiff_mem.norm
      have hadd_abs : MemLp (fun x => |(un n).f x + u.f x|) 2 volume := by
        simpa [Real.norm_eq_abs] using hadd_mem.norm
      have h1 := l2_inner_le_sqrt_mul_sqrt hdiff_abs hadd_abs
      have heq_abs : ∫ x, |(un n).f x ^ 2 - u.f x ^ 2| =
          |∫ x, (|(un n).f x - u.f x| * |(un n).f x + u.f x|)| := by
        rw [abs_of_nonneg (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp; rw [← abs_mul]; congr 1; ring
      have heq_sq1 : ∫ x, |(un n).f x - u.f x| ^ 2 = ∫ x, ((un n).f x - u.f x) ^ 2 := by
        refine integral_congr_ae (Eventually.of_forall fun x => sq_abs _)
      have heq_sq2 : ∫ x, |(un n).f x + u.f x| ^ 2 = ∫ x, ((un n).f x + u.f x) ^ 2 := by
        refine integral_congr_ae (Eventually.of_forall fun x => sq_abs _)
      rw [heq_sq1, heq_sq2] at h1
      have heq_add : Real.sqrt (∫ x, ((un n).f x + u.f x) ^ 2) ≤
          Real.sqrt (∫ x, ((un n).f x - u.f x) ^ 2) + 2 * Real.sqrt (∫ x, u.f x ^ 2) := by
        have hid : (fun x => ((un n).f x + u.f x) ^ 2) =
            fun x => (((un n).f x - u.f x) + 2 * u.f x) ^ 2 := by
          ext x; ring
        rw [hid]
        have htri := norm_add_le (hdiff_mem.toLp _) ((u.fL2.const_mul 2).toLp _)
        have hnorm1 : ‖hdiff_mem.toLp _‖ = Real.sqrt (∫ x, ((un n).f x - u.f x) ^ 2) := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
          congr 1; refine integral_congr_ae ?_
          filter_upwards [hdiff_mem.coeFn_toLp] with x hx
          simp [hx, sq]
        have hnorm2 : ‖(u.fL2.const_mul 2).toLp _‖ = 2 * Real.sqrt (∫ x, u.f x ^ 2) := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
          have heq2 : ∫ x, ⟪((u.fL2.const_mul 2).toLp _ : Space → ℝ) x,
              ((u.fL2.const_mul 2).toLp _ : Space → ℝ) x⟫_ℝ = 4 * ∫ x, u.f x ^ 2 := by
            rw [← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [(u.fL2.const_mul 2).coeFn_toLp] with x hx
            simp only [RCLike.inner_apply, conj_trivial]
            rw [hx]; ring
          rw [heq2, show (4 : ℝ) * ∫ x, u.f x ^ 2 = 2 ^ 2 * ∫ x, u.f x ^ 2 by ring,
            Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
        have hnorm_sum : ‖hdiff_mem.toLp _ + (u.fL2.const_mul 2).toLp _‖ =
            Real.sqrt (∫ x, ((un n).f x - u.f x + 2 * u.f x) ^ 2) := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
          congr 1; refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add (hdiff_mem.toLp _) ((u.fL2.const_mul 2).toLp _),
            hdiff_mem.coeFn_toLp, (u.fL2.const_mul 2).coeFn_toLp] with x hadd hx1 hx2
          simp only [RCLike.inner_apply, conj_trivial, Pi.add_apply] at hadd ⊢
          rw [hadd, hx1, hx2]; ring
        linarith
      rw [heq_abs]
      exact h1.trans (mul_le_mul_of_nonneg_left heq_add (Real.sqrt_nonneg _))
    have ht_rhs : Tendsto (fun n => Real.sqrt (∫ x, ((un n).f x - u.f x) ^ 2) *
        (Real.sqrt (∫ x, ((un n).f x - u.f x) ^ 2) + 2 * Real.sqrt (∫ x, u.f x ^ 2))) atTop (𝓝 0) := by
      have hs : Tendsto (fun n => Real.sqrt (∫ x, ((un n).f x - u.f x) ^ 2)) atTop (𝓝 0) := by
        simpa [Function.comp_def] using (Real.continuous_sqrt.tendsto 0).comp ht
      simpa using hs.mul (hs.add tendsto_const_nhds)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_rhs
      (fun n => integral_nonneg fun _ => abs_nonneg _) hbd_sum
  have h1 := hcomp (fun n => (fn n).re) f.re hre'
  have h2 := hcomp (fun n => (fn n).im) f.im him'
  have hle : ∀ n, ∫ x, |density (fn n) x - density f x| ≤
      (∫ x, |(fn n).re.f x ^ 2 - f.re.f x ^ 2|) + (∫ x, |(fn n).im.f x ^ 2 - f.im.f x ^ 2|) := by
    intro n
    have hi1 : Integrable (fun x => |(fn n).re.f x ^ 2 - f.re.f x ^ 2|) := by
      have hm1 : Integrable (fun x => (fn n).re.f x ^ 2) := by
        simpa [Real.norm_eq_abs, sq_abs] using (fn n).re.fL2.integrable_sq
      have hm2 : Integrable (fun x => f.re.f x ^ 2) := by
        simpa [Real.norm_eq_abs, sq_abs] using f.re.fL2.integrable_sq
      exact (hm1.sub hm2).abs
    have hi2 : Integrable (fun x => |(fn n).im.f x ^ 2 - f.im.f x ^ 2|) := by
      have hm1 : Integrable (fun x => (fn n).im.f x ^ 2) := by
        simpa [Real.norm_eq_abs, sq_abs] using (fn n).im.fL2.integrable_sq
      have hm2 : Integrable (fun x => f.im.f x ^ 2) := by
        simpa [Real.norm_eq_abs, sq_abs] using f.im.fL2.integrable_sq
      exact (hm1.sub hm2).abs
    have hi_lhs : Integrable (fun x => |density (fn n) x - density f x|) := by
      have ha : AEStronglyMeasurable (fun x => |density (fn n) x - density f x|) volume :=
        continuous_abs.comp_aestronglyMeasurable
          ((((fn n).re.fL2.aestronglyMeasurable.pow 2).add ((fn n).im.fL2.aestronglyMeasurable.pow 2)).sub
            ((f.re.fL2.aestronglyMeasurable.pow 2).add (f.im.fL2.aestronglyMeasurable.pow 2)))
      refine (hi1.add hi2).mono' ha (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      unfold density
      rw [show (fn n).re.f x ^ 2 + (fn n).im.f x ^ 2 - (f.re.f x ^ 2 + f.im.f x ^ 2) =
        ((fn n).re.f x ^ 2 - f.re.f x ^ 2) + ((fn n).im.f x ^ 2 - f.im.f x ^ 2) by ring]
      exact abs_add_le _ _
    rw [← integral_add hi1 hi2]
    refine integral_mono hi_lhs (hi1.add hi2) fun x => ?_
    unfold density
    rw [show (fn n).re.f x ^ 2 + (fn n).im.f x ^ 2 - (f.re.f x ^ 2 + f.im.f x ^ 2) =
      ((fn n).re.f x ^ 2 - f.re.f x ^ 2) + ((fn n).im.f x ^ 2 - f.im.f x ^ 2) by ring]
    exact abs_add_le _ _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h1.add h2)
    (fun n => integral_nonneg fun _ => abs_nonneg _) hle

/-! ### 3. Schwacher Gradient für `yLim` über `SafeField` + dominierte Konvergenz -/

private theorem weakGradient_of_ae_safeField_limit
    (yn : ℕ → SegmentProfile) (y : Space → ℝ) (gy : Fin 3 → Space → ℝ)
    (hSafe : ∀ n, SafeField (yn n))
    (hae : ∀ᵐ x ∂volume, Tendsto (fun n => (yn n).y x) atTop (𝓝 (y x)))
    (hgy : ∀ i, MemLp (gy i) 2 volume)
    (hweak_g : ∀ i (v : Lp ℝ 2 (volume : Measure Space)),
      Tendsto (fun n => ⟪((yn n).gradL2 i).toLp _, v⟫_ℝ) atTop (𝓝 ⟪(hgy i).toLp _, v⟫_ℝ)) :
    WeakGradient y gy := by
  intro i test hCinf hsupp
  let dtest : Space → ℝ := fun x => (fderiv ℝ test x) (Pi.single i (1 : ℝ))
  have hcont_dtest : Continuous dtest :=
    ((hCinf.continuous_fderiv (by simp)).clm_apply continuous_const)
  have hsupp_dtest : HasCompactSupport dtest := by
    change HasCompactSupport ((fun L : Space →L[ℝ] ℝ => L (Pi.single i (1 : ℝ))) ∘ fderiv ℝ test)
    exact (hsupp.fderiv ℝ).comp_left rfl
  have hdtest_int : Integrable dtest volume := hcont_dtest.integrable_of_hasCompactSupport hsupp_dtest
  have htest_mem : MemLp test 2 volume := hCinf.continuous.memLp_of_hasCompactSupport hsupp
  have hbd_ae : ∀ n, ∀ᵐ x ∂volume, ‖(yn n).y x * dtest x‖ ≤ Real.log 4 * |dtest x| := by
    intro n
    filter_upwards [hSafe n] with x hx
    have h1 := Real.log_le_log (by positivity) hx.1
    have h2 := Real.log_le_log (Real.exp_pos _) hx.2
    rw [Real.log_exp] at h1 h2
    rw [one_div, Real.log_inv] at h1
    have habs : |(yn n).y x| ≤ Real.log 4 := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right habs (abs_nonneg _)
  have hL : Tendsto (fun n => ∫ x, (yn n).y x * dtest x) atTop (𝓝 (∫ x, y x * dtest x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => Real.log 4 * |dtest x|)
      (fun n => ((yn n).yL6.aestronglyMeasurable).mul hcont_dtest.aestronglyMeasurable)
      (hdtest_int.abs.const_mul (Real.log 4)) hbd_ae ?_
    filter_upwards [hae] with x hx
    exact hx.mul tendsto_const_nhds
  have hR : Tendsto (fun n => -(∫ x, (yn n).grad i x * test x)) atTop (𝓝 (-(∫ x, gy i x * test x))) := by
    have heq_n : ∀ n, ∫ x, (yn n).grad i x * test x = ⟪((yn n).gradL2 i).toLp _, htest_mem.toLp _⟫_ℝ := by
      intro n
      rw [L2.inner_def]
      refine (integral_congr_ae ?_).symm
      filter_upwards [((yn n).gradL2 i).coeFn_toLp, htest_mem.coeFn_toLp] with x hx1 hx2
      simp [hx1, hx2, mul_comm]
    have heq_lim : ∫ x, gy i x * test x = ⟪(hgy i).toLp _, htest_mem.toLp _⟫_ℝ := by
      rw [L2.inner_def]
      refine (integral_congr_ae ?_).symm
      filter_upwards [(hgy i).coeFn_toLp, htest_mem.coeFn_toLp] with x hx1 hx2
      simp [hx1, hx2, mul_comm]
    simp_rw [heq_n, heq_lim]
    exact (hweak_g i (htest_mem.toLp _)).neg
  have heq : ∀ n, ∫ x, (yn n).y x * dtest x = -(∫ x, (yn n).grad i x * test x) :=
    fun n => (yn n).weak i test hCinf hsupp
  exact tendsto_nhds_unique hL (hR.congr (fun n => (heq n).symm))

/-! ### 4. Transfer von gewichteten `L⁴`-Gradienten auf ungewichtete `fieldDistanceFourth` -/

private theorem fieldDistanceFourth_tendsto_zero_of_weighted
    (yn : ℕ → SegmentProfile) (y : SegmentProfile)
    (hSafe : ∀ n, SafeField (yn n)) (hSafe_lim : SafeField y)
    (hy_ae : ∀ᵐ x ∂volume, Tendsto (fun n => (yn n).y x) atTop (𝓝 (y.y x)))
    (hgn4 : ∀ n, Integrable (fun x => (∑ i : Fin 3, weightedGrad (yn n) i x ^ 2) ^ 2))
    (hz4 : Integrable (fun x => (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2))
    (hz_tend : Tendsto (fun n => ∫ x, (∑ i : Fin 3, (weightedGrad (yn n) i x - weightedGrad y i x) ^ 2) ^ 2)
      atTop (𝓝 0)) :
    Tendsto (fun n => fieldDistanceFourth (yn n) y 0) atTop (𝓝 0) := by
  have heq_dist : ∀ n, fieldDistanceFourth (yn n) y 0 =
      ∫ x, (∑ i : Fin 3, ((yn n).grad i x - y.grad i x) ^ 2) ^ 2 := by
    intro n; unfold fieldDistanceFourth; simp
  simp_rw [heq_dist]
  have hexp_neg_bd : ∀ (z : SegmentProfile), SafeField z →
      ∀ᵐ x ∂volume, Real.exp (-(z.y x) / 2) ≤ 2 := by
    intro z hz
    filter_upwards [hz] with x hx
    have hsq : Real.exp (-(z.y x) / 2) ^ 2 = (Real.exp (z.y x))⁻¹ := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg]; ring_nf
    have hinv : (Real.exp (z.y x))⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith [hx.1]
    nlinarith [Real.exp_pos (-(z.y x) / 2)]
  have hterm2_tend : Tendsto (fun n => ∫ x, (Real.exp (-((yn n).y x) / 2) - Real.exp (-(y.y x) / 2)) ^ 4 *
      (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2) atTop (𝓝 0) := by
    have hdc : Tendsto (fun n => ∫ x, (Real.exp (-((yn n).y x) / 2) - Real.exp (-(y.y x) / 2)) ^ 4 *
        (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2) atTop (𝓝 (∫ _ : Space, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (G := ℝ)
        (fun x => 256 * (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2)
        ?_ (hz4.const_mul 256) ?_ ?_
      · intro n
        have h1 : AEStronglyMeasurable (fun x => (Real.exp (-((yn n).y x) / 2) - Real.exp (-(y.y x) / 2)) ^ 4) volume := by
          have ha : AEStronglyMeasurable (fun x => Real.exp (-((yn n).y x) / 2)) volume :=
            ((Real.continuous_exp.measurable.comp (measurable_id.neg.div_const 2)).comp_aemeasurable
              (yn n).yL6.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
          have hb : AEStronglyMeasurable (fun x => Real.exp (-(y.y x) / 2)) volume :=
            ((Real.continuous_exp.measurable.comp (measurable_id.neg.div_const 2)).comp_aemeasurable
              y.yL6.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
          exact (ha.sub hb).pow 4
        exact h1.mul hz4.aestronglyMeasurable
      · intro n
        filter_upwards [hexp_neg_bd (yn n) (hSafe n), hexp_neg_bd y hSafe_lim] with x h1 h2
        have hdiff : |Real.exp (-((yn n).y x) / 2) - Real.exp (-(y.y x) / 2)| ≤ 4 := by
          rw [abs_le]; constructor <;> linarith [Real.exp_pos (-((yn n).y x) / 2), Real.exp_pos (-(y.y x) / 2)]
        have hpow4 : (Real.exp (-((yn n).y x) / 2) - Real.exp (-(y.y x) / 2)) ^ 4 ≤ 256 := by
          have h := pow_le_pow_left₀ (abs_nonneg _) hdiff 4
          calc (Real.exp (-((yn n).y x) / 2) - Real.exp (-(y.y x) / 2)) ^ 4
              = |Real.exp (-((yn n).y x) / 2) - Real.exp (-(y.y x) / 2)| ^ 4 := by
                rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
            _ ≤ 4 ^ 4 := h
            _ = 256 := by norm_num
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
        exact mul_le_mul_of_nonneg_right hpow4 (sq_nonneg _)
      · filter_upwards [hy_ae] with x hx
        have h1 : Tendsto (fun n => Real.exp (-((yn n).y x) / 2)) atTop (𝓝 (Real.exp (-(y.y x) / 2))) :=
          (Real.continuous_exp.tendsto _).comp (hx.neg.div_const 2)
        simpa using ((h1.sub (tendsto_const_nhds (x := Real.exp (-(y.y x) / 2)))).pow 4).mul
          (tendsto_const_nhds (x := (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2))
    simpa using hdc
  have hpw_le : ∀ n, ∀ᵐ x ∂volume, (∑ i : Fin 3, ((yn n).grad i x - y.grad i x) ^ 2) ^ 2 ≤
      128 * (∑ i : Fin 3, (weightedGrad (yn n) i x - weightedGrad y i x) ^ 2) ^ 2 +
      8 * ((Real.exp (-((yn n).y x) / 2) - Real.exp (-(y.y x) / 2)) ^ 4 *
        (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2) := by
    intro n
    filter_upwards [hexp_neg_bd (yn n) (hSafe n)] with x hx
    have hcomp : ∀ i : Fin 3, ((yn n).grad i x - y.grad i x) ^ 2 ≤
        2 * (Real.exp (-((yn n).y x) / 2) ^ 2 * (weightedGrad (yn n) i x - weightedGrad y i x) ^ 2) +
        2 * ((Real.exp (-((yn n).y x) / 2) - Real.exp (-(y.y x) / 2)) ^ 2 * weightedGrad y i x ^ 2) := by
      intro i
      have hid : (yn n).grad i x - y.grad i x =
          Real.exp (-((yn n).y x) / 2) * (weightedGrad (yn n) i x - weightedGrad y i x) +
          (Real.exp (-((yn n).y x) / 2) - Real.exp (-(y.y x) / 2)) * weightedGrad y i x := by
        unfold weightedGrad
        have h1 : Real.exp (-((yn n).y x) / 2) * Real.exp ((yn n).y x / 2) = 1 := by
          rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
        have h2 : Real.exp (-(y.y x) / 2) * Real.exp (y.y x / 2) = 1 := by
          rw [← Real.exp_add, neg_div, neg_add_cancel, Real.exp_zero]
        calc (yn n).grad i x - y.grad i x
            = (Real.exp (-((yn n).y x) / 2) * Real.exp ((yn n).y x / 2)) * (yn n).grad i x -
              (Real.exp (-(y.y x) / 2) * Real.exp (y.y x / 2)) * y.grad i x := by rw [h1, h2, one_mul, one_mul]
          _ = _ := by ring
      rw [hid]
      nlinarith [sq_nonneg (Real.exp (-((yn n).y x) / 2) * (weightedGrad (yn n) i x - weightedGrad y i x) -
        (Real.exp (-((yn n).y x) / 2) - Real.exp (-(y.y x) / 2)) * weightedGrad y i x)]
    have hsum_le : ∑ i : Fin 3, ((yn n).grad i x - y.grad i x) ^ 2 ≤
        8 * ∑ i : Fin 3, (weightedGrad (yn n) i x - weightedGrad y i x) ^ 2 +
        2 * (Real.exp (-((yn n).y x) / 2) - Real.exp (-(y.y x) / 2)) ^ 2 *
          ∑ i : Fin 3, weightedGrad y i x ^ 2 := by
      have h1 : ∑ i : Fin 3, ((yn n).grad i x - y.grad i x) ^ 2 ≤
          ∑ i : Fin 3, (2 * (Real.exp (-((yn n).y x) / 2) ^ 2 * (weightedGrad (yn n) i x - weightedGrad y i x) ^ 2) +
            2 * ((Real.exp (-((yn n).y x) / 2) - Real.exp (-(y.y x) / 2)) ^ 2 * weightedGrad y i x ^ 2)) :=
        Finset.sum_le_sum fun i _ => hcomp i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum] at h1
      have hexp_sq : Real.exp (-((yn n).y x) / 2) ^ 2 ≤ 4 := by
        have := pow_le_pow_left₀ (Real.exp_pos _).le hx 2; linarith
      have hnn : 0 ≤ ∑ i : Fin 3, (weightedGrad (yn n) i x - weightedGrad y i x) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      nlinarith
    have hnn_l : 0 ≤ ∑ i : Fin 3, ((yn n).grad i x - y.grad i x) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq := pow_le_pow_left₀ hnn_l hsum_le 2
    nlinarith [sq_nonneg (8 * ∑ i : Fin 3, (weightedGrad (yn n) i x - weightedGrad y i x) ^ 2 -
      2 * (Real.exp (-((yn n).y x) / 2) - Real.exp (-(y.y x) / 2)) ^ 2 * ∑ i : Fin 3, weightedGrad y i x ^ 2)]
  have hint_diffZ : ∀ n, Integrable (fun x => (∑ i : Fin 3, (weightedGrad (yn n) i x - weightedGrad y i x) ^ 2) ^ 2) := by
    intro n
    have hdom : Integrable (fun x => 8 * ((∑ i : Fin 3, weightedGrad (yn n) i x ^ 2) ^ 2 +
        (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2)) :=
      ((hgn4 n).add hz4).const_mul 8
    have ha : AEStronglyMeasurable (fun x => (∑ i : Fin 3, (weightedGrad (yn n) i x - weightedGrad y i x) ^ 2) ^ 2) volume := by
      refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ => ?_).pow 2
      have h1 : AEStronglyMeasurable (fun x => weightedGrad (yn n) i x) volume :=
        ((Real.continuous_exp.measurable.comp (measurable_id.div_const 2)).comp_aemeasurable
          (yn n).yL6.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.mul ((yn n).gradL2 i).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun x => weightedGrad y i x) volume :=
        ((Real.continuous_exp.measurable.comp (measurable_id.div_const 2)).comp_aemeasurable
          y.yL6.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.mul (y.gradL2 i).aestronglyMeasurable
      exact (h1.sub h2).pow 2
    refine hdom.mono' ha (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsum : ∑ i : Fin 3, (weightedGrad (yn n) i x - weightedGrad y i x) ^ 2 ≤
        2 * ∑ i : Fin 3, weightedGrad (yn n) i x ^ 2 + 2 * ∑ i : Fin 3, weightedGrad y i x ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      nlinarith [sq_nonneg (weightedGrad (yn n) i x + weightedGrad y i x)]
    have hnn : 0 ≤ ∑ i : Fin 3, (weightedGrad (yn n) i x - weightedGrad y i x) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hsq := pow_le_pow_left₀ hnn hsum 2
    nlinarith [sq_nonneg ((∑ i : Fin 3, weightedGrad (yn n) i x ^ 2) - (∑ i : Fin 3, weightedGrad y i x ^ 2))]
  have hint_t2 : ∀ n, Integrable (fun x => (Real.exp (-((yn n).y x) / 2) - Real.exp (-(y.y x) / 2)) ^ 4 *
      (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2) := by
    intro n
    have ha : AEStronglyMeasurable (fun x => (Real.exp (-((yn n).y x) / 2) - Real.exp (-(y.y x) / 2)) ^ 4 *
        (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2) volume := by
      have h1 : AEStronglyMeasurable (fun x => Real.exp (-((yn n).y x) / 2)) volume :=
        ((Real.continuous_exp.measurable.comp (measurable_id.neg.div_const 2)).comp_aemeasurable
          (yn n).yL6.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (fun x => Real.exp (-(y.y x) / 2)) volume :=
        ((Real.continuous_exp.measurable.comp (measurable_id.neg.div_const 2)).comp_aemeasurable
          y.yL6.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
      exact ((h1.sub h2).pow 4).mul hz4.aestronglyMeasurable
    refine (hz4.const_mul 256).mono' ha ?_
    filter_upwards [hexp_neg_bd (yn n) (hSafe n), hexp_neg_bd y hSafe_lim] with x h1 h2
    have hdiff : |Real.exp (-((yn n).y x) / 2) - Real.exp (-(y.y x) / 2)| ≤ 4 := by
      rw [abs_le]; constructor <;> linarith [Real.exp_pos (-((yn n).y x) / 2), Real.exp_pos (-(y.y x) / 2)]
    have hpow4 : (Real.exp (-((yn n).y x) / 2) - Real.exp (-(y.y x) / 2)) ^ 4 ≤ 256 := by
      calc (Real.exp (-((yn n).y x) / 2) - Real.exp (-(y.y x) / 2)) ^ 4
          = |Real.exp (-((yn n).y x) / 2) - Real.exp (-(y.y x) / 2)| ^ 4 := by
            rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
        _ ≤ 4 ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hdiff 4
        _ = 256 := by norm_num
    rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right hpow4 (sq_nonneg _)
  have hint_lhs : ∀ n, Integrable (fun x => (∑ i : Fin 3, ((yn n).grad i x - y.grad i x) ^ 2) ^ 2) := by
    intro n
    have ha : AEStronglyMeasurable (fun x => (∑ i : Fin 3, ((yn n).grad i x - y.grad i x) ^ 2) ^ 2) volume :=
      (Finset.aestronglyMeasurable_sum Finset.univ fun i _ =>
        (((yn n).gradL2 i).aestronglyMeasurable.sub (y.gradL2 i).aestronglyMeasurable).pow 2).pow 2
    refine ((hint_diffZ n).const_mul 128 |>.add ((hint_t2 n).const_mul 8)).mono' ha ?_
    filter_upwards [hpw_le n] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  have hle_int : ∀ n, ∫ x, (∑ i : Fin 3, ((yn n).grad i x - y.grad i x) ^ 2) ^ 2 ≤
      128 * (∫ x, (∑ i : Fin 3, (weightedGrad (yn n) i x - weightedGrad y i x) ^ 2) ^ 2) +
      8 * (∫ x, (Real.exp (-((yn n).y x) / 2) - Real.exp (-(y.y x) / 2)) ^ 4 *
        (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2) := by
    intro n
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add ((hint_diffZ n).const_mul 128) ((hint_t2 n).const_mul 8)]
    exact integral_mono_ae (hint_lhs n) (((hint_diffZ n).const_mul 128).add ((hint_t2 n).const_mul 8)) (hpw_le n)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hz_tend.const_mul 128).add (hterm2_tend.const_mul 8))
    (fun n => integral_nonneg fun _ => sq_nonneg _) hle_int

/-! ### 5. Konvergenz von `normSq`, `weightedNorm`, `matterV`, `weightedV` -/

private theorem weightedNorm_tendsto
    (fn : ℕ → MatterProfile) (yn : ℕ → SegmentProfile) (f : MatterProfile) (y : SegmentProfile)
    (hSafe : ∀ n, SafeField (yn n)) (hSafe_lim : SafeField y)
    (hy_ae : ∀ᵐ x ∂volume, Tendsto (fun n => (yn n).y x) atTop (𝓝 (y.y x)))
    (hdens_int : ∀ n, Integrable (density (fn n)))
    (hdens_lim : Integrable (density f))
    (hdens_tend : Tendsto (fun n => ∫ x, |density (fn n) x - density f x|) atTop (𝓝 0)) :
    Tendsto (fun n => weightedNorm (fn n) (yn n)) atTop (𝓝 (weightedNorm f y)) := by
  have hexp4_bd : ∀ (z : SegmentProfile), SafeField z → ∀ᵐ x ∂volume, Real.exp (-4 * z.y x) ≤ 256 := by
    intro z hz
    filter_upwards [hz] with x hx
    have hpow : Real.exp (-4 * z.y x) = (Real.exp (z.y x))⁻¹ ^ 4 := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; ring_nf
    have hinv : (Real.exp (z.y x))⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith [hx.1]
    rw [hpow]
    exact (pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos _).le) hinv 4).trans_eq (by norm_num)
  have hwn_int : ∀ (g : MatterProfile) (z : SegmentProfile), SafeField z → Integrable (density g) →
      Integrable (fun x => Real.exp (-4 * z.y x) * density g x) := by
    intro g z hz hg
    have ha : AEStronglyMeasurable (fun x => Real.exp (-4 * z.y x) * density g x) volume :=
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).comp_aemeasurable
        z.yL6.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.mul hg.aestronglyMeasurable
    refine (hg.const_mul 256).mono' ha ?_
    filter_upwards [hexp4_bd z hz] with x hx
    have hd_nn : 0 ≤ density g x := by unfold density; positivity
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hd_nn)]
    exact mul_le_mul_of_nonneg_right hx hd_nn
  have hterm2 : Tendsto (fun n => ∫ x, |Real.exp (-4 * (yn n).y x) - Real.exp (-4 * y.y x)| * density f x)
      atTop (𝓝 0) := by
    have hdc : Tendsto (fun n => ∫ x, |Real.exp (-4 * (yn n).y x) - Real.exp (-4 * y.y x)| * density f x)
        atTop (𝓝 (∫ _ : Space, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (G := ℝ) (fun x => 512 * density f x)
        ?_ (hdens_lim.const_mul 512) ?_ ?_
      · intro n
        have h1 : AEStronglyMeasurable (fun x => Real.exp (-4 * (yn n).y x)) volume :=
          ((Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id : Measurable (fun x : ℝ => x)))).comp_aemeasurable
            (yn n).yL6.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun x => Real.exp (-4 * y.y x)) volume :=
          ((Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id : Measurable (fun x : ℝ => x)))).comp_aemeasurable
            y.yL6.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
        exact (continuous_abs.comp_aestronglyMeasurable (h1.sub h2)).mul hdens_lim.aestronglyMeasurable
      · intro n
        filter_upwards [hexp4_bd (yn n) (hSafe n), hexp4_bd y hSafe_lim] with x h1 h2
        have hd_nn : 0 ≤ density f x := by unfold density; positivity
        have habs : |Real.exp (-4 * (yn n).y x) - Real.exp (-4 * y.y x)| ≤ 512 := by
          rw [abs_le]; constructor <;> linarith [Real.exp_pos (-4 * (yn n).y x), Real.exp_pos (-4 * y.y x)]
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hd_nn)]
        exact mul_le_mul_of_nonneg_right habs hd_nn
      · filter_upwards [hy_ae] with x hx
        have h1 : Tendsto (fun n => Real.exp (-4 * (yn n).y x)) atTop (𝓝 (Real.exp (-4 * y.y x))) :=
          (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hx)
        simpa using ((h1.sub (tendsto_const_nhds (x := Real.exp (-4 * y.y x)))).abs).mul
          (tendsto_const_nhds (x := density f x))
    simpa using hdc
  have hdiff_le : ∀ n, |weightedNorm (fn n) (yn n) - weightedNorm f y| ≤
      256 * (∫ x, |density (fn n) x - density f x|) +
      ∫ x, |Real.exp (-4 * (yn n).y x) - Real.exp (-4 * y.y x)| * density f x := by
    intro n
    unfold weightedNorm
    have hi1 := hwn_int (fn n) (yn n) (hSafe n) (hdens_int n)
    have hi2 := hwn_int f y hSafe_lim hdens_lim
    rw [← integral_sub hi1 hi2]
    have hnorm : ‖∫ x, Real.exp (-4 * (yn n).y x) * density (fn n) x - Real.exp (-4 * y.y x) * density f x‖ ≤
        ∫ x, ‖Real.exp (-4 * (yn n).y x) * density (fn n) x - Real.exp (-4 * y.y x) * density f x‖ :=
      norm_integral_le_integral_norm _
    rw [Real.norm_eq_abs] at hnorm
    have hi_rhs1 : Integrable (fun x => 256 * |density (fn n) x - density f x|) :=
      (hdens_int n |>.sub hdens_lim).abs.const_mul 256
    have hi_rhs2 : Integrable (fun x => |Real.exp (-4 * (yn n).y x) - Real.exp (-4 * y.y x)| * density f x) := by
      have ha : AEStronglyMeasurable (fun x => |Real.exp (-4 * (yn n).y x) - Real.exp (-4 * y.y x)| * density f x) volume :=
        (continuous_abs.comp_aestronglyMeasurable (((Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_id : Measurable (fun x : ℝ => x)))).comp_aemeasurable
            (yn n).yL6.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.sub
          ((Real.continuous_exp.measurable.comp
            (measurable_const.mul (measurable_id : Measurable (fun x : ℝ => x)))).comp_aemeasurable
              y.yL6.aestronglyMeasurable.aemeasurable).aestronglyMeasurable)).mul hdens_lim.aestronglyMeasurable
      refine (hdens_lim.const_mul 512).mono' ha ?_
      filter_upwards [hexp4_bd (yn n) (hSafe n), hexp4_bd y hSafe_lim] with x h1 h2
      have hd_nn : 0 ≤ density f x := by unfold density; positivity
      have habs : |Real.exp (-4 * (yn n).y x) - Real.exp (-4 * y.y x)| ≤ 512 := by
        rw [abs_le]; constructor <;> linarith [Real.exp_pos (-4 * (yn n).y x), Real.exp_pos (-4 * y.y x)]
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hd_nn)]
      exact mul_le_mul_of_nonneg_right habs hd_nn
    have hmono : ∫ x, ‖Real.exp (-4 * (yn n).y x) * density (fn n) x - Real.exp (-4 * y.y x) * density f x‖ ≤
        ∫ x, (256 * |density (fn n) x - density f x| +
          |Real.exp (-4 * (yn n).y x) - Real.exp (-4 * y.y x)| * density f x) := by
      refine integral_mono_ae (hi1.sub hi2).norm (hi_rhs1.add hi_rhs2) ?_
      filter_upwards [hexp4_bd (yn n) (hSafe n)] with x hx
      rw [Real.norm_eq_abs]
      have hid : Real.exp (-4 * (yn n).y x) * density (fn n) x - Real.exp (-4 * y.y x) * density f x =
          Real.exp (-4 * (yn n).y x) * (density (fn n) x - density f x) +
          (Real.exp (-4 * (yn n).y x) - Real.exp (-4 * y.y x)) * density f x := by ring
      rw [hid]
      have hd_nn : 0 ≤ density f x := by unfold density; positivity
      calc |Real.exp (-4 * (yn n).y x) * (density (fn n) x - density f x) +
              (Real.exp (-4 * (yn n).y x) - Real.exp (-4 * y.y x)) * density f x|
          ≤ |Real.exp (-4 * (yn n).y x) * (density (fn n) x - density f x)| +
            |(Real.exp (-4 * (yn n).y x) - Real.exp (-4 * y.y x)) * density f x| := abs_add_le _ _
        _ = Real.exp (-4 * (yn n).y x) * |density (fn n) x - density f x| +
            |Real.exp (-4 * (yn n).y x) - Real.exp (-4 * y.y x)| * density f x := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_nonneg hd_nn]
        _ ≤ 256 * |density (fn n) x - density f x| +
            |Real.exp (-4 * (yn n).y x) - Real.exp (-4 * y.y x)| * density f x := by
            gcongr
    rw [integral_add hi_rhs1 hi_rhs2, integral_const_mul] at hmono
    exact hnorm.trans hmono
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [Real.norm_eq_abs]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hdens_tend.const_mul 256).add hterm2)
    (fun n => abs_nonneg _) hdiff_le

private theorem weightedV_tendsto
    (p : Parameters) (fn : ℕ → MatterProfile) (yn : ℕ → SegmentProfile)
    (f : MatterProfile) (y : SegmentProfile)
    (hSafe : ∀ n, SafeField (yn n)) (hSafe_lim : SafeField y)
    (hy_ae : ∀ᵐ x ∂volume, Tendsto (fun n => (yn n).y x) atTop (𝓝 (y.y x)))
    (hdens_int : ∀ n, Integrable (density (fn n)))
    (hdens_lim : Integrable (density f))
    (hdens_tend : Tendsto (fun n => ∫ x, |density (fn n) x - density f x|) atTop (𝓝 0)) :
    Tendsto (fun n => weightedV p (fn n) (yn n)) atTop (𝓝 (weightedV p f y)) := by
  have hexp2_bd : ∀ (z : SegmentProfile), SafeField z → ∀ᵐ x ∂volume, Real.exp (-2 * z.y x) ≤ 16 := by
    intro z hz
    filter_upwards [hz] with x hx
    have hpow : Real.exp (-2 * z.y x) = (Real.exp (z.y x))⁻¹ ^ 2 := by
      rw [← Real.exp_neg, ← Real.exp_nat_mul]; ring_nf
    have hinv : (Real.exp (z.y x))⁻¹ ≤ 4 := by
      rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith [hx.1]
    rw [hpow]
    exact (pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos _).le) hinv 2).trans_eq (by norm_num)
  have hpot_aem : ∀ (g : MatterProfile), Integrable (density g) →
      AEStronglyMeasurable (fun x => potential p (density g x)) volume := by
    intro g hg
    have heq : (fun x => potential p (density g x)) = fun x =>
        (p.m ^ 2 - p.lam) * density g x + (p.lam / p.b) * Real.log (1 + p.b * density g x) := by
      ext x; unfold potential SSZPaper.saturatingPotential; rfl
    rw [heq]
    have h1 : AEStronglyMeasurable (fun x => (p.m ^ 2 - p.lam) * density g x) volume :=
      aestronglyMeasurable_const.mul hg.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun x => (p.lam / p.b) * Real.log (1 + p.b * density g x)) volume :=
      aestronglyMeasurable_const.mul ((Real.measurable_log.comp
        (measurable_const.add (measurable_const.mul measurable_id))).comp_aemeasurable
          hg.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    exact h1.add h2
  have hpot_int : ∀ (g : MatterProfile), Integrable (density g) →
      Integrable (fun x => potential p (density g x)) := by
    intro g hg
    refine (hg.const_mul (p.m ^ 2)).mono' (hpot_aem g hg) (Eventually.of_forall fun x => ?_)
    have hd_nn : 0 ≤ density g x := by unfold density; positivity
    rw [Real.norm_of_nonneg (concrete_potential_nonnegative p (density g x) hd_nn)]
    exact concrete_potential_upper p (density g x) hd_nn
  have hwv_int : ∀ (g : MatterProfile) (z : SegmentProfile), SafeField z → Integrable (density g) →
      Integrable (fun x => Real.exp (-2 * z.y x) * potential p (density g x)) := by
    intro g z hz hg
    have ha : AEStronglyMeasurable (fun x => Real.exp (-2 * z.y x) * potential p (density g x)) volume :=
      ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).comp_aemeasurable
        z.yL6.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.mul (hpot_aem g hg)
    refine ((hpot_int g hg).const_mul 16).mono' ha ?_
    filter_upwards [hexp2_bd z hz] with x hx
    have hd_nn : 0 ≤ density g x := by unfold density; positivity
    have hp_nn : 0 ≤ potential p (density g x) := concrete_potential_nonnegative p (density g x) hd_nn
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hp_nn)]
    exact mul_le_mul_of_nonneg_right hx hp_nn
  have hterm2 : Tendsto (fun n => ∫ x, |Real.exp (-2 * (yn n).y x) - Real.exp (-2 * y.y x)| *
      potential p (density f x)) atTop (𝓝 0) := by
    have hdc : Tendsto (fun n => ∫ x, |Real.exp (-2 * (yn n).y x) - Real.exp (-2 * y.y x)| *
        potential p (density f x)) atTop (𝓝 (∫ _ : Space, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (G := ℝ) (fun x => 32 * potential p (density f x))
        ?_ ((hpot_int f hdens_lim).const_mul 32) ?_ ?_
      · intro n
        have h1 : AEStronglyMeasurable (fun x => Real.exp (-2 * (yn n).y x)) volume :=
          ((Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id : Measurable (fun x : ℝ => x)))).comp_aemeasurable
            (yn n).yL6.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
        have h2 : AEStronglyMeasurable (fun x => Real.exp (-2 * y.y x)) volume :=
          ((Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_id : Measurable (fun x : ℝ => x)))).comp_aemeasurable
            y.yL6.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
        exact (continuous_abs.comp_aestronglyMeasurable (h1.sub h2)).mul (hpot_aem f hdens_lim)
      · intro n
        filter_upwards [hexp2_bd (yn n) (hSafe n), hexp2_bd y hSafe_lim] with x h1 h2
        have hd_nn : 0 ≤ density f x := by unfold density; positivity
        have hp_nn : 0 ≤ potential p (density f x) := concrete_potential_nonnegative p (density f x) hd_nn
        have habs : |Real.exp (-2 * (yn n).y x) - Real.exp (-2 * y.y x)| ≤ 32 := by
          rw [abs_le]; constructor <;> linarith [Real.exp_pos (-2 * (yn n).y x), Real.exp_pos (-2 * y.y x)]
        rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hp_nn)]
        exact mul_le_mul_of_nonneg_right habs hp_nn
      · filter_upwards [hy_ae] with x hx
        have h1 : Tendsto (fun n => Real.exp (-2 * (yn n).y x)) atTop (𝓝 (Real.exp (-2 * y.y x))) :=
          (Real.continuous_exp.tendsto _).comp (tendsto_const_nhds.mul hx)
        simpa using ((h1.sub (tendsto_const_nhds (x := Real.exp (-2 * y.y x)))).abs).mul
          (tendsto_const_nhds (x := potential p (density f x)))
    simpa using hdc
  let L : ℝ := |p.m ^ 2 - p.lam| + p.lam
  have hL_nn : 0 ≤ L := add_nonneg (abs_nonneg _) p.lamPos.le
  have hdiff_le : ∀ n, |weightedV p (fn n) (yn n) - weightedV p f y| ≤
      (16 * L) * (∫ x, |density (fn n) x - density f x|) +
      ∫ x, |Real.exp (-2 * (yn n).y x) - Real.exp (-2 * y.y x)| * potential p (density f x) := by
    intro n
    unfold weightedV
    have hi1 := hwv_int (fn n) (yn n) (hSafe n) (hdens_int n)
    have hi2 := hwv_int f y hSafe_lim hdens_lim
    rw [← integral_sub hi1 hi2]
    have hnorm : ‖∫ x, Real.exp (-2 * (yn n).y x) * potential p (density (fn n) x) -
          Real.exp (-2 * y.y x) * potential p (density f x)‖ ≤
        ∫ x, ‖Real.exp (-2 * (yn n).y x) * potential p (density (fn n) x) -
          Real.exp (-2 * y.y x) * potential p (density f x)‖ :=
      norm_integral_le_integral_norm _
    rw [Real.norm_eq_abs] at hnorm
    have hi_rhs1 : Integrable (fun x => (16 * L) * |density (fn n) x - density f x|) :=
      (hdens_int n |>.sub hdens_lim).abs.const_mul (16 * L)
    have hi_rhs2 : Integrable (fun x => |Real.exp (-2 * (yn n).y x) - Real.exp (-2 * y.y x)| *
        potential p (density f x)) := by
      have ha : AEStronglyMeasurable (fun x => |Real.exp (-2 * (yn n).y x) - Real.exp (-2 * y.y x)| *
          potential p (density f x)) volume :=
        (continuous_abs.comp_aestronglyMeasurable (((Real.continuous_exp.measurable.comp
          (measurable_const.mul (measurable_id : Measurable (fun x : ℝ => x)))).comp_aemeasurable
            (yn n).yL6.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.sub
          ((Real.continuous_exp.measurable.comp
            (measurable_const.mul (measurable_id : Measurable (fun x : ℝ => x)))).comp_aemeasurable
              y.yL6.aestronglyMeasurable.aemeasurable).aestronglyMeasurable)).mul (hpot_aem f hdens_lim)
      refine ((hpot_int f hdens_lim).const_mul 32).mono' ha ?_
      filter_upwards [hexp2_bd (yn n) (hSafe n), hexp2_bd y hSafe_lim] with x h1 h2
      have hd_nn : 0 ≤ density f x := by unfold density; positivity
      have hp_nn : 0 ≤ potential p (density f x) := concrete_potential_nonnegative p (density f x) hd_nn
      have habs : |Real.exp (-2 * (yn n).y x) - Real.exp (-2 * y.y x)| ≤ 32 := by
        rw [abs_le]; constructor <;> linarith [Real.exp_pos (-2 * (yn n).y x), Real.exp_pos (-2 * y.y x)]
      rw [Real.norm_of_nonneg (mul_nonneg (abs_nonneg _) hp_nn)]
      exact mul_le_mul_of_nonneg_right habs hp_nn
    have hmono : ∫ x, ‖Real.exp (-2 * (yn n).y x) * potential p (density (fn n) x) -
            Real.exp (-2 * y.y x) * potential p (density f x)‖ ≤
        ∫ x, ((16 * L) * |density (fn n) x - density f x| +
          |Real.exp (-2 * (yn n).y x) - Real.exp (-2 * y.y x)| * potential p (density f x)) := by
      refine integral_mono_ae (hi1.sub hi2).norm (hi_rhs1.add hi_rhs2) ?_
      filter_upwards [hexp2_bd (yn n) (hSafe n)] with x hx
      rw [Real.norm_eq_abs]
      have hid : Real.exp (-2 * (yn n).y x) * potential p (density (fn n) x) -
            Real.exp (-2 * y.y x) * potential p (density f x) =
          Real.exp (-2 * (yn n).y x) * (potential p (density (fn n) x) - potential p (density f x)) +
          (Real.exp (-2 * (yn n).y x) - Real.exp (-2 * y.y x)) * potential p (density f x) := by ring
      rw [hid]
      have hd_nn1 : 0 ≤ density (fn n) x := by unfold density; positivity
      have hd_nn2 : 0 ≤ density f x := by unfold density; positivity
      have hp_nn : 0 ≤ potential p (density f x) := concrete_potential_nonnegative p (density f x) hd_nn2
      have hlip := potential_lipschitz p hd_nn1 hd_nn2
      calc |Real.exp (-2 * (yn n).y x) * (potential p (density (fn n) x) - potential p (density f x)) +
              (Real.exp (-2 * (yn n).y x) - Real.exp (-2 * y.y x)) * potential p (density f x)|
          ≤ |Real.exp (-2 * (yn n).y x) * (potential p (density (fn n) x) - potential p (density f x))| +
            |(Real.exp (-2 * (yn n).y x) - Real.exp (-2 * y.y x)) * potential p (density f x)| := abs_add_le _ _
        _ = Real.exp (-2 * (yn n).y x) * |potential p (density (fn n) x) - potential p (density f x)| +
            |Real.exp (-2 * (yn n).y x) - Real.exp (-2 * y.y x)| * potential p (density f x) := by
            rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_mul, abs_of_nonneg hp_nn]
        _ ≤ 16 * (L * |density (fn n) x - density f x|) +
            |Real.exp (-2 * (yn n).y x) - Real.exp (-2 * y.y x)| * potential p (density f x) := by
            gcongr
        _ = (16 * L) * |density (fn n) x - density f x| +
            |Real.exp (-2 * (yn n).y x) - Real.exp (-2 * y.y x)| * potential p (density f x) := by ring
    rw [integral_add hi_rhs1 hi_rhs2, integral_const_mul] at hmono
    exact hnorm.trans hmono
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp_rw [Real.norm_eq_abs]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (hdens_tend.const_mul (16 * L)).add hterm2)
    (fun n => abs_nonneg _) hdiff_le

/-! ### 6. Hilfssatz für `L²`-Normgleichheit aus Summe unterhalbstetiger Terme -/

private theorem l2_norm_tendsto_of_weak_and_liminf
    (xn : ℕ → Lp ℝ 2 (volume : Measure Space)) (x₀ : Lp ℝ 2 (volume : Measure Space))
    (hweak : ∀ v : Lp ℝ 2 (volume : Measure Space), Tendsto (fun n => ⟪xn n, v⟫_ℝ) atTop (𝓝 ⟪x₀, v⟫_ℝ))
    (_hbd : ∃ M : ℝ, ∀ n, ‖xn n‖ ≤ M) :
    ∀ ε > 0, ∀ᶠ n in atTop, ‖x₀‖ ^ 2 - ε ≤ ‖xn n‖ ^ 2 := by
  intro ε hε
  by_contra hnot
  have hfreq : ∀ N : ℕ, ∃ n ≥ N, ‖xn n‖ ^ 2 < ‖x₀‖ ^ 2 - ε := by
    intro N; by_contra hN; push Not at hN; exact hnot (eventually_atTop.mpr ⟨N, hN⟩)
  choose next hnext_ge hnext_lt using hfreq
  let sub : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
  have hsub_mono : StrictMono sub :=
    strictMono_nat_of_lt_succ fun k => Nat.lt_of_lt_of_le (Nat.lt_succ_self (sub k)) (hnext_ge (sub k + 1))
  have hsub_le : ∀ k, ‖xn (sub k)‖ ^ 2 ≤ ‖x₀‖ ^ 2 - ε := fun k => by
    cases k with
    | zero => exact (hnext_lt 0).le
    | succ k => exact (hnext_lt (sub k + 1)).le
  have hweak_sub : ∀ v : Lp ℝ 2 (volume : Measure Space),
      Tendsto (fun k => ⟪xn (sub k), v⟫_ℝ) atTop (𝓝 ⟪x₀, v⟫_ℝ) :=
    fun v => (hweak v).comp hsub_mono.tendsto_atTop
  have h0_nn : 0 ≤ ‖x₀‖ ^ 2 - ε := (sq_nonneg _).trans (hsub_le 0)
  have hnorm_le := hilbert_weak_norm_le (Real.sqrt_nonneg (‖x₀‖ ^ 2 - ε))
    (fun k => Real.le_sqrt_of_sq_le (hsub_le k)) hweak_sub
  have hsq_le := pow_le_pow_left₀ (norm_nonneg x₀) hnorm_le 2
  rw [Real.sq_sqrt h0_nn] at hsq_le
  linarith

private theorem component_sq_le_shellData {p : Parameters} (u : QuarticDomain p) (x : Space) :
    (u.1.1.re.f x) ^ 2 ≤ shellData u x ∧
    (u.1.1.im.f x) ^ 2 ≤ shellData u x ∧
    (∀ i : Fin 3, (u.1.1.re.grad i x) ^ 2 ≤ shellData u x) ∧
    (∀ i : Fin 3, (u.1.1.im.grad i x) ^ 2 ≤ shellData u x) ∧
    (u.1.2.y x) ^ 6 ≤ shellData u x ∧
    (∀ i : Fin 3, (u.1.2.grad i x) ^ 2 ≤ shellData u x) ∧
    (fieldGradientSq u.1.2 x) ^ 2 ≤ shellData u x := by
  have hmg : 0 ≤ matterGradientSq u.1.1 x := by unfold matterGradientSq; positivity
  have hd : 0 ≤ density u.1.1 x := density_nonnegative u.1.1 x
  have hfg : 0 ≤ fieldGradientSq u.1.2 x := fieldGradient_nonnegative u.1.2 x
  have hy6 : 0 ≤ (u.1.2.y x) ^ 6 := by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul]; positivity
  have hf4 : 0 ≤ (fieldGradientSq u.1.2 x) ^ 2 := sq_nonneg _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : u.1.1.re.f x ^ 2 ≤ density u.1.1 x := by unfold density; linarith [sq_nonneg (u.1.1.im.f x)]
    unfold shellData; linarith
  · have h1 : u.1.1.im.f x ^ 2 ≤ density u.1.1 x := by unfold density; linarith [sq_nonneg (u.1.1.re.f x)]
    unfold shellData; linarith
  · intro i
    have h1 : (u.1.1.re.grad i x) ^ 2 ≤ matterGradientSq u.1.1 x := by
      unfold matterGradientSq
      have hle := Finset.single_le_sum (f := fun j : Fin 3 => (u.1.1.re.grad j x) ^ 2 + (u.1.1.im.grad j x) ^ 2)
        (fun j _ => by positivity) (Finset.mem_univ i)
      linarith [sq_nonneg (u.1.1.im.grad i x)]
    unfold shellData; linarith
  · intro i
    have h1 : (u.1.1.im.grad i x) ^ 2 ≤ matterGradientSq u.1.1 x := by
      unfold matterGradientSq
      have hle := Finset.single_le_sum (f := fun j : Fin 3 => (u.1.1.re.grad j x) ^ 2 + (u.1.1.im.grad j x) ^ 2)
        (fun j _ => by positivity) (Finset.mem_univ i)
      linarith [sq_nonneg (u.1.1.re.grad i x)]
    unfold shellData; linarith
  · unfold shellData; linarith
  · intro i
    have h1 : (u.1.2.grad i x) ^ 2 ≤ fieldGradientSq u.1.2 x := by
      unfold fieldGradientSq
      exact Finset.single_le_sum (f := fun j : Fin 3 => (u.1.2.grad j x) ^ 2)
        (fun j _ => by positivity) (Finset.mem_univ i)
    unfold shellData; linarith
  · unfold shellData; linarith

private theorem integral_le_shellData {p : Parameters} (u : QuarticDomain p)
    {g : Space → ℝ} (hg : MemLp g 2 volume) (hshell : Integrable (shellData u))
    (hle : ∀ x, (g x) ^ 2 ≤ shellData u x) {B : ℝ} (hB : ∫ x, shellData u x ≤ B) :
    ∫ x, (g x) ^ 2 ≤ B := by
  have hg_int : Integrable (fun x => (g x) ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using hg.integrable_sq
  exact (integral_mono hg_int hshell hle).trans hB

private theorem toLp_coeFn_eq (f : Lp ℝ 2 (volume : Measure Space)) :
    (Lp.memLp f).toLp _ = f :=
  Lp.ext (Lp.memLp f).coeFn_toLp

private theorem weightedGrad_memLp2 {y : SegmentProfile} (hSafe : SafeField y) (i : Fin 3) :
    MemLp (weightedGrad y i) 2 volume := by
  have hmeas : AEStronglyMeasurable (weightedGrad y i) volume :=
    ((Real.continuous_exp.measurable.comp (measurable_id.div_const 2)).comp_aemeasurable
      y.yL6.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.mul (y.gradL2 i).aestronglyMeasurable
  refine ((y.gradL2 i).const_mul 2).mono hmeas ?_
  filter_upwards [hSafe] with x hx
  have hexp : Real.exp (y.y x / 2) ≤ 2 := by
    have hsq : (Real.exp (y.y x / 2)) ^ 2 = Real.exp (y.y x) := by
      rw [← Real.exp_nat_mul]; ring_nf
    nlinarith [hx.2, Real.exp_pos (y.y x / 2)]
  unfold weightedGrad
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right hexp (abs_nonneg _)

private theorem tendsto_of_sum_and_lsc {N : ℕ} (hN : 0 < N) (f : Fin N → ℕ → ℝ) (L : Fin N → ℝ)
    (hsum : Tendsto (fun m => ∑ k : Fin N, f k m) atTop (𝓝 (∑ k : Fin N, L k)))
    (hlsc : ∀ k : Fin N, ∀ ε > 0, ∀ᶠ m in atTop, L k - ε ≤ f k m) :
    ∀ k : Fin N, Tendsto (f k) atTop (𝓝 (L k)) := by
  intro k
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M0, hM0⟩ := (Metric.tendsto_atTop.mp hsum) (ε / 2) (by linarith)
  have hother : ∀ᶠ m in atTop, ∀ j : Fin N, j ≠ k → L j - ε / (2 * (N : ℝ)) ≤ f j m := by
    refine eventually_all.mpr fun j => ?_
    by_cases hjk : j = k
    · exact Eventually.of_forall fun _ h => absurd hjk h
    · filter_upwards [hlsc j (ε / (2 * (N : ℝ))) (div_pos hε (by positivity))] with m hm _
      exact hm
  obtain ⟨M1, hM1⟩ := eventually_atTop.mp (hother.and (hlsc k (ε / 2) (by linarith)))
  refine ⟨max M0 M1, fun m hm => ?_⟩
  have hm0 := hM0 m (le_trans (le_max_left _ _) hm)
  have hm1 := hM1 m (le_trans (le_max_right _ _) hm)
  rw [Real.dist_eq, abs_lt] at hm0 ⊢
  have herase : ∑ j ∈ Finset.univ.erase k, L j - ε / 2 ≤ ∑ j ∈ Finset.univ.erase k, f j m := by
    have h1 := @Finset.sum_le_sum (Fin N) ℝ _ _ (fun j => L j - ε / (2 * (N : ℝ))) (fun j => f j m)
      (Finset.univ.erase k) _ fun j hj => hm1.1 j (Finset.ne_of_mem_erase hj)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hle : ((N - 1 : ℕ) : ℝ) * (ε / (2 * (N : ℝ))) ≤ ε / 2 := by
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hN1 : ((N - 1 : ℕ) : ℝ) ≤ N := Nat.cast_le.mpr (Nat.sub_le N 1)
      calc ((N - 1 : ℕ) : ℝ) * (ε / (2 * (N : ℝ)))
          ≤ (N : ℝ) * (ε / (2 * (N : ℝ))) := mul_le_mul_of_nonneg_right hN1 (by positivity)
        _ = ε / 2 := by field_simp
    linarith
  have hsplit_f : ∑ j : Fin N, f j m = f k m + ∑ j ∈ Finset.univ.erase k, f j m :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
  have hsplit_L : ∑ j : Fin N, L j = L k + ∑ j ∈ Finset.univ.erase k, L j :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
  rw [hsplit_f, hsplit_L] at hm0
  constructor <;> linarith [hm1.2]

private theorem l2_sq_tendsto_of_weak_and_norm
    (gn : ℕ → Space → ℝ) (g : Space → ℝ)
    (hgn : ∀ m, MemLp (gn m) 2 volume) (hg : MemLp g 2 volume)
    (hweak : ∀ v : Lp ℝ 2 (volume : Measure Space),
      Tendsto (fun m => ⟪(hgn m).toLp _, v⟫_ℝ) atTop (𝓝 ⟪hg.toLp _, v⟫_ℝ))
    (hnorm : Tendsto (fun m => ‖(hgn m).toLp _‖) atTop (𝓝 ‖hg.toLp _‖)) :
    Tendsto (fun m => ∫ x, (gn m x - g x) ^ 2) atTop (𝓝 0) := by
  have hst := (hilbert_strong_of_weak_and_norm hweak hnorm).pow 2
  simp only [zero_pow (by norm_num : 2 ≠ 0)] at hst
  refine hst.congr fun m => ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub ((hgn m).toLp _) (hg.toLp _),
    (hgn m).coeFn_toLp, hg.coeFn_toLp] with x hsub hx1 hx2
  simp only [RCLike.inner_apply, conj_trivial, Pi.sub_apply] at hsub ⊢
  rw [hsub, hx1, hx2, sq]

/-! ### 7. Hauptsätze: `NormCompactness` (T08) und `QuarticSmallChargeTarget` (T07) -/

/-- **Vollständige Normkompaktheit für T08 (`NormCompactness`):**
Jede minimierende Folge zu hinreichend kleiner positiver Ladung besitzt nach
Translation eine Teilfolge, die in allen Materie- und Feldnormen stark gegen einen
globalen Minimierer konvergiert. -/
theorem quartic_norm_compactness (p : Parameters) : NormCompactness p := by
  obtain ⟨q, hq, H⟩ := minimizing_translated_L2_weak_subseq p
  refine ⟨q, hq, fun Q hQ hQq e s hs => ?_⟩
  obtain ⟨φ, a, u, ψ, fReLim, fImLim, gReLim, gImLim, gyLim, zLim,
    hφ_mono, hψ_mono, hu_eq, hmin_u, hSafe_u, hShell_u, htight_u,
    hw_re, hw_im, hw_gre, hw_gim, hw_gy, hw_z⟩ := H Q hQ hQq e s hs
  let hInt_u : ∀ n, Integrable (shellData (u n)) := fun n => (hShell_u n).1
  let hBud_u : ∀ n, ∫ x, shellData (u n) x ≤ shellBudget p (p.m * Q) := fun n => (hShell_u n).2
  -- Arbeitet auf der Teilfolge `v k := u (ψ k)`
  let v : ℕ → QuarticDomain p := fun k => u (ψ k)
  have hmin_v : MinimizingSequence (quarticFunctional p Q) e v :=
    ⟨hmin_u.1, hmin_u.2.comp hψ_mono.tendsto_atTop⟩
  have hSafe_v : ∀ k, SafeField (v k).1.2 := fun k => hSafe_u (ψ k)
  have hBud_v : ∀ k, ∫ x, shellData (v k) x ≤ shellBudget p (p.m * Q) := fun k => hBud_u (ψ k)
  have htight_v : ∀ ε > 0, ∃ R > 0, ∀ k, ∫ x in (EuBall 0 R)ᶜ, shellData (v k) x < ε :=
    fun ε hε => let ⟨R, hR, hR'⟩ := htight_u ε hε; ⟨R, hR, fun k => hR' (ψ k)⟩
  have hB0 : 0 ≤ ∫ x, shellData (v 0) x := integral_nonneg fun x => (shell_positive (v 0) x).1
  have hBud_nn : 0 ≤ shellBudget p (p.m * Q) := hB0.trans (hBud_v 0)
  -- 1) Starke L²-Konvergenz für `re.f` und `im.f`
  have hre_strong : Tendsto (fun k => ∫ x, ((v k).1.1.re.f x - fReLim x) ^ 2) atTop (𝓝 0) :=
    h1_tight_weak_implies_strong_L2 (fun k => (v k).1.1.re.f) (fun k => (v k).1.1.re.grad) fReLim
      (fun k => (v k).1.1.re.fL2) (fun k i => (v k).1.1.re.gradL2 i) (Lp.memLp fReLim)
      (fun k => (v k).1.1.re.weak)
      ⟨shellBudget p (p.m * Q), fun k => integral_le_shellData (v k) (v k).1.1.re.fL2 (hInt_u (ψ k))
        (fun x => (component_sq_le_shellData (v k) x).1) (hBud_v k)⟩
      ⟨shellBudget p (p.m * Q), fun k i => integral_le_shellData (v k) ((v k).1.1.re.gradL2 i) (hInt_u (ψ k))
        (fun x => (component_sq_le_shellData (v k) x).2.2.1 i) (hBud_v k)⟩
      (fun ε hε => by
        obtain ⟨R, hR, hR'⟩ := htight_v ε hε
        refine ⟨R, hR, fun k => ?_⟩
        have hle : ∫ x in (EuBall 0 R)ᶜ, (v k).1.1.re.f x ^ 2 ≤ ∫ x in (EuBall 0 R)ᶜ, shellData (v k) x :=
          setIntegral_mono_on (by simpa [Real.norm_eq_abs, sq_abs] using (v k).1.1.re.fL2.integrable_sq.integrableOn)
            (hInt_u (ψ k)).integrableOn (by unfold EuBall Esq; exact (measurableSet_lt (by fun_prop) measurable_const).compl)
            fun x _ => (component_sq_le_shellData (v k) x).1
        exact hle.trans_lt (hR' k))
      (fun w => by simpa [toLp_coeFn_eq] using hw_re w)
  have him_strong : Tendsto (fun k => ∫ x, ((v k).1.1.im.f x - fImLim x) ^ 2) atTop (𝓝 0) :=
    h1_tight_weak_implies_strong_L2 (fun k => (v k).1.1.im.f) (fun k => (v k).1.1.im.grad) fImLim
      (fun k => (v k).1.1.im.fL2) (fun k i => (v k).1.1.im.gradL2 i) (Lp.memLp fImLim)
      (fun k => (v k).1.1.im.weak)
      ⟨shellBudget p (p.m * Q), fun k => integral_le_shellData (v k) (v k).1.1.im.fL2 (hInt_u (ψ k))
        (fun x => (component_sq_le_shellData (v k) x).2.1) (hBud_v k)⟩
      ⟨shellBudget p (p.m * Q), fun k i => integral_le_shellData (v k) ((v k).1.1.im.gradL2 i) (hInt_u (ψ k))
        (fun x => (component_sq_le_shellData (v k) x).2.2.2.1 i) (hBud_v k)⟩
      (fun ε hε => by
        obtain ⟨R, hR, hR'⟩ := htight_v ε hε
        refine ⟨R, hR, fun k => ?_⟩
        have hle : ∫ x in (EuBall 0 R)ᶜ, (v k).1.1.im.f x ^ 2 ≤ ∫ x in (EuBall 0 R)ᶜ, shellData (v k) x :=
          setIntegral_mono_on (by simpa [Real.norm_eq_abs, sq_abs] using (v k).1.1.im.fL2.integrable_sq.integrableOn)
            (hInt_u (ψ k)).integrableOn (by unfold EuBall Esq; exact (measurableSet_lt (by fun_prop) measurable_const).compl)
            fun x _ => (component_sq_le_shellData (v k) x).2.1
        exact hle.trans_lt (hR' k))
      (fun w => by simpa [toLp_coeFn_eq] using hw_im w)
  -- 2) Kubische Feldtransformation `z k = (v k).1.2.y ^ 3` → schwache & starke L²-Konvergenz → starke L⁶-Konvergenz
  let zField : ℕ → Space → ℝ := fun k x => (v k).1.2.y x ^ 3
  let zGrad : ℕ → Fin 3 → Space → ℝ := fun k i x => 3 * (v k).1.2.y x ^ 2 * (v k).1.2.grad i x
  have hzField_mem : ∀ k, MemLp (zField k) 2 volume := fun k => cubicField_memLp2 (v k).1.2
  have hzGrad_mem : ∀ k i, MemLp (zGrad k i) 2 volume := fun k i =>
    (cubicField_grad_L2_bound (v k).1.2 (hSafe_v k) i).1
  have hz_bd : ∀ k, ‖(hzField_mem k).toLp _‖ ≤ Real.sqrt (shellBudget p (p.m * Q)) := by
    intro k
    have hsq : ‖(hzField_mem k).toLp _‖ ^ 2 = ∫ x, (v k).1.2.y x ^ 6 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(hzField_mem k).coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; dsimp [zField]; ring
    have hi_y6 : Integrable (fun x => (v k).1.2.y x ^ 6) := by
      simpa [Real.norm_eq_abs, sq_abs] using (hzField_mem k).integrable_sq.congr
        (Eventually.of_forall fun x => by dsimp [zField]; ring)
    have hint : ∫ x, (v k).1.2.y x ^ 6 ≤ shellBudget p (p.m * Q) :=
      (integral_mono hi_y6 (hInt_u (ψ k))
        fun x => (component_sq_le_shellData (v k) x).2.2.2.2.1).trans (hBud_v k)
    exact Real.le_sqrt_of_sq_le (hsq.trans_le hint)
  obtain ⟨χ, wLim, hχ_mono, hw_zLim⟩ := hilbert_bounded_seq_weak_subseq
    (fun k => (hzField_mem k).toLp _) (Real.sqrt_nonneg _) hz_bd
  have hz_strong : Tendsto (fun m => ∫ x, (zField (χ m) x - wLim x) ^ 2) atTop (𝓝 0) :=
    h1_tight_weak_implies_strong_L2 (fun m => zField (χ m)) (fun m => zGrad (χ m)) wLim
      (fun m => hzField_mem (χ m)) (fun m i => hzGrad_mem (χ m) i) (Lp.memLp wLim)
      (fun m => cubicField_weakGradient (v (χ m)).1.2 (hSafe_v (χ m)))
      ⟨shellBudget p (p.m * Q), fun m => by
        have hint : ∫ x, zField (χ m) x ^ 2 = ∫ x, (v (χ m)).1.2.y x ^ 6 := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_); dsimp [zField]; ring
        rw [hint]
        have hi_y6 : Integrable (fun x => (v (χ m)).1.2.y x ^ 6) := by
          simpa [Real.norm_eq_abs, sq_abs] using (hzField_mem (χ m)).integrable_sq.congr
            (Eventually.of_forall fun x => by dsimp [zField]; ring)
        exact (integral_mono hi_y6 (hInt_u (ψ (χ m)))
          fun x => (component_sq_le_shellData (v (χ m)) x).2.2.2.2.1).trans (hBud_v (χ m))⟩
      ⟨9 * (Real.log 4) ^ 4 * shellBudget p (p.m * Q), fun m i => by
        have h1 := (cubicField_grad_L2_bound (v (χ m)).1.2 (hSafe_v (χ m)) i).2
        have h2 : ∫ x, (v (χ m)).1.2.grad i x ^ 2 ≤ shellBudget p (p.m * Q) :=
          integral_le_shellData (v (χ m)) ((v (χ m)).1.2.gradL2 i) (hInt_u (ψ (χ m)))
            (fun x => (component_sq_le_shellData (v (χ m)) x).2.2.2.2.2.1 i) (hBud_v (χ m))
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))⟩
      (fun ε hε => by
        obtain ⟨R, hR, hR'⟩ := htight_v ε hε
        refine ⟨R, hR, fun m => ?_⟩
        have h1 := cubicField_exterior_tightness (v (χ m)).1.2 R
        have hi_y6 : Integrable (fun x => (v (χ m)).1.2.y x ^ 6) := by
          simpa [Real.norm_eq_abs, sq_abs] using (hzField_mem (χ m)).integrable_sq.congr
            (Eventually.of_forall fun x => by dsimp [zField]; ring)
        have h2 : ∫ x in (EuBall 0 R)ᶜ, (v (χ m)).1.2.y x ^ 6 ≤ ∫ x in (EuBall 0 R)ᶜ, shellData (v (χ m)) x :=
          setIntegral_mono_on hi_y6.integrableOn
            (hInt_u (ψ (χ m))).integrableOn
            (by unfold EuBall Esq; exact (measurableSet_lt (by fun_prop) measurable_const).compl)
            fun x _ => (component_sq_le_shellData (v (χ m)) x).2.2.2.2.1
        exact (h1.le.trans h2).trans_lt (hR' (χ m)))
      (fun w => by simpa [toLp_coeFn_eq _] using hw_zLim.2 w)
  let yLimFun : Space → ℝ := fun x => cbrtReal (wLim x)
  have hyLim_L6 : MemLp yLimFun 6 volume := by
    have hmeas : AEStronglyMeasurable yLimFun volume :=
      (measurable_cbrtReal.comp_aemeasurable (Lp.memLp wLim).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    have heq_en : ∀ x, ‖yLimFun x‖ₑ ^ (6 : ℝ) = ‖wLim x‖ₑ ^ (2 : ℝ) := by
      intro x
      rw [← ofReal_norm, ← ofReal_norm, ENNReal.rpow_ofNat, ENNReal.rpow_ofNat,
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _)]
      congr 1
      rw [Real.norm_eq_abs, Real.norm_eq_abs, show (6 : ℕ) = 2 * 3 by rfl, pow_mul, sq_abs,
        ← pow_mul, show 2 * 3 = 3 * 2 by rfl, pow_mul, sq_abs]
      dsimp [yLimFun]; rw [cbrtReal_cube]
    have hw2_lt : ∫⁻ x, ‖wLim x‖ₑ ^ (2 : ℝ) < ⊤ := by
      have h := (Lp.memLp wLim).eLpNorm_lt_top
      simp only [eLpNorm, show (2 : ℝ≥0∞) ≠ 0 by norm_num, show (2 : ℝ≥0∞) ≠ ⊤ by norm_num,
        ↓reduceIte, eLpNorm', (Lp.memLp wLim).aestronglyMeasurable, ENNReal.toReal_ofNat] at h
      simpa using (ENNReal.rpow_lt_top_iff_of_pos (by norm_num : (0 : ℝ) < 1 / 2)).mp h
    have hy6_lt : eLpNorm yLimFun 6 volume < ⊤ := by
      simp only [eLpNorm, show (6 : ℝ≥0∞) ≠ 0 by norm_num, show (6 : ℝ≥0∞) ≠ ⊤ by norm_num,
        ↓reduceIte, eLpNorm', hmeas, ENNReal.toReal_ofNat]
      simp_rw [heq_en]
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hw2_lt.ne
    exact hy6_lt
  have hy_L6_tend : Tendsto (fun m => ∫ x, ((v (χ m)).1.2.y x - yLimFun x) ^ 6) atTop (𝓝 0) :=
    strong_L6_of_cubic_strong_L2 (fun m => (v (χ m)).1.2) wLim (Lp.memLp wLim) hz_strong
  -- 3) Extrahiere gemeinsame f.ü.-konvergente Teilfolge `κ` für `re.f`, `im.f`, `y`
  obtain ⟨κ₁, hκ₁_mono, hae_re⟩ := exists_subseq_ae_of_pow_integral_tendsto
    (fun m x => (v (χ m)).1.1.re.f x - fReLim x) 2 (by norm_num)
    (fun m => (v (χ m)).1.1.re.fL2.aestronglyMeasurable.sub (Lp.memLp fReLim).aestronglyMeasurable)
    (fun m => by
      simpa [Real.norm_eq_abs, sq_abs] using ((v (χ m)).1.1.re.fL2.sub (Lp.memLp fReLim)).integrable_sq)
    (by
      simpa [Function.comp_def, sq_abs] using hre_strong.comp hχ_mono.tendsto_atTop)
  obtain ⟨κ₂, hκ₂_mono, hae_im⟩ := exists_subseq_ae_of_pow_integral_tendsto
    (fun m x => (v (χ (κ₁ m))).1.1.im.f x - fImLim x) 2 (by norm_num)
    (fun m => (v (χ (κ₁ m))).1.1.im.fL2.aestronglyMeasurable.sub (Lp.memLp fImLim).aestronglyMeasurable)
    (fun m => by
      simpa [Real.norm_eq_abs, sq_abs] using ((v (χ (κ₁ m))).1.1.im.fL2.sub (Lp.memLp fImLim)).integrable_sq)
    (by
      have hc : Tendsto (fun m => ∫ x, ((v (χ (κ₁ m))).1.1.im.f x - fImLim x) ^ 2) atTop (𝓝 0) :=
        (him_strong.comp hχ_mono.tendsto_atTop).comp hκ₁_mono.tendsto_atTop
      exact hc.congr fun m => integral_congr_ae (Eventually.of_forall fun x => (sq_abs _).symm))
  obtain ⟨κ₃, hκ₃_mono, hae_y⟩ := exists_subseq_ae_of_pow_integral_tendsto
    (fun m x => (v (χ (κ₁ (κ₂ m)))).1.2.y x - yLimFun x) 6 (by norm_num)
    (fun m => (v (χ (κ₁ (κ₂ m)))).1.2.yL6.aestronglyMeasurable.sub hyLim_L6.aestronglyMeasurable)
    (fun m => by
      have hdom : Integrable (fun x => 16 * (zField (χ (κ₁ (κ₂ m))) x - wLim x) ^ 2) :=
        (((hzField_mem (χ (κ₁ (κ₂ m)))).sub (Lp.memLp wLim)).integrable_sq.congr
          (Eventually.of_forall fun x => by simp)).const_mul 16
      have ha : AEStronglyMeasurable (fun x => |((v (χ (κ₁ (κ₂ m)))).1.2.y x - yLimFun x)| ^ 6) volume :=
        (continuous_abs.comp_aestronglyMeasurable
          ((v (χ (κ₁ (κ₂ m)))).1.2.yL6.aestronglyMeasurable.sub hyLim_L6.aestronglyMeasurable)).pow 6
      refine hdom.mono' ha (Eventually.of_forall fun x => ?_)
      rw [Real.norm_of_nonneg (by positivity), show (6 : ℕ) = 2 * 3 by rfl, pow_mul, sq_abs,
        ← pow_mul, show 2 * 3 = 6 by rfl]
      have hsub := sub_sixth_le_sq_cube ((v (χ (κ₁ (κ₂ m)))).1.2.y x) (cbrtReal (wLim x))
      rwa [cbrtReal_cube (wLim x)] at hsub)
    (by
      have heq : (fun m => ∫ x, |((v (χ (κ₁ (κ₂ m)))).1.2.y x - yLimFun x)| ^ 6) =
          fun m => ∫ x, ((v (χ (κ₁ (κ₂ m)))).1.2.y x - yLimFun x) ^ 6 := by
        ext m; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp; rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]
      rw [heq]
      exact (hy_L6_tend.comp hκ₁_mono.tendsto_atTop).comp hκ₂_mono.tendsto_atTop)
  let κ : ℕ → ℕ := fun m => χ (κ₁ (κ₂ (κ₃ m)))
  have hκ_mono : StrictMono κ := hχ_mono.comp (hκ₁_mono.comp (hκ₂_mono.comp hκ₃_mono))
  let w : ℕ → QuarticDomain p := fun m => v (κ m)
  have hmin_w : MinimizingSequence (quarticFunctional p Q) e w :=
    ⟨hmin_v.1, hmin_v.2.comp hκ_mono.tendsto_atTop⟩
  have hSafe_w : ∀ m, SafeField (w m).1.2 := fun m => hSafe_v (κ m)
  have hBud_w : ∀ m, ∫ x, shellData (w m) x ≤ shellBudget p (p.m * Q) := fun m => hBud_v (κ m)
  have hy_ae_w : ∀ᵐ x ∂volume, Tendsto (fun m => (w m).1.2.y x) atTop (𝓝 (yLimFun x)) := by
    filter_upwards [hae_y] with x hx
    simpa [sub_zero] using hx.add (tendsto_const_nhds (x := yLimFun x))
  -- 4) Grenzprofile `fLim` und `yLim` sowie `SafeField yLim`
  have hw_re_w : ∀ z : Lp ℝ 2 (volume : Measure Space),
      Tendsto (fun m => ⟪((w m).1.1.re.fL2).toLp _, z⟫_ℝ) atTop (𝓝 ⟪(Lp.memLp fReLim).toLp _, z⟫_ℝ) :=
    fun z => by simpa [Function.comp_def, toLp_coeFn_eq _] using (hw_re z).comp hκ_mono.tendsto_atTop
  have hw_im_w : ∀ z : Lp ℝ 2 (volume : Measure Space),
      Tendsto (fun m => ⟪((w m).1.1.im.fL2).toLp _, z⟫_ℝ) atTop (𝓝 ⟪(Lp.memLp fImLim).toLp _, z⟫_ℝ) :=
    fun z => by simpa [Function.comp_def, toLp_coeFn_eq _] using (hw_im z).comp hκ_mono.tendsto_atTop
  have hw_gre_w : ∀ i (z : Lp ℝ 2 (volume : Measure Space)),
      Tendsto (fun m => ⟪((w m).1.1.re.gradL2 i).toLp _, z⟫_ℝ) atTop (𝓝 ⟪(Lp.memLp (gReLim i)).toLp _, z⟫_ℝ) :=
    fun i z => by simpa [Function.comp_def, toLp_coeFn_eq _] using (hw_gre i z).comp hκ_mono.tendsto_atTop
  have hw_gim_w : ∀ i (z : Lp ℝ 2 (volume : Measure Space)),
      Tendsto (fun m => ⟪((w m).1.1.im.gradL2 i).toLp _, z⟫_ℝ) atTop (𝓝 ⟪(Lp.memLp (gImLim i)).toLp _, z⟫_ℝ) :=
    fun i z => by simpa [Function.comp_def, toLp_coeFn_eq _] using (hw_gim i z).comp hκ_mono.tendsto_atTop
  have hw_gy_w : ∀ i (z : Lp ℝ 2 (volume : Measure Space)),
      Tendsto (fun m => ⟪((w m).1.2.gradL2 i).toLp _, z⟫_ℝ) atTop (𝓝 ⟪(Lp.memLp (gyLim i)).toLp _, z⟫_ℝ) :=
    fun i z => by simpa [Function.comp_def, toLp_coeFn_eq _] using (hw_gy i z).comp hκ_mono.tendsto_atTop
  let fLim : MatterProfile :=
    { re := { f := fReLim
              grad := fun i => gReLim i
              fL2 := Lp.memLp fReLim
              gradL2 := fun i => Lp.memLp (gReLim i)
              weak := weakGradient_of_weak_L2_limit
                (fun m => (w m).1.1.re.f) (fun m => (w m).1.1.re.grad) fReLim (fun i => gReLim i)
                (fun m => (w m).1.1.re.fL2) (fun m i => (w m).1.1.re.gradL2 i)
                (Lp.memLp fReLim) (fun i => Lp.memLp (gReLim i))
                hw_re_w hw_gre_w (fun m => (w m).1.1.re.weak) }
      im := { f := fImLim
              grad := fun i => gImLim i
              fL2 := Lp.memLp fImLim
              gradL2 := fun i => Lp.memLp (gImLim i)
              weak := weakGradient_of_weak_L2_limit
                (fun m => (w m).1.1.im.f) (fun m => (w m).1.1.im.grad) fImLim (fun i => gImLim i)
                (fun m => (w m).1.1.im.fL2) (fun m i => (w m).1.1.im.gradL2 i)
                (Lp.memLp fImLim) (fun i => Lp.memLp (gImLim i))
                hw_im_w hw_gim_w (fun m => (w m).1.1.im.weak) } }
  let yLim : SegmentProfile :=
    { y := yLimFun
      grad := fun i => gyLim i
      yL6 := hyLim_L6
      gradL2 := fun i => Lp.memLp (gyLim i)
      weak := weakGradient_of_ae_safeField_limit
        (fun m => (w m).1.2) yLimFun (fun i => gyLim i)
        hSafe_w hy_ae_w (fun i => Lp.memLp (gyLim i)) hw_gy_w }
  have hSafe_lim : SafeField yLim := safeField_limit_of_ae (fun m => (w m).1.2) yLimFun hSafe_w hy_ae_w
  -- 5) Starke L²-Konvergenz der Materiekomponenten auf `w` und Konvergenz von `density`, `weightedNorm`, `weightedV`
  have hre_w : Tendsto (fun m => ∫ x, ((w m).1.1.re.f x - fLim.re.f x) ^ 2) atTop (𝓝 0) :=
    hre_strong.comp hκ_mono.tendsto_atTop
  have him_w : Tendsto (fun m => ∫ x, ((w m).1.1.im.f x - fLim.im.f x) ^ 2) atTop (𝓝 0) :=
    him_strong.comp hκ_mono.tendsto_atTop
  have hdens_L1 : Tendsto (fun m => ∫ x, |density (w m).1.1 x - density fLim x|) atTop (𝓝 0) :=
    density_L1_tendsto_of_L2 (fun m => (w m).1.1) fLim
      (hre_w.congr fun m => integral_congr_ae (Eventually.of_forall fun x => by ring))
      (him_w.congr fun m => integral_congr_ae (Eventually.of_forall fun x => by ring))
  have hdens_lim_int : Integrable (density fLim) := by
    have h1 : Integrable (fun x => fLim.re.f x ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs] using fLim.re.fL2.integrable_sq
    have h2 : Integrable (fun x => fLim.im.f x ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs] using fLim.im.fL2.integrable_sq
    exact h1.add h2
  have hwn_tend : Tendsto (fun m => weightedNorm (w m).1.1 (w m).1.2) atTop (𝓝 (weightedNorm fLim yLim)) :=
    weightedNorm_tendsto (fun m => (w m).1.1) (fun m => (w m).1.2) fLim yLim
      hSafe_w hSafe_lim hy_ae_w (fun m => (w m).2.1.1.2.1) hdens_lim_int hdens_L1
  have hwV_tend : Tendsto (fun m => weightedV p (w m).1.1 (w m).1.2) atTop (𝓝 (weightedV p fLim yLim)) :=
    weightedV_tendsto p (fun m => (w m).1.1) (fun m => (w m).1.2) fLim yLim
      hSafe_w hSafe_lim hy_ae_w (fun m => (w m).2.1.1.2.1) hdens_lim_int hdens_L1
  -- 6) Positive Grenzmasse `0 < weightedNorm fLim yLim` und `0 < normSq fLim`
  have hwn_pos : 0 < weightedNorm fLim yLim := by
    have hwn_nn : 0 ≤ weightedNorm fLim yLim := by
      unfold weightedNorm
      exact integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le (by unfold density; positivity)
    rcases eq_or_lt_of_le hwn_nn with h0 | hpos
    · exfalso
      have hwn0 : Tendsto (fun m => weightedNorm (w m).1.1 (w m).1.2) atTop (𝓝 0) := by
        simpa [← h0] using hwn_tend
      have hdiv_tend : Tendsto (fun m => Q ^ 2 / (4 * weightedNorm (w m).1.1 (w m).1.2)) atTop atTop := by
        have hinv : Tendsto (fun m => (weightedNorm (w m).1.1 (w m).1.2)⁻¹) atTop atTop :=
          tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hwn0, Eventually.of_forall fun m => (w m).2.1.2.1⟩)
        exact (Tendsto.const_mul_atTop (by positivity : 0 < Q ^ 2 / 4) hinv).congr (fun m => by ring)
      have hle_E : ∀ m, Q ^ 2 / (4 * weightedNorm (w m).1.1 (w m).1.2) ≤ quarticFunctional p Q (w m) := by
        intro m
        unfold quarticFunctional quarticEnergy gravityEnergy
        have hT : 0 ≤ matterT (w m).1.1 := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => by positivity
        have hV : 0 ≤ weightedV p (w m).1.1 (w m).1.2 := by
          unfold weightedV; refine integral_nonneg fun x => mul_nonneg (Real.exp_pos _).le ?_
          exact concrete_potential_nonnegative p _ (by unfold density; positivity)
        have hW2 : 0 ≤ W2 p (w m).1.2 := by
          unfold W2; exact div_nonneg (integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) p.GPos.le)
        have hW4 : 0 ≤ W4 p (w m).1.2 := by
          unfold W4; exact mul_nonneg (div_nonneg (sq_nonneg _)
            (mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le) p.GPos.le))
            (integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
        linarith
      have hE_atTop : Tendsto (fun m => quarticFunctional p Q (w m)) atTop atTop :=
        tendsto_atTop_mono hle_E hdiv_tend
      exact not_tendsto_atTop_of_tendsto_nhds hmin_w.2 hE_atTop
    · exact hpos
  have hnormSq_pos : 0 < normSq fLim := by
    have hle : weightedNorm fLim yLim ≤ 256 * normSq fLim := by
      unfold weightedNorm normSq
      have hexp4 : ∀ᵐ x ∂volume, Real.exp (-4 * yLim.y x) ≤ 256 := by
        filter_upwards [hSafe_lim] with x hx
        have hpow : Real.exp (-4 * yLim.y x) = (Real.exp (yLim.y x))⁻¹ ^ 4 := by
          rw [← Real.exp_neg, ← Real.exp_nat_mul]; ring_nf
        have hinv : (Real.exp (yLim.y x))⁻¹ ≤ 4 := by
          rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith [hx.1]
        rw [hpow]
        exact (pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos _).le) hinv 4).trans_eq (by norm_num)
      have hi1 : Integrable (fun x => Real.exp (-4 * yLim.y x) * density fLim x) := by
        have ha : AEStronglyMeasurable (fun x => Real.exp (-4 * yLim.y x) * density fLim x) volume :=
          ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).comp_aemeasurable
            yLim.yL6.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.mul hdens_lim_int.aestronglyMeasurable
        refine (hdens_lim_int.const_mul 256).mono' ha ?_
        filter_upwards [hexp4] with x hx
        have hd_nn : 0 ≤ density fLim x := by unfold density; positivity
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hd_nn)]
        exact mul_le_mul_of_nonneg_right hx hd_nn
      rw [← integral_const_mul]
      refine integral_mono_ae hi1 (hdens_lim_int.const_mul 256) ?_
      filter_upwards [hexp4] with x hx
      exact mul_le_mul_of_nonneg_right hx (by unfold density; positivity)
    linarith
  -- 7) Identifikation von `zLim` und quartische Unterhalbstetigkeit für `Zₙ`
  have hz_weak_w : ∀ i (z : Lp ℝ 2 (volume : Measure Space)),
      Tendsto (fun m => ∫ x, weightedGrad (w m).1.2 i x * z x) atTop (𝓝 ⟪zLim i, z⟫_ℝ) :=
    fun i z => (hw_z i z).comp hκ_mono.tendsto_atTop
  have hgrad_bd_y : ∀ i : Fin 3, ∃ M : ℝ, ∀ m, ‖((w m).1.2.gradL2 i).toLp _‖ ≤ M := by
    intro i
    refine ⟨Real.sqrt (shellBudget p (p.m * Q)), fun m => ?_⟩
    have hsq : ‖((w m).1.2.gradL2 i).toLp _‖ ^ 2 = ∫ x, (w m).1.2.grad i x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [((w m).1.2.gradL2 i).coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx, sq]
    have hint : ∫ x, (w m).1.2.grad i x ^ 2 ≤ shellBudget p (p.m * Q) :=
      integral_le_shellData (w m) ((w m).1.2.gradL2 i) (hInt_u (ψ (κ m)))
        (fun x => (component_sq_le_shellData (w m) x).2.2.2.2.2.1 i) (hBud_w m)
    exact Real.le_sqrt_of_sq_le (hsq.trans_le hint)
  have hz_id := weightedGrad_weak_limit_id (fun m => (w m).1.2) yLim hSafe_w hSafe_lim hy_ae_w
    gyLim zLim hgrad_bd_y (fun i z => (hw_gy i z).comp hκ_mono.tendsto_atTop) hz_weak_w
  have hZ_weak : ∀ i (z : Lp ℝ 2 (volume : Measure Space)),
      Tendsto (fun m => ⟪((weightedGrad_memLp2 (hSafe_w m) i).toLp _ : Lp ℝ 2 volume), z⟫_ℝ) atTop
        (𝓝 ⟪(weightedGrad_memLp2 hSafe_lim i).toLp _, z⟫_ℝ) := by
    intro i z
    have h1 : ∀ m, ⟪((weightedGrad_memLp2 (hSafe_w m) i).toLp _ : Lp ℝ 2 volume), z⟫_ℝ =
        ∫ x, weightedGrad (w m).1.2 i x * z x := by
      intro m; rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(weightedGrad_memLp2 (hSafe_w m) i).coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx, mul_comm]
    have h2 : ⟪(weightedGrad_memLp2 hSafe_lim i).toLp _, z⟫_ℝ = ⟪zLim i, z⟫_ℝ := by
      rw [L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(weightedGrad_memLp2 hSafe_lim i).coeFn_toLp, hz_id i] with x hx1 hx2
      simp only [RCLike.inner_apply, conj_trivial]
      rw [hx1]; unfold weightedGrad; rw [← hx2, mul_comm]
    simp_rw [h1, h2]
    exact hz_weak_w i z
  have hZ4_int_w : ∀ m, Integrable (fun x => (∑ i : Fin 3, weightedGrad (w m).1.2 i x ^ 2) ^ 2) := by
    intro m
    have heq : (fun x => (∑ i : Fin 3, weightedGrad (w m).1.2 i x ^ 2) ^ 2) =
        fun x => Real.exp (2 * (w m).1.2.y x) * (fieldGradientSq (w m).1.2 x) ^ 2 := by
      ext x
      have hsum : ∑ i : Fin 3, weightedGrad (w m).1.2 i x ^ 2 =
          Real.exp ((w m).1.2.y x) * fieldGradientSq (w m).1.2 x := by
        unfold weightedGrad fieldGradientSq
        have heq_i : ∀ i : Fin 3, (Real.exp ((w m).1.2.y x / 2) * (w m).1.2.grad i x) ^ 2 =
            Real.exp ((w m).1.2.y x) * (w m).1.2.grad i x ^ 2 := by
          intro i
          rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
        simp_rw [heq_i, ← Finset.mul_sum]
      rw [hsum, mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [heq]
    exact (w m).2.2
  have hZ4_bd : ∀ m, ∫ x, (∑ i : Fin 3, weightedGrad (w m).1.2 i x ^ 2) ^ 2 ≤ 16 * shellBudget p (p.m * Q) := by
    intro m
    have hle_ae : ∀ᵐ x ∂volume, (∑ i : Fin 3, weightedGrad (w m).1.2 i x ^ 2) ^ 2 ≤ 16 * shellData (w m) x := by
      filter_upwards [hSafe_w m] with x hx
      have hsum : ∑ i : Fin 3, weightedGrad (w m).1.2 i x ^ 2 =
          Real.exp ((w m).1.2.y x) * fieldGradientSq (w m).1.2 x := by
        unfold weightedGrad fieldGradientSq
        have heq_i : ∀ i : Fin 3, (Real.exp ((w m).1.2.y x / 2) * (w m).1.2.grad i x) ^ 2 =
            Real.exp ((w m).1.2.y x) * (w m).1.2.grad i x ^ 2 := by
          intro i; rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
        simp_rw [heq_i, ← Finset.mul_sum]
      rw [hsum, mul_pow]
      have hexp2 : Real.exp ((w m).1.2.y x) ^ 2 ≤ 16 := by
        have h := pow_le_pow_left₀ (Real.exp_pos _).le hx.2 2
        linarith
      have hfg := (component_sq_le_shellData (w m) x).2.2.2.2.2.2
      exact (mul_le_mul hexp2 hfg (sq_nonneg _) (by norm_num)).trans_eq (by ring)
    have h1 := integral_mono_ae (hZ4_int_w m) ((hInt_u (ψ (κ m))).const_mul 16) hle_ae
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (hBud_w m) (by norm_num))
  have hZ4_lsc := weightedGrad_lsc_and_midpoint (fun m => (w m).1.2) yLim hSafe_w hSafe_lim
    hZ4_int_w hZ4_bd hZ_weak
  -- 8) Zulässigkeit von `(fLim, yLim)` (`uLim : QuarticDomain p`)
  have hadm_lim : QuarticAdmissible p fLim yLim := by
    have hf_adm : FlatAdmissible p fLim := by
      refine ⟨hnormSq_pos, hdens_lim_int, ?_, ?_⟩
      · unfold matterGradientSq
        exact integrable_finsetSum _ fun i _ =>
          Integrable.add (by simpa [Real.norm_eq_abs, sq_abs] using (fLim.re.gradL2 i).integrable_sq)
            (by simpa [Real.norm_eq_abs, sq_abs] using (fLim.im.gradL2 i).integrable_sq)
      · have hpot_aem : AEStronglyMeasurable (fun x => potential p (density fLim x)) volume := by
          have heq : (fun x => potential p (density fLim x)) = fun x =>
              (p.m ^ 2 - p.lam) * density fLim x + (p.lam / p.b) * Real.log (1 + p.b * density fLim x) := by
            ext x; unfold potential SSZPaper.saturatingPotential; rfl
          rw [heq]
          exact (aestronglyMeasurable_const.mul hdens_lim_int.aestronglyMeasurable).add
            (aestronglyMeasurable_const.mul ((Real.measurable_log.comp
              (measurable_const.add (measurable_const.mul measurable_id))).comp_aemeasurable
                hdens_lim_int.aestronglyMeasurable.aemeasurable).aestronglyMeasurable)
        refine (hdens_lim_int.const_mul (p.m ^ 2)).mono' hpot_aem (Eventually.of_forall fun x => ?_)
        have hd_nn : 0 ≤ density fLim x := by unfold density; positivity
        rw [Real.norm_of_nonneg (concrete_potential_nonnegative p (density fLim x) hd_nn)]
        exact concrete_potential_upper p (density fLim x) hd_nn
    have hg_adm : GravityAdmissible p fLim yLim := by
      refine ⟨hf_adm, hwn_pos, ?_, ?_, ?_⟩
      · have hexp4 : ∀ᵐ x ∂volume, Real.exp (-4 * yLim.y x) ≤ 256 := by
          filter_upwards [hSafe_lim] with x hx
          have hpow : Real.exp (-4 * yLim.y x) = (Real.exp (yLim.y x))⁻¹ ^ 4 := by
            rw [← Real.exp_neg, ← Real.exp_nat_mul]; ring_nf
          have hinv : (Real.exp (yLim.y x))⁻¹ ≤ 4 := by
            rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith [hx.1]
          rw [hpow]
          exact (pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos _).le) hinv 4).trans_eq (by norm_num)
        have ha : AEStronglyMeasurable (fun x => Real.exp (-4 * yLim.y x) * density fLim x) volume :=
          ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).comp_aemeasurable
            yLim.yL6.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.mul hdens_lim_int.aestronglyMeasurable
        refine (hdens_lim_int.const_mul 256).mono' ha ?_
        filter_upwards [hexp4] with x hx
        have hd_nn : 0 ≤ density fLim x := by unfold density; positivity
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hd_nn)]
        exact mul_le_mul_of_nonneg_right hx hd_nn
      · have hexp2 : ∀ᵐ x ∂volume, Real.exp (-2 * yLim.y x) ≤ 16 := by
          filter_upwards [hSafe_lim] with x hx
          have hpow : Real.exp (-2 * yLim.y x) = (Real.exp (yLim.y x))⁻¹ ^ 2 := by
            rw [← Real.exp_neg, ← Real.exp_nat_mul]; ring_nf
          have hinv : (Real.exp (yLim.y x))⁻¹ ≤ 4 := by
            rw [inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; linarith [hx.1]
          rw [hpow]
          exact (pow_le_pow_left₀ (inv_nonneg.mpr (Real.exp_pos _).le) hinv 2).trans_eq (by norm_num)
        have ha : AEStronglyMeasurable (fun x => Real.exp (-2 * yLim.y x) * potential p (density fLim x)) volume :=
          ((Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id)).comp_aemeasurable
            yLim.yL6.aestronglyMeasurable.aemeasurable).aestronglyMeasurable.mul hf_adm.2.2.2.aestronglyMeasurable
        refine (hf_adm.2.2.2.const_mul 16).mono' ha ?_
        filter_upwards [hexp2] with x hx
        have hd_nn : 0 ≤ density fLim x := by unfold density; positivity
        have hp_nn : 0 ≤ potential p (density fLim x) := concrete_potential_nonnegative p _ hd_nn
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hp_nn)]
        exact mul_le_mul_of_nonneg_right hx hp_nn
      · unfold fieldGradientSq
        exact integrable_finsetSum _ fun i _ => by
          simpa [Real.norm_eq_abs, sq_abs] using yLim.gradL2 i |>.integrable_sq
    refine ⟨hg_adm, ?_⟩
    have heq : (fun x => Real.exp (2 * yLim.y x) * fieldGradientSq yLim x ^ 2) =
        fun x => (∑ i : Fin 3, weightedGrad yLim i x ^ 2) ^ 2 := by
      ext x
      have hsum : ∑ i : Fin 3, weightedGrad yLim i x ^ 2 =
          Real.exp (yLim.y x) * fieldGradientSq yLim x := by
        unfold weightedGrad fieldGradientSq
        have heq_i : ∀ i : Fin 3, (Real.exp (yLim.y x / 2) * yLim.grad i x) ^ 2 =
            Real.exp (yLim.y x) * yLim.grad i x ^ 2 := by
          intro i; rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
        simp_rw [heq_i, ← Finset.mul_sum]
      rw [hsum, mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [heq]
    exact hZ4_lsc.1
  let uLim : QuarticDomain p := ⟨(fLim, yLim), hadm_lim⟩
  -- 9) Unterhalbstetigkeit jeder Gradientenkomponente & Energiegleichheit `quarticFunctional p Q uLim = e`
  have hre_g_lsc : ∀ i : Fin 3, ∀ ε > 0, ∀ᶠ m in atTop,
      ‖(fLim.re.gradL2 i).toLp _‖ ^ 2 - ε ≤ ‖((w m).1.1.re.gradL2 i).toLp _‖ ^ 2 :=
    fun i ε hε => l2_norm_tendsto_of_weak_and_liminf
      (fun m => ((w m).1.1.re.gradL2 i).toLp _) ((fLim.re.gradL2 i).toLp _)
      (hw_gre_w i) ⟨Real.sqrt (shellBudget p (p.m * Q)), fun m => by
        have hsq : ‖((w m).1.1.re.gradL2 i).toLp _‖ ^ 2 = ∫ x, (w m).1.1.re.grad i x ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [((w m).1.1.re.gradL2 i).coeFn_toLp] with x hx
          simp only [RCLike.inner_apply, conj_trivial]; rw [hx, sq]
        exact Real.le_sqrt_of_sq_le (hsq.trans_le (integral_le_shellData (w m) ((w m).1.1.re.gradL2 i)
          (hInt_u (ψ (κ m))) (fun x => (component_sq_le_shellData (w m) x).2.2.1 i) (hBud_w m)))⟩ ε hε
  have him_g_lsc : ∀ i : Fin 3, ∀ ε > 0, ∀ᶠ m in atTop,
      ‖(fLim.im.gradL2 i).toLp _‖ ^ 2 - ε ≤ ‖((w m).1.1.im.gradL2 i).toLp _‖ ^ 2 :=
    fun i ε hε => l2_norm_tendsto_of_weak_and_liminf
      (fun m => ((w m).1.1.im.gradL2 i).toLp _) ((fLim.im.gradL2 i).toLp _)
      (hw_gim_w i) ⟨Real.sqrt (shellBudget p (p.m * Q)), fun m => by
        have hsq : ‖((w m).1.1.im.gradL2 i).toLp _‖ ^ 2 = ∫ x, (w m).1.1.im.grad i x ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [((w m).1.1.im.gradL2 i).coeFn_toLp] with x hx
          simp only [RCLike.inner_apply, conj_trivial]; rw [hx, sq]
        exact Real.le_sqrt_of_sq_le (hsq.trans_le (integral_le_shellData (w m) ((w m).1.1.im.gradL2 i)
          (hInt_u (ψ (κ m))) (fun x => (component_sq_le_shellData (w m) x).2.2.2.1 i) (hBud_w m)))⟩ ε hε
  have hy_g_lsc : ∀ i : Fin 3, ∀ ε > 0, ∀ᶠ m in atTop,
      ‖(yLim.gradL2 i).toLp _‖ ^ 2 - ε ≤ ‖((w m).1.2.gradL2 i).toLp _‖ ^ 2 :=
    fun i ε hε => l2_norm_tendsto_of_weak_and_liminf
      (fun m => ((w m).1.2.gradL2 i).toLp _) ((yLim.gradL2 i).toLp _)
      (hw_gy_w i) (hgrad_bd_y i) ε hε
  have hZ4_lsc_ev : ∀ ε > 0, ∀ᶠ m in atTop,
      (∫ x, (∑ i : Fin 3, weightedGrad yLim i x ^ 2) ^ 2) - ε ≤
        ∫ x, (∑ i : Fin 3, weightedGrad (w m).1.2 i x ^ 2) ^ 2 := by
    intro ε hε
    by_contra hnot
    have hfreq : ∀ N : ℕ, ∃ m ≥ N,
        ∫ x, (∑ i : Fin 3, weightedGrad (w m).1.2 i x ^ 2) ^ 2 <
          (∫ x, (∑ i : Fin 3, weightedGrad yLim i x ^ 2) ^ 2) - ε := by
      intro N; by_contra hN; push Not at hN; exact hnot (eventually_atTop.mpr ⟨N, hN⟩)
    choose next hnext_ge hnext_lt using hfreq
    let sub : ℕ → ℕ := Nat.rec (next 0) (fun _ prev => next (prev + 1))
    have hsub_mono : StrictMono sub :=
      strictMono_nat_of_lt_succ fun k => Nat.lt_of_lt_of_le (Nat.lt_succ_self (sub k)) (hnext_ge (sub k + 1))
    have hsub_le : ∀ k, ∫ x, (∑ i : Fin 3, weightedGrad (w (sub k)).1.2 i x ^ 2) ^ 2 ≤
        (∫ x, (∑ i : Fin 3, weightedGrad yLim i x ^ 2) ^ 2) - ε := fun k => by
      cases k with
      | zero => exact (hnext_lt 0).le
      | succ k => exact (hnext_lt (sub k + 1)).le
    have hlsc := (quartic_lsc_of_weak_L2
      (fun k i => weightedGrad (w (sub k)).1.2 i) (fun i => weightedGrad yLim i)
      (fun k i => weightedGrad_memLp2 (hSafe_w (sub k)) i) (fun i => weightedGrad_memLp2 hSafe_lim i)
      (fun k => hZ4_int_w (sub k)) hsub_le
      (fun i z => (hZ_weak i z).comp hsub_mono.tendsto_atTop)).2
    linarith
  have hmT_eq : ∀ f : MatterProfile, matterT f =
      ∑ i : Fin 3, (‖(f.re.gradL2 i).toLp _‖ ^ 2 + ‖(f.im.gradL2 i).toLp _‖ ^ 2) := by
    intro f
    unfold matterT matterGradientSq
    have hfin : ∫ x, (∑ i : Fin 3, (f.re.grad i x ^ 2 + f.im.grad i x ^ 2)) =
        ∑ i : Fin 3, ∫ x, (f.re.grad i x ^ 2 + f.im.grad i x ^ 2) :=
      integral_finsetSum Finset.univ fun i _ =>
        Integrable.add (by simpa [Real.norm_eq_abs, sq_abs] using (f.re.gradL2 i).integrable_sq)
          (by simpa [Real.norm_eq_abs, sq_abs] using (f.im.gradL2 i).integrable_sq)
    rw [hfin]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : ‖(f.re.gradL2 i).toLp _‖ ^ 2 = ∫ x, f.re.grad i x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(f.re.gradL2 i).coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx, sq]
    have h2 : ‖(f.im.gradL2 i).toLp _‖ ^ 2 = ∫ x, f.im.grad i x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(f.im.gradL2 i).coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx, sq]
    rw [h1, h2, integral_add
      (by simpa [Real.norm_eq_abs, sq_abs] using (f.re.gradL2 i).integrable_sq)
      (by simpa [Real.norm_eq_abs, sq_abs] using (f.im.gradL2 i).integrable_sq)]
  have hW2_eq : ∀ y : SegmentProfile, W2 p y =
      (∑ i : Fin 3, ‖(y.gradL2 i).toLp _‖ ^ 2) / (8 * Real.pi * p.G) := by
    intro y; unfold W2 fieldGradientSq
    have hfin : ∫ x, (∑ i : Fin 3, y.grad i x ^ 2) = ∑ i : Fin 3, ∫ x, y.grad i x ^ 2 :=
      integral_finsetSum Finset.univ fun i _ =>
        by simpa [Real.norm_eq_abs, sq_abs] using (y.gradL2 i).integrable_sq
    rw [hfin]; congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine (integral_congr_ae ?_).symm
    filter_upwards [(y.gradL2 i).coeFn_toLp] with x hx
    simp only [RCLike.inner_apply, conj_trivial]; rw [hx, sq]
  have hW4_eq : ∀ (y : SegmentProfile),
      W4 p y = (p.ell ^ 2 / (8 * Real.pi * p.G)) * ∫ x, (∑ i : Fin 3, weightedGrad y i x ^ 2) ^ 2 := by
    intro y; unfold W4; congr 1; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hsum : ∑ i : Fin 3, weightedGrad y i x ^ 2 = Real.exp (y.y x) * fieldGradientSq y x := by
      unfold weightedGrad fieldGradientSq
      have heq_i : ∀ i : Fin 3, (Real.exp (y.y x / 2) * y.grad i x) ^ 2 =
          Real.exp (y.y x) * y.grad i x ^ 2 := by
        intro i; rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      simp_rw [heq_i, ← Finset.mul_sum]
    dsimp; rw [hsum, mul_pow, ← Real.exp_nat_mul]; ring_nf
  let cG : ℝ := 1 / (8 * Real.pi * p.G)
  let cEll : ℝ := p.ell ^ 2 / (8 * Real.pi * p.G)
  have hcG_pos : 0 < cG := by
    dsimp [cG]; exact div_pos one_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) p.GPos)
  have hcEll_nn : 0 ≤ cEll := by
    dsimp [cEll]; exact div_nonneg (sq_nonneg _) (mul_pos (mul_pos (by norm_num) Real.pi_pos) p.GPos).le
  have hE_le : quarticFunctional p Q uLim ≤ e := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hwn_inv_tend : Tendsto (fun m => Q ^ 2 / (4 * weightedNorm (w m).1.1 (w m).1.2)) atTop
        (𝓝 (Q ^ 2 / (4 * weightedNorm fLim yLim))) :=
      tendsto_const_nhds.div (hwn_tend.const_mul 4) (by linarith)
    have hnon_grad : Tendsto (fun m => Q ^ 2 / (4 * weightedNorm (w m).1.1 (w m).1.2) +
        weightedV p (w m).1.1 (w m).1.2) atTop
        (𝓝 (Q ^ 2 / (4 * weightedNorm fLim yLim) + weightedV p fLim yLim)) :=
      hwn_inv_tend.add hwV_tend
    obtain ⟨M0, hM0⟩ := (Metric.tendsto_atTop.mp hnon_grad) (ε / 12) (by linarith)
    obtain ⟨ME, hME⟩ := (Metric.tendsto_atTop.mp hmin_w.2) (ε / 12) (by linarith)
    have h_ev : ∀ᶠ m in atTop,
        (∀ i : Fin 3, ‖(fLim.re.gradL2 i).toLp _‖ ^ 2 - ε / 36 ≤ ‖((w m).1.1.re.gradL2 i).toLp _‖ ^ 2) ∧
        (∀ i : Fin 3, ‖(fLim.im.gradL2 i).toLp _‖ ^ 2 - ε / 36 ≤ ‖((w m).1.1.im.gradL2 i).toLp _‖ ^ 2) ∧
        (∀ i : Fin 3, cG * ‖(yLim.gradL2 i).toLp _‖ ^ 2 - ε / 36 ≤ cG * ‖((w m).1.2.gradL2 i).toLp _‖ ^ 2) ∧
        ((cEll * ∫ x, (∑ i : Fin 3, weightedGrad yLim i x ^ 2) ^ 2) - ε / 12 ≤
          cEll * ∫ x, (∑ i : Fin 3, weightedGrad (w m).1.2 i x ^ 2) ^ 2) := by
      have h1 : ∀ᶠ m in atTop, ∀ i : Fin 3,
          ‖(fLim.re.gradL2 i).toLp _‖ ^ 2 - ε / 36 ≤ ‖((w m).1.1.re.gradL2 i).toLp _‖ ^ 2 :=
        eventually_all.mpr fun i => hre_g_lsc i (ε / 36) (by linarith)
      have h2 : ∀ᶠ m in atTop, ∀ i : Fin 3,
          ‖(fLim.im.gradL2 i).toLp _‖ ^ 2 - ε / 36 ≤ ‖((w m).1.1.im.gradL2 i).toLp _‖ ^ 2 :=
        eventually_all.mpr fun i => him_g_lsc i (ε / 36) (by linarith)
      have h3 : ∀ᶠ m in atTop, ∀ i : Fin 3,
          cG * ‖(yLim.gradL2 i).toLp _‖ ^ 2 - ε / 36 ≤ cG * ‖((w m).1.2.gradL2 i).toLp _‖ ^ 2 := by
        refine eventually_all.mpr fun i => ?_
        filter_upwards [hy_g_lsc i (ε / (36 * cG)) (div_pos (by linarith) (by positivity))] with m hm
        have hmul := mul_le_mul_of_nonneg_left hm hcG_pos.le
        rw [mul_sub] at hmul
        have hcG_ne : cG ≠ 0 := hcG_pos.ne'
        linarith [show cG * (ε / (36 * cG)) = ε / 36 by field_simp]
      have h4 : ∀ᶠ m in atTop,
          (cEll * ∫ x, (∑ i : Fin 3, weightedGrad yLim i x ^ 2) ^ 2) - ε / 12 ≤
            cEll * ∫ x, (∑ i : Fin 3, weightedGrad (w m).1.2 i x ^ 2) ^ 2 := by
        by_cases hc : cEll = 0
        · refine Eventually.of_forall fun m => ?_; rw [hc]; linarith
        · have hc_pos : 0 < cEll := lt_of_le_of_ne hcEll_nn (Ne.symm hc)
          filter_upwards [hZ4_lsc_ev (ε / (12 * cEll)) (div_pos (by linarith) (by positivity))] with m hm
          have hmul := mul_le_mul_of_nonneg_left hm hc_pos.le
          rw [mul_sub, show cEll * (ε / (12 * cEll)) = ε / 12 by field_simp] at hmul
          exact hmul
      exact h1.and (h2.and (h3.and h4))
    obtain ⟨M1, hM1⟩ := eventually_atTop.mp h_ev
    let m := max M0 (max ME M1)
    have hm0 := hM0 m (le_max_left _ _)
    have hmE := hME m ((le_max_left _ _).trans (le_max_right _ _))
    have hm1 := hM1 m ((le_max_right _ _).trans (le_max_right _ _))
    rw [Real.dist_eq, abs_lt] at hm0 hmE
    have hsum_re : ∑ i : Fin 3, ‖(fLim.re.gradL2 i).toLp _‖ ^ 2 - ε / 12 ≤
        ∑ i : Fin 3, ‖((w m).1.1.re.gradL2 i).toLp _‖ ^ 2 := by
      have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hm1.1 i
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      simp only [Nat.cast_ofNat] at h; linarith
    have hsum_im : ∑ i : Fin 3, ‖(fLim.im.gradL2 i).toLp _‖ ^ 2 - ε / 12 ≤
        ∑ i : Fin 3, ‖((w m).1.1.im.gradL2 i).toLp _‖ ^ 2 := by
      have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hm1.2.1 i
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      simp only [Nat.cast_ofNat] at h; linarith
    have hsum_y : ∑ i : Fin 3, cG * ‖(yLim.gradL2 i).toLp _‖ ^ 2 - ε / 12 ≤
        ∑ i : Fin 3, cG * ‖((w m).1.2.gradL2 i).toLp _‖ ^ 2 := by
      have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hm1.2.2.1 i
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      simp only [Nat.cast_ofNat] at h; linarith
    have hlim_eq : quarticFunctional p Q uLim =
        (Q ^ 2 / (4 * weightedNorm fLim yLim) + weightedV p fLim yLim) +
        (∑ i : Fin 3, ‖(fLim.re.gradL2 i).toLp _‖ ^ 2 + ∑ i : Fin 3, ‖(fLim.im.gradL2 i).toLp _‖ ^ 2) +
        (∑ i : Fin 3, cG * ‖(yLim.gradL2 i).toLp _‖ ^ 2) +
        cEll * ∫ x, (∑ i : Fin 3, weightedGrad yLim i x ^ 2) ^ 2 := by
      change quarticEnergy p Q fLim yLim = _
      unfold quarticEnergy gravityEnergy
      rw [hmT_eq, hW2_eq, hW4_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp [cG, cEll]; ring
    have hm_eq : quarticFunctional p Q (w m) =
        (Q ^ 2 / (4 * weightedNorm (w m).1.1 (w m).1.2) + weightedV p (w m).1.1 (w m).1.2) +
        (∑ i : Fin 3, ‖((w m).1.1.re.gradL2 i).toLp _‖ ^ 2 + ∑ i : Fin 3, ‖((w m).1.1.im.gradL2 i).toLp _‖ ^ 2) +
        (∑ i : Fin 3, cG * ‖((w m).1.2.gradL2 i).toLp _‖ ^ 2) +
        cEll * ∫ x, (∑ i : Fin 3, weightedGrad (w m).1.2 i x ^ 2) ^ 2 := by
      change quarticEnergy p Q (w m).1.1 (w m).1.2 = _
      unfold quarticEnergy gravityEnergy
      rw [hmT_eq, hW2_eq, hW4_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp [cG, cEll]; ring
    linarith [hm1.2.2.2]
  have huLim_eq_e : quarticFunctional p Q uLim = e :=
    le_antisymm hE_le (hmin_w.1.1 uLim)
  have hglobal : SSZPaper.GlobalMinimum (quarticFunctional p Q) uLim :=
    fun z => huLim_eq_e.symm ▸ hmin_w.1.1 z
  -- 10) Konvergenz aller einzelnen Gradiententerme aus Energiegleichheit über `tendsto_of_sum_and_lsc`
  have hwn_inv_tend : Tendsto (fun m => Q ^ 2 / (4 * weightedNorm (w m).1.1 (w m).1.2)) atTop
      (𝓝 (Q ^ 2 / (4 * weightedNorm fLim yLim))) :=
    tendsto_const_nhds.div (hwn_tend.const_mul 4) (by linarith)
  have hgrad_sum_tend : Tendsto (fun m =>
      (∑ i : Fin 3, ‖((w m).1.1.re.gradL2 i).toLp _‖ ^ 2) +
      (∑ i : Fin 3, ‖((w m).1.1.im.gradL2 i).toLp _‖ ^ 2) +
      (∑ i : Fin 3, cG * ‖((w m).1.2.gradL2 i).toLp _‖ ^ 2) +
      cEll * ∫ x, (∑ i : Fin 3, weightedGrad (w m).1.2 i x ^ 2) ^ 2) atTop
      (𝓝 ((∑ i : Fin 3, ‖(fLim.re.gradL2 i).toLp _‖ ^ 2) +
        (∑ i : Fin 3, ‖(fLim.im.gradL2 i).toLp _‖ ^ 2) +
        (∑ i : Fin 3, cG * ‖(yLim.gradL2 i).toLp _‖ ^ 2) +
        cEll * ∫ x, (∑ i : Fin 3, weightedGrad yLim i x ^ 2) ^ 2)) := by
    have heq_m : ∀ m, (∑ i : Fin 3, ‖((w m).1.1.re.gradL2 i).toLp _‖ ^ 2) +
        (∑ i : Fin 3, ‖((w m).1.1.im.gradL2 i).toLp _‖ ^ 2) +
        (∑ i : Fin 3, cG * ‖((w m).1.2.gradL2 i).toLp _‖ ^ 2) +
        cEll * ∫ x, (∑ i : Fin 3, weightedGrad (w m).1.2 i x ^ 2) ^ 2 =
        quarticFunctional p Q (w m) - (Q ^ 2 / (4 * weightedNorm (w m).1.1 (w m).1.2) +
          weightedV p (w m).1.1 (w m).1.2) := by
      intro m; change _ = quarticEnergy p Q (w m).1.1 (w m).1.2 - _
      unfold quarticEnergy gravityEnergy
      rw [hmT_eq, hW2_eq, hW4_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp [cG, cEll]; ring
    have heq_lim : (∑ i : Fin 3, ‖(fLim.re.gradL2 i).toLp _‖ ^ 2) +
        (∑ i : Fin 3, ‖(fLim.im.gradL2 i).toLp _‖ ^ 2) +
        (∑ i : Fin 3, cG * ‖(yLim.gradL2 i).toLp _‖ ^ 2) +
        cEll * ∫ x, (∑ i : Fin 3, weightedGrad yLim i x ^ 2) ^ 2 =
        e - (Q ^ 2 / (4 * weightedNorm fLim yLim) + weightedV p fLim yLim) := by
      rw [← huLim_eq_e]; change _ = quarticEnergy p Q fLim yLim - _
      unfold quarticEnergy gravityEnergy
      rw [hmT_eq, hW2_eq, hW4_eq, Finset.sum_add_distrib, ← Finset.mul_sum]
      dsimp [cG, cEll]; ring
    simp_rw [heq_m, heq_lim]
    exact hmin_w.2.sub (hwn_inv_tend.add hwV_tend)
  let f4 : Fin 4 → ℕ → ℝ := fun k m => match k with
    | ⟨0, _⟩ => ∑ i : Fin 3, ‖((w m).1.1.re.gradL2 i).toLp _‖ ^ 2
    | ⟨1, _⟩ => ∑ i : Fin 3, ‖((w m).1.1.im.gradL2 i).toLp _‖ ^ 2
    | ⟨2, _⟩ => ∑ i : Fin 3, cG * ‖((w m).1.2.gradL2 i).toLp _‖ ^ 2
    | ⟨3, _⟩ => cEll * ∫ x, (∑ i : Fin 3, weightedGrad (w m).1.2 i x ^ 2) ^ 2
  let L4 : Fin 4 → ℝ := fun k => match k with
    | ⟨0, _⟩ => ∑ i : Fin 3, ‖(fLim.re.gradL2 i).toLp _‖ ^ 2
    | ⟨1, _⟩ => ∑ i : Fin 3, ‖(fLim.im.gradL2 i).toLp _‖ ^ 2
    | ⟨2, _⟩ => ∑ i : Fin 3, cG * ‖(yLim.gradL2 i).toLp _‖ ^ 2
    | ⟨3, _⟩ => cEll * ∫ x, (∑ i : Fin 3, weightedGrad yLim i x ^ 2) ^ 2
  have hsum4 : Tendsto (fun m => ∑ k : Fin 4, f4 k m) atTop (𝓝 (∑ k : Fin 4, L4 k)) := by
    have hm_eq : ∀ m, ∑ k : Fin 4, f4 k m = f4 0 m + f4 1 m + f4 2 m + f4 3 m := fun m => by
      rw [Fin.sum_univ_four]
    have hL_eq : ∑ k : Fin 4, L4 k = L4 0 + L4 1 + L4 2 + L4 3 := by
      rw [Fin.sum_univ_four]
    simp_rw [hm_eq, hL_eq]
    exact hgrad_sum_tend
  have hlsc4 : ∀ k : Fin 4, ∀ ε > 0, ∀ᶠ m in atTop, L4 k - ε ≤ f4 k m := by
    intro k ε hε
    fin_cases k
    · have ha : ∀ᶠ m in atTop, ∀ i : Fin 3,
          ‖(fLim.re.gradL2 i).toLp _‖ ^ 2 - ε / 3 ≤ ‖((w m).1.1.re.gradL2 i).toLp _‖ ^ 2 :=
        eventually_all.mpr fun i => hre_g_lsc i (ε / 3) (by linarith)
      filter_upwards [ha] with m hm
      have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hm i
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      dsimp [f4, L4]; simp only [Nat.cast_ofNat] at h; linarith
    · have ha : ∀ᶠ m in atTop, ∀ i : Fin 3,
          ‖(fLim.im.gradL2 i).toLp _‖ ^ 2 - ε / 3 ≤ ‖((w m).1.1.im.gradL2 i).toLp _‖ ^ 2 :=
        eventually_all.mpr fun i => him_g_lsc i (ε / 3) (by linarith)
      filter_upwards [ha] with m hm
      have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hm i
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      dsimp [f4, L4]; simp only [Nat.cast_ofNat] at h; linarith
    · have ha : ∀ᶠ m in atTop, ∀ i : Fin 3,
          cG * ‖(yLim.gradL2 i).toLp _‖ ^ 2 - ε / 3 ≤ cG * ‖((w m).1.2.gradL2 i).toLp _‖ ^ 2 := by
        refine eventually_all.mpr fun i => ?_
        filter_upwards [hy_g_lsc i (ε / (3 * cG)) (div_pos hε (by positivity))] with m hm
        have hmul := mul_le_mul_of_nonneg_left hm hcG_pos.le; rw [mul_sub] at hmul
        have hcG_ne : cG ≠ 0 := hcG_pos.ne'; linarith [show cG * (ε / (3 * cG)) = ε / 3 by field_simp]
      filter_upwards [ha] with m hm
      have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hm i
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
      dsimp [f4, L4]; simp only [Nat.cast_ofNat] at h; linarith
    · by_cases hc : cEll = 0
      · exact Eventually.of_forall fun m => by dsimp [f4, L4]; rw [hc]; linarith
      · have hc_pos : 0 < cEll := lt_of_le_of_ne hcEll_nn (Ne.symm hc)
        filter_upwards [hZ4_lsc_ev (ε / cEll) (div_pos hε hc_pos)] with m hm
        have hmul := mul_le_mul_of_nonneg_left hm hc_pos.le; rw [mul_sub] at hmul
        dsimp [f4, L4]; linarith [show cEll * (ε / cEll) = ε by field_simp]
  have h4_tend := tendsto_of_sum_and_lsc (by norm_num) f4 L4 hsum4 hlsc4
  have hre_g_sq := tendsto_of_sum_and_lsc (by norm_num : 0 < 3)
    (fun i m => ‖((w m).1.1.re.gradL2 i).toLp _‖ ^ 2)
    (fun i => ‖(fLim.re.gradL2 i).toLp _‖ ^ 2) (h4_tend 0) hre_g_lsc
  have him_g_sq := tendsto_of_sum_and_lsc (by norm_num : 0 < 3)
    (fun i m => ‖((w m).1.1.im.gradL2 i).toLp _‖ ^ 2)
    (fun i => ‖(fLim.im.gradL2 i).toLp _‖ ^ 2) (h4_tend 1) him_g_lsc
  have hy_g_sq_cG := tendsto_of_sum_and_lsc (by norm_num : 0 < 3)
    (fun i m => cG * ‖((w m).1.2.gradL2 i).toLp _‖ ^ 2)
    (fun i => cG * ‖(yLim.gradL2 i).toLp _‖ ^ 2) (h4_tend 2) fun i ε hε => by
      filter_upwards [hy_g_lsc i (ε / cG) (div_pos hε hcG_pos)] with m hm
      have hmul := mul_le_mul_of_nonneg_left hm hcG_pos.le; rw [mul_sub] at hmul
      have hcG_ne : cG ≠ 0 := hcG_pos.ne'; linarith [show cG * (ε / cG) = ε by field_simp]
  have hre_g_norm : ∀ i : Fin 3, Tendsto (fun m => ‖((w m).1.1.re.gradL2 i).toLp _‖) atTop
      (𝓝 ‖(fLim.re.gradL2 i).toLp _‖) := fun i => by
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto _).comp (hre_g_sq i)
  have him_g_norm : ∀ i : Fin 3, Tendsto (fun m => ‖((w m).1.1.im.gradL2 i).toLp _‖) atTop
      (𝓝 ‖(fLim.im.gradL2 i).toLp _‖) := fun i => by
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
      (Real.continuous_sqrt.tendsto _).comp (him_g_sq i)
  have hy_g_norm : ∀ i : Fin 3, Tendsto (fun m => ‖((w m).1.2.gradL2 i).toLp _‖) atTop
      (𝓝 ‖(yLim.gradL2 i).toLp _‖) := fun i => by
    have ht := (hy_g_sq_cG i).const_mul cG⁻¹
    simp only [inv_mul_cancel_left₀ hcG_pos.ne'] at ht
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using (Real.continuous_sqrt.tendsto _).comp ht
  have hZ4_norm_tend : Tendsto (fun m => ∫ x, (∑ i : Fin 3, weightedGrad (w m).1.2 i x ^ 2) ^ 2) atTop
      (𝓝 (∫ x, (∑ i : Fin 3, weightedGrad yLim i x ^ 2) ^ 2)) := by
    have hcEll_pos : 0 < cEll := by
      dsimp [cEll]; exact div_pos (sq_pos_of_pos p.ellPos) (mul_pos (mul_pos (by norm_num) Real.pi_pos) p.GPos)
    have ht := (h4_tend 3).const_mul cEll⁻¹
    simpa [f4, L4, inv_mul_cancel_left₀ hcEll_pos.ne'] using ht
  -- 11) Starke L²- und L⁴-Gradientenkonvergenz und Abschluss von `NormCompactness`
  have hre_g_strong : ∀ i : Fin 3, Tendsto (fun m => ∫ x, ((w m).1.1.re.grad i x - fLim.re.grad i x) ^ 2) atTop (𝓝 0) :=
    fun i => l2_sq_tendsto_of_weak_and_norm (fun m => (w m).1.1.re.grad i) (fLim.re.grad i)
      (fun m => (w m).1.1.re.gradL2 i) (fLim.re.gradL2 i)
      (fun z => by simpa [fLim] using hw_gre_w i z) (hre_g_norm i)
  have him_g_strong : ∀ i : Fin 3, Tendsto (fun m => ∫ x, ((w m).1.1.im.grad i x - fLim.im.grad i x) ^ 2) atTop (𝓝 0) :=
    fun i => l2_sq_tendsto_of_weak_and_norm (fun m => (w m).1.1.im.grad i) (fLim.im.grad i)
      (fun m => (w m).1.1.im.gradL2 i) (fLim.im.gradL2 i)
      (fun z => by simpa [fLim] using hw_gim_w i z) (him_g_norm i)
  have hy_g_strong : ∀ i : Fin 3, Tendsto (fun m => ∫ x, ((w m).1.2.grad i x - yLim.grad i x) ^ 2) atTop (𝓝 0) :=
    fun i => l2_sq_tendsto_of_weak_and_norm (fun m => (w m).1.2.grad i) (yLim.grad i)
      (fun m => (w m).1.2.gradL2 i) (yLim.gradL2 i)
      (fun z => by simpa [yLim] using hw_gy_w i z) (hy_g_norm i)
  have hZ4_strong := weightedGrad_strong_L4_of_norm_tendsto (fun m => (w m).1.2) yLim hSafe_w hSafe_lim
    hZ4_int_w hZ_weak hZ4_norm_tend
  have hf4_strong := fieldDistanceFourth_tendsto_zero_of_weighted (fun m => (w m).1.2) yLim
    hSafe_w hSafe_lim hy_ae_w hZ4_int_w hZ4_lsc.1 hZ4_strong
  have hmatter_tend : Tendsto (fun m => matterDistanceSq (w m).1.1 fLim 0) atTop (𝓝 0) := by
    have heq : ∀ m, matterDistanceSq (w m).1.1 fLim 0 =
        (∫ x, ((w m).1.1.re.f x - fLim.re.f x) ^ 2) +
        (∫ x, ((w m).1.1.im.f x - fLim.im.f x) ^ 2) +
        ∑ i : Fin 3, ((∫ x, ((w m).1.1.re.grad i x - fLim.re.grad i x) ^ 2) +
          (∫ x, ((w m).1.1.im.grad i x - fLim.im.grad i x) ^ 2)) := by
      intro m; unfold matterDistanceSq; simp only [add_zero]
      have h1 : ∫ x, (((w m).1.1.re.f x - fLim.re.f x) ^ 2 + ((w m).1.1.im.f x - fLim.im.f x) ^ 2) =
          (∫ x, ((w m).1.1.re.f x - fLim.re.f x) ^ 2) + (∫ x, ((w m).1.1.im.f x - fLim.im.f x) ^ 2) :=
        integral_add
          (by simpa [Real.norm_eq_abs, sq_abs] using ((w m).1.1.re.fL2.sub fLim.re.fL2).integrable_sq)
          (by simpa [Real.norm_eq_abs, sq_abs] using ((w m).1.1.im.fL2.sub fLim.im.fL2).integrable_sq)
      have h2 : ∫ x, ∑ i : Fin 3, (((w m).1.1.re.grad i x - fLim.re.grad i x) ^ 2 +
            ((w m).1.1.im.grad i x - fLim.im.grad i x) ^ 2) =
          ∑ i : Fin 3, ((∫ x, ((w m).1.1.re.grad i x - fLim.re.grad i x) ^ 2) +
            (∫ x, ((w m).1.1.im.grad i x - fLim.im.grad i x) ^ 2)) := by
        trans ∑ i : Fin 3, ∫ x, (((w m).1.1.re.grad i x - fLim.re.grad i x) ^ 2 +
            ((w m).1.1.im.grad i x - fLim.im.grad i x) ^ 2)
        · exact integral_finsetSum Finset.univ fun i _ =>
            Integrable.add
              (by simpa [Real.norm_eq_abs, sq_abs] using ((w m).1.1.re.gradL2 i |>.sub (fLim.re.gradL2 i)).integrable_sq)
              (by simpa [Real.norm_eq_abs, sq_abs] using ((w m).1.1.im.gradL2 i |>.sub (fLim.im.gradL2 i)).integrable_sq)
        · refine Finset.sum_congr rfl fun i _ => integral_add
            (by simpa [Real.norm_eq_abs, sq_abs] using ((w m).1.1.re.gradL2 i |>.sub (fLim.re.gradL2 i)).integrable_sq)
            (by simpa [Real.norm_eq_abs, sq_abs] using ((w m).1.1.im.gradL2 i |>.sub (fLim.im.gradL2 i)).integrable_sq)
      rw [h1, h2]
    simp_rw [heq]
    have hsum : Tendsto (fun m => ∑ i : Fin 3, ((∫ x, ((w m).1.1.re.grad i x - fLim.re.grad i x) ^ 2) +
        (∫ x, ((w m).1.1.im.grad i x - fLim.im.grad i x) ^ 2))) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ => (hre_g_strong i).add (him_g_strong i)
    simpa using ((hre_w.add him_w).add hsum)
  have hfield2_tend : Tendsto (fun m => fieldDistanceSq (w m).1.2 yLim 0) atTop (𝓝 0) := by
    have heq : ∀ m, fieldDistanceSq (w m).1.2 yLim 0 =
        ∑ i : Fin 3, ∫ x, ((w m).1.2.grad i x - yLim.grad i x) ^ 2 := by
      intro m; unfold fieldDistanceSq; simp only [add_zero]
      exact integral_finsetSum Finset.univ fun i _ =>
        by simpa [Real.norm_eq_abs, sq_abs] using ((w m).1.2.gradL2 i |>.sub (yLim.gradL2 i)).integrable_sq
    simp_rw [heq]
    simpa using tendsto_finsetSum Finset.univ fun i _ => hy_g_strong i
  let index : ℕ → ℕ := fun m => φ (ψ (κ m))
  let shift : ℕ → Space := fun m => a (ψ (κ m))
  refine ⟨uLim, index, shift, hφ_mono.comp (hψ_mono.comp hκ_mono), hglobal, ?_⟩
  have htot : Tendsto (fun m => matterDistanceSq (w m).1.1 fLim 0 +
      fieldDistanceSq (w m).1.2 yLim 0 + fieldDistanceFourth (w m).1.2 yLim 0) atTop (𝓝 0) := by
    simpa using (hmatter_tend.add hfield2_tend).add hf4_strong
  refine htot.congr fun m => ?_
  have hw_eq : w m = shiftDomain p (s (index m)) (shift m) := hu_eq (ψ (κ m))
  change matterDistanceSq (w m).1.1 fLim 0 + fieldDistanceSq (w m).1.2 yLim 0 +
      fieldDistanceFourth (w m).1.2 yLim 0 =
    matterDistanceSq (s (index m)).1.1 fLim (shift m) +
      fieldDistanceSq (s (index m)).1.2 yLim (shift m) +
      fieldDistanceFourth (s (index m)).1.2 yLim (shift m)
  rw [hw_eq]
  simp only [matterDistanceSq, fieldDistanceSq, fieldDistanceFourth, add_zero]
  rfl

theorem quartic_compactness_target (p : Parameters) : QuarticCompactnessTarget p :=
  (compactness_iff_norm p).mpr (quartic_norm_compactness p)

theorem quartic_small_charge_target (p : Parameters) : QuarticSmallChargeTarget p :=
  quartic_small_charge_of_compactness p (quartic_compactness_target p)

end

end SSZ.M1

#print axioms SSZ.M1.quartic_norm_compactness
#print axioms SSZ.M1.quartic_compactness_target
#print axioms SSZ.M1.quartic_small_charge_target


