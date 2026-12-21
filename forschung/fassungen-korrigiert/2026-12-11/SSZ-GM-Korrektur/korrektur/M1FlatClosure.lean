import korrektur.M1FlatTightness
import korrektur.M1H1Compactness
import korrektur.M1CubicFieldCompactness
import korrektur.M1SchwacheKompaktheit

set_option autoImplicit false

noncomputable section

open SSZPaper.Korrektur.Analytic
open MeasureTheory Filter Topology

namespace SSZ.M1

section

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

theorem flat_potential_lipschitz (p : Parameters) {u₁ u₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) :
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

theorem flat_density_L1_tendsto_of_L2
    (fn : ℕ → MatterProfile) (f : MatterProfile)
    (hre : Tendsto (fun n => ∫ x, ((fn n).re.f x - f.re.f x) ^ 2) atTop (𝓝 0))
    (him : Tendsto (fun n => ∫ x, ((fn n).im.f x - f.im.f x) ^ 2) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |density (fn n) x - density f x|) atTop (𝓝 0) := by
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
      have heq_sq1 : ∫ x, |(un n).f x - u.f x| ^ 2 = ∫ x, ((un n).f x - u.f x) ^ 2 :=
        integral_congr_ae (Eventually.of_forall fun x => sq_abs _)
      have heq_sq2 : ∫ x, |(un n).f x + u.f x| ^ 2 = ∫ x, ((un n).f x + u.f x) ^ 2 :=
        integral_congr_ae (Eventually.of_forall fun x => sq_abs _)
      rw [heq_sq1, heq_sq2] at h1
      have heq_add : Real.sqrt (∫ x, ((un n).f x + u.f x) ^ 2) ≤
          Real.sqrt (∫ x, ((un n).f x - u.f x) ^ 2) + 2 * Real.sqrt (∫ x, u.f x ^ 2) := by
        have hid : (fun x => ((un n).f x + u.f x) ^ 2) =
            fun x => (((un n).f x - u.f x) + 2 * u.f x) ^ 2 := by
          ext x; ring
        rw [hid]
        have htri := norm_add_le (hdiff_mem.toLp _) ((2 : ℝ) • u.fL2.toLp _)
        have hnorm1 : ‖hdiff_mem.toLp _‖ = Real.sqrt (∫ x, ((un n).f x - u.f x) ^ 2) := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
          congr 1; refine integral_congr_ae ?_
          filter_upwards [hdiff_mem.coeFn_toLp] with x hx
          simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; ring
        have hnorm2 : ‖(2 : ℝ) • u.fL2.toLp _‖ = 2 * Real.sqrt (∫ x, u.f x ^ 2) := by
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          congr 1
          rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
          congr 1; refine integral_congr_ae ?_
          filter_upwards [u.fL2.coeFn_toLp] with x hx
          simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; ring
        have hnorm3 : ‖hdiff_mem.toLp _ + (2 : ℝ) • u.fL2.toLp _‖ =
            Real.sqrt (∫ x, ((un n).f x - u.f x + 2 * u.f x) ^ 2) := by
          rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
          congr 1; refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_add (hdiff_mem.toLp _) ((2 : ℝ) • u.fL2.toLp _),
            hdiff_mem.coeFn_toLp, Lp.coeFn_smul (2 : ℝ) (u.fL2.toLp _), u.fL2.coeFn_toLp]
            with x hadd h1' hsm h2'
          simp only [RCLike.inner_apply, conj_trivial, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hadd hsm ⊢
          rw [hadd, h1', hsm, h2']; ring
        rw [hnorm1, hnorm2, hnorm3] at htri
        exact htri
      rw [heq_abs]
      exact h1.trans (mul_le_mul_of_nonneg_left heq_add (Real.sqrt_nonneg _))
    have hlim0 : Tendsto (fun n => Real.sqrt (∫ x, ((un n).f x - u.f x) ^ 2) *
        (Real.sqrt (∫ x, ((un n).f x - u.f x) ^ 2) + 2 * Real.sqrt (∫ x, u.f x ^ 2))) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n => Real.sqrt (∫ x, ((un n).f x - u.f x) ^ 2)) atTop (𝓝 0) := by
        simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp ht
      simpa using hsq.mul (hsq.add tendsto_const_nhds)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim0
      (fun n => integral_nonneg fun x => abs_nonneg _) hbd_sum
  have h1 := hcomp (fun n => (fn n).re) f.re hre
  have h2 := hcomp (fun n => (fn n).im) f.im him
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h1.add h2)
    (fun n => integral_nonneg fun x => abs_nonneg _) (fun n => ?_)
  have hi1 : Integrable (fun x => |(fn n).re.f x ^ 2 - f.re.f x ^ 2|) := by
    simpa only [Real.norm_eq_abs, sq_abs, Pi.sub_apply] using
      ((fn n).re.fL2.integrable_sq.sub f.re.fL2.integrable_sq).norm
  have hi2 : Integrable (fun x => |(fn n).im.f x ^ 2 - f.im.f x ^ 2|) := by
    simpa only [Real.norm_eq_abs, sq_abs, Pi.sub_apply] using
      ((fn n).im.fL2.integrable_sq.sub f.im.fL2.integrable_sq).norm
  have hi_tot : Integrable (fun x => |density (fn n) x - density f x|) := by
    refine (hi1.add hi2).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact ((fn n).re.fL2.aestronglyMeasurable.pow 2 |>.add
          ((fn n).im.fL2.aestronglyMeasurable.pow 2)).sub
        ((f.re.fL2.aestronglyMeasurable.pow 2).add
          (f.im.fL2.aestronglyMeasurable.pow 2)) |>.norm
    · simp only [Real.norm_eq_abs, abs_abs, density]
      calc |(fn n).re.f x ^ 2 + (fn n).im.f x ^ 2 - (f.re.f x ^ 2 + f.im.f x ^ 2)|
          = |((fn n).re.f x ^ 2 - f.re.f x ^ 2) + ((fn n).im.f x ^ 2 - f.im.f x ^ 2)| := by ring_nf
        _ ≤ |(fn n).re.f x ^ 2 - f.re.f x ^ 2| + |(fn n).im.f x ^ 2 - f.im.f x ^ 2| := abs_add_le _ _
  calc ∫ x, |density (fn n) x - density f x|
      ≤ ∫ x, (|(fn n).re.f x ^ 2 - f.re.f x ^ 2| + |(fn n).im.f x ^ 2 - f.im.f x ^ 2|) := by
        refine integral_mono hi_tot (hi1.add hi2) fun x => ?_
        calc |density (fn n) x - density f x|
            = |((fn n).re.f x ^ 2 - f.re.f x ^ 2) + ((fn n).im.f x ^ 2 - f.im.f x ^ 2)| := by
              unfold density; ring_nf
          _ ≤ |(fn n).re.f x ^ 2 - f.re.f x ^ 2| + |(fn n).im.f x ^ 2 - f.im.f x ^ 2| := abs_add_le _ _
    _ = (∫ x, |(fn n).re.f x ^ 2 - f.re.f x ^ 2|) + (∫ x, |(fn n).im.f x ^ 2 - f.im.f x ^ 2|) :=
        integral_add hi1 hi2

theorem flat_l2_norm_sq_lsc {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (un : ℕ → H) (u : H)
    (hw : ∀ v : H, Tendsto (fun n => inner ℝ (un n) v) atTop (𝓝 (inner ℝ u v))) :
    ∀ ε > 0, ∀ᶠ n in atTop, ‖u‖ ^ 2 - ε ≤ ‖un n‖ ^ 2 := by
  intro ε hε
  by_cases hu : ‖u‖ = 0
  · filter_upwards with n
    rw [hu, zero_pow two_ne_zero]
    linarith [sq_nonneg ‖un n‖]
  · have hlim : Tendsto (fun n => 2 * inner ℝ (un n) u - ‖u‖ ^ 2) atTop (𝓝 (‖u‖ ^ 2)) := by
      have h1 : Tendsto (fun n => 2 * inner ℝ (un n) u - ‖u‖ ^ 2) atTop (𝓝 (2 * inner ℝ u u - ‖u‖ ^ 2)) :=
        ((hw u).const_mul 2).sub_const _
      simpa [real_inner_self_eq_norm_sq, two_mul] using h1
    filter_upwards [hlim.eventually (lt_mem_nhds (by linarith : ‖u‖ ^ 2 - ε < ‖u‖ ^ 2))] with n hn
    have hsq : 0 ≤ ‖un n - u‖ ^ 2 := sq_nonneg _
    rw [norm_sub_sq_real] at hsq
    linarith

theorem flat_tendsto_of_sum_and_lsc {N : ℕ} (hN : 0 < N) (f : Fin N → ℕ → ℝ) (L : Fin N → ℝ)
    (hsum : Tendsto (fun n => ∑ i : Fin N, f i n) atTop (𝓝 (∑ i : Fin N, L i)))
    (hlsc : ∀ i ε, 0 < ε → ∀ᶠ n in atTop, L i - ε ≤ f i n) :
    ∀ i, Tendsto (fun n => f i n) atTop (𝓝 (L i)) := by
  intro i
  rw [Metric.tendsto_atTop]
  intro ε hε
  have h1 : ∀ᶠ n in atTop, (∑ j : Fin N, f j n) < (∑ j : Fin N, L j) + ε / 2 :=
    hsum.eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ n in atTop, ∀ j : Fin N, L j - ε / (2 * N) ≤ f j n :=
    eventually_all.mpr fun j => hlsc j (ε / (2 * N)) (by positivity)
  obtain ⟨M, hM⟩ := (h1.and h2).exists_forall_of_atTop
  refine ⟨M, fun n hn => ?_⟩
  obtain ⟨hup, hlow⟩ := hM n hn
  rw [Real.dist_eq, abs_lt]
  have hNi : (∑ j ∈ Finset.univ.erase i, L j) - (N - 1 : ℝ) * (ε / (2 * N)) ≤
      ∑ j ∈ Finset.univ.erase i, f j n := by
    have hle := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ.erase i) => hlow j
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pred hN] at hle
    exact hle
  have hsplit_f : ∑ j : Fin N, f j n = f i n + ∑ j ∈ Finset.univ.erase i, f j n :=
    (Finset.add_sum_erase Finset.univ (fun j => f j n) (Finset.mem_univ i)).symm
  have hsplit_L : ∑ j : Fin N, L j = L i + ∑ j ∈ Finset.univ.erase i, L j :=
    (Finset.add_sum_erase Finset.univ L (Finset.mem_univ i)).symm
  have h1le : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hNpos : (0 : ℝ) < N := by linarith
  have hrem : (N - 1 : ℝ) * (ε / (2 * N)) ≤ ε / 2 := by
    have hle1 : (N - 1 : ℝ) ≤ N := by linarith
    calc (N - 1 : ℝ) * (ε / (2 * N)) ≤ N * (ε / (2 * N)) :=
          mul_le_mul_of_nonneg_right hle1 (by positivity)
      _ = ε / 2 := by field_simp
  have hlow_i := hlow i
  have hle_low : ε / (2 * N) < ε := div_lt_self hε (by linarith)
  constructor <;> linarith

theorem flat_l2_sq_tendsto_of_weak_and_norm
    (fn : ℕ → Space → ℝ) (f : Space → ℝ)
    (hfn : ∀ n, MemLp (fn n) 2 volume) (hf : MemLp f 2 volume)
    (hweak : ∀ v : Lp ℝ 2 (volume : Measure Space),
      Tendsto (fun n => inner ℝ ((hfn n).toLp _) v) atTop (𝓝 (inner ℝ (hf.toLp _) v)))
    (hnorm : Tendsto (fun n => ‖(hfn n).toLp _‖) atTop (𝓝 ‖hf.toLp _‖)) :
    Tendsto (fun n => ∫ x, (fn n x - f x) ^ 2) atTop (𝓝 0) := by
  have hLp : Tendsto (fun n => ‖(hfn n).toLp _ - hf.toLp _‖) atTop (𝓝 0) :=
    hilbert_strong_of_weak_and_norm hweak hnorm
  have hsq : Tendsto (fun n => ‖(hfn n).toLp _ - hf.toLp _‖ ^ 2) atTop (𝓝 0) := by
    simpa using hLp.pow 2
  refine hsq.congr fun n => ?_
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub ((hfn n).toLp _) (hf.toLp _), (hfn n).coeFn_toLp, hf.coeFn_toLp]
    with x hsub h1 h2
  simp only [RCLike.inner_apply, conj_trivial, Pi.sub_apply] at hsub ⊢
  rw [hsub, h1, h2]
  ring

theorem extract_weak_L2_fin3
    (seq : ℕ → Fin 3 → Lp ℝ 2 (volume : Measure Space))
    {R : ℝ} (hR : 0 ≤ R) (hb : ∀ n i, ‖seq n i‖ ≤ R) :
    ∃ (ψ : ℕ → ℕ) (lim : Fin 3 → Lp ℝ 2 (volume : Measure Space)),
      StrictMono ψ ∧
      ∀ i v, Tendsto (fun n => inner ℝ (seq (ψ n) i) v) atTop (𝓝 (inner ℝ (lim i) v)) := by
  obtain ⟨ψ0, lim0, hψ0, hw0⟩ :=
    hilbert_bounded_seq_weak_subseq (fun n => seq n 0) hR (fun n => hb n 0)
  obtain ⟨ψ1, lim1, hψ1, hw1⟩ :=
    hilbert_bounded_seq_weak_subseq (fun n => seq (ψ0 n) 1) hR (fun n => hb (ψ0 n) 1)
  obtain ⟨ψ2, lim2, hψ2, hw2⟩ :=
    hilbert_bounded_seq_weak_subseq (fun n => seq (ψ0 (ψ1 n)) 2) hR (fun n => hb (ψ0 (ψ1 n)) 2)
  let ψ (n : ℕ) := ψ0 (ψ1 (ψ2 n))
  have hψ : StrictMono ψ := hψ0.comp (hψ1.comp hψ2)
  let lim : Fin 3 → Lp ℝ 2 (volume : Measure Space)
    | 0 => lim0
    | 1 => lim1
    | 2 => lim2
  refine ⟨ψ, lim, hψ, fun i v => ?_⟩
  fin_cases i
  · exact (hw0.2 v).comp (hψ1.comp hψ2).tendsto_atTop
  · exact (hw1.2 v).comp hψ2.tendsto_atTop
  · exact hw2.2 v

theorem flat_compactness_target (p : Parameters) : FlatCompactnessTarget p := by
  intro Q hQ e he seq hmin
  obtain ⟨φ, a, u, hφ_mono, hu_eq, hmin_u, ⟨c, hc, hc_loc⟩, ⟨K, hK⟩, htight⟩ :=
    flat_minimizing_tight_bounds p hQ he seq hmin
  have hK0 : 0 ≤ K := (integral_nonneg fun x => (shell_positive (flatToQuartic p (u 0)) x).1).trans (hK 0)
  have h_shell_int : ∀ n, Integrable (shellData (flatToQuartic p (u n))) :=
    fun n => flat_shell_integrable p (u n)
  have h_le_shell : ∀ n (g : Space → ℝ) (hg : MemLp g 2 volume),
      (∀ x, g x ^ 2 ≤ shellData (flatToQuartic p (u n)) x) →
      ‖hg.toLp g‖ ≤ Real.sqrt K := by
    intro n g hg hpt
    have hsq : ‖hg.toLp g‖ ^ 2 = ∫ x, g x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hg.coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; ring
    have hi : Integrable (fun x => g x ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs] using hg.integrable_sq
    exact Real.le_sqrt_of_sq_le (hsq.trans_le ((integral_mono hi (h_shell_int n) hpt).trans (hK n)))
  have hre_bd : ∀ n, ‖(u n).1.re.fL2.toLp _‖ ≤ Real.sqrt K := fun n =>
    h_le_shell n (u n).1.re.f (u n).1.re.fL2 fun x => by
      simp [shellData, flatToQuartic, fieldGradientSq, vacuum, density]
      have hm_nn : 0 ≤ matterGradientSq (u n).1 x :=
        Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith [sq_nonneg ((u n).1.im.f x), hm_nn]
  have him_bd : ∀ n, ‖(u n).1.im.fL2.toLp _‖ ≤ Real.sqrt K := fun n =>
    h_le_shell n (u n).1.im.f (u n).1.im.fL2 fun x => by
      simp [shellData, flatToQuartic, fieldGradientSq, vacuum, density]
      have hm_nn : 0 ≤ matterGradientSq (u n).1 x :=
        Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith [sq_nonneg ((u n).1.re.f x), hm_nn]
  have hgre_bd : ∀ n i, ‖((u n).1.re.gradL2 i).toLp _‖ ≤ Real.sqrt K := fun n i =>
    h_le_shell n ((u n).1.re.grad i) ((u n).1.re.gradL2 i) fun x => by
      simp [shellData, flatToQuartic, fieldGradientSq, vacuum]
      have h1 : (u n).1.re.grad i x ^ 2 ≤ (u n).1.re.grad i x ^ 2 + (u n).1.im.grad i x ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      have h2 : (u n).1.re.grad i x ^ 2 + (u n).1.im.grad i x ^ 2 ≤ matterGradientSq (u n).1 x :=
        Finset.single_le_sum (f := fun j : Fin 3 => (u n).1.re.grad j x ^ 2 + (u n).1.im.grad j x ^ 2)
          (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
      linarith [density_nonnegative (u n).1 x]
  have hgim_bd : ∀ n i, ‖((u n).1.im.gradL2 i).toLp _‖ ≤ Real.sqrt K := fun n i =>
    h_le_shell n ((u n).1.im.grad i) ((u n).1.im.gradL2 i) fun x => by
      simp [shellData, flatToQuartic, fieldGradientSq, vacuum]
      have h1 : (u n).1.im.grad i x ^ 2 ≤ (u n).1.re.grad i x ^ 2 + (u n).1.im.grad i x ^ 2 :=
        le_add_of_nonneg_left (sq_nonneg _)
      have h2 : (u n).1.re.grad i x ^ 2 + (u n).1.im.grad i x ^ 2 ≤ matterGradientSq (u n).1 x :=
        Finset.single_le_sum (f := fun j : Fin 3 => (u n).1.re.grad j x ^ 2 + (u n).1.im.grad j x ^ 2)
          (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
      linarith [density_nonnegative (u n).1 x]
  obtain ⟨ψ1, fReLim, hψ1, hw_re1⟩ :=
    hilbert_bounded_seq_weak_subseq (fun n => (u n).1.re.fL2.toLp _) (Real.sqrt_nonneg _) hre_bd
  obtain ⟨ψ2, fImLim, hψ2, hw_im2⟩ :=
    hilbert_bounded_seq_weak_subseq (fun n => (u (ψ1 n)).1.im.fL2.toLp _) (Real.sqrt_nonneg _)
      (fun n => him_bd (ψ1 n))
  obtain ⟨ψ3, gReLim, hψ3, hw_gre3⟩ :=
    extract_weak_L2_fin3 (fun n i => ((u (ψ1 (ψ2 n))).1.re.gradL2 i).toLp _) (Real.sqrt_nonneg _)
      (fun n i => hgre_bd (ψ1 (ψ2 n)) i)
  obtain ⟨ψ4, gImLim, hψ4, hw_gim4⟩ :=
    extract_weak_L2_fin3 (fun n i => ((u (ψ1 (ψ2 (ψ3 n)))).1.im.gradL2 i).toLp _) (Real.sqrt_nonneg _)
      (fun n i => hgim_bd (ψ1 (ψ2 (ψ3 n))) i)
  let ψ (n : ℕ) := ψ1 (ψ2 (ψ3 (ψ4 n)))
  have hψ_mono : StrictMono ψ := hψ1.comp (hψ2.comp (hψ3.comp hψ4))
  let v (n : ℕ) := u (ψ n)
  have hmin_v : MinimizingSequence (flatFunctional p Q) e v :=
    ⟨hmin_u.1, hmin_u.2.comp hψ_mono.tendsto_atTop⟩
  have hw_re : ∀ w, Tendsto (fun n => inner ℝ ((v n).1.re.fL2.toLp _) w) atTop (𝓝 (inner ℝ fReLim w)) :=
    fun w => (hw_re1.2 w).comp (hψ2.comp (hψ3.comp hψ4)).tendsto_atTop
  have hw_im : ∀ w, Tendsto (fun n => inner ℝ ((v n).1.im.fL2.toLp _) w) atTop (𝓝 (inner ℝ fImLim w)) :=
    fun w => (hw_im2.2 w).comp (hψ3.comp hψ4).tendsto_atTop
  have hw_gre : ∀ i w, Tendsto (fun n => inner ℝ (((v n).1.re.gradL2 i).toLp _) w) atTop (𝓝 (inner ℝ (gReLim i) w)) :=
    fun i w => (hw_gre3 i w).comp hψ4.tendsto_atTop
  have hw_gim : ∀ i w, Tendsto (fun n => inner ℝ (((v n).1.im.gradL2 i).toLp _) w) atTop (𝓝 (inner ℝ (gImLim i) w)) :=
    hw_gim4
  have hre_strong : Tendsto (fun n => ∫ x, ((v n).1.re.f x - fReLim x) ^ 2) atTop (𝓝 0) :=
    h1_tight_weak_implies_strong_L2 (fun n => (v n).1.re.f) (fun n => (v n).1.re.grad) fReLim
      (fun n => (v n).1.re.fL2) (fun n i => (v n).1.re.gradL2 i) (Lp.memLp fReLim)
      (fun n => (v n).1.re.weak)
      ⟨K, fun n => by
        have hsq : ∫ x, (v n).1.re.f x ^ 2 ≤ ∫ x, shellData (flatToQuartic p (v n)) x :=
          integral_mono
            (by simpa [Real.norm_eq_abs, sq_abs] using (v n).1.re.fL2.integrable_sq)
            (h_shell_int (ψ n)) fun x => by
              simp [shellData, flatToQuartic, fieldGradientSq, vacuum, density]
              have hm_nn : 0 ≤ matterGradientSq (v n).1 x :=
                Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
              linarith [sq_nonneg ((v n).1.im.f x), hm_nn]
        exact hsq.trans (hK (ψ n))⟩
      ⟨K, fun n i => by
        have hsq : ∫ x, (v n).1.re.grad i x ^ 2 ≤ ∫ x, shellData (flatToQuartic p (v n)) x :=
          integral_mono
            (by simpa [Real.norm_eq_abs, sq_abs] using ((v n).1.re.gradL2 i).integrable_sq)
            (h_shell_int (ψ n)) fun x => by
              simp [shellData, flatToQuartic, fieldGradientSq, vacuum]
              have h1 : (v n).1.re.grad i x ^ 2 ≤ (v n).1.re.grad i x ^ 2 + (v n).1.im.grad i x ^ 2 :=
                le_add_of_nonneg_right (sq_nonneg _)
              have h2 : (v n).1.re.grad i x ^ 2 + (v n).1.im.grad i x ^ 2 ≤ matterGradientSq (v n).1 x :=
                Finset.single_le_sum (f := fun j : Fin 3 => (v n).1.re.grad j x ^ 2 + (v n).1.im.grad j x ^ 2)
                  (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
              linarith [density_nonnegative (v n).1 x]
        exact hsq.trans (hK (ψ n))⟩
      (fun ε hε => by
        obtain ⟨R, hR, hR'⟩ := htight ε hε
        refine ⟨R, hR, fun n => ?_⟩
        have hle : ∫ x in (EuBall 0 R)ᶜ, (v n).1.re.f x ^ 2 ≤
            ∫ x in (EuBall 0 R)ᶜ, shellData (flatToQuartic p (v n)) x :=
          setIntegral_mono_on
            (by simpa [Real.norm_eq_abs, sq_abs] using (v n).1.re.fL2.integrable_sq.integrableOn)
            (h_shell_int (ψ n)).integrableOn (measurableSet_EuBall _ _).compl fun x _ => by
              simp [shellData, flatToQuartic, fieldGradientSq, vacuum, density]
              have hm_nn : 0 ≤ matterGradientSq (v n).1 x :=
                Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
              linarith [sq_nonneg ((v n).1.im.f x), hm_nn]
        exact hle.trans_lt (hR' (ψ n)))
      (fun w => by simpa [Lp.toLp_coeFn] using hw_re w)
  have him_strong : Tendsto (fun n => ∫ x, ((v n).1.im.f x - fImLim x) ^ 2) atTop (𝓝 0) :=
    h1_tight_weak_implies_strong_L2 (fun n => (v n).1.im.f) (fun n => (v n).1.im.grad) fImLim
      (fun n => (v n).1.im.fL2) (fun n i => (v n).1.im.gradL2 i) (Lp.memLp fImLim)
      (fun n => (v n).1.im.weak)
      ⟨K, fun n => by
        have hsq : ∫ x, (v n).1.im.f x ^ 2 ≤ ∫ x, shellData (flatToQuartic p (v n)) x :=
          integral_mono
            (by simpa [Real.norm_eq_abs, sq_abs] using (v n).1.im.fL2.integrable_sq)
            (h_shell_int (ψ n)) fun x => by
              simp [shellData, flatToQuartic, fieldGradientSq, vacuum, density]
              have hm_nn : 0 ≤ matterGradientSq (v n).1 x :=
                Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
              linarith [sq_nonneg ((v n).1.re.f x), hm_nn]
        exact hsq.trans (hK (ψ n))⟩
      ⟨K, fun n i => by
        have hsq : ∫ x, (v n).1.im.grad i x ^ 2 ≤ ∫ x, shellData (flatToQuartic p (v n)) x :=
          integral_mono
            (by simpa [Real.norm_eq_abs, sq_abs] using ((v n).1.im.gradL2 i).integrable_sq)
            (h_shell_int (ψ n)) fun x => by
              simp [shellData, flatToQuartic, fieldGradientSq, vacuum]
              have h1 : (v n).1.im.grad i x ^ 2 ≤ (v n).1.re.grad i x ^ 2 + (v n).1.im.grad i x ^ 2 :=
                le_add_of_nonneg_left (sq_nonneg _)
              have h2 : (v n).1.re.grad i x ^ 2 + (v n).1.im.grad i x ^ 2 ≤ matterGradientSq (v n).1 x :=
                Finset.single_le_sum (f := fun j : Fin 3 => (v n).1.re.grad j x ^ 2 + (v n).1.im.grad j x ^ 2)
                  (fun j _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i)
              linarith [density_nonnegative (v n).1 x]
        exact hsq.trans (hK (ψ n))⟩
      (fun ε hε => by
        obtain ⟨R, hR, hR'⟩ := htight ε hε
        refine ⟨R, hR, fun n => ?_⟩
        have hle : ∫ x in (EuBall 0 R)ᶜ, (v n).1.im.f x ^ 2 ≤
            ∫ x in (EuBall 0 R)ᶜ, shellData (flatToQuartic p (v n)) x :=
          setIntegral_mono_on
            (by simpa [Real.norm_eq_abs, sq_abs] using (v n).1.im.fL2.integrable_sq.integrableOn)
            (h_shell_int (ψ n)).integrableOn (measurableSet_EuBall _ _).compl fun x _ => by
              simp [shellData, flatToQuartic, fieldGradientSq, vacuum, density]
              have hm_nn : 0 ≤ matterGradientSq (v n).1 x :=
                Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
              linarith [sq_nonneg ((v n).1.re.f x), hm_nn]
        exact hle.trans_lt (hR' (ψ n)))
      (fun w => by simpa [Lp.toLp_coeFn] using hw_im w)
  have hw_re_grad : WeakGradient fReLim (fun i x => gReLim i x) :=
    weakGradient_of_weak_L2_limit (fun n => (v n).1.re.f) (fun n => (v n).1.re.grad)
      fReLim (fun i x => gReLim i x)
      (fun n => (v n).1.re.fL2) (fun n i => (v n).1.re.gradL2 i)
      (Lp.memLp fReLim) (fun i => Lp.memLp (gReLim i))
      (fun w => by simpa [Lp.toLp_coeFn] using hw_re w)
      (fun i w => by simpa [Lp.toLp_coeFn] using hw_gre i w)
      (fun n => (v n).1.re.weak)
  have hw_im_grad : WeakGradient fImLim (fun i x => gImLim i x) :=
    weakGradient_of_weak_L2_limit (fun n => (v n).1.im.f) (fun n => (v n).1.im.grad)
      fImLim (fun i x => gImLim i x)
      (fun n => (v n).1.im.fL2) (fun n i => (v n).1.im.gradL2 i)
      (Lp.memLp fImLim) (fun i => Lp.memLp (gImLim i))
      (fun w => by simpa [Lp.toLp_coeFn] using hw_im w)
      (fun i w => by simpa [Lp.toLp_coeFn] using hw_gim i w)
      (fun n => (v n).1.im.weak)
  let fLim : MatterProfile :=
    ⟨⟨fReLim, fun i x => gReLim i x, Lp.memLp fReLim, fun i => Lp.memLp (gReLim i), hw_re_grad⟩,
     ⟨fImLim, fun i x => gImLim i x, Lp.memLp fImLim, fun i => Lp.memLp (gImLim i), hw_im_grad⟩⟩
  have hdens_L1 : Tendsto (fun n => ∫ x, |density (v n).1 x - density fLim x|) atTop (𝓝 0) :=
    flat_density_L1_tendsto_of_L2 (fun n => (v n).1) fLim hre_strong him_strong
  have hdens_lim_int : Integrable (density fLim) :=
    Integrable.add
      (by simpa [Real.norm_eq_abs, sq_abs] using fLim.re.fL2.integrable_sq)
      (by simpa [Real.norm_eq_abs, sq_abs] using fLim.im.fL2.integrable_sq)
  have hgrad_lim_int : Integrable (matterGradientSq fLim) :=
    integrable_finsetSum Finset.univ fun i _ =>
      Integrable.add
        (by simpa [Real.norm_eq_abs, sq_abs] using (fLim.re.gradL2 i).integrable_sq)
        (by simpa [Real.norm_eq_abs, sq_abs] using (fLim.im.gradL2 i).integrable_sq)
  have hpot_lim_int : Integrable (fun x => potential p (density fLim x)) := by
    refine hdens_lim_int.const_mul (p.m ^ 2) |>.mono' ?_ (Eventually.of_forall fun x => ?_)
    · have hmeas_pot : Measurable (potential p) := by
        unfold potential SSZPaper.saturatingPotential
        exact (measurable_const.mul measurable_id).add
          (measurable_const.mul (Real.measurable_log.comp
            (measurable_const.add (measurable_const.mul measurable_id))))
      exact (hmeas_pot.comp_aemeasurable hdens_lim_int.1.aemeasurable).aestronglyMeasurable
    · have hd0 : 0 ≤ density fLim x := density_nonnegative fLim x
      unfold potential SSZPaper.saturatingPotential
      have hlog0 : 0 ≤ Real.log (1 + p.b * density fLim x) :=
        Real.log_nonneg (by have := p.bPos; nlinarith)
      have hlog1 : Real.log (1 + p.b * density fLim x) ≤ p.b * density fLim x := by
        have h := Real.log_le_sub_one_of_pos (by have := p.bPos; positivity : 0 < 1 + p.b * density fLim x)
        linarith
      have hlam_pos : 0 ≤ p.lam / p.b := div_nonneg p.lamPos.le p.bPos.le
      have hmst : 0 ≤ p.m ^ 2 - p.lam := by rw [← mstar_square]; positivity
      have hnn : 0 ≤ (p.m ^ 2 - p.lam) * density fLim x + p.lam / p.b * Real.log (1 + p.b * density fLim x) := by
        nlinarith
      rw [Real.norm_of_nonneg hnn]
      have hmul : p.lam / p.b * Real.log (1 + p.b * density fLim x) ≤ p.lam * density fLim x := by
        have hbne : p.b ≠ 0 := p.bPos.ne'
        calc p.lam / p.b * Real.log (1 + p.b * density fLim x)
            ≤ p.lam / p.b * (p.b * density fLim x) := mul_le_mul_of_nonneg_left hlog1 hlam_pos
          _ = p.lam * density fLim x := by field_simp
      linarith
  have hN_tend : Tendsto (fun n => normSq (v n).1) atTop (𝓝 (normSq fLim)) := by
    have h0 : Tendsto (fun n => |normSq (v n).1 - normSq fLim|) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdens_L1
        (fun _ => abs_nonneg _) (fun n => ?_)
      have hdens_n : Integrable (density (v n).1) :=
        Integrable.add
          (by simpa [Real.norm_eq_abs, sq_abs] using (v n).1.re.fL2.integrable_sq)
          (by simpa [Real.norm_eq_abs, sq_abs] using (v n).1.im.fL2.integrable_sq)
      unfold normSq
      rw [← integral_sub hdens_n hdens_lim_int]
      exact abs_integral_le_integral_abs
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h0)
  have hN_pos : 0 < normSq fLim := by
    have hloc_tend : Tendsto (fun n => ∫ x in EuBall 0 2, density (v n).1 x) atTop
        (𝓝 (∫ x in EuBall 0 2, density fLim x)) := by
      have h0 : Tendsto (fun n => |(∫ x in EuBall 0 2, density (v n).1 x) -
          (∫ x in EuBall 0 2, density fLim x)|) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdens_L1
          (fun _ => abs_nonneg _) (fun n => ?_)
        have hdens_n : Integrable (density (v n).1) :=
          Integrable.add
            (by simpa [Real.norm_eq_abs, sq_abs] using (v n).1.re.fL2.integrable_sq)
            (by simpa [Real.norm_eq_abs, sq_abs] using (v n).1.im.fL2.integrable_sq)
        rw [← integral_sub hdens_n.integrableOn hdens_lim_int.integrableOn]
        calc |∫ x in EuBall 0 2, (density (v n).1 x - density fLim x)|
            ≤ ∫ x in EuBall 0 2, |density (v n).1 x - density fLim x| := abs_integral_le_integral_abs
          _ ≤ ∫ x, |density (v n).1 x - density fLim x| :=
              setIntegral_le_integral (hdens_n.sub hdens_lim_int).norm
                (Eventually.of_forall fun _ => abs_nonneg _)
      exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h0)
    have hge : c ≤ ∫ x in EuBall 0 2, density fLim x :=
      ge_of_tendsto hloc_tend (Eventually.of_forall fun n => hc_loc (ψ n))
    have hle : ∫ x in EuBall 0 2, density fLim x ≤ normSq fLim := by
      unfold normSq
      exact setIntegral_le_integral hdens_lim_int (Eventually.of_forall fun x => density_nonnegative fLim x)
    linarith
  let uLim : FlatDomain p := ⟨fLim, hN_pos, hdens_lim_int, hgrad_lim_int, hpot_lim_int⟩
  have hV_tend : Tendsto (fun n => matterV p (v n).1) atTop (𝓝 (matterV p fLim)) := by
    let Lip := |p.m ^ 2 - p.lam| + p.lam
    have hLip_nn : 0 ≤ Lip := add_nonneg (abs_nonneg _) p.lamPos.le
    have h0 : Tendsto (fun n => |matterV p (v n).1 - matterV p fLim|) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hdens_L1.const_mul Lip) (fun _ => abs_nonneg _) (fun n => ?_)
      unfold matterV
      rw [← integral_sub (v n).2.2.2.2 hpot_lim_int]
      refine abs_integral_le_integral_abs.trans ?_
      have hdens_n : Integrable (density (v n).1) :=
        Integrable.add
          (by simpa [Real.norm_eq_abs, sq_abs] using (v n).1.re.fL2.integrable_sq)
          (by simpa [Real.norm_eq_abs, sq_abs] using (v n).1.im.fL2.integrable_sq)
      rw [← integral_const_mul]
      exact integral_mono ((v n).2.2.2.2.sub hpot_lim_int).norm
        ((hdens_n.sub hdens_lim_int).norm.const_mul Lip)
        fun x => flat_potential_lipschitz p (density_nonnegative _ x) (density_nonnegative _ x)
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h0)
  have hQ_tend : Tendsto (fun n => Q ^ 2 / (4 * normSq (v n).1)) atTop (𝓝 (Q ^ 2 / (4 * normSq fLim))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.mul hN_tend) (by positivity)
  have hre_g_lsc : ∀ i ε, 0 < ε → ∀ᶠ n in atTop,
      ‖(fLim.re.gradL2 i).toLp _‖ ^ 2 - ε ≤ ‖((v n).1.re.gradL2 i).toLp _‖ ^ 2 := fun i =>
    flat_l2_norm_sq_lsc (fun n => ((v n).1.re.gradL2 i).toLp _) ((fLim.re.gradL2 i).toLp _)
      (fun w => by simpa [fLim, Lp.toLp_coeFn] using hw_gre i w)
  have him_g_lsc : ∀ i ε, 0 < ε → ∀ᶠ n in atTop,
      ‖(fLim.im.gradL2 i).toLp _‖ ^ 2 - ε ≤ ‖((v n).1.im.gradL2 i).toLp _‖ ^ 2 := fun i =>
    flat_l2_norm_sq_lsc (fun n => ((v n).1.im.gradL2 i).toLp _) ((fLim.im.gradL2 i).toLp _)
      (fun w => by simpa [fLim, Lp.toLp_coeFn] using hw_gim i w)
  have hT_eq : ∀ f0 : MatterProfile, matterT f0 =
      ∑ i : Fin 3, (‖(f0.re.gradL2 i).toLp _‖ ^ 2 + ‖(f0.im.gradL2 i).toLp _‖ ^ 2) := by
    intro f0
    unfold matterT matterGradientSq
    have hint_i : ∀ i : Fin 3, Integrable (fun x => f0.re.grad i x ^ 2 + f0.im.grad i x ^ 2) := fun i =>
      Integrable.add
        (by simpa [Real.norm_eq_abs, sq_abs] using (f0.re.gradL2 i).integrable_sq)
        (by simpa [Real.norm_eq_abs, sq_abs] using (f0.im.gradL2 i).integrable_sq)
    rw [integral_finsetSum Finset.univ (fun i _ => hint_i i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_add
      (by simpa [Real.norm_eq_abs, sq_abs] using (f0.re.gradL2 i).integrable_sq)
      (by simpa [Real.norm_eq_abs, sq_abs] using (f0.im.gradL2 i).integrable_sq)]
    congr 1
    · rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(f0.re.gradL2 i).coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; ring
    · rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(f0.im.gradL2 i).coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; ring
  have hT_lsc : ∀ ε > 0, ∀ᶠ n in atTop, matterT fLim - ε ≤ matterT (v n).1 := by
    intro ε hε
    have hre_ev : ∀ᶠ n in atTop, ∀ i : Fin 3,
        ‖(fLim.re.gradL2 i).toLp _‖ ^ 2 - ε / 6 ≤ ‖((v n).1.re.gradL2 i).toLp _‖ ^ 2 :=
      eventually_all.mpr fun i => hre_g_lsc i (ε / 6) (by positivity)
    have him_ev : ∀ᶠ n in atTop, ∀ i : Fin 3,
        ‖(fLim.im.gradL2 i).toLp _‖ ^ 2 - ε / 6 ≤ ‖((v n).1.im.gradL2 i).toLp _‖ ^ 2 :=
      eventually_all.mpr fun i => him_g_lsc i (ε / 6) (by positivity)
    filter_upwards [hre_ev, him_ev] with n hre_n him_n
    rw [hT_eq fLim, hT_eq (v n).1]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => add_le_add (hre_n i) (him_n i)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
    simp only [Finset.sum_add_distrib]
    linarith
  have hE_le : flatFunctional p Q uLim ≤ e := by
    by_contra hlt
    rw [not_le] at hlt
    set δ := flatFunctional p Q uLim - e
    have hδ : 0 < δ := sub_pos.mpr hlt
    have h1 := hT_lsc (δ / 4) (by positivity)
    have h2 := hQ_tend.eventually (lt_mem_nhds (by linarith : Q ^ 2 / (4 * normSq fLim) - δ / 4 < Q ^ 2 / (4 * normSq fLim)))
    have h3 := hV_tend.eventually (lt_mem_nhds (by linarith : matterV p fLim - δ / 4 < matterV p fLim))
    have h4 := hmin_v.2.eventually (gt_mem_nhds (by linarith : e < e + δ / 4))
    obtain ⟨n, hn1, hn2, hn3, hn4⟩ := (h1.and (h2.and (h3.and h4))).exists
    change Q ^ 2 / (4 * normSq (v n).1) + matterT (v n).1 + matterV p (v n).1 < e + δ / 4 at hn4
    have hE_uLim : flatFunctional p Q uLim = Q ^ 2 / (4 * normSq fLim) + matterT fLim + matterV p fLim := rfl
    linarith
  have hE_eq : flatFunctional p Q uLim = e := le_antisymm hE_le (hmin_v.1.1 uLim)
  have hglobal : SSZPaper.GlobalMinimum (flatFunctional p Q) uLim := by
    intro w; rw [hE_eq]; exact hmin_v.1.1 w
  have hT_tend : Tendsto (fun n => matterT (v n).1) atTop (𝓝 (matterT fLim)) := by
    have hE_diff : Tendsto (fun n => flatFunctional p Q (v n) -
        (Q ^ 2 / (4 * normSq (v n).1) + matterV p (v n).1)) atTop
        (𝓝 (e - (Q ^ 2 / (4 * normSq fLim) + matterV p fLim))) :=
      hmin_v.2.sub (hQ_tend.add hV_tend)
    refine hE_diff.congr' (Eventually.of_forall fun n => ?_) |>.trans_eq ?_
    · change Q ^ 2 / (4 * normSq (v n).1) + matterT (v n).1 + matterV p (v n).1 -
          (Q ^ 2 / (4 * normSq (v n).1) + matterV p (v n).1) = matterT (v n).1
      ring
    · rw [← hE_eq]
      congr 1
      change Q ^ 2 / (4 * normSq fLim) + matterT fLim + matterV p fLim -
          (Q ^ 2 / (4 * normSq fLim) + matterV p fLim) = matterT fLim
      ring
  have hre_g_sq : ∀ i : Fin 3,
      Tendsto (fun n => ‖((v n).1.re.gradL2 i).toLp _‖ ^ 2) atTop (𝓝 (‖(fLim.re.gradL2 i).toLp _‖ ^ 2)) := by
    have h2 := flat_tendsto_of_sum_and_lsc (by norm_num : 0 < 2)
      (fun k n => match k with
        | 0 => ∑ i : Fin 3, ‖((v n).1.re.gradL2 i).toLp _‖ ^ 2
        | 1 => ∑ i : Fin 3, ‖((v n).1.im.gradL2 i).toLp _‖ ^ 2)
      (fun k => match k with
        | 0 => ∑ i : Fin 3, ‖(fLim.re.gradL2 i).toLp _‖ ^ 2
        | 1 => ∑ i : Fin 3, ‖(fLim.im.gradL2 i).toLp _‖ ^ 2)
      (by
        refine hT_tend.congr' (Eventually.of_forall fun n => ?_) |>.trans_eq ?_
        · rw [hT_eq (v n).1]; simp [Finset.sum_add_distrib]
        · rw [hT_eq fLim]; simp [Finset.sum_add_distrib])
      (fun k ε hε => by
        fin_cases k
        · have ha := eventually_all.mpr fun i => hre_g_lsc i (ε / 3) (by positivity)
          filter_upwards [ha] with n hn
          have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hn i
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_ofNat] at hsum
          linarith
        · have ha := eventually_all.mpr fun i => him_g_lsc i (ε / 3) (by positivity)
          filter_upwards [ha] with n hn
          have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hn i
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_ofNat] at hsum
          linarith)
    exact flat_tendsto_of_sum_and_lsc (by norm_num : 0 < 3)
      (fun i n => ‖((v n).1.re.gradL2 i).toLp _‖ ^ 2)
      (fun i => ‖(fLim.re.gradL2 i).toLp _‖ ^ 2) (h2 0) hre_g_lsc
  have him_g_sq : ∀ i : Fin 3,
      Tendsto (fun n => ‖((v n).1.im.gradL2 i).toLp _‖ ^ 2) atTop (𝓝 (‖(fLim.im.gradL2 i).toLp _‖ ^ 2)) := by
    have h2 := flat_tendsto_of_sum_and_lsc (by norm_num : 0 < 2)
      (fun k n => match k with
        | 0 => ∑ i : Fin 3, ‖((v n).1.re.gradL2 i).toLp _‖ ^ 2
        | 1 => ∑ i : Fin 3, ‖((v n).1.im.gradL2 i).toLp _‖ ^ 2)
      (fun k => match k with
        | 0 => ∑ i : Fin 3, ‖(fLim.re.gradL2 i).toLp _‖ ^ 2
        | 1 => ∑ i : Fin 3, ‖(fLim.im.gradL2 i).toLp _‖ ^ 2)
      (by
        refine hT_tend.congr' (Eventually.of_forall fun n => ?_) |>.trans_eq ?_
        · rw [hT_eq (v n).1]; simp [Finset.sum_add_distrib]
        · rw [hT_eq fLim]; simp [Finset.sum_add_distrib])
      (fun k ε hε => by
        fin_cases k
        · have ha := eventually_all.mpr fun i => hre_g_lsc i (ε / 3) (by positivity)
          filter_upwards [ha] with n hn
          have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hn i
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_ofNat] at hsum
          linarith
        · have ha := eventually_all.mpr fun i => him_g_lsc i (ε / 3) (by positivity)
          filter_upwards [ha] with n hn
          have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hn i
          simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, Nat.cast_ofNat] at hsum
          linarith)
    exact flat_tendsto_of_sum_and_lsc (by norm_num : 0 < 3)
      (fun i n => ‖((v n).1.im.gradL2 i).toLp _‖ ^ 2)
      (fun i => ‖(fLim.im.gradL2 i).toLp _‖ ^ 2) (h2 1) him_g_lsc
  have hre_g_strong : ∀ i : Fin 3,
      Tendsto (fun n => ∫ x, ((v n).1.re.grad i x - fLim.re.grad i x) ^ 2) atTop (𝓝 0) := fun i =>
    flat_l2_sq_tendsto_of_weak_and_norm (fun n => (v n).1.re.grad i) (fLim.re.grad i)
      (fun n => (v n).1.re.gradL2 i) (fLim.re.gradL2 i)
      (fun w => by simpa [fLim, Lp.toLp_coeFn] using hw_gre i w)
      (by simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto _).comp (hre_g_sq i))
  have him_g_strong : ∀ i : Fin 3,
      Tendsto (fun n => ∫ x, ((v n).1.im.grad i x - fLim.im.grad i x) ^ 2) atTop (𝓝 0) := fun i =>
    flat_l2_sq_tendsto_of_weak_and_norm (fun n => (v n).1.im.grad i) (fLim.im.grad i)
      (fun n => (v n).1.im.gradL2 i) (fLim.im.gradL2 i)
      (fun w => by simpa [fLim, Lp.toLp_coeFn] using hw_gim i w)
      (by simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto _).comp (him_g_sq i))
  have hmatter_tend : Tendsto (fun n => matterDistanceSq (v n).1 fLim 0) atTop (𝓝 0) := by
    have heq : ∀ n, matterDistanceSq (v n).1 fLim 0 =
        (∫ x, ((v n).1.re.f x - fLim.re.f x) ^ 2) +
        (∫ x, ((v n).1.im.f x - fLim.im.f x) ^ 2) +
        ∑ i : Fin 3, ((∫ x, ((v n).1.re.grad i x - fLim.re.grad i x) ^ 2) +
          (∫ x, ((v n).1.im.grad i x - fLim.im.grad i x) ^ 2)) := by
      intro n; unfold matterDistanceSq; simp only [add_zero]
      have h1 : ∫ x, (((v n).1.re.f x - fLim.re.f x) ^ 2 + ((v n).1.im.f x - fLim.im.f x) ^ 2) =
          (∫ x, ((v n).1.re.f x - fLim.re.f x) ^ 2) + (∫ x, ((v n).1.im.f x - fLim.im.f x) ^ 2) :=
        integral_add
          (by simpa [Real.norm_eq_abs, sq_abs] using ((v n).1.re.fL2.sub fLim.re.fL2).integrable_sq)
          (by simpa [Real.norm_eq_abs, sq_abs] using ((v n).1.im.fL2.sub fLim.im.fL2).integrable_sq)
      have h2 : ∫ x, ∑ i : Fin 3, (((v n).1.re.grad i x - fLim.re.grad i x) ^ 2 +
            ((v n).1.im.grad i x - fLim.im.grad i x) ^ 2) =
          ∑ i : Fin 3, ((∫ x, ((v n).1.re.grad i x - fLim.re.grad i x) ^ 2) +
            (∫ x, ((v n).1.im.grad i x - fLim.im.grad i x) ^ 2)) := by
        trans ∑ i : Fin 3, ∫ x, (((v n).1.re.grad i x - fLim.re.grad i x) ^ 2 +
            ((v n).1.im.grad i x - fLim.im.grad i x) ^ 2)
        · exact integral_finsetSum Finset.univ fun i _ =>
            Integrable.add
              (by simpa [Real.norm_eq_abs, sq_abs] using ((v n).1.re.gradL2 i |>.sub (fLim.re.gradL2 i)).integrable_sq)
              (by simpa [Real.norm_eq_abs, sq_abs] using ((v n).1.im.gradL2 i |>.sub (fLim.im.gradL2 i)).integrable_sq)
        · refine Finset.sum_congr rfl fun i _ => integral_add
            (by simpa [Real.norm_eq_abs, sq_abs] using ((v n).1.re.gradL2 i |>.sub (fLim.re.gradL2 i)).integrable_sq)
            (by simpa [Real.norm_eq_abs, sq_abs] using ((v n).1.im.gradL2 i |>.sub (fLim.im.gradL2 i)).integrable_sq)
      rw [h1, h2]
    simp_rw [heq]
    have hsum : Tendsto (fun n => ∑ i : Fin 3, ((∫ x, ((v n).1.re.grad i x - fLim.re.grad i x) ^ 2) +
        (∫ x, ((v n).1.im.grad i x - fLim.im.grad i x) ^ 2))) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun i _ => (hre_g_strong i).add (him_g_strong i)
    simpa using (hre_strong.add him_strong).add hsum
  refine ⟨uLim, fun n => φ (ψ n), fun n => a (ψ n), hφ_mono.comp hψ_mono, hglobal, ?_⟩
  refine hmatter_tend.congr fun n => ?_
  have hvn : v n = shiftFlat p (seq (φ (ψ n))) (a (ψ n)) := hu_eq (ψ n)
  change matterDistanceSq (v n).1 fLim 0 =
    matterDistanceSq (seq (φ (ψ n))).1 fLim (a (ψ n))
  rw [hvn]
  simp only [matterDistanceSq, shiftFlat, shiftMatter, shiftReal, add_zero]

end

end SSZ.M1
