import ElemFourierDecay
import Mathlib.Analysis.Fourier.Inversion

/-!
# ElemFourierInversion — Punktweise Fourier-Inversion, Vaughan-Reduktion & `M_H²`-Darstellung

Dieses Modul verbindet `ElemFourierRegularization.lean`, `ElemFourierDecay.lean` und
die exakte endliche Vaughan-Identität für den elementaren Zweifenster-Kern `elemW`
(`A = 6/5, B = 3/2, C = 15/8`) vollständig ohne `sorry` und ausschließlich mit
Standardaxiomen `[propext, Classical.choice, Quot.sound]`:

1. **Stetigkeit von `elemKReg betaBump δ` (`elemKReg_betaBump_continuous`):**
   Über die stetige Fortsetzung `betaBumpExt` (`betaBump(0) = betaBump(1) = 0`),
   die lineare Substitution `u = v + δ * r` und dominierte Konvergenz mit `|k_*| ∈ L¹(ℝ)`.
2. **Konventionsbrücke zu Mathlibs `𝓕` / `𝓕⁻` (`real_fourier_eq_fourierElem`):**
   `𝓕 (fun v => (f v : ℂ)) w = fourierElem f (2 * π * w)`.
3. **Punktweise Fourier-Inversion bei festem `δ > 0` (`elemKReg_betaBump_fourier_inversion`):**
   `(elemKReg betaBump δ v : ℂ) = (1 / (2π)) * ∫ t, fourierElem (elemKReg betaBump δ) t * e^{i t v} dt`
   für alle `δ > 0` und alle `v : ℝ` (aus `Continuous.fourierInv_fourier_eq`).
4. **Exakte endliche Vaughan-Reduktion für `elemT X` (`elemT_eq_vaughan_sum`):**
   Für alle `X ≥ 2` und `H = ⌊√(eC * X)⌋` (ohne Restglied!):
   `elemT X = -(1 / √X) * ∑_{a,b ∈ [1, H]} (μ(a)μ(b) / √(ab)) * k_*(log(ab / X))`.
5. **Regularisierte Vaughan–Fourier-Faktorisierung (`elemTReg_eq_fourier_moebiusSq`):**
   Mit `M_H(t) = ∑_{a=1}^H μ(a) a^{-1/2 + i t}` gilt für alle `δ > 0` und `X ≥ 2`:
   `(elemTReg δ X : ℂ) = -(1 / (2π √X)) * ∫ t, k̂_δ(t) * e^{-i t log X} * M_H(t)² dt`,
   woraus unmittelbar die Betragsschranke `norm_elemTReg_le_fourier_moebiusSq` folgt.
6. **Gültiger einseitiger Grenzübergang bei festem `X ≥ 2` (`elemTReg_tendsto_elemT`):**
   `elemTReg δ X → elemT X` für `δ ↓ 0` bei jedem **festen** `X ≥ 2`.

**Ehrlicher Forschungsstatus:** Der Grenzübergang `δ ↓ 0` wird ausdrücklich bei **festem**
`X ≥ 2` geführt und **nicht** mit `X → ∞` (bzw. `H → ∞`) vertauscht. Eine gleichmäßige
arithmetische Abschätzung `∫ |k̂_δ(t)| · |M_H(t)|² dt ≪ X^ε`, der unbedingte Producer
`T_*(X) ≥ -C_ε X^{-1/2+ε}` und `RiemannHypothesis` bleiben weiterhin **offen**.
-/

set_option autoImplicit false
open MeasureTheory Filter Set Real Complex ArithmeticFunction
open scoped BigOperators Topology FourierTransform

namespace RH.A11.FourierInv

open RH.A11.Elem RH.A11.Dirichlet RH.A11.VaughanElem RH.A11.FourierReg RH.A11.FourierDecay

noncomputable section

/-- Durch null auf `ℝ` fortgesetztes `C²`-Profil `betaBump`. -/
def betaBumpExt (r : ℝ) : ℝ :=
  if r ∈ Ioo (0 : ℝ) 1 then betaBump r else 0

theorem betaBumpExt_continuous : Continuous betaBumpExt := by
  have hb := betaBump_boundary_zero
  have heq : betaBumpExt = fun r : ℝ =>
      if r ≤ 0 then (0 : ℝ) else if r ≤ 1 then betaBump r else 0 := by
    funext r
    unfold betaBumpExt
    by_cases h0 : r ≤ 0
    · have hnot : r ∉ Ioo (0 : ℝ) 1 := fun h => not_lt_of_ge h0 h.1
      simp [h0, hnot]
    · push Not at h0
      by_cases h1 : r < 1
      · have hmem : r ∈ Ioo (0 : ℝ) 1 := ⟨h0, h1⟩
        simp [not_le_of_gt h0, h1.le, hmem]
      · push Not at h1
        have hnot : r ∉ Ioo (0 : ℝ) 1 := fun h => not_lt_of_ge h1 h.2
        by_cases he : r = 1
        · subst he; simp [hb.2.1]
        · have hgt : 1 < r := lt_of_le_of_ne h1 (Ne.symm he)
          simp [not_le_of_gt h0, not_le_of_gt hgt, hnot]
  rw [heq]
  refine Continuous.if_le continuous_const ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (by unfold betaBump; fun_prop) continuous_const
      continuous_id continuous_const ?_
    intro r hr
    subst hr
    exact hb.2.1
  · intro r hr
    subst hr
    simp [hb.1]

theorem abs_betaBumpExt_le (r : ℝ) : |betaBumpExt r| ≤ 140 := by
  unfold betaBumpExt
  split_ifs with h
  · rw [abs_of_nonneg (betaBump_nonneg h)]
    unfold betaBump
    have hr0 : 0 ≤ r := h.1.le
    have hr1 : r ≤ 1 := h.2.le
    have h1 : r ^ 3 ≤ 1 := pow_le_one₀ hr0 hr1
    have h2 : (1 - r) ^ 3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have hprod : r ^ 3 * (1 - r) ^ 3 ≤ 1 := by
      have := mul_le_mul h1 h2 (by positivity) zero_le_one
      linarith
    linarith
  · norm_num

/-- **Stetigkeit von `elemKReg betaBump δ` auf ganz `ℝ` für jedes `δ > 0`.** -/
theorem elemKReg_betaBump_continuous {δ : ℝ} (hδ : 0 < δ) :
    Continuous (elemKReg betaBump δ) := by
  have hrew : elemKReg betaBump δ = fun v : ℝ =>
      δ⁻¹ * ∫ u : ℝ, betaBumpExt ((u - v) / δ) * elemKLog u := by
    funext v
    unfold elemKReg
    have h1 : ∫ r in Ioo (0 : ℝ) 1, betaBump r * elemKLog (v + δ * r) =
        ∫ r : ℝ, betaBumpExt r * elemKLog (v + δ * r) := by
      rw [← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      unfold betaBumpExt
      by_cases hr : r ∈ Ioo (0 : ℝ) 1 <;> simp [hr]
    rw [h1]
    have hshift : (∫ r : ℝ, betaBumpExt r * elemKLog (v + δ * r)) =
        ∫ r : ℝ, betaBumpExt ((δ * r) / δ) * elemKLog (v + δ * r) := by
      refine integral_congr_ae (Eventually.of_forall fun r => ?_)
      simp [mul_div_cancel_left₀ _ hδ.ne']
    rw [hshift]
    have hscale := Measure.integral_comp_mul_left
      (fun w : ℝ => betaBumpExt (w / δ) * elemKLog (v + w)) δ
    rw [abs_of_pos (inv_pos.mpr hδ), smul_eq_mul] at hscale
    rw [hscale]
    congr 1
    have htrans := MeasureTheory.integral_add_left_eq_self (μ := volume)
      (fun u : ℝ => betaBumpExt ((u - v) / δ) * elemKLog u) v
    have hsub : (fun w : ℝ => betaBumpExt ((v + w - v) / δ) * elemKLog (v + w)) =
        fun w : ℝ => betaBumpExt (w / δ) * elemKLog (v + w) := by
      funext w; congr 2; ring
    rw [hsub] at htrans
    exact htrans
  rw [hrew]
  refine continuous_const.mul ?_
  refine continuous_of_dominated (bound := fun u : ℝ => 140 * |elemKLog u|) ?_ ?_ ?_ ?_
  · intro v
    exact (betaBumpExt_continuous.comp ((continuous_id.sub continuous_const).div_const δ)).aestronglyMeasurable.mul
      elemKLog_measurable.aestronglyMeasurable
  · intro v
    filter_upwards with u
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (abs_betaBumpExt_le _) (abs_nonneg _)
  · exact elemK_log_integrable.norm.const_mul 140
  · filter_upwards with u
    exact (betaBumpExt_continuous.comp ((continuous_const.sub continuous_id).div_const δ)).mul continuous_const

/-- Konventionsbrücke zwischen Mathlibs `𝓕` und `fourierElem`. -/
theorem real_fourier_eq_fourierElem (f : ℝ → ℝ) (w : ℝ) :
    𝓕 (fun v : ℝ => (f v : ℂ)) w = fourierElem f (2 * Real.pi * w) := by
  rw [Real.fourier_eq']
  unfold fourierElem
  refine integral_congr_ae (Eventually.of_forall fun v => ?_)
  dsimp only
  rw [smul_eq_mul, mul_comm]
  congr 2
  change (↑(-2 * Real.pi * (w * v)) * Complex.I) = -Complex.I * ↑(2 * Real.pi * w) * ↑v
  push_cast
  ring

theorem real_fourier_elemKReg_integrable {δ : ℝ} (hδ : 0 < δ) :
    Integrable (𝓕 (fun v : ℝ => (elemKReg betaBump δ v : ℂ))) := by
  have heq : 𝓕 (fun v : ℝ => (elemKReg betaBump δ v : ℂ)) =
      fun w : ℝ => fourierElem (elemKReg betaBump δ) ((2 * Real.pi) * w) :=
    funext (real_fourier_eq_fourierElem _)
  rw [heq]
  exact (elemKReg_betaBump_fourier_integrable hδ).comp_mul_left' (by positivity)

/-- **Punktweise Fourier-Inversion bei festem `δ > 0`:**
    Für jedes `δ > 0` und jedes `v ∈ ℝ` gilt exakt
    `(elemKReg betaBump δ v : ℂ) = (1 / (2π)) * ∫ t, k̂_δ(t) * e^{i t v} dt`. -/
theorem elemKReg_betaBump_fourier_inversion {δ : ℝ} (hδ : 0 < δ) (v : ℝ) :
    (elemKReg betaBump δ v : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, fourierElem (elemKReg betaBump δ) t *
          Complex.exp (Complex.I * (t : ℂ) * (v : ℂ)) := by
  have hφ_int : IntegrableOn betaBump (Ioo (0 : ℝ) 1) :=
    ((show Continuous betaBump by unfold betaBump; fun_prop).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  have hf_cont : Continuous (fun u : ℝ => (elemKReg betaBump δ u : ℂ)) :=
    Complex.continuous_ofReal.comp (elemKReg_betaBump_continuous hδ)
  have hf_int : Integrable (fun u : ℝ => (elemKReg betaBump δ u : ℂ)) :=
    (elemKReg_integrable hφ_int).ofReal
  have hff_int : Integrable (𝓕 (fun u : ℝ => (elemKReg betaBump δ u : ℂ))) :=
    real_fourier_elemKReg_integrable hδ
  have hinv := congr_fun (hf_cont.fourierInv_fourier_eq hf_int hff_int) v
  rw [← hinv, Real.fourierInv_eq']
  have hrew : (∫ w : ℝ, Complex.exp (↑(2 * Real.pi * inner ℝ w v) * Complex.I) •
      𝓕 (fun u : ℝ => (elemKReg betaBump δ u : ℂ)) w) =
      ∫ w : ℝ, fourierElem (elemKReg betaBump δ) ((2 * Real.pi) * w) *
        Complex.exp (Complex.I * (((2 * Real.pi) * w : ℝ) : ℂ) * (v : ℂ)) := by
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    dsimp only
    rw [smul_eq_mul, real_fourier_eq_fourierElem, mul_comm]
    congr 2
    change (↑(2 * Real.pi * (v * w)) * Complex.I) = Complex.I * ↑(2 * Real.pi * w) * ↑v
    push_cast
    ring
  rw [hrew]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hscale := Measure.integral_comp_mul_left
    (fun t : ℝ => fourierElem (elemKReg betaBump δ) t * Complex.exp (Complex.I * (t : ℂ) * (v : ℂ)))
    (2 * Real.pi)
  rw [abs_of_pos (inv_pos.mpr h2pi_pos), Complex.real_smul] at hscale
  simpa [one_div] using hscale

/-- Abgeschnittene Möbius-Funktion `μ_≤H`. -/
def muLe (H : ℕ) : ArithmeticFunction ℤ :=
  ⟨fun n => if n ≤ H then ArithmeticFunction.moebius n else 0, by simp⟩

/-- **Exakte endliche Möbius–Vaughan-Zerlegung für `n < (H + 1)²`:**
    `μ(n) = 2 μ_≤H(n) - ∑_{a,b ∈ [1, H], ab ∣ n} μ(a) μ(b)`. -/
theorem moebius_vaughan_decomp (H n : ℕ) (hn0 : 1 ≤ n) (hn : n < (H + 1) ^ 2) :
    ArithmeticFunction.moebius n =
      2 * muLe H n -
        ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
          if a * b ∣ n then ArithmeticFunction.moebius a * ArithmeticFunction.moebius b else 0 := by
  let zZ : ArithmeticFunction ℤ := (ArithmeticFunction.zeta : ArithmeticFunction ℤ)
  let μG : ArithmeticFunction ℤ := ArithmeticFunction.moebius - muLe H
  have hμG_le : ∀ k : ℕ, k ≤ H → μG k = 0 := by
    intro k hk
    change ArithmeticFunction.moebius k - muLe H k = 0
    simp [muLe, hk]
  have htail_zero : (μG * μG * zZ) n = 0 := by
    rw [ArithmeticFunction.mul_apply]
    refine Finset.sum_eq_zero fun p hp => ?_
    have hp_dvd : p.1 * p.2 = n := (Nat.mem_divisorsAntidiagonal.mp hp).1
    have hp1_le : p.1 ≤ n := by
      have hn0 : n ≠ 0 := (Nat.mem_divisorsAntidiagonal.mp hp).2
      have hp2_pos : 0 < p.2 := Nat.pos_of_ne_zero fun h => by simp [h] at hp_dvd; exact hn0 hp_dvd.symm
      calc p.1 ≤ p.1 * p.2 := Nat.le_mul_of_pos_right p.1 hp2_pos
        _ = n := hp_dvd
    have hsq_zero : (μG * μG) p.1 = 0 := by
      rw [ArithmeticFunction.mul_apply]
      refine Finset.sum_eq_zero fun q hq => ?_
      have hq_eq : q.1 * q.2 = p.1 := (Nat.mem_divisorsAntidiagonal.mp hq).1
      by_cases h1 : q.1 ≤ H
      · simp [hμG_le q.1 h1]
      · by_cases h2 : q.2 ≤ H
        · simp [hμG_le q.2 h2]
        · exfalso
          have hge : (H + 1) ^ 2 ≤ q.1 * q.2 := by
            rw [sq]
            exact Nat.mul_le_mul (by omega) (by omega)
          omega
    simp [hsq_zero]
  have halg : μG * μG * zZ =
      ArithmeticFunction.moebius - 2 * muLe H + muLe H * muLe H * zZ := by
    have hmz : ArithmeticFunction.moebius * zZ = 1 :=
      ArithmeticFunction.moebius_mul_coe_zeta
    dsimp only [μG]
    calc (ArithmeticFunction.moebius - muLe H) * (ArithmeticFunction.moebius - muLe H) * zZ
        = ArithmeticFunction.moebius * (ArithmeticFunction.moebius * zZ) -
          2 * muLe H * (ArithmeticFunction.moebius * zZ) + muLe H * muLe H * zZ := by ring
      _ = ArithmeticFunction.moebius - 2 * muLe H + muLe H * muLe H * zZ := by rw [hmz]; ring
  rw [halg] at htail_zero
  have heval : ArithmeticFunction.moebius n - 2 * muLe H n + (muLe H * muLe H * zZ) n = 0 := by
    change (ArithmeticFunction.moebius n - ((2 : ArithmeticFunction ℤ) * muLe H) n) +
      (muLe H * muLe H * zZ) n = 0 at htail_zero
    have h2 : ((2 : ArithmeticFunction ℤ) * muLe H) n = 2 * muLe H n := by
      rw [show (2 : ArithmeticFunction ℤ) = 1 + 1 by norm_num, add_mul, one_mul]
      change muLe H n + muLe H n = 2 * muLe H n; ring
    linarith
  have hconv : (muLe H * muLe H * zZ) n =
      ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
        if a * b ∣ n then ArithmeticFunction.moebius a * ArithmeticFunction.moebius b else 0 := by
    rw [ArithmeticFunction.mul_apply]
    have hstep1 : ∑ p ∈ n.divisorsAntidiagonal, (muLe H * muLe H) p.1 * zZ p.2 =
        ∑ d ∈ n.divisors, (muLe H * muLe H) d := by
      by_cases hn0 : n = 0
      · subst hn0; simp
      · refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p hp
          exact Nat.mem_divisors.mpr ⟨⟨p.2, (Nat.mem_divisorsAntidiagonal.mp hp).1.symm⟩, hn0⟩
        · intro p1 hp1 p2 hp2 heq
          have h1 := (Nat.mem_divisorsAntidiagonal.mp hp1).1
          have h2 := (Nat.mem_divisorsAntidiagonal.mp hp2).1
          have hp1_pos : 0 < p1.1 := Nat.pos_of_ne_zero fun h => by simp [h] at h1; exact hn0 h1.symm
          exact Prod.ext heq (Nat.eq_of_mul_eq_mul_left hp1_pos (by rw [← heq] at h2; exact h1.trans h2.symm))
        · intro d hd
          have hd_dvd := (Nat.mem_divisors.mp hd).1
          refine ⟨(d, n / d), Nat.mem_divisorsAntidiagonal.mpr ⟨Nat.mul_div_cancel' hd_dvd, hn0⟩, rfl⟩
        · intro p hp
          have hp2_ne : p.2 ≠ 0 := fun h => by
            have := (Nat.mem_divisorsAntidiagonal.mp hp).1
            simp [h] at this
            exact hn0 this.symm
          have hz1 : zZ p.2 = 1 := by
            dsimp only [zZ]
            simp [ArithmeticFunction.zeta_apply, hp2_ne]
          rw [hz1, mul_one]
    rw [hstep1]
    have hn0_ne : n ≠ 0 := by omega
    have hsum_div : ∑ d ∈ n.divisors, (muLe H * muLe H) d =
        ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
          if a * b ∣ n then ArithmeticFunction.moebius a * ArithmeticFunction.moebius b else 0 := by
      simp_rw [ArithmeticFunction.mul_apply]
      have h1 : ∑ d ∈ n.divisors, ∑ q ∈ d.divisorsAntidiagonal, muLe H q.1 * muLe H q.2 =
          ∑ d ∈ n.divisors, ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
            if a * b = d then ArithmeticFunction.moebius a * ArithmeticFunction.moebius b else 0 := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd0 : d ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.pos_of_mem_divisors hd)
        rw [← Finset.sum_product']
        let S := d.divisorsAntidiagonal.filter (fun q => q.1 ∈ Finset.Icc 1 H ∧ q.2 ∈ Finset.Icc 1 H)
        have hLHS : ∑ q ∈ S, muLe H q.1 * muLe H q.2 =
            ∑ q ∈ d.divisorsAntidiagonal, muLe H q.1 * muLe H q.2 := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun q hin hnot => ?_
          have hmul := (Nat.mem_divisorsAntidiagonal.mp hin).1
          have hq1_pos : 1 ≤ q.1 := Nat.one_le_iff_ne_zero.mpr fun h => by simp [h] at hmul; exact hd0 hmul.symm
          have hq2_pos : 1 ≤ q.2 := Nat.one_le_iff_ne_zero.mpr fun h => by simp [h] at hmul; exact hd0 hmul.symm
          have hnotH : ¬ (q.1 ≤ H ∧ q.2 ≤ H) := fun h => hnot (Finset.mem_filter.mpr
            ⟨hin, Finset.mem_Icc.mpr ⟨hq1_pos, h.1⟩, Finset.mem_Icc.mpr ⟨hq2_pos, h.2⟩⟩)
          by_cases h1 : q.1 ≤ H
          · have h2 : ¬ q.2 ≤ H := fun h => hnotH ⟨h1, h⟩
            simp [muLe, h2]
          · simp [muLe, h1]
        have hRHS : ∑ q ∈ S,
              (if q.1 * q.2 = d then ArithmeticFunction.moebius q.1 * ArithmeticFunction.moebius q.2 else 0) =
            ∑ q ∈ Finset.Icc 1 H ×ˢ Finset.Icc 1 H,
              (if q.1 * q.2 = d then ArithmeticFunction.moebius q.1 * ArithmeticFunction.moebius q.2 else 0) := by
          refine Finset.sum_subset (fun q hq => Finset.mem_product.mpr (Finset.mem_filter.mp hq).2)
            fun q hin hnot => ?_
          have hmem := Finset.mem_product.mp hin
          have hne : q.1 * q.2 ≠ d := fun heq => hnot (Finset.mem_filter.mpr
            ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨heq, hd0⟩, hmem⟩)
          simp [hne]
        have hmid : ∑ q ∈ S, muLe H q.1 * muLe H q.2 =
            ∑ q ∈ S, (if q.1 * q.2 = d then ArithmeticFunction.moebius q.1 * ArithmeticFunction.moebius q.2 else 0) := by
          refine Finset.sum_congr rfl fun q hq => ?_
          have ⟨hdiv, hmem⟩ := Finset.mem_filter.mp hq
          have hmul := (Nat.mem_divisorsAntidiagonal.mp hdiv).1
          simp [muLe, (Finset.mem_Icc.mp hmem.1).2, (Finset.mem_Icc.mp hmem.2).2, hmul]
        exact hLHS.symm.trans (hmid.trans hRHS)
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hdvd : a * b ∣ n
      · have hmem : a * b ∈ n.divisors := Nat.mem_divisors.mpr ⟨hdvd, hn0_ne⟩
        rw [Finset.sum_eq_single (a * b) (fun d _ hne => by simp [hne.symm]) (fun h => absurd hmem h)]
        simp [hdvd]
      · simp only [hdvd, ↓reduceIte]
        refine Finset.sum_eq_zero fun d hd => ?_
        have hne : a * b ≠ d := fun heq => hdvd (heq ▸ (Nat.mem_divisors.mp hd).1)
        simp [hne]
    exact hsum_div
  linarith

/-- **Exakte endliche Vaughan-Reduktion für `elemT X` (`X ≥ 2`, kein Restglied):**
    Mit `H = ⌊√(eC * X)⌋` gilt
    `elemT X = -(1 / √X) * ∑_{a,b ∈ [1, H]} (μ(a) μ(b) / √(ab)) * k_*(log(ab / X))`. -/
theorem elemT_eq_vaughan_sum {X : ℝ} (hX : 2 ≤ X) :
    let H := Nat.floor (Real.sqrt (eC * X))
    elemT X =
      -(1 / Real.sqrt X) *
        ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
          ((ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) /
            Real.sqrt ((a : ℝ) * (b : ℝ))) *
            elemKLog (Real.log ((a : ℝ) * (b : ℝ) / X)) := by
  intro H
  have hX_pos : 0 < X := by linarith
  set K := Nat.floor (eC * X)
  have hK_le : (K : ℝ) ≤ eC * X := Nat.floor_le (by positivity [eC_pos])
  have hH_lt_AX : (H : ℝ) < eA * X := by
    have hH_le : (H : ℝ) ≤ Real.sqrt (eC * X) := Nat.floor_le (Real.sqrt_nonneg _)
    have hsq : eC * X < (eA * X) ^ 2 := by
      unfold eA eC
      nlinarith
    have hrt : Real.sqrt (eC * X) < eA * X := by
      calc Real.sqrt (eC * X) < Real.sqrt ((eA * X) ^ 2) :=
            Real.sqrt_lt_sqrt (by positivity [eC_pos]) hsq
        _ = eA * X := Real.sqrt_sq (by positivity [eA_pos])
    linarith
  have hK_lt_Hsq : K < (H + 1) ^ 2 := by
    have hrt_lt : Real.sqrt (eC * X) < (H : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsq : eC * X < ((H + 1 : ℕ) : ℝ) ^ 2 := by
      have := sq_lt_sq' (by linarith [Real.sqrt_nonneg (eC * X)]) hrt_lt
      rw [Real.sq_sqrt (by positivity [eC_pos])] at this
      exact_mod_cast this
    exact_mod_cast lt_of_le_of_lt hK_le hsq
  have hfin : elemT X = ∑ n ∈ Finset.Icc 1 K,
      (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) * elemW ((n : ℝ) / X) := by
    unfold elemT
    have hft := (hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
      (f := fun n : ℕ => if n = 0 then (0 : ℝ) else
        ((ArithmeticFunction.moebius n : ℤ) : ℝ) / (n : ℝ) * elemW ((n : ℝ) / X))
      (s := Finset.Icc 1 K) fun n hn => by
        by_cases h0 : n = 0
        · simp [h0]
        · have hgt : K < n := by simp only [Finset.mem_Icc, not_and_or, not_le] at hn; omega
          have hge : eC * X < (n : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hgt)
          have hnot : (n : ℝ) / X ∉ Ico eA eC := fun h => not_lt_of_ge ((le_div_iff₀ hX_pos).mpr hge.le) h.2
          simp [h0, elemW_eq_zero_of_not_mem hnot]).tsum_eq
    rw [hft]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
    simp [hn0]
  rw [hfin]
  have hdecomp : ∀ n ∈ Finset.Icc 1 K,
      (ArithmeticFunction.moebius n : ℝ) / (n : ℝ) * elemW ((n : ℝ) / X) =
        -(∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
          if a * b ∣ n then
            ((ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) / (n : ℝ)) *
              elemW ((n : ℝ) / X)
          else 0) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hnK : n ≤ K := (Finset.mem_Icc.mp hn).2
    have hlt_sq : n < (H + 1) ^ 2 := lt_of_le_of_lt hnK hK_lt_Hsq
    have hμ := moebius_vaughan_decomp H n hn1 hlt_sq
    have hμH_zero : muLe H n = 0 ∨ elemW ((n : ℝ) / X) = 0 := by
      by_cases hle : n ≤ H
      · right
        have hlt : (n : ℝ) / X < eA := (div_lt_iff₀ hX_pos).mpr (lt_of_le_of_lt (by exact_mod_cast hle) hH_lt_AX)
        exact elemW_eq_zero_of_not_mem fun h => not_lt_of_ge h.1 hlt
      · left; simp [muLe, hle]
    have hμ_real : (ArithmeticFunction.moebius n : ℝ) * elemW ((n : ℝ) / X) =
        -(∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
          if a * b ∣ n then (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) else 0) *
          elemW ((n : ℝ) / X) := by
      have hcast : (ArithmeticFunction.moebius n : ℝ) =
          2 * (muLe H n : ℝ) -
            ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
              if a * b ∣ n then (ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) else 0 := by
        exact_mod_cast hμ
      rw [hcast]
      rcases hμH_zero with h0 | hw0
      · simp [h0]
      · simp [hw0]
    rw [div_mul_eq_mul_div, hμ_real, neg_mul, neg_div, Finset.sum_mul, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hdecomp, Finset.sum_neg_distrib, Finset.sum_comm]
  have hswap : ∑ a ∈ Finset.Icc 1 H, ∑ n ∈ Finset.Icc 1 K, ∑ b ∈ Finset.Icc 1 H,
      (if a * b ∣ n then
        ((ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) / (n : ℝ)) *
          elemW ((n : ℝ) / X)
       else 0) =
      ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
        ((ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) / ((a : ℝ) * (b : ℝ))) *
          elemK ((a : ℝ) * (b : ℝ) / X) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b hb => ?_
    have ha_pos : 0 < a := (Finset.mem_Icc.mp ha).1
    have hb_pos : 0 < b := (Finset.mem_Icc.mp hb).1
    have hab_pos : 0 < a * b := Nat.mul_pos ha_pos hb_pos
    have hab_rpos : (0 : ℝ) < (a : ℝ) * (b : ℝ) := by positivity
    have hsum_m : ∑ n ∈ Finset.Icc 1 K,
        (if a * b ∣ n then
          ((ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) / (n : ℝ)) *
            elemW ((n : ℝ) / X)
         else 0) =
        ((ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) / ((a : ℝ) * (b : ℝ))) *
          ∑ m ∈ Finset.Icc 1 (K / (a * b)), elemW ((m : ℝ) * ((a : ℝ) * (b : ℝ) / X)) / (m : ℝ) := by
      rw [← Finset.sum_filter, Finset.mul_sum]
      symm
      refine Finset.sum_bij (fun m _ => a * b * m) ?_ ?_ ?_ ?_
      · intro m hm
        have hm1 := (Finset.mem_Icc.mp hm).1
        have hm2 := (Finset.mem_Icc.mp hm).2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hab_pos hm1, by linarith [(Nat.le_div_iff_mul_le hab_pos).mp hm2]⟩,
           dvd_mul_right _ _⟩
      · intro m1 _ m2 _ heq; exact Nat.eq_of_mul_eq_mul_left hab_pos heq
      · intro n hn
        have ⟨hn_icc, hdvd⟩ := Finset.mem_filter.mp hn
        obtain ⟨m, rfl⟩ := hdvd
        have hn1 := (Finset.mem_Icc.mp hn_icc).1
        have hnK := (Finset.mem_Icc.mp hn_icc).2
        have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr fun h => by simp [h] at hn1
        have hm2 : m ≤ K / (a * b) := (Nat.le_div_iff_mul_le hab_pos).mpr (by linarith)
        exact ⟨m, Finset.mem_Icc.mpr ⟨hm1, hm2⟩, rfl⟩
      · intro m hm
        have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (by have := (Finset.mem_Icc.mp hm).1; omega : m ≠ 0)
        push_cast
        have harg : (a : ℝ) * (b : ℝ) * (m : ℝ) / X = (m : ℝ) * ((a : ℝ) * (b : ℝ) / X) := by ring
        rw [harg]
        field_simp [hab_rpos.ne', hm_ne]
    have hK_eq : elemK ((a : ℝ) * (b : ℝ) / X) =
        ∑ m ∈ Finset.Icc 1 (K / (a * b)), elemW ((m : ℝ) * ((a : ℝ) * (b : ℝ) / X)) / (m : ℝ) := by
      unfold elemK
      have hfin_k := (hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ)
        (f := fun m : ℕ => if m = 0 then (0 : ℝ) else elemW ((m : ℝ) * ((a : ℝ) * (b : ℝ) / X)) / (m : ℝ))
        (s := Finset.Icc 1 (K / (a * b))) fun m hm => by
          by_cases h0 : m = 0
          · simp [h0]
          · have hgt : K / (a * b) < m := by simp only [Finset.mem_Icc, not_and_or, not_le] at hm; omega
            have hmul_gt : K < a * b * m := by
              by_contra hle; push Not at hle
              exact not_le_of_gt hgt ((Nat.le_div_iff_mul_le hab_pos).mpr (by linarith))
            have hge : eC * X < ((a * b * m : ℕ) : ℝ) :=
              lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hmul_gt)
            have hge' : eC ≤ (m : ℝ) * ((a : ℝ) * (b : ℝ) / X) := by
              rw [mul_div_assoc', le_div_iff₀ hX_pos]; push_cast at hge; linarith
            have hnot : (m : ℝ) * ((a : ℝ) * (b : ℝ) / X) ∉ Ico eA eC := fun h => not_lt_of_ge hge' h.2
            simp [h0, elemW_eq_zero_of_not_mem hnot]).tsum_eq
      rw [hfin_k]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
      simp [hm0]
    rw [hsum_m, hK_eq]
  rw [hswap]
  have hpull : -(1 / Real.sqrt X) *
      ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
        ((ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) /
          Real.sqrt ((a : ℝ) * (b : ℝ))) *
          elemKLog (Real.log ((a : ℝ) * (b : ℝ) / X)) =
      -(∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
        (1 / Real.sqrt X) *
          (((ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) /
            Real.sqrt ((a : ℝ) * (b : ℝ))) *
            elemKLog (Real.log ((a : ℝ) * (b : ℝ) / X)))) := by
    rw [neg_mul, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
  rw [hpull]
  congr 1
  refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hb).1
  have hab_pos : (0 : ℝ) < (a : ℝ) * (b : ℝ) := mul_pos ha_pos hb_pos
  unfold elemKLog
  rw [Real.exp_log (div_pos hab_pos hX_pos)]
  have hexp_half : Real.exp (-Real.log ((a : ℝ) * (b : ℝ) / X) / 2) =
      Real.sqrt X / Real.sqrt ((a : ℝ) * (b : ℝ)) := by
    rw [neg_div, Real.exp_neg, show Real.log ((a : ℝ) * (b : ℝ) / X) / 2 =
        Real.log (Real.sqrt ((a : ℝ) * (b : ℝ) / X)) by
      rw [Real.log_sqrt (div_pos hab_pos hX_pos).le],
      Real.exp_log (Real.sqrt_pos.mpr (div_pos hab_pos hX_pos)),
      Real.sqrt_div hab_pos.le, inv_div]
  rw [hexp_half]
  have hsab : Real.sqrt ((a : ℝ) * (b : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr hab_pos).ne'
  have hsX : Real.sqrt X ≠ 0 := (Real.sqrt_pos.mpr hX_pos).ne'
  have hsq : Real.sqrt ((a : ℝ) * (b : ℝ)) ^ 2 = (a : ℝ) * (b : ℝ) := Real.sq_sqrt hab_pos.le
  field_simp [hsab, hsX]
  rw [hsq]; ring

/-- Endliches Möbius-Dirichlet-Polynom `M_H(t) = ∑_{a=1}^H μ(a) a^{-1/2 + i t}`. -/
def moebiusPoly (H : ℕ) (t : ℝ) : ℂ :=
  ∑ a ∈ Finset.Icc 1 H,
    (ArithmeticFunction.moebius a : ℂ) * ((a : ℂ) ^ (-(1 / 2 : ℂ) + Complex.I * (t : ℂ)))

/-- Durch `betaBump` einseitig geglättete endliche Vaughan-Summe `T_δ(X)`. -/
def elemTReg (δ X : ℝ) : ℝ :=
  -(1 / Real.sqrt X) *
    ∑ a ∈ Finset.Icc 1 (Nat.floor (Real.sqrt (eC * X))),
    ∑ b ∈ Finset.Icc 1 (Nat.floor (Real.sqrt (eC * X))),
      ((ArithmeticFunction.moebius a : ℝ) * (ArithmeticFunction.moebius b : ℝ) /
        Real.sqrt ((a : ℝ) * (b : ℝ))) *
        elemKReg betaBump δ (Real.log ((a : ℝ) * (b : ℝ) / X))

/-- **Regularisierte Vaughan–Fourier-Faktorisierung (`M_H²`-Darstellung):**
    Für alle `δ > 0` und `X ≥ 2` gilt exakt
    `(elemTReg δ X : ℂ) = -(1 / (2π √X)) * ∫ t, k̂_δ(t) * e^{-i t log X} * M_H(t)² dt`. -/
theorem elemTReg_eq_fourier_moebiusSq {δ X : ℝ} (hδ : 0 < δ) (hX : 2 ≤ X) :
    (elemTReg δ X : ℂ) =
      -(1 / (2 * Real.pi * Real.sqrt X : ℂ)) *
        ∫ t : ℝ, fourierElem (elemKReg betaBump δ) t *
          Complex.exp (-Complex.I * (t : ℂ) * (Real.log X : ℂ)) *
          (moebiusPoly (Nat.floor (Real.sqrt (eC * X))) t) ^ 2 := by
  set H := Nat.floor (Real.sqrt (eC * X))
  have hX_pos : 0 < X := by linarith
  have hk_int : Integrable (fourierElem (elemKReg betaBump δ)) :=
    elemKReg_betaBump_fourier_integrable hδ
  have hterm_int : ∀ a ∈ Finset.Icc 1 H, ∀ b ∈ Finset.Icc 1 H,
      Integrable (fun t : ℝ =>
        ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) /
          (Real.sqrt ((a : ℝ) * (b : ℝ)) : ℂ)) *
          (fourierElem (elemKReg betaBump δ) t *
            Complex.exp (Complex.I * (t : ℂ) * (Real.log ((a : ℝ) * (b : ℝ) / X) : ℂ)))) := by
    intro a _ b _
    refine (hk_int.norm.mono' ?_ ?_).const_mul _
    · exact hk_int.aestronglyMeasurable.mul
        (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).aestronglyMeasurable
    · filter_upwards with t
      rw [norm_mul, Complex.norm_exp]
      have : (Complex.I * (t : ℂ) * (Real.log ((a : ℝ) * (b : ℝ) / X) : ℂ)).re = 0 := by simp
      rw [this, Real.exp_zero, mul_one]
  unfold elemTReg
  push_cast
  have hsubst : ∀ a ∈ Finset.Icc 1 H, ∀ b ∈ Finset.Icc 1 H,
      ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) /
        (Real.sqrt ((a : ℝ) * (b : ℝ)) : ℂ)) *
        (elemKReg betaBump δ (Real.log ((a : ℝ) * (b : ℝ) / X)) : ℂ) =
      (1 / (2 * Real.pi : ℂ)) *
        ∫ t : ℝ, ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) /
          (Real.sqrt ((a : ℝ) * (b : ℝ)) : ℂ)) *
          (fourierElem (elemKReg betaBump δ) t *
            Complex.exp (Complex.I * (t : ℂ) * (Real.log ((a : ℝ) * (b : ℝ) / X) : ℂ))) := by
    intro a _ b _
    rw [elemKReg_betaBump_fourier_inversion hδ, integral_const_mul]
    ring
  rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => hsubst a ha b hb]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_congr rfl (fun a ha => integral_finsetSum (Finset.Icc 1 H) fun b hb => hterm_int a ha b hb)]
  rw [← integral_finsetSum (Finset.Icc 1 H) fun a ha => integrable_finsetSum (Finset.Icc 1 H) fun b hb => hterm_int a ha b hb]
  have hcoeff : -(1 / (Real.sqrt X : ℂ)) * (1 / (2 * Real.pi : ℂ)) =
      -(1 / (2 * Real.pi * Real.sqrt X : ℂ)) := by ring
  rw [← mul_assoc, hcoeff]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  have hpoly : ∑ a ∈ Finset.Icc 1 H, ∑ b ∈ Finset.Icc 1 H,
      ((ArithmeticFunction.moebius a : ℂ) * (ArithmeticFunction.moebius b : ℂ) /
        (Real.sqrt ((a : ℝ) * (b : ℝ)) : ℂ)) *
        (fourierElem (elemKReg betaBump δ) t *
          Complex.exp (Complex.I * (t : ℂ) * (Real.log ((a : ℝ) * (b : ℝ) / X) : ℂ))) =
      fourierElem (elemKReg betaBump δ) t *
        Complex.exp (-Complex.I * (t : ℂ) * (Real.log X : ℂ)) *
        (moebiusPoly H t) ^ 2 := by
    rw [sq, moebiusPoly, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp ha).1
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hb).1
    have hpow : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) →
        ((n : ℂ) ^ (-(1 / 2 : ℂ) + Complex.I * (t : ℂ))) =
          (1 / (Real.sqrt (n : ℝ) : ℂ)) * Complex.exp (Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ)) := by
      intro n hn
      have hne : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_natCast n, ← Complex.ofReal_log hn.le]
      have hsplit : (Real.log (n : ℝ) : ℂ) * (-(1 / 2 : ℂ) + Complex.I * (t : ℂ)) =
          (-(Real.log (n : ℝ) / 2 : ℝ) : ℂ) + Complex.I * (t : ℂ) * (Real.log (n : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsplit, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
      have hhalf : Real.exp (-(Real.log (n : ℝ) / 2)) = 1 / Real.sqrt (n : ℝ) := by
        rw [Real.exp_neg, ← Real.log_sqrt hn.le, Real.exp_log (Real.sqrt_pos.mpr hn), one_div]
      rw [hhalf]; push_cast; rfl
    rw [hpow a ha_pos, hpow b hb_pos, Real.sqrt_mul ha_pos.le,
        Real.log_div (mul_pos ha_pos hb_pos).ne' hX_pos.ne', Real.log_mul ha_pos.ne' hb_pos.ne']
    simp only [Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_add]
    have hexp : Complex.exp (Complex.I * (t : ℂ) * ((Real.log (a : ℝ) : ℂ) + (Real.log (b : ℝ) : ℂ) - (Real.log X : ℂ))) =
        Complex.exp (-Complex.I * (t : ℂ) * (Real.log X : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) * (Real.log (a : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) * (Real.log (b : ℝ) : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  exact hpoly

/-- **Direkte Betragsschranke über `∫ |k̂_δ(t)| · |M_H(t)|² dt`:** -/
theorem norm_elemTReg_le_fourier_moebiusSq {δ X : ℝ} (hδ : 0 < δ) (hX : 2 ≤ X) :
    |elemTReg δ X| ≤
      (1 / (2 * Real.pi * Real.sqrt X)) *
        ∫ t : ℝ, ‖fourierElem (elemKReg betaBump δ) t‖ *
          ‖moebiusPoly (Nat.floor (Real.sqrt (eC * X))) t‖ ^ 2 := by
  have h := elemTReg_eq_fourier_moebiusSq hδ hX
  have hX_pos : 0 < X := by linarith
  have hnorm : |elemTReg δ X| = ‖(elemTReg δ X : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm, h, norm_mul, norm_neg, norm_div, norm_one]
  have hden : ‖(2 * Real.pi * Real.sqrt X : ℂ)‖ = 2 * Real.pi * Real.sqrt X := by
    have : (0 : ℝ) ≤ 2 * Real.pi * Real.sqrt X := by positivity
    rw [show (2 * Real.pi * Real.sqrt X : ℂ) = ((2 * Real.pi * Real.sqrt X : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg this]
  rw [hden]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc ‖∫ t : ℝ, fourierElem (elemKReg betaBump δ) t *
          Complex.exp (-Complex.I * (t : ℂ) * (Real.log X : ℂ)) *
          (moebiusPoly (Nat.floor (Real.sqrt (eC * X))) t) ^ 2‖
      ≤ ∫ t : ℝ, ‖fourierElem (elemKReg betaBump δ) t *
          Complex.exp (-Complex.I * (t : ℂ) * (Real.log X : ℂ)) *
          (moebiusPoly (Nat.floor (Real.sqrt (eC * X))) t) ^ 2‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, ‖fourierElem (elemKReg betaBump δ) t‖ *
          ‖moebiusPoly (Nat.floor (Real.sqrt (eC * X))) t‖ ^ 2 := by
        refine integral_congr_ae (Eventually.of_forall fun t => ?_)
        dsimp only
        rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp]
        have : (-Complex.I * (t : ℂ) * (Real.log X : ℂ)).re = 0 := by simp
        rw [this, Real.exp_zero, mul_one]

/-- **Gültiger einseitiger Grenzübergang `δ ↓ 0` bei jedem festen `X ≥ 2`:**
    (Ausdrücklich ohne Vertauschung mit `X → ∞` bzw. `H → ∞`!) -/
theorem elemTReg_tendsto_elemT {X : ℝ} (hX : 2 ≤ X) :
    Tendsto (fun δ : ℝ => elemTReg δ X) (nhdsWithin 0 (Ioi 0)) (nhds (elemT X)) := by
  have hφ_int : IntegrableOn betaBump (Ioo (0 : ℝ) 1) :=
    ((show Continuous betaBump by unfold betaBump; fun_prop).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioo_subset_Icc_self
  rw [elemT_eq_vaughan_sum hX]
  unfold elemTReg
  refine Tendsto.const_mul _ ?_
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
  exact (elemKReg_tendsto hφ_int (fun _ hr => betaBump_nonneg hr) betaBump_integral_one _).const_mul _

end

end RH.A11.FourierInv

