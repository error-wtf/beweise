import Mathlib
import SignedNearFrequencyProducer

/-!
# RH-Kernelklassen-No-Go via Banach–Steinhaus (P6)

Dieses Modul formalisiert den zentralen funktionalanalytischen Teil des No-Go-Arguments
gegen einen universellen Producer über die gesamte breite Klasse `AdmissibleLogKernel`:

1. `admissibleLogKernel_of_integrable`: Jede Funktion `khat ∈ L¹(ℝ, ℂ)` erzeugt
   über Fourier-Inversion kanonisch ein Paar `(K, k)` mit `AdmissibleLogKernel K k khat`.
2. `T_H_op`: Die stetigen `ℂ`-linearen Operatoren
   $$T_H(h) = \frac{1}{2\pi H^{2\varepsilon}} \int_{\mathbb R} h(t)\,e^{-it\log(H^2)}\,M_H(t)^2\,dt$$
   auf `Lp ℂ 1 volume`.
3. `universal_admissible_producer_implies_M_poly_sup_bound`:
   Gälte `SignedPhaseIIIProducerTarget 1 ε` für **alle** `khat ∈ L¹(ℝ, ℂ)`, so wäre
   `{T_H : H ≥ 1}` punktweise beschränkt; aus dem Banach–Steinhaus-Satz (`banach_steinhaus`)
   folgt dann eine gleichmäßige Normschranke `‖T_H‖ ≤ M` und damit durch Testen auf
   kleinen Intervallen die gleichmäßige sup-Schranke
   $$\forall H \ge 1,\; \forall t \in \mathbb R,\qquad \|M_H(t)\|^2 \le 2\pi M\, H^{2\varepsilon}.$$
   Für `0 < ε < 1/2` widerspricht dies der Kronecker-Untergrenze `sup_t |M_H(t)| ≫ √H`.
-/

set_option autoImplicit false
noncomputable section

namespace RH.AdmissibleLogKernelNoGo

open Complex MeasureTheory Filter Set
open scoped BigOperators Topology
open RH.TorusMoebiusMellin
open RH.SignedNearFrequencyProducer

/-- Kanonische Konstruktion von `(K, k)` aus beliebigem `khat ∈ L¹(ℝ, ℂ)`. -/
def k_of_khat (khat : ℝ → ℂ) (v : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) * ∫ t : ℝ, khat t * Complex.exp (Complex.I * t * v)

def K_of_khat (khat : ℝ → ℂ) (y : ℝ) : ℂ :=
  (Real.sqrt y : ℂ) * k_of_khat khat (Real.log y)

theorem admissibleLogKernel_of_integrable {khat : ℝ → ℂ} (hkhat : Integrable khat) :
    AdmissibleLogKernel (K_of_khat khat) (k_of_khat khat) khat where
  integrable_khat := hkhat
  kernel_eq _ _ := rfl
  fourier_inv _ := rfl

/-- Punktweise Schranke `‖M_poly H t‖ ≤ H` für `H : ℕ`. -/
theorem norm_M_poly_le (H : ℕ) (t : ℝ) : ‖M_poly H t‖ ≤ (H : ℝ) := by
  unfold M_poly
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ n ∈ Finset.Icc 1 H,
      ‖(ArithmeticFunction.moebius n : ℂ) / (Real.sqrt n : ℂ) *
        Complex.exp (Complex.I * t * Real.log n)‖ ≤ 1 := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hsqrt : 1 ≤ Real.sqrt n := by
      simpa using Real.sqrt_le_sqrt hn1
    have hnorm_exp : ‖Complex.exp (Complex.I * t * Real.log n)‖ = 1 := by
      have harg : Complex.I * (t : ℂ) * (Real.log n : ℂ) =
          (((t * Real.log n : ℝ) : ℂ)) * Complex.I := by
        push_cast; ring
      rw [harg, Complex.norm_exp_ofReal_mul_I]
    have hmu_le : |((ArithmeticFunction.moebius n : ℤ) : ℝ)| ≤ 1 := by
      by_cases hsq : Squarefree n
      · rw [ArithmeticFunction.moebius_apply_of_squarefree hsq]
        simp
      · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
        simp
    rw [norm_mul, hnorm_exp, mul_one, norm_div, Complex.norm_intCast,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc
      |((ArithmeticFunction.moebius n : ℤ) : ℝ)| / Real.sqrt n
          ≤ 1 / Real.sqrt n := div_le_div_of_nonneg_right hmu_le (Real.sqrt_nonneg _)
      _ ≤ 1 / 1 := div_le_div_of_nonneg_left zero_le_one zero_lt_one hsqrt
      _ = 1 := div_one 1
  calc
    ∑ n ∈ Finset.Icc 1 H,
        ‖(ArithmeticFunction.moebius n : ℂ) / (Real.sqrt n : ℂ) *
          Complex.exp (Complex.I * t * Real.log n)‖
        ≤ ∑ _n ∈ Finset.Icc 1 H, (1 : ℝ) := Finset.sum_le_sum hterm
    _ = ((Finset.Icc 1 H).card : ℝ) := by simp
    _ = (H : ℝ) := by simp

private theorem continuous_M_poly (H : ℕ) : Continuous (M_poly H) := by
  unfold M_poly
  refine continuous_finsetSum (Finset.Icc 1 H) fun n _ => ?_
  refine continuous_const.mul ?_
  refine Complex.continuous_exp.comp ?_
  exact (continuous_const.mul Complex.continuous_ofReal).mul continuous_const

private def kernelWeight (H : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (-Complex.I * t * Real.log ((H : ℝ) ^ 2)) * (M_poly H t) ^ 2

private theorem continuous_kernelWeight (H : ℕ) : Continuous (kernelWeight H) := by
  unfold kernelWeight
  refine (Complex.continuous_exp.comp ?_).mul ((continuous_M_poly H).pow 2)
  exact (continuous_const.mul Complex.continuous_ofReal).mul continuous_const

private theorem norm_kernelWeight_le (H : ℕ) (t : ℝ) : ‖kernelWeight H t‖ ≤ (H : ℝ) ^ 2 := by
  unfold kernelWeight
  have hnorm_exp : ‖Complex.exp (-Complex.I * t * Real.log ((H : ℝ) ^ 2))‖ = 1 := by
    have harg : -Complex.I * (t : ℂ) * (Real.log ((H : ℝ) ^ 2) : ℂ) =
        (((-(t * Real.log ((H : ℝ) ^ 2)) : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  rw [norm_mul, hnorm_exp, one_mul, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_M_poly_le H t) 2

/-- Der `ℂ`-lineare stetige Operator `T_H(h)` auf `Lp ℂ 1 volume`. -/
def T_H_op (H : ℕ) (ε : ℝ) : Lp ℂ 1 (volume : Measure ℝ) →L[ℂ] ℂ :=
  let c : ℂ := (1 / ((2 * Real.pi * (H : ℝ) ^ (2 * ε) : ℝ) : ℂ))
  let F : Lp ℂ 1 (volume : Measure ℝ) →ₗ[ℂ] ℂ :=
    { toFun := fun h => c * ∫ t : ℝ, (h t) * kernelWeight H t
      map_add' := fun h₁ h₂ => by
        have hint₁ : Integrable (fun t => h₁ t * kernelWeight H t) := by
          have h1 : Integrable (fun t => (h₁ t : ℂ)) := L1.integrable_coeFn h₁
          refine (h1.norm.const_mul ((H : ℝ) ^ 2)).mono' ?_ (Eventually.of_forall fun t => ?_)
          · exact ((Lp.aestronglyMeasurable h₁).mul
              (continuous_kernelWeight H).aestronglyMeasurable)
          · rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (norm_kernelWeight_le H t) (norm_nonneg _)
        have hint₂ : Integrable (fun t => h₂ t * kernelWeight H t) := by
          have h2 : Integrable (fun t => (h₂ t : ℂ)) := L1.integrable_coeFn h₂
          refine (h2.norm.const_mul ((H : ℝ) ^ 2)).mono' ?_ (Eventually.of_forall fun t => ?_)
          · exact ((Lp.aestronglyMeasurable h₂).mul
              (continuous_kernelWeight H).aestronglyMeasurable)
          · rw [norm_mul, mul_comm]
            exact mul_le_mul_of_nonneg_right (norm_kernelWeight_le H t) (norm_nonneg _)
        have hae : (fun t => ((h₁ + h₂ : Lp ℂ 1 volume) t) * kernelWeight H t) =ᵐ[volume]
            fun t => h₁ t * kernelWeight H t + h₂ t * kernelWeight H t := by
          filter_upwards [Lp.coeFn_add h₁ h₂] with t ht
          rw [ht]
          simp [add_mul]
        rw [integral_congr_ae hae, integral_add hint₁ hint₂, mul_add]
      map_smul' := fun a h => by
        have hae : (fun t => ((a • h : Lp ℂ 1 volume) t) * kernelWeight H t) =ᵐ[volume]
            fun t => a * (h t * kernelWeight H t) := by
          filter_upwards [Lp.coeFn_smul a h] with t ht
          rw [ht]
          simp [smul_eq_mul, mul_assoc]
        rw [RingHom.id_apply, integral_congr_ae hae, integral_const_mul, smul_eq_mul]
        ring }
  F.mkContinuous (‖c‖ * (H : ℝ) ^ 2) fun h => by
    have h1 : Integrable (fun t => (h t : ℂ)) := L1.integrable_coeFn h
    have hint : Integrable (fun t => h t * kernelWeight H t) := by
      refine (h1.norm.const_mul ((H : ℝ) ^ 2)).mono' ?_ (Eventually.of_forall fun t => ?_)
      · exact ((Lp.aestronglyMeasurable h).mul
          (continuous_kernelWeight H).aestronglyMeasurable)
      · rw [norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_kernelWeight_le H t) (norm_nonneg _)
    have hnorm_int : ‖∫ t : ℝ, h t * kernelWeight H t‖ ≤
        (H : ℝ) ^ 2 * ∫ t : ℝ, ‖h t‖ := by
      calc
        ‖∫ t : ℝ, h t * kernelWeight H t‖ ≤ ∫ t : ℝ, ‖h t * kernelWeight H t‖ :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ t : ℝ, (H : ℝ) ^ 2 * ‖h t‖ := by
          refine integral_mono hint.norm (h1.norm.const_mul ((H : ℝ) ^ 2)) fun t => ?_
          rw [norm_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (norm_kernelWeight_le H t) (norm_nonneg _)
        _ = (H : ℝ) ^ 2 * ∫ t : ℝ, ‖h t‖ := integral_const_mul _ _
    have hL1 : ∫ t : ℝ, ‖h t‖ = ‖h‖ := (L1.norm_eq_integral_norm h).symm
    calc
      ‖c * ∫ t : ℝ, h t * kernelWeight H t‖
          = ‖c‖ * ‖∫ t : ℝ, h t * kernelWeight H t‖ := norm_mul _ _
      _ ≤ ‖c‖ * ((H : ℝ) ^ 2 * ∫ t : ℝ, ‖h t‖) :=
          mul_le_mul_of_nonneg_left hnorm_int (norm_nonneg _)
      _ = (‖c‖ * (H : ℝ) ^ 2) * ‖h‖ := by rw [hL1]; ring

private theorem T_H_op_apply_eq (H : ℕ) (hH : 1 ≤ H) (ε : ℝ)
    {khat : ℝ → ℂ} (hkhat : Integrable khat) :
    T_H_op H ε ((memLp_one_iff_integrable.mpr hkhat).toLp khat) =
      (((H : ℝ) ^ (1 - 2 * ε) : ℝ) : ℂ) * I_fourier H ((H : ℝ) ^ 2) khat := by
  have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hae : (fun t => (((memLp_one_iff_integrable.mpr hkhat).toLp khat : Lp ℂ 1 volume) t) *
      kernelWeight H t) =ᵐ[volume]
      fun t => khat t * kernelWeight H t := by
    filter_upwards [(memLp_one_iff_integrable.mpr hkhat).coeFn_toLp] with t ht
    rw [ht]
  dsimp [T_H_op]
  rw [integral_congr_ae hae]
  unfold I_fourier
  have hsqrt : Real.sqrt ((H : ℝ) ^ 2) = H := Real.sqrt_sq hH_pos.le
  have hkw : (fun t => khat t * kernelWeight H t) =
      fun t => khat t * Complex.exp (-Complex.I * t * Real.log ((H : ℝ) ^ 2)) * (M_poly H t) ^ 2 := by
    ext t; unfold kernelWeight; ring
  rw [hsqrt, hkw]
  have hpow : (((H : ℝ) ^ (1 - 2 * ε) : ℝ) : ℂ) * (1 / (2 * Real.pi * (H : ℝ) : ℂ)) =
      (1 / ((2 * Real.pi * (H : ℝ) ^ (2 * ε) : ℝ) : ℂ)) := by
    have h1 : (H : ℝ) ^ (1 - 2 * ε) / (H : ℝ) = ((H : ℝ) ^ (2 * ε))⁻¹ := by
      rw [Real.rpow_sub hH_pos, Real.rpow_one]
      have hH_ne : (H : ℝ) ≠ 0 := hH_pos.ne'
      field_simp [hH_ne]
    have hc : (((H : ℝ) ^ (1 - 2 * ε) : ℝ) : ℂ) / (H : ℂ) =
        (((H : ℝ) ^ (2 * ε) : ℝ) : ℂ)⁻¹ := by
      exact_mod_cast h1
    calc
      (((H : ℝ) ^ (1 - 2 * ε) : ℝ) : ℂ) * (1 / (2 * Real.pi * (H : ℝ) : ℂ))
          = ((((H : ℝ) ^ (1 - 2 * ε) : ℝ) : ℂ) / (H : ℂ)) * (1 / (2 * Real.pi : ℂ)) := by
          rw [Complex.ofReal_natCast]; ring
      _ = (((H : ℝ) ^ (2 * ε) : ℝ) : ℂ)⁻¹ * (1 / (2 * Real.pi : ℂ)) := by rw [hc]
      _ = 1 / ((2 * Real.pi * (H : ℝ) ^ (2 * ε) : ℝ) : ℂ) := by push_cast; simp
  calc
    (1 / ((2 * Real.pi * (H : ℝ) ^ (2 * ε) : ℝ) : ℂ)) *
        ∫ t : ℝ, khat t * Complex.exp (-Complex.I * t * Real.log ((H : ℝ) ^ 2)) * (M_poly H t) ^ 2
        = (((H : ℝ) ^ (1 - 2 * ε) : ℝ) : ℂ) * (1 / (2 * Real.pi * (H : ℝ) : ℂ)) *
          ∫ t : ℝ, khat t * Complex.exp (-Complex.I * t * Real.log ((H : ℝ) ^ 2)) * (M_poly H t) ^ 2 := by
          rw [hpow]
    _ = (((H : ℝ) ^ (1 - 2 * ε) : ℝ) : ℂ) *
          ((1 / (2 * Real.pi * (H : ℝ) : ℂ)) *
            ∫ t : ℝ, khat t * Complex.exp (-Complex.I * t * Real.log ((H : ℝ) ^ 2)) * (M_poly H t) ^ 2) := by
          ring

/-- **No-Go-Reduktion (Banach–Steinhaus) für `AdmissibleLogKernel`:**
Gälte `SignedPhaseIIIProducerTarget 1 ε K k khat` für alle `khat ∈ L¹(ℝ, ℂ)`, so wäre
`sup_{t ∈ ℝ} ‖M_H(t)‖² ≤ 2π M · H^{2ε}` für eine feste Konstante `M ≥ 0` und alle `H ≥ 1`. -/
theorem universal_admissible_producer_implies_M_poly_sup_bound (ε : ℝ)
    (h_univ : ∀ khat : ℝ → ℂ, Integrable khat →
      ∃ K k, SignedPhaseIIIProducerTarget 1 ε K k khat) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ H : ℕ, 1 ≤ H → ∀ t : ℝ,
      ‖M_poly H t‖ ^ 2 ≤ 2 * Real.pi * M * (H : ℝ) ^ (2 * ε) := by
  have hpt : ∀ h : Lp ℂ 1 (volume : Measure ℝ), ∃ C : ℝ, ∀ H : {H : ℕ // 1 ≤ H},
      ‖T_H_op H.1 ε h‖ ≤ C := by
    intro h
    have hk : Integrable (fun t => (h t : ℂ)) := L1.integrable_coeFn h
    have h_re_pos := h_univ (fun t => h t) hk
    have h_re_neg := h_univ (fun t => -(h t)) hk.neg
    have h_im_neg := h_univ (fun t => Complex.I * h t) (hk.const_mul Complex.I)
    have h_im_pos := h_univ (fun t => (-Complex.I) * h t) (hk.const_mul (-Complex.I))
    obtain ⟨K₁, k₁, hp₁⟩ := h_re_pos
    obtain ⟨K₂, k₂, hp₂⟩ := h_re_neg
    obtain ⟨K₃, k₃, hp₃⟩ := h_im_neg
    obtain ⟨K₄, k₄, hp₄⟩ := h_im_pos
    obtain ⟨C₁, hC₁, hb₁⟩ := signed_phaseIII_producer_implies_fourier_bound hp₁
    obtain ⟨C₂, hC₂, hb₂⟩ := signed_phaseIII_producer_implies_fourier_bound hp₂
    obtain ⟨C₃, hC₃, hb₃⟩ := signed_phaseIII_producer_implies_fourier_bound hp₃
    obtain ⟨C₄, hC₄, hb₄⟩ := signed_phaseIII_producer_implies_fourier_bound hp₄
    refine ⟨C₁ + C₂ + C₃ + C₄, fun ⟨H, hH⟩ => ?_⟩
    have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
    have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have hX1 : (1 : ℝ) ≤ (H : ℝ) ^ 2 := by nlinarith
    have hHR : (H : ℝ) ^ 2 ≤ 1 * (H : ℝ) ^ 2 := by ring_nf; rfl
    have hscale_bound : ∀ {khat : ℝ → ℂ} (hkhat : Integrable khat) {C : ℝ},
        (I_fourier H ((H : ℝ) ^ 2) khat).re ≤ C * ((H : ℝ) ^ 2) ^ (-(1 / 2 : ℝ) + ε) →
        (T_H_op H ε ((memLp_one_iff_integrable.mpr hkhat).toLp khat)).re ≤ C := by
      intro khat hkhat C hI
      rw [T_H_op_apply_eq H hH ε hkhat]
      have hr : ((((H : ℝ) ^ (1 - 2 * ε) : ℝ) : ℂ) * I_fourier H ((H : ℝ) ^ 2) khat).re =
          (H : ℝ) ^ (1 - 2 * ε) * (I_fourier H ((H : ℝ) ^ 2) khat).re := by
        simp [Complex.mul_re]
      rw [hr]
      have hpow_eq : (H : ℝ) ^ (1 - 2 * ε) * ((H : ℝ) ^ 2) ^ (-(1 / 2 : ℝ) + ε) = 1 := by
        rw [← Real.rpow_natCast (H : ℝ) 2, ← Real.rpow_mul hH_pos.le,
          ← Real.rpow_add hH_pos]
        have hexp : 1 - 2 * ε + (2 : ℕ) * (-(1 / 2 : ℝ) + ε) = 0 := by push_cast; ring
        rw [hexp, Real.rpow_zero]
      calc
        (H : ℝ) ^ (1 - 2 * ε) * (I_fourier H ((H : ℝ) ^ 2) khat).re
            ≤ (H : ℝ) ^ (1 - 2 * ε) * (C * ((H : ℝ) ^ 2) ^ (-(1 / 2 : ℝ) + ε)) :=
          mul_le_mul_of_nonneg_left hI (Real.rpow_nonneg hH_pos.le _)
        _ = C * ((H : ℝ) ^ (1 - 2 * ε) * ((H : ℝ) ^ 2) ^ (-(1 / 2 : ℝ) + ε)) := by ring
        _ = C := by rw [hpow_eq, mul_one]
    have h1 := hscale_bound hk (hb₁ H ((H : ℝ) ^ 2) hX1 hHR).2
    have h2 := hscale_bound hk.neg (hb₂ H ((H : ℝ) ^ 2) hX1 hHR).2
    have h3 := hscale_bound (hk.const_mul Complex.I) (hb₃ H ((H : ℝ) ^ 2) hX1 hHR).2
    have h4 := hscale_bound (hk.const_mul (-Complex.I)) (hb₄ H ((H : ℝ) ^ 2) hX1 hHR).2
    have htoLp_eq : (memLp_one_iff_integrable.mpr hk).toLp (fun t => (h t : ℂ)) = h :=
      Lp.toLp_coeFn h (Lp.memLp h)
    have htoLp_neg : (memLp_one_iff_integrable.mpr hk.neg).toLp (-fun t => (h t : ℂ)) = -h := by
      ext
      filter_upwards [(memLp_one_iff_integrable.mpr hk.neg).coeFn_toLp, Lp.coeFn_neg h]
        with t ht1 ht2
      rw [ht1, ht2]
    have htoLp_I : (memLp_one_iff_integrable.mpr (hk.const_mul Complex.I)).toLp
        (fun t => Complex.I * h t) = Complex.I • h := by
      ext
      filter_upwards [(memLp_one_iff_integrable.mpr (hk.const_mul Complex.I)).coeFn_toLp,
        Lp.coeFn_smul Complex.I h] with t ht1 ht2
      rw [ht1, ht2]; simp [smul_eq_mul]
    have htoLp_negI : (memLp_one_iff_integrable.mpr (hk.const_mul (-Complex.I))).toLp
        (fun t => (-Complex.I) * h t) = (-Complex.I) • h := by
      ext
      filter_upwards [(memLp_one_iff_integrable.mpr (hk.const_mul (-Complex.I))).coeFn_toLp,
        Lp.coeFn_smul (-Complex.I) h] with t ht1 ht2
      rw [ht1, ht2]; simp [smul_eq_mul]
    rw [htoLp_eq] at h1
    rw [htoLp_neg, map_neg, Complex.neg_re] at h2
    rw [htoLp_I, map_smul, smul_eq_mul, Complex.I_mul_re] at h3
    rw [htoLp_negI, map_smul, smul_eq_mul, neg_mul, Complex.neg_re,
      Complex.I_mul_re, neg_neg] at h4
    have hre_abs : |(T_H_op H ε h).re| ≤ max C₁ C₂ :=
      abs_le.mpr ⟨by linarith [le_max_right C₁ C₂], by linarith [le_max_left C₁ C₂]⟩
    have him_abs : |(T_H_op H ε h).im| ≤ max C₃ C₄ :=
      abs_le.mpr ⟨by linarith [le_max_left C₃ C₄], by linarith [le_max_right C₃ C₄]⟩
    have hnorm := Complex.norm_le_abs_re_add_abs_im (T_H_op H ε h)
    have hmax1 : max C₁ C₂ ≤ C₁ + C₂ := max_le (by linarith) (by linarith)
    have hmax2 : max C₃ C₄ ≤ C₃ + C₄ := max_le (by linarith) (by linarith)
    linarith
  obtain ⟨M, hM⟩ := banach_steinhaus (g := fun H : {H : ℕ // 1 ≤ H} => T_H_op H.1 ε) hpt
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨1, le_rfl⟩)
  refine ⟨M, hM0, fun H hH t₀ => ?_⟩
  by_cases hM_zero : M_poly H t₀ = 0
  · rw [hM_zero, norm_zero, zero_pow (by norm_num)]
    positivity
  · have hkw_ne : kernelWeight H t₀ ≠ 0 := by
      unfold kernelWeight
      exact mul_ne_zero (Complex.exp_ne_zero _) (pow_ne_zero 2 hM_zero)
    let θ : ℂ := (‖kernelWeight H t₀‖ : ℂ) / kernelWeight H t₀
    have hθ_norm : ‖θ‖ = 1 := by
      dsimp [θ]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hkw_ne)]
    have hθ_mul : θ * kernelWeight H t₀ = (‖kernelWeight H t₀‖ : ℂ) := by
      dsimp [θ]
      field_simp [hkw_ne]
    have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
    have hkw_norm : ‖kernelWeight H t₀‖ = ‖M_poly H t₀‖ ^ 2 := by
      unfold kernelWeight
      have hnorm_exp : ‖Complex.exp (-Complex.I * t₀ * Real.log ((H : ℝ) ^ 2))‖ = 1 := by
        have harg : -Complex.I * (t₀ : ℂ) * (Real.log ((H : ℝ) ^ 2) : ℂ) =
            (((-(t₀ * Real.log ((H : ℝ) ^ 2)) : ℝ) : ℂ)) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, hnorm_exp, one_mul, norm_pow]
    -- Test auf Intervallen `[t₀, t₀ + 1/(n+1)]`
    have h_avg_bound : ∀ n : ℕ,
        ‖((1 / ((2 * Real.pi * (H : ℝ) ^ (2 * ε) : ℝ) : ℂ)) *
          ((n + 1 : ℂ) * ∫ t in t₀..(t₀ + 1 / ((n : ℝ) + 1)), θ * kernelWeight H t))‖ ≤ M := by
      intro n
      let δ : ℝ := 1 / ((n : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      let s : Set ℝ := Set.Ioc t₀ (t₀ + δ)
      let f_n : ℝ → ℂ := s.indicator (fun _ => θ)
      have hf_int : Integrable f_n := by
        rw [integrable_indicator_iff measurableSet_Ioc]
        exact integrableOn_const (hs := by simp [Real.volume_Ioc])
      have hf_mem : MemLp f_n 1 volume := memLp_one_iff_integrable.mpr hf_int
      have hf_norm : ‖hf_mem.toLp f_n‖ = δ := by
        rw [L1.norm_eq_integral_norm]
        have hae : (fun t => ‖(hf_mem.toLp f_n : Lp ℂ 1 volume) t‖) =ᵐ[volume]
            fun t => s.indicator (fun _ => (1 : ℝ)) t := by
          filter_upwards [hf_mem.coeFn_toLp] with t ht
          by_cases hmem : t ∈ s <;> simp [f_n, ht, hmem, hθ_norm]
        rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc, setIntegral_const,
          smul_eq_mul, mul_one, Real.volume_real_Ioc_of_le (by linarith : t₀ ≤ t₀ + δ)]
        ring
      have hbound := (T_H_op H ε).le_opNorm (hf_mem.toLp f_n)
      have hop := hbound.trans (mul_le_mul_of_nonneg_right (hM ⟨H, hH⟩) (norm_nonneg _))
      rw [hf_norm] at hop
      have hint_eq : ∫ t : ℝ, (hf_mem.toLp f_n : Lp ℂ 1 volume) t * kernelWeight H t =
          ∫ t in t₀..(t₀ + δ), θ * kernelWeight H t := by
        have hae : (fun t => (hf_mem.toLp f_n : Lp ℂ 1 volume) t * kernelWeight H t) =ᵐ[volume]
            fun t => s.indicator (fun t => θ * kernelWeight H t) t := by
          filter_upwards [hf_mem.coeFn_toLp] with t ht
          by_cases hmem : t ∈ s <;> simp [f_n, ht, hmem]
        rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc,
          ← intervalIntegral.integral_of_le (by linarith : t₀ ≤ t₀ + δ)]
      have hop' : ‖(1 / ((2 * Real.pi * (H : ℝ) ^ (2 * ε) : ℝ) : ℂ)) *
          ∫ t in t₀..(t₀ + δ), θ * kernelWeight H t‖ ≤ M * δ := by
        dsimp [T_H_op] at hop
        rw [← hint_eq]
        simpa using hop
      have hmul_inv : ‖((n + 1 : ℂ) * ((1 / ((2 * Real.pi * (H : ℝ) ^ (2 * ε) : ℝ) : ℂ)) *
          ∫ t in t₀..(t₀ + δ), θ * kernelWeight H t))‖ ≤ M := by
        rw [norm_mul]
        have hn1 : ‖(n + 1 : ℂ)‖ = (n : ℝ) + 1 := by
          have : (n + 1 : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [hn1]
        have hδinv : ((n : ℝ) + 1) * δ = 1 := by dsimp [δ]; field_simp
        calc
          ((n : ℝ) + 1) * ‖(1 / ((2 * Real.pi * (H : ℝ) ^ (2 * ε) : ℝ) : ℂ)) *
              ∫ t in t₀..(t₀ + δ), θ * kernelWeight H t‖
              ≤ ((n : ℝ) + 1) * (M * δ) := mul_le_mul_of_nonneg_left hop' (by positivity)
          _ = M * (((n : ℝ) + 1) * δ) := by ring
          _ = M := by rw [hδinv, mul_one]
      convert hmul_inv using 2
      ring
    have htend : Tendsto (fun n : ℕ =>
        (n + 1 : ℂ) * ∫ t in t₀..(t₀ + 1 / ((n : ℝ) + 1)), θ * kernelWeight H t)
        atTop (𝓝 (θ * kernelWeight H t₀)) := by
      have hcont : Continuous (fun t => θ * kernelWeight H t) :=
        continuous_const.mul (continuous_kernelWeight H)
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨r, hr, hr_bound⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (η / 2) (by positivity)
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hr
      refine ⟨N, fun n hn => ?_⟩
      let δ : ℝ := 1 / ((n : ℝ) + 1)
      have hδ : 0 < δ := by positivity
      have hδr : δ < r := by
        have : (1 / ((n : ℝ) + 1)) ≤ 1 / ((N : ℝ) + 1) := by gcongr
        exact this.trans_lt hN
      have hdiff_eq : ((n + 1 : ℂ) * ∫ t in t₀..(t₀ + δ), θ * kernelWeight H t) - θ * kernelWeight H t₀ =
          (n + 1 : ℂ) * ∫ t in t₀..(t₀ + δ), (θ * kernelWeight H t - θ * kernelWeight H t₀) := by
        have hint1 : IntervalIntegrable (fun t => θ * kernelWeight H t) volume t₀ (t₀ + δ) :=
          hcont.intervalIntegrable _ _
        have hint2 : IntervalIntegrable (fun _ : ℝ => θ * kernelWeight H t₀) volume t₀ (t₀ + δ) :=
          continuous_const.intervalIntegrable _ _
        rw [intervalIntegral.integral_sub hint1 hint2, intervalIntegral.integral_const,
          add_sub_cancel_left]
        have hinv : (n + 1 : ℂ) * (δ • (θ * kernelWeight H t₀)) = θ * kernelWeight H t₀ := by
          rw [Complex.real_smul]
          have : (n + 1 : ℂ) * (δ : ℂ) = 1 := by
            dsimp [δ]; push_cast; field_simp
          rw [← mul_assoc, this, one_mul]
        rw [mul_sub, hinv]
      rw [Complex.dist_eq]
      change ‖((n + 1 : ℂ) * ∫ t in t₀..(t₀ + δ), θ * kernelWeight H t) - θ * kernelWeight H t₀‖ < η
      rw [hdiff_eq, norm_mul]
      have hn1 : ‖(n + 1 : ℂ)‖ = (n : ℝ) + 1 := by
        have : (n + 1 : ℂ) = (((n : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hn1]
      have hint_norm : ‖∫ t in t₀..(t₀ + δ), (θ * kernelWeight H t - θ * kernelWeight H t₀)‖ ≤
          ∫ t in t₀..(t₀ + δ), ‖θ * kernelWeight H t - θ * kernelWeight H t₀‖ :=
        intervalIntegral.norm_integral_le_integral_norm (by linarith : t₀ ≤ t₀ + δ)
      have h_on : ∫ t in t₀..(t₀ + δ), ‖θ * kernelWeight H t - θ * kernelWeight H t₀‖ ≤
          ∫ _ in t₀..(t₀ + δ), (η / 2) := by
        refine intervalIntegral.integral_mono_on (by linarith : t₀ ≤ t₀ + δ)
          ((hcont.sub continuous_const).norm.intervalIntegrable _ _)
          (continuous_const.intervalIntegrable _ _) fun t ht => ?_
        have hdist : dist t t₀ < r := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
          linarith [ht.2]
        rw [← Complex.dist_eq]
        exact (hr_bound hdist).le
      rw [intervalIntegral.integral_const, add_sub_cancel_left, smul_eq_mul] at h_on
      have hmul_le : ((n : ℝ) + 1) *
          ‖∫ t in t₀..(t₀ + δ), (θ * kernelWeight H t - θ * kernelWeight H t₀)‖ ≤
          ((n : ℝ) + 1) * (δ * (η / 2)) :=
        mul_le_mul_of_nonneg_left (hint_norm.trans h_on) (by positivity)
      have hδinv : ((n : ℝ) + 1) * (δ * (η / 2)) = η / 2 := by
        have : ((n : ℝ) + 1) * δ = 1 := by dsimp [δ]; field_simp
        rw [← mul_assoc, this, one_mul]
      linarith
    have htend_norm : Tendsto (fun n : ℕ =>
        ‖(1 / ((2 * Real.pi * (H : ℝ) ^ (2 * ε) : ℝ) : ℂ)) *
          ((n + 1 : ℂ) * ∫ t in t₀..(t₀ + 1 / ((n : ℝ) + 1)), θ * kernelWeight H t)‖)
        atTop (𝓝 ‖(1 / ((2 * Real.pi * (H : ℝ) ^ (2 * ε) : ℝ) : ℂ)) * (θ * kernelWeight H t₀)‖) :=
      ((continuous_const.mul continuous_id).norm.continuousAt.tendsto).comp htend
    have hlim_le : ‖(1 / ((2 * Real.pi * (H : ℝ) ^ (2 * ε) : ℝ) : ℂ)) * (θ * kernelWeight H t₀)‖ ≤ M :=
      le_of_tendsto htend_norm (Eventually.of_forall h_avg_bound)
    rw [hθ_mul, norm_mul, norm_div, norm_one, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), hkw_norm] at hlim_le
    have hdenom_pos : 0 < 2 * Real.pi * (H : ℝ) ^ (2 * ε) := by
      refine mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.rpow_pos_of_pos hH_pos _)
    rw [Real.norm_of_nonneg hdenom_pos.le, one_div, inv_mul_eq_div] at hlim_le
    exact (div_le_iff₀ hdenom_pos).mp hlim_le |>.trans_eq (by ring)

end RH.AdmissibleLogKernelNoGo

#print axioms RH.AdmissibleLogKernelNoGo.admissibleLogKernel_of_integrable
#print axioms RH.AdmissibleLogKernelNoGo.norm_M_poly_le
#print axioms RH.AdmissibleLogKernelNoGo.universal_admissible_producer_implies_M_poly_sup_bound

