import korrektur.M1FlatClosure
import korrektur.M1T02
import korrektur.M1H1
import korrektur.M1Kugelmittel

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

open SSZPaper.Korrektur.Analytic
open MeasureTheory Filter Set Topology

namespace SSZ.M1

section

/-! ## Teil 1: Homogene Gagliardo-Nirenberg-Schranke und kleine Ladung -/

private theorem realProfile_norm_zero_of_grad_zero (u : RealProfile)
    (hg : ∀ i : Fin 3, ∫ x, u.grad i x ^ 2 = 0) :
    ∫ x, u.f x ^ 2 = 0 := by
  have htr : ∀ h : Space, ∫ x, (u.f (x - h) - u.f x) ^ 2 = 0 := by
    intro h
    have hle := L2_translate_le_of_weakGradient u.fL2 u.gradL2 u.weak h
    have h0 : (∑ i : Fin 3, |h i| * Real.sqrt (∫ x, u.grad i x ^ 2)) ^ 2 = 0 := by
      simp [hg]
    exact le_antisymm (hle.trans_eq h0) (integral_nonneg fun _ => sq_nonneg _)
  have hu_int : Integrable (fun x => u.f x ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using u.fL2.integrable_sq
  have heq_norm : ∀ h : Space, ∫ x, u.f x ^ 2 = ∫ x, u.f (x - h) * u.f x := by
    intro h
    have hf_sub : MemLp (fun x => u.f (x - h)) 2 volume :=
      u.fL2.comp_measurePreserving (measurePreserving_sub_right volume h)
    have hdiff : MemLp (fun x => u.f x - u.f (x - h)) 2 volume := u.fL2.sub hf_sub
    have hcs := l2_inner_le_sqrt_mul_sqrt hdiff u.fL2
    have hdiff0 : ∫ x, (u.f x - u.f (x - h)) ^ 2 = 0 := by
      have hid : (fun x => (u.f x - u.f (x - h)) ^ 2) = fun x => (u.f (x - h) - u.f x) ^ 2 := by
        ext x; ring
      rw [hid, htr h]
    rw [hdiff0, Real.sqrt_zero, zero_mul] at hcs
    have hzero : ∫ x, (u.f x - u.f (x - h)) * u.f x = 0 :=
      abs_eq_zero.mp (le_antisymm hcs (abs_nonneg _))
    have hprod : Integrable (fun x => u.f (x - h) * u.f x) :=
      hf_sub.integrable_mul u.fL2
    have hid : (fun x => u.f x ^ 2) = fun x => (u.f x - u.f (x - h)) * u.f x + u.f (x - h) * u.f x := by
      ext x; ring
    rw [hid]
    simpa [hzero] using integral_add (hdiff.integrable_mul u.fL2) hprod
  by_contra hne
  have hpos : 0 < ∫ x, u.f x ^ 2 :=
    lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) (Ne.symm hne)
  have hext := exterior_tendsto_zero hu_int (0 : Space)
  obtain ⟨R, hR⟩ := (hext.eventually (gt_mem_nhds (by linarith : 0 < (∫ x, u.f x ^ 2) / 4))).exists
  let R' := max 1 R
  have hR'_pos : (0 : ℝ) < R' := by positivity
  have hmBall : MeasurableSet (EuBall (0 : Space) R') := measurableSet_EuBall _ _
  have hR'_ext : ∫ x in (EuBall 0 R')ᶜ, u.f x ^ 2 < (∫ x, u.f x ^ 2) / 4 := by
    have hsub_set : (EuBall (0 : Space) R')ᶜ ⊆ (EuBall (0 : Space) R)ᶜ := by
      intro x hx
      simp only [Set.mem_compl_iff, EuBall, Esq, Set.mem_ofPred_eq, not_lt] at hx ⊢
      have hle : (R : ℝ) ≤ (R' : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg R
      have hsq : (R : ℝ) ^ 2 ≤ (R' : ℝ) ^ 2 := sq_le_sq' (by linarith) hle
      linarith
    exact (setIntegral_mono_set hu_int.integrableOn
      (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hsub_set)).trans_lt hR
  let h : Space := fun _ => 2 * (R' : ℝ) + 1
  have hsplit := heq_norm h
  have hsub_int : Integrable (fun x => u.f (x - h) ^ 2) := by
    simpa [sub_eq_add_neg] using hu_int.comp_add_right (-h)
  have hf_sub : MemLp (fun x => u.f (x - h)) 2 volume :=
    u.fL2.comp_measurePreserving (measurePreserving_sub_right volume h)
  have hprod_int : Integrable (fun x => u.f (x - h) * u.f x) :=
    hf_sub.integrable_mul u.fL2
  have hsplit_int : (∫ x in EuBall 0 R', u.f (x - h) * u.f x) +
      (∫ x in (EuBall 0 R')ᶜ, u.f (x - h) * u.f x) = ∫ x, u.f (x - h) * u.f x :=
    integral_add_compl hmBall hprod_int
  have h1_le : |∫ x in EuBall 0 R', u.f (x - h) * u.f x| ≤
      Real.sqrt (∫ x in EuBall 0 R', u.f (x - h) ^ 2) * Real.sqrt (∫ x, u.f x ^ 2) := by
    have hm1 : MemLp ((EuBall (0 : Space) R').indicator (fun y => u.f (y - h))) 2 volume :=
      hf_sub.indicator hmBall.nullMeasurableSet
    have hcs := l2_inner_le_sqrt_mul_sqrt hm1 u.fL2
    have hid1 : ∫ x in EuBall 0 R', u.f (x - h) * u.f x =
        ∫ x, (EuBall (0 : Space) R').indicator (fun y => u.f (y - h)) x * u.f x := by
      rw [← integral_indicator hmBall]
      congr 1; ext x; by_cases hx : x ∈ EuBall (0 : Space) R' <;> simp [hx]
    have hid2 : ∫ x, (EuBall (0 : Space) R').indicator (fun y => u.f (y - h)) x ^ 2 =
        ∫ x in EuBall 0 R', u.f (x - h) ^ 2 := by
      rw [← integral_indicator hmBall]
      congr 1; ext x; by_cases hx : x ∈ EuBall (0 : Space) R' <;> simp [hx]
    rw [hid1, ← hid2]; exact hcs
  have hsub_ext : ∫ x in EuBall 0 R', u.f (x - h) ^ 2 ≤ ∫ x in (EuBall 0 R')ᶜ, u.f x ^ 2 := by
    have hpre : EuBall (0 : Space) R' ⊆ (fun x : Space => x - h) ⁻¹' (EuBall (0 : Space) R')ᶜ := by
      intro x hx
      simp only [Set.mem_preimage, Set.mem_compl_iff, EuBall, Esq, Set.mem_ofPred_eq, not_lt] at hx ⊢
      have hx0 : x 0 ^ 2 < (R' : ℝ) ^ 2 := by
        have hle : x 0 ^ 2 ≤ ∑ i : Fin 3, (x - 0) i ^ 2 := by
          simpa using Finset.single_le_sum (f := fun i : Fin 3 => x i ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 3))
        linarith
      have hx0_abs : |x 0| < (R' : ℝ) := by
        rw [← sq_abs (x 0)] at hx0
        nlinarith [abs_nonneg (x 0)]
      have hxh0 : (R' : ℝ) ≤ |(x - h) 0| := by
        have hh0 : h 0 = 2 * (R' : ℝ) + 1 := rfl
        have hlt : x 0 < (R' : ℝ) := (abs_lt.mp hx0_abs).2
        have hneg : (x - h) 0 ≤ -((R' : ℝ) + 1) := by
          change x 0 - h 0 ≤ -((R' : ℝ) + 1); linarith
        rw [abs_of_nonpos (by linarith)]
        linarith
      have hsq0 : (R' : ℝ) ^ 2 ≤ (x - h) 0 ^ 2 := by
        rw [← sq_abs ((x - h) 0)]
        exact sq_le_sq' (by linarith) hxh0
      have hsum0 : (x - h) 0 ^ 2 ≤ ∑ i : Fin 3, ((x - h) - 0) i ^ 2 := by
        simpa using Finset.single_le_sum (f := fun i : Fin 3 => (x - h) i ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 3))
      linarith
    have h1 : ∫ x in EuBall 0 R', u.f (x - h) ^ 2 ≤
        ∫ x in (fun x : Space => x - h) ⁻¹' (EuBall 0 R')ᶜ, u.f (x - h) ^ 2 :=
      setIntegral_mono_set hsub_int.integrableOn
        (ae_of_all _ fun _ => sq_nonneg _) (ae_of_all _ hpre)
    have h2 : ∫ x in (fun x : Space => x - h) ⁻¹' (EuBall 0 R')ᶜ, u.f (x - h) ^ 2 =
        ∫ x in (EuBall 0 R')ᶜ, u.f x ^ 2 := by
      have hm_pre : MeasurableSet ((fun x : Space => x - h) ⁻¹' (EuBall 0 R')ᶜ) :=
        hmBall.compl.preimage (measurable_id.sub_const h)
      rw [← integral_indicator hm_pre, ← integral_indicator hmBall.compl]
      have hind : ((fun x : Space => x - h) ⁻¹' (EuBall 0 R')ᶜ).indicator (fun x => u.f (x - h) ^ 2) =
          fun x => ((EuBall 0 R')ᶜ).indicator (fun y => u.f y ^ 2) (x - h) := by
        ext x; by_cases hx : x - h ∈ (EuBall 0 R')ᶜ <;> simp [Set.indicator] at hx ⊢ <;> simp [hx]
      rw [hind]
      simpa [sub_eq_add_neg] using integral_add_right_eq_self
        (((EuBall 0 R')ᶜ).indicator (fun y => u.f y ^ 2)) (-h)
    exact h1.trans_eq h2
  have h2_le : |∫ x in (EuBall 0 R')ᶜ, u.f (x - h) * u.f x| ≤
      Real.sqrt (∫ x, u.f x ^ 2) * Real.sqrt (∫ x in (EuBall 0 R')ᶜ, u.f x ^ 2) := by
    have hm2 : MemLp ((EuBall (0 : Space) R')ᶜ.indicator u.f) 2 volume :=
      u.fL2.indicator hmBall.compl.nullMeasurableSet
    have hcs := l2_inner_le_sqrt_mul_sqrt hf_sub hm2
    have hid1 : ∫ x in (EuBall 0 R')ᶜ, u.f (x - h) * u.f x =
        ∫ x, u.f (x - h) * (EuBall (0 : Space) R')ᶜ.indicator u.f x := by
      rw [← integral_indicator hmBall.compl]
      congr 1; ext x; by_cases hx : x ∈ (EuBall (0 : Space) R')ᶜ <;> simp [hx]
    have hid2 : ∫ x, (EuBall (0 : Space) R')ᶜ.indicator u.f x ^ 2 =
        ∫ x in (EuBall 0 R')ᶜ, u.f x ^ 2 := by
      rw [← integral_indicator hmBall.compl]
      congr 1; ext x; by_cases hx : x ∈ (EuBall (0 : Space) R')ᶜ <;> simp [hx]
    have hid3 : ∫ x, u.f (x - h) ^ 2 = ∫ x, u.f x ^ 2 := by
      simpa [sub_eq_add_neg] using integral_add_right_eq_self (fun y => u.f y ^ 2) (-h)
    rw [hid1, ← hid2, ← hid3]; exact hcs
  have hlt1 : Real.sqrt (∫ x in EuBall 0 R', u.f (x - h) ^ 2) * Real.sqrt (∫ x, u.f x ^ 2) <
      (∫ x, u.f x ^ 2) / 2 := by
    have hA : ∫ x in EuBall 0 R', u.f (x - h) ^ 2 < (∫ x, u.f x ^ 2) / 4 :=
      hsub_ext.trans_lt hR'_ext
    calc Real.sqrt (∫ x in EuBall 0 R', u.f (x - h) ^ 2) * Real.sqrt (∫ x, u.f x ^ 2)
        < Real.sqrt ((∫ x, u.f x ^ 2) / 4) * Real.sqrt (∫ x, u.f x ^ 2) :=
          mul_lt_mul_of_pos_right
            (Real.sqrt_lt_sqrt (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _)) hA)
            (Real.sqrt_pos.mpr hpos)
      _ = (∫ x, u.f x ^ 2) / 2 := by
          rw [Real.sqrt_div hpos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          ring_nf; rw [Real.sq_sqrt hpos.le]
  have hlt2 : Real.sqrt (∫ x, u.f x ^ 2) * Real.sqrt (∫ x in (EuBall 0 R')ᶜ, u.f x ^ 2) <
      (∫ x, u.f x ^ 2) / 2 := by
    calc Real.sqrt (∫ x, u.f x ^ 2) * Real.sqrt (∫ x in (EuBall 0 R')ᶜ, u.f x ^ 2)
        < Real.sqrt (∫ x, u.f x ^ 2) * Real.sqrt ((∫ x, u.f x ^ 2) / 4) :=
          mul_lt_mul_of_pos_left
            (Real.sqrt_lt_sqrt (setIntegral_nonneg_of_ae (Eventually.of_forall fun _ => sq_nonneg _)) hR'_ext)
            (Real.sqrt_pos.mpr hpos)
      _ = (∫ x, u.f x ^ 2) / 2 := by
          rw [Real.sqrt_div hpos.le, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
          ring_nf; rw [Real.sq_sqrt hpos.le]
  have hle_tot : ∫ x, u.f x ^ 2 ≤
      |∫ x in EuBall 0 R', u.f (x - h) * u.f x| + |∫ x in (EuBall 0 R')ᶜ, u.f (x - h) * u.f x| := by
    rw [hsplit, ← hsplit_int]
    exact (le_abs_self _).trans (abs_add_le _ _)
  linarith [h1_le, h2_le, hlt1, hlt2]

private lemma memLp_comp_inv_smul {g : Space → ℝ} (hg : MemLp g 2 volume) {R : ℝ} (hR : 0 < R) :
    MemLp (fun x => g (R⁻¹ • x)) 2 volume := by
  have hm : AEStronglyMeasurable (fun x : Space => g (R⁻¹ • x)) volume :=
    hg.aestronglyMeasurable.comp_quasiMeasurePreserving
      (Measure.quasiMeasurePreserving_smul volume (inv_ne_zero hR.ne'))
  refine (memLp_two_iff_integrable_sq hm).mpr ?_
  have hsq : Integrable (fun x => g x ^ 2) volume := by
    simpa [Real.norm_eq_abs, sq_abs] using hg.integrable_sq
  exact hsq.comp_smul (inv_ne_zero hR.ne')

private def scaleAmpSpatialReal (α R : ℝ) (hR : 0 < R) (u : RealProfile) : RealProfile where
  f x := α * u.f (R⁻¹ • x)
  grad i x := (α * R⁻¹) * u.grad i (R⁻¹ • x)
  fL2 := (memLp_comp_inv_smul u.fL2 hR).const_mul α
  gradL2 i := (memLp_comp_inv_smul (u.gradL2 i) hR).const_mul (α * R⁻¹)
  weak := by
    intro i test hC hsupp
    let ψ : Space → ℝ := fun y => test (R • y)
    have hψC : ContDiff ℝ _ ψ := contDiff_comp_smul hC R
    have hψsupp : HasCompactSupport ψ := hasCompactSupport_comp_smul hsupp hR.ne'
    have hw := u.weak i ψ hψC hψsupp
    have hder : ∀ y, fderiv ℝ ψ y (Pi.single i (1 : ℝ)) =
        R * fderiv ℝ test (R • y) (Pi.single i (1 : ℝ)) := fun y =>
      partialD_comp_smul hC i y
    have hLHS : ∫ x, (α * u.f (R⁻¹ • x)) * fderiv ℝ test x (Pi.single i (1 : ℝ)) =
        α * R ^ 3 * ∫ y, u.f y * fderiv ℝ test (R • y) (Pi.single i (1 : ℝ)) := by
      have hid : (fun x => (α * u.f (R⁻¹ • x)) * fderiv ℝ test x (Pi.single i (1 : ℝ))) =
          fun x => α * (u.f (R⁻¹ • x) * fderiv ℝ test (R • (R⁻¹ • x)) (Pi.single i (1 : ℝ))) := by
        ext x
        rw [smul_inv_smul₀ hR.ne']
        ring
      rw [hid, integral_const_mul, integral_scale hR (fun y => u.f y * fderiv ℝ test (R • y) (Pi.single i (1 : ℝ)))]
      ring
    have hRHS : ∫ x, ((α * R⁻¹) * u.grad i (R⁻¹ • x)) * test x =
        α * R⁻¹ * R ^ 3 * ∫ y, u.grad i y * test (R • y) := by
      have hid : (fun x => ((α * R⁻¹) * u.grad i (R⁻¹ • x)) * test x) =
          fun x => (α * R⁻¹) * (u.grad i (R⁻¹ • x) * test (R • (R⁻¹ • x))) := by
        ext x
        rw [smul_inv_smul₀ hR.ne']
        ring
      rw [hid, integral_const_mul, integral_scale hR (fun y => u.grad i y * test (R • y))]
      ring
    have hw' : R * ∫ y, u.f y * fderiv ℝ test (R • y) (Pi.single i (1 : ℝ)) =
        -∫ y, u.grad i y * test (R • y) := by
      have heq : (fun y => u.f y * fderiv ℝ ψ y (Pi.single i (1 : ℝ))) =
          fun y => R * (u.f y * fderiv ℝ test (R • y) (Pi.single i (1 : ℝ))) := by
        ext y; rw [hder y]; ring
      rw [heq, integral_const_mul] at hw
      exact hw
    rw [hLHS, hRHS]
    have hRne : R ≠ 0 := hR.ne'
    calc α * R ^ 3 * ∫ y, u.f y * fderiv ℝ test (R • y) (Pi.single i (1 : ℝ))
        = (α * R ^ 2) * (R * ∫ y, u.f y * fderiv ℝ test (R • y) (Pi.single i (1 : ℝ))) := by ring
      _ = (α * R ^ 2) * (-∫ y, u.grad i y * test (R • y)) := by rw [hw']
      _ = -(α * R⁻¹ * R ^ 3 * ∫ y, u.grad i y * test (R • y)) := by field_simp

private lemma realProfile_fourth_le_sqrt_two_six (u : RealProfile)
    (h6 : Integrable (fun x => u.f x ^ 6)) :
    Integrable (fun x => u.f x ^ 4) ∧
      (∫ x, u.f x ^ 4) ^ 2 ≤ (∫ x, u.f x ^ 2) * (∫ x, u.f x ^ 6) := by
  have hm3 : MemLp (fun x => u.f x ^ 3) 2 volume := by
    have hm : AEStronglyMeasurable (fun x => u.f x ^ 3) volume :=
      u.fL2.aestronglyMeasurable.pow 3
    refine (memLp_two_iff_integrable_sq hm).mpr ?_
    simpa [show (fun x => (u.f x ^ 3) ^ 2) = fun x => u.f x ^ 6 from funext fun x => by ring] using h6
  have hprod : Integrable (fun x => u.f x ^ 4) := by
    have hid : (fun x => u.f x ^ 4) = fun x => u.f x * u.f x ^ 3 := by
      ext x; ring
    rw [hid]
    exact u.fL2.integrable_mul hm3
  refine ⟨hprod, ?_⟩
  have hcs := l2_inner_le_sqrt_mul_sqrt u.fL2 hm3
  have hid1 : |∫ x, u.f x * u.f x ^ 3| = ∫ x, u.f x ^ 4 := by
    rw [abs_of_nonneg (integral_nonneg fun x => by
      have : u.f x * u.f x ^ 3 = (u.f x ^ 2) ^ 2 := by ring
      rw [this]; exact sq_nonneg _)]
    congr 1; ext x; ring
  have hid2 : ∫ x, (u.f x ^ 3) ^ 2 = ∫ x, u.f x ^ 6 := by
    congr 1; ext x; ring
  rw [hid1, hid2] at hcs
  have hsq : (∫ x, u.f x ^ 4) ^ 2 ≤
      (Real.sqrt (∫ x, u.f x ^ 2) * Real.sqrt (∫ x, u.f x ^ 6)) ^ 2 :=
    sq_le_sq' (by
      have h4 : 0 ≤ ∫ x, u.f x ^ 4 := integral_nonneg fun x => by
        have : u.f x ^ 4 = (u.f x ^ 2) ^ 2 := by ring
        rw [this]; exact sq_nonneg _
      linarith) hcs
  rwa [mul_pow, Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _),
    Real.sq_sqrt (integral_nonneg fun x => Even.pow_nonneg (by decide : Even 6) _)] at hsq

private theorem realProfile_gn_fourth (u : RealProfile) :
    Integrable (fun x => u.f x ^ 4) ∧
      (∫ x, u.f x ^ 4) ^ 2 ≤ (sobBound 1 ^ 6).toReal * (∫ x, u.f x ^ 2) *
        (∑ i : Fin 3, ∫ x, u.grad i x ^ 2) ^ 3 := by
  let N := ∫ x, u.f x ^ 2
  let T := ∑ i : Fin 3, ∫ x, u.grad i x ^ 2
  have hN_nn : 0 ≤ N := integral_nonneg fun _ => sq_nonneg _
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun i _ => integral_nonneg fun x => sq_nonneg (u.grad i x)
  have hu_int : Integrable (fun x => u.f x ^ 2) := by
    simpa [Real.norm_eq_abs, sq_abs] using u.fL2.integrable_sq
  by_cases hT0 : T = 0
  · have hg0 : ∀ i : Fin 3, ∫ x, u.grad i x ^ 2 = 0 := by
      intro i
      have hle : ∫ x, u.grad i x ^ 2 ≤ T :=
        Finset.single_le_sum (f := fun j : Fin 3 => ∫ x, u.grad j x ^ 2)
          (fun j _ => integral_nonneg fun x => sq_nonneg (u.grad j x)) (Finset.mem_univ i)
      have hnn : 0 ≤ ∫ x, u.grad i x ^ 2 := integral_nonneg fun x => sq_nonneg (u.grad i x)
      linarith
    have hN0 : N = 0 := realProfile_norm_zero_of_grad_zero u hg0
    have hae : (fun x => u.f x ^ 2) =ᵐ[volume] fun _ => 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hu_int).mp hN0
    have hae4 : (fun x => u.f x ^ 4) =ᵐ[volume] fun _ => 0 := by
      filter_upwards [hae] with x hx
      have : u.f x ^ 4 = (u.f x ^ 2) ^ 2 := by ring
      rw [this, hx]; norm_num
    refine ⟨(integrable_zero _ _ _).congr hae4.symm, ?_⟩
    rw [integral_congr_ae hae4, integral_zero, zero_pow two_ne_zero]
    positivity
  · have hT_pos : 0 < T := lt_of_le_of_ne hT_nn (Ne.symm hT0)
    by_cases hN0 : N = 0
    · have hae : (fun x => u.f x ^ 2) =ᵐ[volume] fun _ => 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hu_int).mp hN0
      have hae4 : (fun x => u.f x ^ 4) =ᵐ[volume] fun _ => 0 := by
        filter_upwards [hae] with x hx
        have : u.f x ^ 4 = (u.f x ^ 2) ^ 2 := by ring
        rw [this, hx]; norm_num
      refine ⟨(integrable_zero _ _ _).congr hae4.symm, ?_⟩
      rw [integral_congr_ae hae4, integral_zero, zero_pow two_ne_zero]
      positivity
    · have hN_pos : 0 < N := lt_of_le_of_ne hN_nn (Ne.symm hN0)
      let R := Real.sqrt (T / N)
      have hR : 0 < R := Real.sqrt_pos.mpr (div_pos hT_pos hN_pos)
      let α := Real.sqrt (Real.sqrt N / (T * Real.sqrt T))
      have hα_pos : 0 < α := Real.sqrt_pos.mpr (div_pos (Real.sqrt_pos.mpr hN_pos)
        (mul_pos hT_pos (Real.sqrt_pos.mpr hT_pos)))
      let g := scaleAmpSpatialReal α R hR u
      have hgN : ∫ x, g.f x ^ 2 = 1 := by
        have hid : (fun x => g.f x ^ 2) = fun x => α ^ 2 * (u.f (R⁻¹ • x) ^ 2) := by
          ext x; simp [g, scaleAmpSpatialReal]; ring
        rw [hid, integral_const_mul, integral_scale hR (fun y => u.f y ^ 2)]
        have hα2 : α ^ 2 = Real.sqrt N / (T * Real.sqrt T) :=
          Real.sq_sqrt (div_pos (Real.sqrt_pos.mpr hN_pos) (mul_pos hT_pos (Real.sqrt_pos.mpr hT_pos))).le
        have hR2 : R ^ 2 = T / N := Real.sq_sqrt (div_pos hT_pos hN_pos).le
        have hRT : R = Real.sqrt T / Real.sqrt N := Real.sqrt_div hT_pos.le N
        rw [show α ^ 2 * (R ^ 3 * ∫ x, u.f x ^ 2) = α ^ 2 * R ^ 2 * R * N by ring, hα2, hR2, hRT]
        have hsN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
        have hsT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
        field_simp
      have hgT : ∀ i : Fin 3, ∫ x, g.grad i x ^ 2 ≤ 1 := by
        intro i
        have hid : (fun x => g.grad i x ^ 2) = fun x => (α * R⁻¹) ^ 2 * (u.grad i (R⁻¹ • x) ^ 2) := by
          ext x; simp [g, scaleAmpSpatialReal]; ring
        rw [hid, integral_const_mul, integral_scale hR (fun y => u.grad i y ^ 2)]
        have hle_T : ∫ x, u.grad i x ^ 2 ≤ T :=
          Finset.single_le_sum (f := fun j : Fin 3 => ∫ x, u.grad j x ^ 2)
            (fun _ _ => integral_nonneg fun _ => sq_nonneg _) (Finset.mem_univ i)
        have hcoeff : (α * R⁻¹) ^ 2 * R ^ 3 = T⁻¹ := by
          have hα2 : α ^ 2 = Real.sqrt N / (T * Real.sqrt T) :=
            Real.sq_sqrt (div_pos (Real.sqrt_pos.mpr hN_pos) (mul_pos hT_pos (Real.sqrt_pos.mpr hT_pos))).le
          have hRT : R = Real.sqrt T / Real.sqrt N := Real.sqrt_div hT_pos.le N
          have hRne : R ≠ 0 := hR.ne'
          calc (α * R⁻¹) ^ 2 * R ^ 3 = α ^ 2 * R := by field_simp
            _ = (Real.sqrt N / (T * Real.sqrt T)) * (Real.sqrt T / Real.sqrt N) := by rw [hα2, hRT]
            _ = T⁻¹ := by
                have hsN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
                have hsT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
                field_simp
        calc (α * R⁻¹) ^ 2 * (R ^ 3 * ∫ x, u.grad i x ^ 2)
            = ((α * R⁻¹) ^ 2 * R ^ 3) * ∫ x, u.grad i x ^ 2 := by ring
          _ = T⁻¹ * ∫ x, u.grad i x ^ 2 := by rw [hcoeff]
          _ ≤ T⁻¹ * T := mul_le_mul_of_nonneg_left hle_T (inv_nonneg.mpr hT_pos.le)
          _ = 1 := inv_mul_cancel₀ hT_pos.ne'
      obtain ⟨hg6_int, hg6_bd⟩ := realProfile_six g (by norm_num) hgN.le hgT
      have hu6_int : Integrable (fun x => u.f x ^ 6) := by
        have hid : (fun y => u.f y ^ 6) = fun y => α⁻¹ ^ 6 * g.f (R • y) ^ 6 := by
          ext y; simp [g, scaleAmpSpatialReal]
          rw [inv_smul_smul₀ hR.ne']
          have hαne : α ≠ 0 := hα_pos.ne'
          field_simp
        rw [hid]
        exact (hg6_int.comp_smul hR.ne').const_mul (α⁻¹ ^ 6)
      have hu6_bd : ∫ x, u.f x ^ 6 ≤ (sobBound 1 ^ 6).toReal * T ^ 3 := by
        have heq : ∫ x, g.f x ^ 6 = T⁻¹ ^ 3 * ∫ x, u.f x ^ 6 := by
          have hid : (fun x => g.f x ^ 6) = fun x => α ^ 6 * (u.f (R⁻¹ • x) ^ 6) := by
            ext x; simp [g, scaleAmpSpatialReal]; ring
          rw [hid, integral_const_mul, integral_scale hR (fun y => u.f y ^ 6)]
          have hcoeff : α ^ 6 * R ^ 3 = T⁻¹ ^ 3 := by
            have hα2 : α ^ 2 = Real.sqrt N / (T * Real.sqrt T) :=
              Real.sq_sqrt (div_pos (Real.sqrt_pos.mpr hN_pos) (mul_pos hT_pos (Real.sqrt_pos.mpr hT_pos))).le
            have hRT : R = Real.sqrt T / Real.sqrt N := Real.sqrt_div hT_pos.le N
            have h1 : α ^ 2 * R = T⁻¹ := by
              rw [hα2, hRT]
              have hsN : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
              have hsT : Real.sqrt T ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
              field_simp
            calc α ^ 6 * R ^ 3 = (α ^ 2 * R) ^ 3 := by ring
              _ = T⁻¹ ^ 3 := by rw [h1]
          rw [← mul_assoc, hcoeff]
        rw [heq] at hg6_bd
        calc ∫ x, u.f x ^ 6 = T ^ 3 * (T⁻¹ ^ 3 * ∫ x, u.f x ^ 6) := by
              have hTne : T ≠ 0 := hT_pos.ne'; field_simp
          _ ≤ T ^ 3 * (sobBound 1 ^ 6).toReal :=
              mul_le_mul_of_nonneg_left hg6_bd (pow_nonneg hT_pos.le 3)
          _ = (sobBound 1 ^ 6).toReal * T ^ 3 := by ring
      obtain ⟨hu4_int, hu4_bd⟩ := realProfile_fourth_le_sqrt_two_six u hu6_int
      refine ⟨hu4_int, ?_⟩
      calc (∫ x, u.f x ^ 4) ^ 2 ≤ N * (∫ x, u.f x ^ 6) := hu4_bd
        _ ≤ N * ((sobBound 1 ^ 6).toReal * T ^ 3) := mul_le_mul_of_nonneg_left hu6_bd hN_nn
        _ = (sobBound 1 ^ 6).toReal * N * T ^ 3 := by ring

private theorem flat_gn_sq_bound :
    ∃ C_gn > 0, ∀ f : MatterProfile,
      Integrable (fun x => density f x ^ 2) ∧
        (∫ x, density f x ^ 2) ^ 2 ≤ C_gn ^ 2 * normSq f * (matterT f) ^ 3 := by
  let C0 := Real.sqrt (16 * ((sobBound 1 ^ 6).toReal + 1))
  have hC0_pos : 0 < C0 := Real.sqrt_pos.mpr (by positivity)
  refine ⟨C0, hC0_pos, fun f => ?_⟩
  obtain ⟨hre4_int, hre4_bd⟩ := realProfile_gn_fourth f.re
  obtain ⟨him4_int, him4_bd⟩ := realProfile_gn_fourth f.im
  have hdens_int : Integrable (fun x => density f x ^ 2) := by
    refine ((hre4_int.add him4_int).const_mul 2).mono' ?_ (Eventually.of_forall fun x => ?_)
    · exact ((f.re.fL2.aestronglyMeasurable.pow 2).add
        (f.im.fL2.aestronglyMeasurable.pow 2)).pow 2
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      simp only [Pi.add_apply, density]
      nlinarith [sq_nonneg (f.re.f x ^ 2 - f.im.f x ^ 2)]
  refine ⟨hdens_int, ?_⟩
  have hle_sum : ∫ x, density f x ^ 2 ≤ 2 * (∫ x, f.re.f x ^ 4) + 2 * (∫ x, f.im.f x ^ 4) := by
    have h1 : ∫ x, density f x ^ 2 ≤ ∫ x, (2 * f.re.f x ^ 4 + 2 * f.im.f x ^ 4) := by
      refine integral_mono hdens_int ((hre4_int.const_mul 2).add (him4_int.const_mul 2)) fun x => ?_
      unfold density
      nlinarith [sq_nonneg (f.re.f x ^ 2 - f.im.f x ^ 2)]
    rwa [integral_add (hre4_int.const_mul 2) (him4_int.const_mul 2),
      integral_const_mul, integral_const_mul] at h1
  have hT_re : ∑ i : Fin 3, ∫ x, f.re.grad i x ^ 2 ≤ matterT f := by
    unfold matterT matterGradientSq
    have hint : ∀ i : Fin 3, Integrable (fun x => f.re.grad i x ^ 2 + f.im.grad i x ^ 2) := fun i =>
      Integrable.add
        (by simpa [Real.norm_eq_abs, sq_abs] using (f.re.gradL2 i).integrable_sq)
        (by simpa [Real.norm_eq_abs, sq_abs] using (f.im.gradL2 i).integrable_sq)
    rw [integral_finsetSum Finset.univ (fun i _ => hint i)]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi1 : Integrable (fun x => f.re.grad i x ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs] using (f.re.gradL2 i).integrable_sq
    exact integral_mono hi1 (hint i) fun x => le_add_of_nonneg_right (sq_nonneg _)
  have hT_im : ∑ i : Fin 3, ∫ x, f.im.grad i x ^ 2 ≤ matterT f := by
    unfold matterT matterGradientSq
    have hint : ∀ i : Fin 3, Integrable (fun x => f.re.grad i x ^ 2 + f.im.grad i x ^ 2) := fun i =>
      Integrable.add
        (by simpa [Real.norm_eq_abs, sq_abs] using (f.re.gradL2 i).integrable_sq)
        (by simpa [Real.norm_eq_abs, sq_abs] using (f.im.gradL2 i).integrable_sq)
    rw [integral_finsetSum Finset.univ (fun i _ => hint i)]
    refine Finset.sum_le_sum fun i _ => ?_
    have hi2 : Integrable (fun x => f.im.grad i x ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs] using (f.im.gradL2 i).integrable_sq
    exact integral_mono hi2 (hint i) fun x => le_add_of_nonneg_left (sq_nonneg _)
  have hN_re : ∫ x, f.re.f x ^ 2 ≤ normSq f := by
    unfold normSq density
    have hi1 : Integrable (fun x => f.re.f x ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs] using f.re.fL2.integrable_sq
    have hi2 : Integrable (fun x => f.im.f x ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs] using f.im.fL2.integrable_sq
    exact integral_mono hi1 (hi1.add hi2) fun x => le_add_of_nonneg_right (sq_nonneg _)
  have hN_im : ∫ x, f.im.f x ^ 2 ≤ normSq f := by
    unfold normSq density
    have hi1 : Integrable (fun x => f.re.f x ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs] using f.re.fL2.integrable_sq
    have hi2 : Integrable (fun x => f.im.f x ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs] using f.im.fL2.integrable_sq
    exact integral_mono hi2 (hi1.add hi2) fun x => le_add_of_nonneg_left (sq_nonneg _)
  have hT_nn : 0 ≤ matterT f := integral_nonneg fun x =>
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hN_nn : 0 ≤ normSq f := integral_nonneg fun x => density_nonnegative f x
  have hS : (sobBound 1 ^ 6).toReal ≤ (sobBound 1 ^ 6).toReal + 1 := by linarith
  have hS_nn : 0 ≤ (sobBound 1 ^ 6).toReal := ENNReal.toReal_nonneg
  have hre4_bd' : (∫ x, f.re.f x ^ 4) ^ 2 ≤ ((sobBound 1 ^ 6).toReal + 1) * normSq f * (matterT f) ^ 3 :=
    hre4_bd.trans (mul_le_mul (mul_le_mul hS hN_re (integral_nonneg fun _ => sq_nonneg _) (by positivity))
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hT_re 3)
      (pow_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) 3) (by positivity))
  have him4_bd' : (∫ x, f.im.f x ^ 4) ^ 2 ≤ ((sobBound 1 ^ 6).toReal + 1) * normSq f * (matterT f) ^ 3 :=
    him4_bd.trans (mul_le_mul (mul_le_mul hS hN_im (integral_nonneg fun _ => sq_nonneg _) (by positivity))
      (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hT_im 3)
      (pow_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) 3) (by positivity))
  have h_sq : (∫ x, density f x ^ 2) ^ 2 ≤ 8 * ((∫ x, f.re.f x ^ 4) ^ 2 + (∫ x, f.im.f x ^ 4) ^ 2) := by
    have hnn : 0 ≤ ∫ x, density f x ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have h1 := pow_le_pow_left₀ hnn hle_sum 2
    nlinarith [sq_nonneg ((∫ x, f.re.f x ^ 4) - (∫ x, f.im.f x ^ 4))]
  have hC0_sq : C0 ^ 2 = 16 * ((sobBound 1 ^ 6).toReal + 1) := Real.sq_sqrt (by positivity)
  rw [hC0_sq]
  linarith

private theorem flat_small_charge_no_bound (p : Parameters) :
    ∃ Q_low > 0, ∀ Q, 0 < Q → Q < Q_low →
      ∀ f : FlatDomain p, p.m * Q < flatFunctional p Q f := by
  obtain ⟨C_gn, hC_pos, hgn⟩ := flat_gn_sq_bound
  let C' := p.lam * p.b / 2 * C_gn
  have hC'_pos : 0 < C' := by
    have := p.lamPos; have := p.bPos; positivity
  let Q_low := mstar p / (C' * p.m)
  have hQ_low_pos : 0 < Q_low := by
    have := mstar_positive p; have := p.mPos; positivity
  refine ⟨Q_low, hQ_low_pos, fun Q hQ hQlt f => ?_⟩
  by_contra hle
  rw [not_lt] at hle
  have hb := flat_bounds_of_le p hQ f (by linarith : flatFunctional p Q f ≤ p.m * Q + 1)
  have hN_pos : 0 < normSq f.1 := f.2.1
  have hT_pos : 0 < matterT f.1 := by
    by_contra hT0
    have hT_nn : 0 ≤ matterT f.1 := integral_nonneg fun x =>
      Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hT_eq : matterT f.1 = 0 := le_antisymm (not_lt.mp hT0) hT_nn
    have hre0 : ∀ i : Fin 3, ∫ x, f.1.re.grad i x ^ 2 = 0 := by
      intro i
      have hi : Integrable (fun x => f.1.re.grad i x ^ 2) := by
        simpa [Real.norm_eq_abs, sq_abs] using (f.1.re.gradL2 i).integrable_sq
      have hle_T : ∫ x, f.1.re.grad i x ^ 2 ≤ matterT f.1 := by
        unfold matterT matterGradientSq
        have hint : ∀ j : Fin 3, Integrable (fun x => f.1.re.grad j x ^ 2 + f.1.im.grad j x ^ 2) := fun j =>
          Integrable.add
            (by simpa [Real.norm_eq_abs, sq_abs] using (f.1.re.gradL2 j).integrable_sq)
            (by simpa [Real.norm_eq_abs, sq_abs] using (f.1.im.gradL2 j).integrable_sq)
        rw [integral_finsetSum Finset.univ (fun j _ => hint j)]
        exact (integral_mono hi (hint i) fun x => le_add_of_nonneg_right (sq_nonneg _)).trans
          (Finset.single_le_sum (f := fun j : Fin 3 => ∫ x, f.1.re.grad j x ^ 2 + f.1.im.grad j x ^ 2)
            (fun _ _ => integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i))
      have hnn : 0 ≤ ∫ x, f.1.re.grad i x ^ 2 := integral_nonneg fun x => sq_nonneg (f.1.re.grad i x)
      linarith
    have him0 : ∀ i : Fin 3, ∫ x, f.1.im.grad i x ^ 2 = 0 := by
      intro i
      have hi : Integrable (fun x => f.1.im.grad i x ^ 2) := by
        simpa [Real.norm_eq_abs, sq_abs] using (f.1.im.gradL2 i).integrable_sq
      have hle_T : ∫ x, f.1.im.grad i x ^ 2 ≤ matterT f.1 := by
        unfold matterT matterGradientSq
        have hint : ∀ j : Fin 3, Integrable (fun x => f.1.re.grad j x ^ 2 + f.1.im.grad j x ^ 2) := fun j =>
          Integrable.add
            (by simpa [Real.norm_eq_abs, sq_abs] using (f.1.re.gradL2 j).integrable_sq)
            (by simpa [Real.norm_eq_abs, sq_abs] using (f.1.im.gradL2 j).integrable_sq)
        rw [integral_finsetSum Finset.univ (fun j _ => hint j)]
        exact (integral_mono hi (hint i) fun x => le_add_of_nonneg_left (sq_nonneg _)).trans
          (Finset.single_le_sum (f := fun j : Fin 3 => ∫ x, f.1.re.grad j x ^ 2 + f.1.im.grad j x ^ 2)
            (fun _ _ => integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i))
      have hnn : 0 ≤ ∫ x, f.1.im.grad i x ^ 2 := integral_nonneg fun x => sq_nonneg (f.1.im.grad i x)
      linarith
    have hN_re0 := realProfile_norm_zero_of_grad_zero f.1.re hre0
    have hN_im0 := realProfile_norm_zero_of_grad_zero f.1.im him0
    have hN0 : normSq f.1 = 0 := by
      unfold normSq density
      rw [integral_add
        (by simpa [Real.norm_eq_abs, sq_abs] using f.1.re.fL2.integrable_sq)
        (by simpa [Real.norm_eq_abs, sq_abs] using f.1.im.fL2.integrable_sq), hN_re0, hN_im0, add_zero]
    linarith
  obtain ⟨hdens2_int, hgn_f⟩ := hgn f.1
  have hgain_int : Integrable (flatGain p f.1) := flatGain_integrable p f
  have hV_eq : matterV p f.1 = p.m ^ 2 * normSq f.1 - ∫ x, flatGain p f.1 x := by
    have hsub : (fun x => potential p (density f.1 x)) =
        fun x => p.m ^ 2 * density f.1 x - flatGain p f.1 x := by
      ext x; unfold flatGain; ring
    unfold matterV normSq
    rw [hsub, integral_sub (f.2.2.1.const_mul (p.m ^ 2)) hgain_int, integral_const_mul]
  have hgain_le : ∫ x, flatGain p f.1 x ≤ (p.lam * p.b / 2) * ∫ x, density f.1 x ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono hgain_int (hdens2_int.const_mul _) fun x =>
      flatGain_le_sq p f.1 x
  have hamgm : p.m * Q ≤ Q ^ 2 / (4 * normSq f.1) + p.m ^ 2 * normSq f.1 := by
    have hsq : 0 ≤ (Q / (2 * Real.sqrt (normSq f.1)) - p.m * Real.sqrt (normSq f.1)) ^ 2 := sq_nonneg _
    have hsN : Real.sqrt (normSq f.1) ^ 2 = normSq f.1 := Real.sq_sqrt hN_pos.le
    have hden : Real.sqrt (normSq f.1) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
    have hid : (Q / (2 * Real.sqrt (normSq f.1)) - p.m * Real.sqrt (normSq f.1)) ^ 2 =
        Q ^ 2 / (4 * normSq f.1) + p.m ^ 2 * normSq f.1 - p.m * Q := by
      field_simp; rw [hsN]; ring
    linarith
  have hE_eq : flatFunctional p Q f = Q ^ 2 / (4 * normSq f.1) + matterT f.1 + matterV p f.1 := rfl
  have hT_le_gain : matterT f.1 ≤ ∫ x, flatGain p f.1 x := by linarith
  have hT_le_C' : matterT f.1 ≤ C' * Real.sqrt (normSq f.1 * matterT f.1) * matterT f.1 := by
    have hdens2_le : ∫ x, density f.1 x ^ 2 ≤ C_gn * Real.sqrt (normSq f.1 * (matterT f.1) ^ 3) := by
      have h1 : (∫ x, density f.1 x ^ 2) ^ 2 ≤ (C_gn * Real.sqrt (normSq f.1 * (matterT f.1) ^ 3)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hN_pos.le (pow_nonneg hT_pos.le 3))]
        linarith
      exact (abs_le_of_sq_le_sq' h1 (mul_nonneg hC_pos.le (Real.sqrt_nonneg _))).2
    have hsqrt_pow : Real.sqrt (normSq f.1 * (matterT f.1) ^ 3) =
        Real.sqrt (normSq f.1 * matterT f.1) * matterT f.1 := by
      rw [show normSq f.1 * (matterT f.1) ^ 3 = (normSq f.1 * matterT f.1) * (matterT f.1) ^ 2 by ring,
        Real.sqrt_mul (mul_nonneg hN_pos.le hT_pos.le), Real.sqrt_sq hT_pos.le]
    calc matterT f.1 ≤ (p.lam * p.b / 2) * ∫ x, density f.1 x ^ 2 := hT_le_gain.trans hgain_le
      _ ≤ (p.lam * p.b / 2) * (C_gn * (Real.sqrt (normSq f.1 * matterT f.1) * matterT f.1)) := by
          have := p.lamPos; have := p.bPos
          gcongr; rwa [hsqrt_pow] at hdens2_le
      _ = C' * Real.sqrt (normSq f.1 * matterT f.1) * matterT f.1 := by dsimp [C']; ring
  have h1_le : 1 ≤ C' * Real.sqrt (normSq f.1 * matterT f.1) := by
    have hmul : 1 * matterT f.1 ≤ (C' * Real.sqrt (normSq f.1 * matterT f.1)) * matterT f.1 := by
      linarith
    exact le_of_mul_le_mul_right hmul hT_pos
  have hN_ub : normSq f.1 ≤ p.m * Q / (mstar p) ^ 2 := by
    have hV_lb : mstar p ^ 2 * normSq f.1 ≤ matterV p f.1 := by
      unfold matterV normSq
      rw [← integral_const_mul]
      exact integral_mono (f.2.2.1.const_mul _) f.2.2.2.2 fun x =>
        concrete_potential_lower p (density f.1 x) (density_nonnegative f.1 x)
    have hQ_nn : 0 ≤ Q ^ 2 / (4 * normSq f.1) := by positivity
    have hm_nn : 0 ≤ matterT f.1 := hT_pos.le
    have hmst : 0 < (mstar p) ^ 2 := sq_pos_of_pos (mstar_positive p)
    rw [le_div_iff₀ hmst]
    linarith
  have hT_ub : matterT f.1 ≤ p.m * Q := by
    have hV_nn : 0 ≤ matterV p f.1 := integral_nonneg fun x =>
      (concrete_potential_lower p (density f.1 x) (density_nonnegative f.1 x)).trans'
        (mul_nonneg (sq_nonneg _) (density_nonnegative _ x))
    have hQ_nn : 0 ≤ Q ^ 2 / (4 * normSq f.1) := by positivity
    linarith
  have hNT_ub : normSq f.1 * matterT f.1 ≤ (p.m * Q / mstar p) ^ 2 := by
    calc normSq f.1 * matterT f.1 ≤ (p.m * Q / (mstar p) ^ 2) * (p.m * Q) :=
          mul_le_mul hN_ub hT_ub hT_pos.le (by have := mstar_positive p; have := p.mPos; positivity)
      _ = (p.m * Q / mstar p) ^ 2 := by ring
  have hsqrt_ub : Real.sqrt (normSq f.1 * matterT f.1) ≤ p.m * Q / mstar p := by
    calc Real.sqrt (normSq f.1 * matterT f.1) ≤ Real.sqrt ((p.m * Q / mstar p) ^ 2) :=
          Real.sqrt_le_sqrt hNT_ub
      _ = p.m * Q / mstar p :=
          Real.sqrt_sq (by have := mstar_positive p; have := p.mPos; positivity)
  have hcontra : 1 ≤ C' * (p.m * Q / mstar p) :=
    h1_le.trans (mul_le_mul_of_nonneg_left hsqrt_ub hC'_pos.le)
  have hQ_lt' : C' * (p.m * Q / mstar p) < 1 := by
    have hmst : 0 < mstar p := mstar_positive p
    rw [show C' * (p.m * Q / mstar p) = Q / Q_low by
      dsimp [Q_low]; have := p.mPos.ne'; have := hC'_pos.ne'; have := hmst.ne'; field_simp]
    exact (div_lt_one hQ_low_pos).mpr hQlt
  linarith

/-! ## Teil 2: Große Ladung und Schwellenstruktur -/

private theorem flat_large_charge_binding (p : Parameters) :
    ∃ Q_hi > 0, ∀ Q, Q_hi ≤ Q → flatInfimum p Q < p.m * Q := by
  let f0 := kollapsMatter kollapsDaten 1 (by norm_num)
  have hf0_adm : FlatAdmissible p f0 := (kollaps_admissible p kollapsDaten (by norm_num) 0).1
  have hN0 : 0 < normSq f0 := hf0_adm.1
  let f0_dom : FlatDomain p := ⟨f0, hf0_adm⟩
  have hgain_int : Integrable (flatGain p f0) := flatGain_integrable p f0_dom
  have hV0_lt : matterV p f0 < p.m ^ 2 * normSq f0 := by
    have hgain_pos : 0 < ∫ x, flatGain p f0 x := by
      by_contra hle
      have h0 : ∫ x, flatGain p f0 x = 0 :=
        le_antisymm (not_lt.mp hle) (integral_nonneg (flatGain_nn p f0))
      have hae := (integral_eq_zero_iff_of_nonneg_ae
        (ae_of_all _ (flatGain_nn p f0)) hgain_int).mp h0
      have hae_d : density f0 =ᵐ[volume] fun _ => 0 := by
        filter_upwards [hae] with x hx
        by_contra hne
        have hr : 0 < density f0 x := lt_of_le_of_ne (density_nonnegative f0 x) (Ne.symm hne)
        have hlog : Real.log (1 + p.b * density f0 x) < p.b * density f0 x := by
          have h1 := Real.log_lt_sub_one_of_pos (by have := p.bPos; positivity : 0 < 1 + p.b * density f0 x)
            (by have := p.bPos; linarith [mul_pos p.bPos hr])
          linarith
        have hpos : 0 < flatGain p f0 x := by
          unfold flatGain potential SSZPaper.saturatingPotential
          rw [← mstar_square]
          have hlam_pos : 0 < p.lam / p.b := div_pos p.lamPos p.bPos
          have hmul : p.lam / p.b * Real.log (1 + p.b * density f0 x) < p.lam / p.b * (p.b * density f0 x) :=
            mul_lt_mul_of_pos_left hlog hlam_pos
          have hbne : p.b ≠ 0 := p.bPos.ne'
          rw [show p.lam / p.b * (p.b * density f0 x) = p.lam * density f0 x by field_simp] at hmul
          nlinarith [mstar_square p]
        simp only [Pi.zero_apply] at hx
        linarith
      have hN0_zero : normSq f0 = 0 := by
        unfold normSq; rw [integral_congr_ae hae_d, integral_zero]
      linarith
    have hV_eq : matterV p f0 = p.m ^ 2 * normSq f0 - ∫ x, flatGain p f0 x := by
      have hsub : (fun x => potential p (density f0 x)) =
          fun x => p.m ^ 2 * density f0 x - flatGain p f0 x := by
        ext x; unfold flatGain; ring
      unfold matterV normSq
      rw [hsub, integral_sub (hf0_adm.2.1.const_mul (p.m ^ 2)) hgain_int, integral_const_mul]
    linarith
  have hV0_nn : 0 ≤ matterV p f0 := integral_nonneg fun x =>
    (concrete_potential_lower p (density f0 x) (density_nonnegative f0 x)).trans'
      (mul_nonneg (sq_nonneg _) (density_nonnegative _ x))
  let κ := Real.sqrt (matterV p f0 / normSq f0)
  have hκ_nn : 0 ≤ κ := Real.sqrt_nonneg _
  have hκ_lt : κ < p.m := by
    rw [← Real.sqrt_sq p.mPos.le]
    exact Real.sqrt_lt_sqrt (div_nonneg hV0_nn hN0.le) ((div_lt_iff₀ hN0).mpr hV0_lt)
  have hκ_pos : 0 < κ := by
    have hV0_pos : 0 < matterV p f0 := by
      have hmst : 0 < mstar p ^ 2 := sq_pos_of_pos (mstar_positive p)
      have hle : mstar p ^ 2 * normSq f0 ≤ matterV p f0 := by
        unfold matterV normSq; rw [← integral_const_mul]
        exact integral_mono (hf0_adm.2.1.const_mul _) hf0_adm.2.2.2 fun x =>
          concrete_potential_lower p (density f0 x) (density_nonnegative f0 x)
      nlinarith
    exact Real.sqrt_pos.mpr (div_pos hV0_pos hN0)
  let N0 := normSq f0
  let V0 := matterV p f0
  let T0 := matterT f0
  have hT0_nn : 0 ≤ T0 := integral_nonneg fun x =>
    Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  let Q_hi' := 1 + Real.sqrt ((T0 ^ 3 + 1) / (2 * κ * N0 * (p.m - κ) ^ 3))
  have hQ_hi'_pos : 0 < Q_hi' := by positivity
  refine ⟨Q_hi', hQ_hi'_pos, fun Q hQ_ge => ?_⟩
  have hQ_pos : 0 < Q := lt_of_lt_of_le hQ_hi'_pos hQ_ge
  let R : ℝ := (Q / (2 * κ * N0)) ^ (1 / 3 : ℝ)
  have hR_pos : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have hR3 : R ^ 3 = Q / (2 * κ * N0) := by
    rw [← Real.rpow_natCast R 3, ← Real.rpow_mul (by positivity)]
    norm_num
  let fR : FlatDomain p :=
    ⟨kollapsMatter kollapsDaten R hR_pos, (kollaps_admissible p kollapsDaten hR_pos 0).1⟩
  have hNR : normSq fR.1 = R ^ 3 * N0 := by
    have h1 := kollapsMatter_normSq kollapsDaten hR_pos
    have h2 := kollapsMatter_normSq kollapsDaten (by norm_num : (0 : ℝ) < 1)
    simp only [one_pow, one_mul] at h2
    change normSq (kollapsMatter kollapsDaten R hR_pos) = R ^ 3 * normSq f0
    rw [h1, h2]
  have hTR : matterT fR.1 = R * T0 := by
    have h1 := kollapsMatter_matterT kollapsDaten hR_pos
    have h2 := kollapsMatter_matterT kollapsDaten (by norm_num : (0 : ℝ) < 1)
    simp only [one_mul] at h2
    change matterT (kollapsMatter kollapsDaten R hR_pos) = R * matterT f0
    rw [h1, h2]
  have hVR : matterV p fR.1 = R ^ 3 * V0 := by
    have hV_scale : ∀ {r : ℝ} (hr : 0 < r),
        matterV p (kollapsMatter kollapsDaten r hr) = r ^ 3 * ∫ x, potential p (kollapsDaten.h x ^ 2) := by
      intro r hr
      unfold matterV
      have hd : density (kollapsMatter kollapsDaten r hr) = fun x => kollapsDaten.h (r⁻¹ • x) ^ 2 := by
        ext x; exact (kollapsMatter_density kollapsDaten hr) ▸ rfl
      rw [hd]
      exact integral_scale hr (fun x => potential p (kollapsDaten.h x ^ 2))
    have h1 := hV_scale hR_pos
    have h2 := hV_scale (by norm_num : (0 : ℝ) < 1)
    simp only [one_pow, one_mul] at h2
    change matterV p (kollapsMatter kollapsDaten R hR_pos) = R ^ 3 * matterV p f0
    rw [h1, h2]
  have hκ2 : V0 = κ ^ 2 * N0 := by
    change matterV p f0 = κ ^ 2 * normSq f0
    dsimp [κ]
    rw [Real.sq_sqrt (div_nonneg hV0_nn hN0.le)]
    field_simp [hN0.ne']
  have hquad : Q ^ 2 / (4 * normSq fR.1) + matterV p fR.1 = κ * Q := by
    rw [hNR, hVR, hR3, hκ2]
    have hN0_ne : N0 ≠ 0 := hN0.ne'
    have hκ_ne : κ ≠ 0 := hκ_pos.ne'
    field_simp
    ring
  have hT_lt : matterT fR.1 < (p.m - κ) * Q := by
    rw [hTR]
    have h3 : (R * T0) ^ 3 < ((p.m - κ) * Q) ^ 3 := by
      rw [mul_pow, hR3, mul_pow]
      have hQ_sq : (T0 ^ 3 + 1) / (2 * κ * N0 * (p.m - κ) ^ 3) < Q ^ 2 := by
        have h1 : Real.sqrt ((T0 ^ 3 + 1) / (2 * κ * N0 * (p.m - κ) ^ 3)) < Q := by
          linarith
        have h2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg ((T0 ^ 3 + 1) / (2 * κ * N0 * (p.m - κ) ^ 3))]) h1
        rwa [Real.sq_sqrt (by positivity)] at h2
      have hden_pos : 0 < 2 * κ * N0 * (p.m - κ) ^ 3 := by
        have : 0 < p.m - κ := sub_pos.mpr hκ_lt
        positivity
      have hmul := (div_lt_iff₀ hden_pos).mp hQ_sq
      calc Q / (2 * κ * N0) * T0 ^ 3
          < Q / (2 * κ * N0) * (T0 ^ 3 + 1) := by gcongr; linarith
        _ = Q * (T0 ^ 3 + 1) / (2 * κ * N0) := by ring
        _ < Q * (Q ^ 2 * (2 * κ * N0 * (p.m - κ) ^ 3)) / (2 * κ * N0) := by
            gcongr
        _ = (p.m - κ) ^ 3 * Q ^ 3 := by
            have hN0_ne : N0 ≠ 0 := hN0.ne'
            have hκ_ne : κ ≠ 0 := hκ_pos.ne'
            field_simp
    by_contra hle
    rw [not_lt] at hle
    have := pow_le_pow_left₀ (mul_nonneg (sub_nonneg.mpr hκ_lt.le) hQ_pos.le) hle 3
    linarith
  have hE_lt : flatFunctional p Q fR < p.m * Q := by
    change Q ^ 2 / (4 * normSq fR.1) + matterT fR.1 + matterV p fR.1 < p.m * Q
    linarith
  exact lt_of_le_of_lt ((flatInfimum_witness p hQ_pos).1 fR) hE_lt

def flatQc (p : Parameters) : ℝ :=
  sInf {Q : ℝ | 0 < Q ∧ flatInfimum p Q < p.m * Q}

theorem flatQc_pos (p : Parameters) : 0 < flatQc p := by
  obtain ⟨Q_low, hQ_low_pos, hsmall⟩ := flat_small_charge_no_bound p
  obtain ⟨Q_hi, hQ_hi_pos, hlarge⟩ := flat_large_charge_binding p
  have hne : {Q : ℝ | 0 < Q ∧ flatInfimum p Q < p.m * Q}.Nonempty :=
    ⟨Q_hi, hQ_hi_pos, hlarge Q_hi le_rfl⟩
  have hbd : ∀ Q ∈ {Q : ℝ | 0 < Q ∧ flatInfimum p Q < p.m * Q}, Q_low ≤ Q := by
    intro Q ⟨hQ, hlt⟩
    by_contra hlt_low
    rw [not_le] at hlt_low
    have hge : p.m * Q ≤ flatInfimum p Q := by
      by_contra hinf_lt
      rw [not_le] at hinf_lt
      obtain ⟨f, hf⟩ := (flatInfimum_witness p hQ).2 (p.m * Q - flatInfimum p Q) (by linarith)
      linarith [hsmall Q hQ hlt_low f]
    linarith
  exact lt_of_lt_of_le hQ_low_pos (le_csInf hne hbd)

theorem flatInfimum_eq_mQ_of_le_Qc (p : Parameters) {Q : ℝ} (hQ : 0 < Q) (hle : Q ≤ flatQc p) :
    flatInfimum p Q = p.m * Q := by
  have hle_mQ : flatInfimum p Q ≤ p.m * Q := flatInfimum_le_mQ p hQ
  refine le_antisymm hle_mQ ?_
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨Q_low, hQ_low_pos, hsmall⟩ := flat_small_charge_no_bound p
  have hbd : BddBelow {q : ℝ | 0 < q ∧ flatInfimum p q < p.m * q} :=
    ⟨Q_low, fun q ⟨hq, hqlt⟩ => by
      by_contra hlt_low
      rw [not_le] at hlt_low
      have hge : p.m * q ≤ flatInfimum p q := by
        by_contra hinf_lt
        rw [not_le] at hinf_lt
        obtain ⟨f, hf⟩ := (flatInfimum_witness p hq).2 (p.m * q - flatInfimum p q) (by linarith)
        linarith [hsmall q hq hlt_low f]
      linarith⟩
  have hmem : Q ∈ {q : ℝ | 0 < q ∧ flatInfimum p q < p.m * q} := ⟨hQ, hlt⟩
  have hQc_le : flatQc p ≤ Q := csInf_le hbd hmem
  have hQc_eq : Q = flatQc p := le_antisymm hle hQc_le
  have hcont := flatInfimum_continuous_at p hQ
  let δ := (p.m * Q - flatInfimum p Q) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨ε, hε, hball⟩ := hcont δ hδ
  let η := min (Q / 2) (min (ε / 2) (δ / (2 * p.m)))
  have hη : 0 < η := by
    have := p.mPos; positivity
  let Q' := Q - η
  have hQ'pos : 0 < Q' := by
    have : η ≤ Q / 2 := min_le_left _ _
    linarith
  have hdist : |Q' - Q| < ε := by
    rw [abs_of_neg (by linarith)]
    have : η ≤ ε / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have hval := hball Q' hQ'pos hdist
  have hQ'lt : flatInfimum p Q' < p.m * Q' := by
    have h1 : flatInfimum p Q' < flatInfimum p Q + δ := (abs_lt.mp hval).2 |> fun h => by linarith
    have h2 : η ≤ δ / (2 * p.m) := (min_le_right _ _).trans (min_le_right _ _)
    have h3 : p.m * η ≤ δ / 2 := by
      have hm := p.mPos
      calc p.m * η ≤ p.m * (δ / (2 * p.m)) := mul_le_mul_of_nonneg_left h2 hm.le
        _ = δ / 2 := by field_simp [hm.ne']
    dsimp [Q', δ] at *
    linarith
  have hQc_le' : flatQc p ≤ Q' := csInf_le hbd ⟨hQ'pos, hQ'lt⟩
  linarith

theorem flatInfimum_lt_mQ_of_Qc_lt (p : Parameters) {Q : ℝ} (hQ : flatQc p < Q) :
    flatInfimum p Q < p.m * Q := by
  have hne : {q : ℝ | 0 < q ∧ flatInfimum p q < p.m * q}.Nonempty := by
    obtain ⟨Q_hi, hQ_hi_pos, hlarge⟩ := flat_large_charge_binding p
    exact ⟨Q_hi, hQ_hi_pos, hlarge Q_hi le_rfl⟩
  obtain ⟨q, ⟨hq_pos, hq_lt⟩, hq_le⟩ := exists_lt_of_csInf_lt hne hQ
  have ht1 : 1 < Q / q := by rw [one_lt_div hq_pos]; exact hq_le
  have h_le_t := flatInfimum_strict_scaling p hq_pos ht1 hq_lt
  have hq_ne : q ≠ 0 := hq_pos.ne'
  rw [show Q / q * q = Q by field_simp] at h_le_t
  have hmul : Q / q * flatInfimum p q < Q / q * (p.m * q) :=
    mul_lt_mul_of_pos_left hq_lt (div_pos (lt_trans (flatQc_pos p) hQ) hq_pos)
  rw [show Q / q * (p.m * q) = p.m * Q by field_simp] at hmul
  exact h_le_t.trans hmul

theorem flat_no_minimum_below_Qc (p : Parameters) {Q : ℝ} (hQ : 0 < Q) (hlt : Q < flatQc p) :
    ¬ ∃ f : FlatDomain p, SSZPaper.GlobalMinimum (flatFunctional p Q) f := by
  rintro ⟨f, hf⟩
  have hE_eq : flatFunctional p Q f = p.m * Q := by
    have hinf := flatInfimum_witness p hQ
    have h1 : flatFunctional p Q f ≤ flatInfimum p Q := by
      by_contra hgt
      rw [not_le] at hgt
      obtain ⟨g, hg⟩ := hinf.2 (flatFunctional p Q f - flatInfimum p Q) (by linarith)
      linarith [hf g]
    exact le_antisymm (h1.trans_eq (flatInfimum_eq_mQ_of_le_Qc p hQ hlt.le))
      ((flatInfimum_eq_mQ_of_le_Qc p hQ hlt.le) ▸ hinf.1 f)
  let t := (Q + flatQc p) / (2 * Q)
  have ht1 : 1 < t := by
    dsimp [t]; rw [one_lt_div (by positivity)]; linarith
  have htQ_lt : t * Q < flatQc p := by
    dsimp [t]; field_simp [hQ.ne']; linarith
  have htQ_pos : 0 < t * Q := mul_pos (by linarith) hQ
  have hsc := flat_scale_eq p (Q := Q) ht1 f
  have hdef_pos : 0 < ∫ x, flatDefect p t f.1 x := by
    by_contra hle
    have hdef_int : Integrable (flatDefect p t f.1) := flatDefect_integrable p ht1 f
    have h0 : ∫ x, flatDefect p t f.1 x = 0 :=
      le_antisymm (not_lt.mp hle) (integral_nonneg (flatDefect_nn p ht1 f.1))
    have hae := (integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ (flatDefect_nn p ht1 f.1)) hdef_int).mp h0
    have hae_d : density f.1 =ᵐ[volume] fun _ => 0 := by
      filter_upwards [hae] with x hx
      by_contra hne
      have hr : 0 < density f.1 x := lt_of_le_of_ne (density_nonnegative f.1 x) (Ne.symm hne)
      have hpos : 0 < flatDefect p t f.1 x := by
        let r := density f.1 x
        have hb := p.bPos
        have hl := p.lamPos
        have hlog : Real.log (1 + p.b * r) < p.b * r := by
          have h1 := Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + p.b * r) (by linarith [mul_pos hb hr])
          linarith
        have hgain_pos : 0 < flatGain p f.1 x := by
          unfold flatGain potential SSZPaper.saturatingPotential
          rw [← mstar_square]
          have hlam_pos : 0 < p.lam / p.b := div_pos hl hb
          have hmul : p.lam / p.b * Real.log (1 + p.b * r) < p.lam / p.b * (p.b * r) :=
            mul_lt_mul_of_pos_left hlog hlam_pos
          have hbne : p.b ≠ 0 := hb.ne'
          rw [show p.lam / p.b * (p.b * r) = p.lam * r by field_simp] at hmul
          change 0 < p.m ^ 2 * r - (mstar p ^ 2 * r + p.lam / p.b * Real.log (1 + p.b * r))
          nlinarith [mstar_square p]
        have hg : flatGain p f.1 x = p.lam / p.b * logGain (p.b * r) := by
          unfold flatGain potential SSZPaper.saturatingPotential logGain
          dsimp only [r]; field_simp [hb.ne']; ring
        have hd_eq : flatDefect p t f.1 x = p.lam / p.b * logDefect t (p.b * r) := by
          unfold flatDefect potential SSZPaper.saturatingPotential logDefect
          dsimp only [r]; field_simp [hb.ne']; ring
        have hc : logGain (p.b * r) ≤ coeff p t r * logDefect t (p.b * r) := by
          rw [coeff, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
          exact logGain_le_defect ht1 (by positivity) (mul_le_mul_of_nonneg_left le_rfl hb.le)
        have hle_def : flatGain p f.1 x ≤ coeff p t r * flatDefect p t f.1 x := by
          rw [hg, hd_eq]
          convert mul_le_mul_of_nonneg_left hc (div_nonneg hl.le hb.le) using 1
          ring
        have hcoeff_pos : 0 < coeff p t r := by unfold coeff; positivity
        by_contra hle_d
        rw [not_lt] at hle_d
        have : coeff p t r * flatDefect p t f.1 x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hcoeff_pos.le hle_d
        linarith
      simp only [Pi.zero_apply] at hx
      linarith
    have hN0 : normSq f.1 = 0 := by unfold normSq; rw [integral_congr_ae hae_d, integral_zero]
    linarith [f.2.1]
  have hinf_le : flatInfimum p (t * Q) ≤ flatFunctional p (t * Q) (scaleFlat p ht1 f) :=
    (flatInfimum_witness p htQ_pos).1 _
  have hmQ_eq : flatInfimum p (t * Q) = p.m * (t * Q) :=
    flatInfimum_eq_mQ_of_le_Qc p htQ_pos htQ_lt.le
  rw [hE_eq] at hsc
  linarith [show t * (p.m * Q) = p.m * (t * Q) by ring]

theorem flat_minimum_above_Qc (p : Parameters) {Q : ℝ} (hlt : flatQc p < Q) :
    ∃ f : FlatDomain p, SSZPaper.GlobalMinimum (flatFunctional p Q) f := by
  have hQ : 0 < Q := lt_trans (flatQc_pos p) hlt
  have he_lt : flatInfimum p Q < p.m * Q := flatInfimum_lt_mQ_of_Qc_lt p hlt
  have hw := flatInfimum_witness p hQ
  have hex : ∀ n : ℕ, ∃ f : FlatDomain p, flatFunctional p Q f < flatInfimum p Q + 1 / ((n : ℝ) + 1) :=
    fun n => hw.2 (1 / ((n : ℝ) + 1)) (by positivity)
  choose seq hseq using hex
  have hmin : MinimizingSequence (flatFunctional p Q) (flatInfimum p Q) seq := by
    refine ⟨hw, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hw.1 (seq n)))]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    linarith [hseq n]
  obtain ⟨f, _, _, _, hf_min, _⟩ := flat_compactness_target p Q hQ (flatInfimum p Q) he_lt seq hmin
  exact ⟨f, hf_min⟩

/-! ## Teil 3: Kritischer Endpunkt `Q = flatQc p` und Abschluss von T01 -/

private theorem flat_masked_ball_density_tendsto
    (v : ℕ → MatterProfile) (fLim : MatterProfile)
    {K : ℝ} (_hK_nn : 0 ≤ K)
    (hre_bd : ∀ k, ∫ x, (v k).re.f x ^ 2 ≤ K)
    (him_bd : ∀ k, ∫ x, (v k).im.f x ^ 2 ≤ K)
    (hgre_bd : ∀ k i, ∫ x, (v k).re.grad i x ^ 2 ≤ K)
    (hgim_bd : ∀ k i, ∫ x, (v k).im.grad i x ^ 2 ≤ K)
    (hw_re : ∀ w : Lp ℝ 2 (volume : Measure Space),
      Tendsto (fun k => inner ℝ ((v k).re.fL2.toLp _) w) atTop (𝓝 (inner ℝ (fLim.re.fL2.toLp _) w)))
    (hw_im : ∀ w : Lp ℝ 2 (volume : Measure Space),
      Tendsto (fun k => inner ℝ ((v k).im.fL2.toLp _) w) atTop (𝓝 (inner ℝ (fLim.im.fL2.toLp _) w)))
    {R : ℝ} (hR : 0 < R) :
    Tendsto (fun k => ∫ x in EuBall 0 R, density (v k) x) atTop
      (𝓝 (∫ x in EuBall 0 R, density fLim x)) := by
  let m := radialMask (0 : Space) R hR
  obtain ⟨C_W, hC_W, hW⟩ := radialWindow_bound
  have hmask_real : ∀ (un : ℕ → RealProfile) (uLim : RealProfile),
      (∀ k, ∫ x, (un k).f x ^ 2 ≤ K) →
      (∀ k i, ∫ x, (un k).grad i x ^ 2 ≤ K) →
      (∀ w : Lp ℝ 2 (volume : Measure Space),
        Tendsto (fun k => inner ℝ ((un k).fL2.toLp _) w) atTop (𝓝 (inner ℝ (uLim.fL2.toLp _) w))) →
      Tendsto (fun k => ∫ x, ((maskedReal m (un k)).f x - (maskedReal m uLim).f x) ^ 2) atTop (𝓝 0) := by
    intro un uLim hu_bd hgu_bd hwu
    have hK_bd : ∀ k, ∫ x, (maskedReal m (un k)).f x ^ 2 ≤ K := fun k => by
      have hi1 : Integrable (fun x => (maskedReal m (un k)).f x ^ 2) := by
        simpa [Real.norm_eq_abs, sq_abs] using (maskedReal m (un k)).fL2.integrable_sq
      have hi2 : Integrable (fun x => (un k).f x ^ 2) := by
        simpa [Real.norm_eq_abs, sq_abs] using (un k).fL2.integrable_sq
      refine (integral_mono hi1 hi2 fun x => ?_).trans (hu_bd k)
      change (m.a x * (un k).f x) ^ 2 ≤ (un k).f x ^ 2
      rw [mul_pow]
      exact mul_le_of_le_one_left (sq_nonneg _) (by
        have h1 := (m.bounds x).1; have h2 := (m.bounds x).2; nlinarith)
    have hK_grad : ∀ k i, ∫ x, (maskedReal m (un k)).grad i x ^ 2 ≤
        (2 + 2 * (C_W / R) ^ 2) * K := fun k i => by
      have hi1 : Integrable (fun x => (maskedReal m (un k)).grad i x ^ 2) := by
        simpa [Real.norm_eq_abs, sq_abs] using ((maskedReal m (un k)).gradL2 i).integrable_sq
      have hi2 : Integrable (fun x => 2 * (un k).grad i x ^ 2 + 2 * (C_W / R) ^ 2 * (un k).f x ^ 2) :=
        ((show Integrable (fun x => (un k).grad i x ^ 2) by
            simpa [Real.norm_eq_abs, sq_abs] using ((un k).gradL2 i).integrable_sq).const_mul 2).add
          ((show Integrable (fun x => (un k).f x ^ 2) by
            simpa [Real.norm_eq_abs, sq_abs] using (un k).fL2.integrable_sq).const_mul _)
      have hmono := integral_mono hi1 hi2 fun x => by
        change (m.a x * (un k).grad i x + partialD m.a i x * (un k).f x) ^ 2 ≤
          2 * (un k).grad i x ^ 2 + 2 * (C_W / R) ^ 2 * (un k).f x ^ 2
        have h1 : (m.a x * (un k).grad i x) ^ 2 ≤ (un k).grad i x ^ 2 := by
          rw [mul_pow]
          exact mul_le_of_le_one_left (sq_nonneg _) (by
            have := (m.bounds x).1; have := (m.bounds x).2; nlinarith)
        have h2 : (partialD m.a i x * (un k).f x) ^ 2 ≤ (C_W / R) ^ 2 * (un k).f x ^ 2 := by
          rw [mul_pow]
          have hd := radialMask_deriv hW (0 : Space) hR i x
          have hd2 : partialD m.a i x ^ 2 ≤ (C_W / R) ^ 2 := by
            rw [← sq_abs (partialD m.a i x)]
            exact sq_le_sq' (by linarith [abs_nonneg (partialD m.a i x), div_nonneg hC_W.le hR.le]) hd
          exact mul_le_mul_of_nonneg_right hd2 (sq_nonneg _)
        nlinarith [sq_nonneg (m.a x * (un k).grad i x - partialD m.a i x * (un k).f x)]
      have hi_g : Integrable (fun x => (un k).grad i x ^ 2) volume :=
        by simpa [Real.norm_eq_abs, sq_abs] using ((un k).gradL2 i).integrable_sq
      have hi_f : Integrable (fun x => (un k).f x ^ 2) volume :=
        by simpa [Real.norm_eq_abs, sq_abs] using (un k).fL2.integrable_sq
      have hsplit : ∫ x, (2 * (un k).grad i x ^ 2 + 2 * (C_W / R) ^ 2 * (un k).f x ^ 2) =
          2 * (∫ x, (un k).grad i x ^ 2) + 2 * (C_W / R) ^ 2 * (∫ x, (un k).f x ^ 2) := by
        rw [integral_add (hi_g.const_mul 2) (hi_f.const_mul (2 * (C_W / R) ^ 2)),
            integral_const_mul, integral_const_mul]
      rw [hsplit] at hmono
      have hk1 := hgu_bd k i
      have hk2 := hu_bd k
      have hc2 : 0 ≤ (C_W / R) ^ 2 := sq_nonneg _
      nlinarith
    have htight_m : ∀ ε > 0, ∃ R' > 0, ∀ k,
        ∫ x in (EuBall 0 R')ᶜ, (maskedReal m (un k)).f x ^ 2 < ε := fun ε hε => by
      refine ⟨2 * R, by positivity, fun k => ?_⟩
      have hzero : ∫ x in (EuBall 0 (2 * R))ᶜ, (maskedReal m (un k)).f x ^ 2 = 0 := by
        refine setIntegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x hx => ?_)
        have hma := (radialMask_outside (a := (0 : Space)) hR hx).1
        simp [maskedReal, m, hma]
      rw [hzero]; exact hε
    have hweak_m : ∀ w : Lp ℝ 2 (volume : Measure Space),
        Tendsto (fun k => inner ℝ ((maskedReal m (un k)).fL2.toLp _) w) atTop
          (𝓝 (inner ℝ ((maskedReal m uLim).fL2.toLp _) w)) := by
      intro w
      have hmw_mem : MemLp (fun x => m.a x * w x) 2 volume := by
        refine (Lp.memLp w).norm.mono' ?_ (Eventually.of_forall fun x => ?_)
        · exact ((m.smooth.continuous.aestronglyMeasurable).mul (Lp.memLp w).aestronglyMeasurable)
        · simp only [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
            ⟨by linarith [(m.bounds x).1], (m.bounds x).2⟩)
      have heq_n : ∀ k, inner ℝ ((maskedReal m (un k)).fL2.toLp _) w =
          inner ℝ ((un k).fL2.toLp _) (hmw_mem.toLp _) := fun k => by
        rw [L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(maskedReal m (un k)).fL2.coeFn_toLp, (un k).fL2.coeFn_toLp, hmw_mem.coeFn_toLp] with x h0 h1 h2
        simp only [RCLike.inner_apply, conj_trivial]
        rw [h0, h1, h2]
        change w x * (m.a x * (un k).f x) = (m.a x * w x) * (un k).f x
        ring
      have heq_lim : inner ℝ ((maskedReal m uLim).fL2.toLp _) w =
          inner ℝ (uLim.fL2.toLp _) (hmw_mem.toLp _) := by
        rw [L2.inner_def, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(maskedReal m uLim).fL2.coeFn_toLp, uLim.fL2.coeFn_toLp, hmw_mem.coeFn_toLp] with x h0 h1 h2
        simp only [RCLike.inner_apply, conj_trivial]
        rw [h0, h1, h2]
        change w x * (m.a x * uLim.f x) = (m.a x * w x) * uLim.f x
        ring
      simp_rw [heq_n, heq_lim]
      exact hwu (hmw_mem.toLp _)
    exact h1_tight_weak_implies_strong_L2
      (fun k => (maskedReal m (un k)).f) (fun k => (maskedReal m (un k)).grad)
      (maskedReal m uLim).f
      (fun k => (maskedReal m (un k)).fL2) (fun k i => (maskedReal m (un k)).gradL2 i)
      (maskedReal m uLim).fL2
      (fun k => (maskedReal m (un k)).weak)
      ⟨K, hK_bd⟩ ⟨(2 + 2 * (C_W / R) ^ 2) * K, hK_grad⟩ htight_m hweak_m
  have hre_s := hmask_real (fun k => (v k).re) fLim.re hre_bd hgre_bd hw_re
  have him_s := hmask_real (fun k => (v k).im) fLim.im him_bd hgim_bd hw_im
  have hL1 := flat_density_L1_tendsto_of_L2 (fun k => maskedMatter m (v k)) (maskedMatter m fLim)
    hre_s him_s
  have h0 : Tendsto (fun k => |(∫ x in EuBall 0 R, density (v k) x) -
      (∫ x in EuBall 0 R, density fLim x)|) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hL1
      (fun _ => abs_nonneg _) (fun k => ?_)
    have heq_k : ∫ x in EuBall 0 R, density (v k) x =
        ∫ x in EuBall 0 R, density (maskedMatter m (v k)) x := by
      refine setIntegral_congr_ae (measurableSet_EuBall _ _) (Eventually.of_forall fun x hx => ?_)
      have h1 := (radialMask_inside (a := (0 : Space)) hR hx).1
      simp [maskedMatter, maskedReal, density, m, h1]
    have heq_lim : ∫ x in EuBall 0 R, density fLim x =
        ∫ x in EuBall 0 R, density (maskedMatter m fLim) x := by
      refine setIntegral_congr_ae (measurableSet_EuBall _ _) (Eventually.of_forall fun x hx => ?_)
      have h1 := (radialMask_inside (a := (0 : Space)) hR hx).1
      simp [maskedMatter, maskedReal, density, m, h1]
    rw [heq_k, heq_lim]
    have hi_k : Integrable (density (maskedMatter m (v k))) :=
      Integrable.add
        (by simpa [Real.norm_eq_abs, sq_abs] using (maskedMatter m (v k)).re.fL2.integrable_sq)
        (by simpa [Real.norm_eq_abs, sq_abs] using (maskedMatter m (v k)).im.fL2.integrable_sq)
    have hi_lim : Integrable (density (maskedMatter m fLim)) :=
      Integrable.add
        (by simpa [Real.norm_eq_abs, sq_abs] using (maskedMatter m fLim).re.fL2.integrable_sq)
        (by simpa [Real.norm_eq_abs, sq_abs] using (maskedMatter m fLim).im.fL2.integrable_sq)
    rw [← integral_sub hi_k.integrableOn hi_lim.integrableOn]
    exact abs_integral_le_integral_abs.trans
      (setIntegral_le_integral (hi_k.sub hi_lim).norm (Eventually.of_forall fun _ => abs_nonneg _))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h0)

set_option maxHeartbeats 1600000 in
theorem flat_endpoint_minimum (p : Parameters) :
    ∃ f : FlatDomain p, SSZPaper.GlobalMinimum (flatFunctional p (flatQc p)) f := by
  have hQc_pos : 0 < flatQc p := flatQc_pos p
  let Qn : ℕ → ℝ := fun n => flatQc p + 1 / ((n : ℝ) + 1)
  have hQn_gt : ∀ n, flatQc p < Qn n := fun n => by
    dsimp [Qn]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  have hQn_le : ∀ n, Qn n ≤ flatQc p + 1 := fun n => by
    dsimp [Qn]
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    linarith
  have hex : ∀ n : ℕ, ∃ f : FlatDomain p, SSZPaper.GlobalMinimum (flatFunctional p (Qn n)) f :=
    fun n => flat_minimum_above_Qc p (hQn_gt n)
  choose fn hfn using hex
  have hfn_lt : ∀ n, flatFunctional p (Qn n) (fn n) < p.m * Qn n := fun n => by
    have hinf := flatInfimum_witness p (lt_trans hQc_pos (hQn_gt n))
    have heq : flatFunctional p (Qn n) (fn n) = flatInfimum p (Qn n) := by
      refine le_antisymm ?_ (hinf.1 (fn n))
      by_contra hgt
      rw [not_le] at hgt
      obtain ⟨g, hg⟩ := hinf.2 (flatFunctional p (Qn n) (fn n) - flatInfimum p (Qn n)) (by linarith)
      linarith [hfn n g]
    rw [heq]
    exact flatInfimum_lt_mQ_of_Qc_lt p (hQn_gt n)
  let M_bd := p.m * (flatQc p + 1)
  have hM_bd_pos : 0 < M_bd := by have := p.mPos; positivity
  have hfn_bd : ∀ n, flatFunctional p (Qn n) (fn n) ≤ M_bd := fun n =>
    (hfn_lt n).le.trans (mul_le_mul_of_nonneg_left (hQn_le n) p.mPos.le)
  let N_max := M_bd / (mstar p) ^ 2
  let T_max := M_bd
  let N_min := (flatQc p) ^ 2 / (4 * M_bd)
  have hN_min_pos : 0 < N_min := by positivity
  have hN_ub : ∀ n, normSq (fn n).1 ≤ N_max := fun n => by
    -- Direct from `mstar^2 * N ≤ V ≤ E ≤ M_bd`:
    have hV_lb : mstar p ^ 2 * normSq (fn n).1 ≤ matterV p (fn n).1 := by
      unfold matterV normSq; rw [← integral_const_mul]
      exact integral_mono ((fn n).2.2.1.const_mul _) (fn n).2.2.2.2 fun x =>
        concrete_potential_lower p (density (fn n).1 x) (density_nonnegative (fn n).1 x)
    have hQ_nn : 0 ≤ Qn n ^ 2 / (4 * normSq (fn n).1) := div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (fn n).2.1.le)
    have hT_nn : 0 ≤ matterT (fn n).1 := integral_nonneg fun x =>
      Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hmst : 0 < mstar p ^ 2 := sq_pos_of_pos (mstar_positive p)
    rw [le_div_iff₀ hmst]
    have hE := hfn_bd n
    change Qn n ^ 2 / (4 * normSq (fn n).1) + matterT (fn n).1 + matterV p (fn n).1 ≤ M_bd at hE
    linarith
  have hT_ub : ∀ n, matterT (fn n).1 ≤ T_max := fun n => by
    have hQ_nn : 0 ≤ Qn n ^ 2 / (4 * normSq (fn n).1) := div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (fn n).2.1.le)
    have hV_nn : 0 ≤ matterV p (fn n).1 := integral_nonneg fun x =>
      (concrete_potential_lower p (density (fn n).1 x) (density_nonnegative (fn n).1 x)).trans'
        (mul_nonneg (sq_nonneg _) (density_nonnegative _ x))
    have hE := hfn_bd n
    change Qn n ^ 2 / (4 * normSq (fn n).1) + matterT (fn n).1 + matterV p (fn n).1 ≤ M_bd at hE
    linarith
  have hN_lb : ∀ n, N_min ≤ normSq (fn n).1 := fun n => by
    have hT_nn : 0 ≤ matterT (fn n).1 := integral_nonneg fun x =>
      Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hV_nn : 0 ≤ matterV p (fn n).1 := integral_nonneg fun x =>
      (concrete_potential_lower p (density (fn n).1 x) (density_nonnegative (fn n).1 x)).trans'
        (mul_nonneg (sq_nonneg _) (density_nonnegative _ x))
    have hE := hfn_bd n
    change Qn n ^ 2 / (4 * normSq (fn n).1) + matterT (fn n).1 + matterV p (fn n).1 ≤ M_bd at hE
    have hQ_le : Qn n ^ 2 / (4 * normSq (fn n).1) ≤ M_bd := by linarith
    have h1 : Qn n ^ 2 / (4 * M_bd) ≤ normSq (fn n).1 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (mul_pos (by norm_num) (fn n).2.1)] at hQ_le
      linarith
    have hq_sq : (flatQc p) ^ 2 ≤ Qn n ^ 2 :=
      sq_le_sq' (by linarith [hQn_gt n]) (hQn_gt n).le
    exact (div_le_div_of_nonneg_right hq_sq (by positivity)).trans h1
  obtain ⟨C_gn, hC_gn_pos, hgn⟩ := flat_gn_sq_bound
  let C' := p.lam * p.b / 2 * C_gn
  have hC'_pos : 0 < C' := by have := p.lamPos; have := p.bPos; positivity
  let c_T := 1 / (C' ^ 2 * N_max)
  have hc_T_pos : 0 < c_T := by
    have hmst : 0 < mstar p ^ 2 := sq_pos_of_pos (mstar_positive p)
    have hN_max_pos : 0 < N_max := div_pos hM_bd_pos hmst
    positivity
  have hT_lb : ∀ n, c_T ≤ matterT (fn n).1 := fun n => by
    have hN_pos : 0 < normSq (fn n).1 := (fn n).2.1
    have hT_pos : 0 < matterT (fn n).1 := by
      by_contra hT0
      have hT_nn : 0 ≤ matterT (fn n).1 := integral_nonneg fun x =>
        Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
      have hT_eq : matterT (fn n).1 = 0 := le_antisymm (not_lt.mp hT0) hT_nn
      have hre0 : ∀ i : Fin 3, ∫ x, (fn n).1.re.grad i x ^ 2 = 0 := fun i => by
        have hi : Integrable (fun x => (fn n).1.re.grad i x ^ 2) := by
          simpa [Real.norm_eq_abs, sq_abs] using ((fn n).1.re.gradL2 i).integrable_sq
        have hint : ∀ j : Fin 3, Integrable (fun x => (fn n).1.re.grad j x ^ 2 + (fn n).1.im.grad j x ^ 2) := fun j =>
          Integrable.add
            (by simpa [Real.norm_eq_abs, sq_abs] using ((fn n).1.re.gradL2 j).integrable_sq)
            (by simpa [Real.norm_eq_abs, sq_abs] using ((fn n).1.im.gradL2 j).integrable_sq)
        have hle_T : ∫ x, (fn n).1.re.grad i x ^ 2 ≤ matterT (fn n).1 := by
          unfold matterT matterGradientSq
          rw [integral_finsetSum Finset.univ (fun j _ => hint j)]
          exact (integral_mono hi (hint i) fun x => le_add_of_nonneg_right (sq_nonneg _)).trans
            (Finset.single_le_sum (f := fun j : Fin 3 => ∫ x, (fn n).1.re.grad j x ^ 2 + (fn n).1.im.grad j x ^ 2)
              (fun _ _ => integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i))
        have hnn : 0 ≤ ∫ x, (fn n).1.re.grad i x ^ 2 := integral_nonneg fun x => sq_nonneg ((fn n).1.re.grad i x)
        linarith
      have him0 : ∀ i : Fin 3, ∫ x, (fn n).1.im.grad i x ^ 2 = 0 := fun i => by
        have hi : Integrable (fun x => (fn n).1.im.grad i x ^ 2) := by
          simpa [Real.norm_eq_abs, sq_abs] using ((fn n).1.im.gradL2 i).integrable_sq
        have hint : ∀ j : Fin 3, Integrable (fun x => (fn n).1.re.grad j x ^ 2 + (fn n).1.im.grad j x ^ 2) := fun j =>
          Integrable.add
            (by simpa [Real.norm_eq_abs, sq_abs] using ((fn n).1.re.gradL2 j).integrable_sq)
            (by simpa [Real.norm_eq_abs, sq_abs] using ((fn n).1.im.gradL2 j).integrable_sq)
        have hle_T : ∫ x, (fn n).1.im.grad i x ^ 2 ≤ matterT (fn n).1 := by
          unfold matterT matterGradientSq
          rw [integral_finsetSum Finset.univ (fun j _ => hint j)]
          exact (integral_mono hi (hint i) fun x => le_add_of_nonneg_left (sq_nonneg _)).trans
            (Finset.single_le_sum (f := fun j : Fin 3 => ∫ x, (fn n).1.re.grad j x ^ 2 + (fn n).1.im.grad j x ^ 2)
              (fun _ _ => integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i))
        have hnn : 0 ≤ ∫ x, (fn n).1.im.grad i x ^ 2 := integral_nonneg fun x => sq_nonneg ((fn n).1.im.grad i x)
        linarith
      have hN0 : normSq (fn n).1 = 0 := by
        unfold normSq density
        rw [integral_add
          (by simpa [Real.norm_eq_abs, sq_abs] using (fn n).1.re.fL2.integrable_sq)
          (by simpa [Real.norm_eq_abs, sq_abs] using (fn n).1.im.fL2.integrable_sq),
          realProfile_norm_zero_of_grad_zero _ hre0,
          realProfile_norm_zero_of_grad_zero _ him0, add_zero]
      linarith
    obtain ⟨hdens2_int, hgn_f⟩ := hgn (fn n).1
    have hgain_int := flatGain_integrable p (fn n)
    have hV_eq : matterV p (fn n).1 = p.m ^ 2 * normSq (fn n).1 - ∫ x, flatGain p (fn n).1 x := by
      have hsub : (fun x => potential p (density (fn n).1 x)) =
          fun x => p.m ^ 2 * density (fn n).1 x - flatGain p (fn n).1 x := by
        ext x; unfold flatGain; ring
      unfold matterV normSq
      rw [hsub, integral_sub ((fn n).2.2.1.const_mul (p.m ^ 2)) hgain_int, integral_const_mul]
    have hgain_le : ∫ x, flatGain p (fn n).1 x ≤ (p.lam * p.b / 2) * ∫ x, density (fn n).1 x ^ 2 := by
      rw [← integral_const_mul]
      exact integral_mono hgain_int (hdens2_int.const_mul _) fun x => flatGain_le_sq p (fn n).1 x
    have hamgm : p.m * Qn n ≤ Qn n ^ 2 / (4 * normSq (fn n).1) + p.m ^ 2 * normSq (fn n).1 := by
      have hsq : 0 ≤ (Qn n / (2 * Real.sqrt (normSq (fn n).1)) - p.m * Real.sqrt (normSq (fn n).1)) ^ 2 := sq_nonneg _
      have hsN : Real.sqrt (normSq (fn n).1) ^ 2 = normSq (fn n).1 := Real.sq_sqrt hN_pos.le
      have hden : Real.sqrt (normSq (fn n).1) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
      have hid : (Qn n / (2 * Real.sqrt (normSq (fn n).1)) - p.m * Real.sqrt (normSq (fn n).1)) ^ 2 =
          Qn n ^ 2 / (4 * normSq (fn n).1) + p.m ^ 2 * normSq (fn n).1 - p.m * Qn n := by
        field_simp; rw [hsN]; ring
      linarith
    have hE_lt := hfn_lt n
    change Qn n ^ 2 / (4 * normSq (fn n).1) + matterT (fn n).1 + matterV p (fn n).1 < p.m * Qn n at hE_lt
    have hT_le_gain : matterT (fn n).1 ≤ ∫ x, flatGain p (fn n).1 x := by linarith
    have hdens2_le : ∫ x, density (fn n).1 x ^ 2 ≤
        C_gn * Real.sqrt (normSq (fn n).1 * (matterT (fn n).1) ^ 3) := by
      have h1 : (∫ x, density (fn n).1 x ^ 2) ^ 2 ≤
          (C_gn * Real.sqrt (normSq (fn n).1 * (matterT (fn n).1) ^ 3)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg hN_pos.le (pow_nonneg hT_pos.le 3))]
        linarith
      exact (abs_le_of_sq_le_sq' h1 (mul_nonneg hC_gn_pos.le (Real.sqrt_nonneg _))).2
    have hsqrt_pow : Real.sqrt (normSq (fn n).1 * (matterT (fn n).1) ^ 3) =
        Real.sqrt (normSq (fn n).1 * matterT (fn n).1) * matterT (fn n).1 := by
      rw [show normSq (fn n).1 * (matterT (fn n).1) ^ 3 =
          (normSq (fn n).1 * matterT (fn n).1) * (matterT (fn n).1) ^ 2 by ring,
        Real.sqrt_mul (mul_nonneg hN_pos.le hT_pos.le), Real.sqrt_sq hT_pos.le]
    have hT_le_C' : matterT (fn n).1 ≤ C' * Real.sqrt (normSq (fn n).1 * matterT (fn n).1) * matterT (fn n).1 := by
      calc matterT (fn n).1 ≤ (p.lam * p.b / 2) * ∫ x, density (fn n).1 x ^ 2 := hT_le_gain.trans hgain_le
        _ ≤ (p.lam * p.b / 2) * (C_gn * (Real.sqrt (normSq (fn n).1 * matterT (fn n).1) * matterT (fn n).1)) := by
            have := p.lamPos; have := p.bPos; gcongr; rwa [hsqrt_pow] at hdens2_le
        _ = C' * Real.sqrt (normSq (fn n).1 * matterT (fn n).1) * matterT (fn n).1 := by dsimp [C']; ring
    have h1_le : 1 ≤ C' * Real.sqrt (normSq (fn n).1 * matterT (fn n).1) :=
      le_of_mul_le_mul_right (by linarith : 1 * matterT (fn n).1 ≤ _) hT_pos
    have hsq1 : 1 ≤ C' ^ 2 * (normSq (fn n).1 * matterT (fn n).1) := by
      have h1 := pow_le_pow_left₀ (by norm_num) h1_le 2
      rwa [one_pow, mul_pow, Real.sq_sqrt (mul_nonneg hN_pos.le hT_pos.le)] at h1
    have hsq2 : 1 ≤ C' ^ 2 * (N_max * matterT (fn n).1) :=
      hsq1.trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hN_ub n) hT_pos.le) (sq_nonneg C'))
    have hmst : 0 < mstar p ^ 2 := sq_pos_of_pos (mstar_positive p)
    have hN_max_pos : 0 < N_max := div_pos hM_bd_pos hmst
    dsimp [c_T]
    rw [div_le_iff₀ (mul_pos (sq_pos_of_pos hC'_pos) hN_max_pos)]
    linarith
  have hdens2_lb : ∀ n, 2 * c_T / (p.lam * p.b) ≤ ∫ x, density (fn n).1 x ^ 2 := fun n => by
    have hgain_int := flatGain_integrable p (fn n)
    have hV_eq : matterV p (fn n).1 = p.m ^ 2 * normSq (fn n).1 - ∫ x, flatGain p (fn n).1 x := by
      have hsub : (fun x => potential p (density (fn n).1 x)) =
          fun x => p.m ^ 2 * density (fn n).1 x - flatGain p (fn n).1 x := by
        ext x; unfold flatGain; ring
      unfold matterV normSq
      rw [hsub, integral_sub ((fn n).2.2.1.const_mul (p.m ^ 2)) hgain_int, integral_const_mul]
    have hamgm : p.m * Qn n ≤ Qn n ^ 2 / (4 * normSq (fn n).1) + p.m ^ 2 * normSq (fn n).1 := by
      have hN_pos : 0 < normSq (fn n).1 := (fn n).2.1
      have hsq : 0 ≤ (Qn n / (2 * Real.sqrt (normSq (fn n).1)) - p.m * Real.sqrt (normSq (fn n).1)) ^ 2 := sq_nonneg _
      have hsN : Real.sqrt (normSq (fn n).1) ^ 2 = normSq (fn n).1 := Real.sq_sqrt hN_pos.le
      have hden : Real.sqrt (normSq (fn n).1) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
      have hid : (Qn n / (2 * Real.sqrt (normSq (fn n).1)) - p.m * Real.sqrt (normSq (fn n).1)) ^ 2 =
          Qn n ^ 2 / (4 * normSq (fn n).1) + p.m ^ 2 * normSq (fn n).1 - p.m * Qn n := by
        field_simp; rw [hsN]; ring
      linarith
    have hE_lt := hfn_lt n
    change Qn n ^ 2 / (4 * normSq (fn n).1) + matterT (fn n).1 + matterV p (fn n).1 < p.m * Qn n at hE_lt
    have hgain_le : ∫ x, flatGain p (fn n).1 x ≤ (p.lam * p.b / 2) * ∫ x, density (fn n).1 x ^ 2 := by
      rw [← integral_const_mul]
      exact integral_mono hgain_int ((hgn (fn n).1).1.const_mul _) fun x => flatGain_le_sq p (fn n).1 x
    have h1 : c_T ≤ (p.lam * p.b / 2) * ∫ x, density (fn n).1 x ^ 2 :=
      (hT_lb n).trans ((by linarith : matterT (fn n).1 ≤ ∫ x, flatGain p (fn n).1 x).trans hgain_le)
    have hlb : 0 < p.lam * p.b := mul_pos p.lamPos p.bPos
    rw [div_le_iff₀ hlb]
    linarith
  let K := N_max + T_max
  have hK_pos : 0 < K := by
    have hmst : 0 < mstar p ^ 2 := sq_pos_of_pos (mstar_positive p)
    have hN_max_pos : 0 < N_max := div_pos hM_bd_pos hmst
    positivity
  let c_d := 2 * c_T / (p.lam * p.b)
  have hc_d_pos : 0 < c_d := div_pos (mul_pos (by norm_num) hc_T_pos) (mul_pos p.lamPos p.bPos)
  obtain ⟨c_loc, hc_loc_pos, hloc_lemma⟩ := local_mass_of_density_gap p K hc_d_pos
  have hloc : ∀ n, ∃ a : Space, c_loc ≤ ∫ x in EuBall a 2, density (fn n).1 x := fun n => by
    refine hloc_lemma (flatToQuartic p (fn n)) (flat_shell_integrable p (fn n)) ?_ (hgn (fn n).1).1 (hdens2_lb n)
    have hsh : ∫ x, shellData (flatToQuartic p (fn n)) x = normSq (fn n).1 + matterT (fn n).1 := by
      have h1 : shellData (flatToQuartic p (fn n)) =
          fun x => density (fn n).1 x + matterGradientSq (fn n).1 x := by
        ext x; simp [shellData, flatToQuartic, fieldGradientSq, vacuum]; ring
      rw [h1, integral_add (fn n).2.2.1 (fn n).2.2.2.1]; rfl
    rw [hsh]; exact add_le_add (hN_ub n) (hT_ub n)
  choose a ha using hloc
  let un : ℕ → FlatDomain p := fun n => shiftFlat p (fn n) (a n)
  have hun_loc : ∀ n, c_loc ≤ ∫ x in EuBall 0 2, density (un n).1 x := fun n => by
    have heq : ∫ x in EuBall 0 2, density (un n).1 x = ∫ x in EuBall (a n) 2, density (fn n).1 x := by
      have hpre : (fun x : Space => x + a n) ⁻¹' EuBall (a n) 2 = EuBall 0 2 := by
        ext x; simp [EuBall]
      have hm_pre : MeasurableSet ((fun x : Space => x + a n) ⁻¹' EuBall (a n) 2) :=
        (measurableSet_EuBall _ _).preimage (measurable_id.add_const (a n))
      rw [← hpre, ← integral_indicator hm_pre, ← integral_indicator (measurableSet_EuBall (a n) 2)]
      have hind : ((fun x : Space => x + a n) ⁻¹' EuBall (a n) 2).indicator (fun x => density (un n).1 x) =
          fun x => (EuBall (a n) 2).indicator (density (fn n).1) (x + a n) := by
        ext x
        have hdens : density (un n).1 x = density (fn n).1 (x + a n) := by
          simp [un, shiftFlat, shift_density]
        by_cases hx : x + a n ∈ EuBall (a n) 2 <;> simp [Set.indicator] at hx ⊢ <;> simp [hx, hdens]
      rw [hind]
      exact integral_add_right_eq_self ((EuBall (a n) 2).indicator (density (fn n).1)) (a n)
    rw [heq]; exact ha n
  have hun_N_ub : ∀ n, normSq (un n).1 ≤ N_max := fun n => by
    have : normSq (un n).1 = normSq (fn n).1 := by
      unfold normSq; simpa [un, shiftFlat, shift_density] using integral_add_right_eq_self (density (fn n).1) (a n)
    rw [this]; exact hN_ub n
  have hun_N_lb : ∀ n, N_min ≤ normSq (un n).1 := fun n => by
    have : normSq (un n).1 = normSq (fn n).1 := by
      unfold normSq; simpa [un, shiftFlat, shift_density] using integral_add_right_eq_self (density (fn n).1) (a n)
    rw [this]; exact hN_lb n
  have hun_T_ub : ∀ n, matterT (un n).1 ≤ T_max := fun n => by
    have : matterT (un n).1 = matterT (fn n).1 := by
      unfold matterT; simpa [un, shiftFlat, shift_matterGradientSq] using
        integral_add_right_eq_self (matterGradientSq (fn n).1) (a n)
    rw [this]; exact hT_ub n
  have hun_shell_ub : ∀ n, ∫ x, shellData (flatToQuartic p (un n)) x ≤ K := fun n => by
    have h1 : shellData (flatToQuartic p (un n)) =
        fun x => density (un n).1 x + matterGradientSq (un n).1 x := by
      ext x; simp [shellData, flatToQuartic, fieldGradientSq, vacuum]; ring
    rw [h1, integral_add (un n).2.2.1 (un n).2.2.2.1]
    exact add_le_add (hun_N_ub n) (hun_T_ub n)
  have hun_EQc_tend : Tendsto (fun n => flatFunctional p (flatQc p) (un n)) atTop (𝓝 (p.m * flatQc p)) := by
    have hlow : ∀ n, p.m * flatQc p ≤ flatFunctional p (flatQc p) (un n) := fun n => by
      rw [← flatInfimum_eq_mQ_of_le_Qc p hQc_pos le_rfl]
      exact (flatInfimum_witness p hQc_pos).1 (un n)
    have hup : ∀ n, flatFunctional p (flatQc p) (un n) ≤ p.m * Qn n := fun n => by
      rw [flatFunctional_shift]
      have h1 : flatFunctional p (flatQc p) (fn n) ≤ flatFunctional p (Qn n) (fn n) := by
        change flatQc p ^ 2 / (4 * normSq (fn n).1) + matterT (fn n).1 + matterV p (fn n).1 ≤
          Qn n ^ 2 / (4 * normSq (fn n).1) + matterT (fn n).1 + matterV p (fn n).1
        have hq : flatQc p ^ 2 ≤ Qn n ^ 2 := sq_le_sq' (by linarith [hQn_gt n]) (hQn_gt n).le
        have hden : 0 < 4 * normSq (fn n).1 := mul_pos (by norm_num) (fn n).2.1
        gcongr
      exact h1.trans (hfn_lt n).le
    have hQn_tend : Tendsto (fun n => p.m * Qn n) atTop (𝓝 (p.m * flatQc p)) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 : Tendsto Qn atTop (𝓝 (flatQc p)) := by
        simpa [Qn] using tendsto_const_nhds.add h1
      simpa using h2.const_mul p.m
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hQn_tend hlow hup
  -- Weak L² extraction + convergent normSq subsequence
  have hK_nn : 0 ≤ K := hK_pos.le
  have hre_bd : ∀ n, ‖(un n).1.re.fL2.toLp _‖ ≤ Real.sqrt K := fun n => by
    have hsq : ‖(un n).1.re.fL2.toLp _‖ ^ 2 = ∫ x, (un n).1.re.f x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(un n).1.re.fL2.coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; ring
    have hi : Integrable (fun x => (un n).1.re.f x ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs] using (un n).1.re.fL2.integrable_sq
    have hle : ∫ x, (un n).1.re.f x ^ 2 ≤ normSq (un n).1 := by
      unfold normSq density
      exact integral_mono hi (un n).2.2.1 fun x => le_add_of_nonneg_right (sq_nonneg _)
    exact Real.le_sqrt_of_sq_le (hsq.trans_le (hle.trans ((hun_N_ub n).trans (by
      have hT0 : 0 ≤ T_max := hM_bd_pos.le; dsimp [K]; linarith))))
  have him_bd : ∀ n, ‖(un n).1.im.fL2.toLp _‖ ≤ Real.sqrt K := fun n => by
    have hsq : ‖(un n).1.im.fL2.toLp _‖ ^ 2 = ∫ x, (un n).1.im.f x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(un n).1.im.fL2.coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; ring
    have hi : Integrable (fun x => (un n).1.im.f x ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs] using (un n).1.im.fL2.integrable_sq
    have hle : ∫ x, (un n).1.im.f x ^ 2 ≤ normSq (un n).1 := by
      unfold normSq density
      exact integral_mono hi (un n).2.2.1 fun x => le_add_of_nonneg_left (sq_nonneg _)
    exact Real.le_sqrt_of_sq_le (hsq.trans_le (hle.trans ((hun_N_ub n).trans (by
      have hT0 : 0 ≤ T_max := hM_bd_pos.le; dsimp [K]; linarith))))
  have hgre_bd : ∀ n i, ‖((un n).1.re.gradL2 i).toLp _‖ ≤ Real.sqrt K := fun n i => by
    have hsq : ‖((un n).1.re.gradL2 i).toLp _‖ ^ 2 = ∫ x, (un n).1.re.grad i x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [((un n).1.re.gradL2 i).coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; ring
    have hi : Integrable (fun x => (un n).1.re.grad i x ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs] using ((un n).1.re.gradL2 i).integrable_sq
    have hint : ∀ j : Fin 3, Integrable (fun x => (un n).1.re.grad j x ^ 2 + (un n).1.im.grad j x ^ 2) := fun j =>
      Integrable.add
        (by simpa [Real.norm_eq_abs, sq_abs] using ((un n).1.re.gradL2 j).integrable_sq)
        (by simpa [Real.norm_eq_abs, sq_abs] using ((un n).1.im.gradL2 j).integrable_sq)
    have hle : ∫ x, (un n).1.re.grad i x ^ 2 ≤ matterT (un n).1 := by
      unfold matterT matterGradientSq
      rw [integral_finsetSum Finset.univ (fun j _ => hint j)]
      exact (integral_mono hi (hint i) fun x => le_add_of_nonneg_right (sq_nonneg _)).trans
        (Finset.single_le_sum (f := fun j : Fin 3 => ∫ x, (un n).1.re.grad j x ^ 2 + (un n).1.im.grad j x ^ 2)
          (fun _ _ => integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i))
    exact Real.le_sqrt_of_sq_le (hsq.trans_le (hle.trans ((hun_T_ub n).trans (by
      have hmst : 0 < mstar p ^ 2 := sq_pos_of_pos (mstar_positive p)
      have hN0 : 0 ≤ N_max := div_nonneg hM_bd_pos.le hmst.le
      dsimp [K]; linarith))))
  have hgim_bd : ∀ n i, ‖((un n).1.im.gradL2 i).toLp _‖ ≤ Real.sqrt K := fun n i => by
    have hsq : ‖((un n).1.im.gradL2 i).toLp _‖ ^ 2 = ∫ x, (un n).1.im.grad i x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [((un n).1.im.gradL2 i).coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; ring
    have hi : Integrable (fun x => (un n).1.im.grad i x ^ 2) := by
      simpa [Real.norm_eq_abs, sq_abs] using ((un n).1.im.gradL2 i).integrable_sq
    have hint : ∀ j : Fin 3, Integrable (fun x => (un n).1.re.grad j x ^ 2 + (un n).1.im.grad j x ^ 2) := fun j =>
      Integrable.add
        (by simpa [Real.norm_eq_abs, sq_abs] using ((un n).1.re.gradL2 j).integrable_sq)
        (by simpa [Real.norm_eq_abs, sq_abs] using ((un n).1.im.gradL2 j).integrable_sq)
    have hle : ∫ x, (un n).1.im.grad i x ^ 2 ≤ matterT (un n).1 := by
      unfold matterT matterGradientSq
      rw [integral_finsetSum Finset.univ (fun j _ => hint j)]
      exact (integral_mono hi (hint i) fun x => le_add_of_nonneg_left (sq_nonneg _)).trans
        (Finset.single_le_sum (f := fun j : Fin 3 => ∫ x, (un n).1.re.grad j x ^ 2 + (un n).1.im.grad j x ^ 2)
          (fun _ _ => integral_nonneg fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)) (Finset.mem_univ i))
    exact Real.le_sqrt_of_sq_le (hsq.trans_le (hle.trans ((hun_T_ub n).trans (by
      have hmst : 0 < mstar p ^ 2 := sq_pos_of_pos (mstar_positive p)
      have hN0 : 0 ≤ N_max := div_nonneg hM_bd_pos.le hmst.le
      dsimp [K]; linarith))))
  obtain ⟨ψ1, fReLim, hψ1, hw_re1⟩ :=
    hilbert_bounded_seq_weak_subseq (fun n => (un n).1.re.fL2.toLp _) (Real.sqrt_nonneg _) hre_bd
  obtain ⟨ψ2, fImLim, hψ2, hw_im2⟩ :=
    hilbert_bounded_seq_weak_subseq (fun n => (un (ψ1 n)).1.im.fL2.toLp _) (Real.sqrt_nonneg _)
      (fun n => him_bd (ψ1 n))
  obtain ⟨ψ3, gReLim, hψ3, hw_gre3⟩ :=
    extract_weak_L2_fin3 (fun n i => ((un (ψ1 (ψ2 n))).1.re.gradL2 i).toLp _) (Real.sqrt_nonneg _)
      (fun n i => hgre_bd (ψ1 (ψ2 n)) i)
  obtain ⟨ψ4, gImLim, hψ4, hw_gim4⟩ :=
    extract_weak_L2_fin3 (fun n i => ((un (ψ1 (ψ2 (ψ3 n)))).1.im.gradL2 i).toLp _) (Real.sqrt_nonneg _)
      (fun n i => hgim_bd (ψ1 (ψ2 (ψ3 n))) i)
  let ψ0 (n : ℕ) := ψ1 (ψ2 (ψ3 (ψ4 n)))
  have hψ0_mono : StrictMono ψ0 := hψ1.comp (hψ2.comp (hψ3.comp hψ4))
  have hcomp_N : IsCompact (Set.Icc N_min N_max) := isCompact_Icc
  obtain ⟨N_tot, hN_tot_mem, ψ5, hψ5_mono, hN_tot_tend⟩ :=
    hcomp_N.tendsto_subseq (fun n => ⟨hun_N_lb (ψ0 n), hun_N_ub (ψ0 n)⟩)
  let ψ (n : ℕ) := ψ0 (ψ5 n)
  have hψ_mono : StrictMono ψ := hψ0_mono.comp hψ5_mono
  let v (n : ℕ) := un (ψ n)
  have hw_re : ∀ w, Tendsto (fun n => inner ℝ ((v n).1.re.fL2.toLp _) w) atTop (𝓝 (inner ℝ fReLim w)) :=
    fun w => (hw_re1.2 w).comp ((hψ2.comp (hψ3.comp hψ4)).comp hψ5_mono).tendsto_atTop
  have hw_im : ∀ w, Tendsto (fun n => inner ℝ ((v n).1.im.fL2.toLp _) w) atTop (𝓝 (inner ℝ fImLim w)) :=
    fun w => (hw_im2.2 w).comp ((hψ3.comp hψ4).comp hψ5_mono).tendsto_atTop
  have hw_gre : ∀ i w, Tendsto (fun n => inner ℝ (((v n).1.re.gradL2 i).toLp _) w) atTop (𝓝 (inner ℝ (gReLim i) w)) :=
    fun i w => (hw_gre3 i w).comp (hψ4.comp hψ5_mono).tendsto_atTop
  have hw_gim : ∀ i w, Tendsto (fun n => inner ℝ (((v n).1.im.gradL2 i).toLp _) w) atTop (𝓝 (inner ℝ (gImLim i) w)) :=
    fun i w => (hw_gim4 i w).comp hψ5_mono.tendsto_atTop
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
  have hv_re_bd : ∀ k, ∫ x, (v k).1.re.f x ^ 2 ≤ K := fun k => by
    have hsq : ‖((v k).1.re.fL2.toLp _)‖ ^ 2 = ∫ x, (v k).1.re.f x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(v k).1.re.fL2.coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; ring
    rw [← hsq]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hre_bd (ψ k)) 2).trans_eq (Real.sq_sqrt hK_nn)
  have hv_im_bd : ∀ k, ∫ x, (v k).1.im.f x ^ 2 ≤ K := fun k => by
    have hsq : ‖((v k).1.im.fL2.toLp _)‖ ^ 2 = ∫ x, (v k).1.im.f x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(v k).1.im.fL2.coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; ring
    rw [← hsq]
    exact (pow_le_pow_left₀ (norm_nonneg _) (him_bd (ψ k)) 2).trans_eq (Real.sq_sqrt hK_nn)
  have hv_gre_bd : ∀ k i, ∫ x, (v k).1.re.grad i x ^ 2 ≤ K := fun k i => by
    have hsq : ‖(((v k).1.re.gradL2 i).toLp _)‖ ^ 2 = ∫ x, (v k).1.re.grad i x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [((v k).1.re.gradL2 i).coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; ring
    rw [← hsq]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hgre_bd (ψ k) i) 2).trans_eq (Real.sq_sqrt hK_nn)
  have hv_gim_bd : ∀ k i, ∫ x, (v k).1.im.grad i x ^ 2 ≤ K := fun k i => by
    have hsq : ‖(((v k).1.im.gradL2 i).toLp _)‖ ^ 2 = ∫ x, (v k).1.im.grad i x ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [((v k).1.im.gradL2 i).coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; ring
    rw [← hsq]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hgim_bd (ψ k) i) 2).trans_eq (Real.sq_sqrt hK_nn)
  have hball_tend : ∀ {R : ℝ}, 0 < R →
      Tendsto (fun k => ∫ x in EuBall 0 R, density (v k).1 x) atTop
        (𝓝 (∫ x in EuBall 0 R, density fLim x)) := fun hR =>
    flat_masked_ball_density_tendsto (fun k => (v k).1) fLim hK_nn
      hv_re_bd hv_im_bd hv_gre_bd hv_gim_bd
      (fun w => by simpa [fLim, Lp.toLp_coeFn] using hw_re w)
      (fun w => by simpa [fLim, Lp.toLp_coeFn] using hw_im w)
      hR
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
      have h1 := (concrete_potential_lower p (density fLim x) hd0).trans' (mul_nonneg (sq_nonneg _) hd0)
      have h2 := concrete_potential_upper p (density fLim x) hd0
      rw [Real.norm_of_nonneg h1]
      exact h2
  have hN_lim_pos : 0 < normSq fLim := by
    have hge : c_loc ≤ ∫ x in EuBall 0 2, density fLim x :=
      ge_of_tendsto (hball_tend (by norm_num)) (Eventually.of_forall fun k => hun_loc (ψ k))
    have hle : ∫ x in EuBall 0 2, density fLim x ≤ normSq fLim := by
      unfold normSq
      exact setIntegral_le_integral hdens_lim_int (Eventually.of_forall fun x => density_nonnegative fLim x)
    linarith
  let fLim_dom : FlatDomain p := ⟨fLim, hN_lim_pos, hdens_lim_int, hgrad_lim_int, hpot_lim_int⟩
  have hN_lim_le_tot : normSq fLim ≤ N_tot := by
    by_contra hgt
    rw [not_le] at hgt
    have hext := exterior_tendsto_zero hdens_lim_int (0 : Space)
    obtain ⟨R, hR⟩ := (hext.eventually (gt_mem_nhds (by linarith : 0 < (normSq fLim - N_tot) / 2))).exists
    let R' : ℝ := max 1 R
    have hR'_pos : 0 < R' := by positivity
    have hR'_ext : ∫ x in (EuBall 0 R')ᶜ, density fLim x < (normSq fLim - N_tot) / 2 := by
      have hsub : (EuBall (0 : Space) R')ᶜ ⊆ (EuBall (0 : Space) R)ᶜ := by
        intro x hx
        simp only [Set.mem_compl_iff, EuBall, Esq, Set.mem_ofPred_eq, not_lt] at hx ⊢
        have hle : (R : ℝ) ≤ R' := le_max_right _ _
        by_cases hR0 : 0 ≤ R
        · have hsq : R ^ 2 ≤ R' ^ 2 := sq_le_sq' (by linarith [le_max_right (1 : ℝ) R]) hle
          linarith
        · have hE0 : 0 ≤ Esq x := Finset.sum_nonneg fun _ _ => sq_nonneg _
          have : R' = 1 := max_eq_left (by linarith)
          exact le_of_lt (by nlinarith)
      exact (setIntegral_mono_set hdens_lim_int.integrableOn
        (ae_of_all _ fun x => density_nonnegative fLim x) (ae_of_all _ hsub)).trans_lt hR
    have hsplit : (∫ x in EuBall 0 R', density fLim x) +
        (∫ x in (EuBall 0 R')ᶜ, density fLim x) = normSq fLim := by
      unfold normSq; convert integral_add_compl (measurableSet_EuBall _ _) hdens_lim_int
    have hball_le : ∫ x in EuBall 0 R', density fLim x ≤ N_tot := by
      have hle_v : ∀ k, ∫ x in EuBall 0 R', density (v k).1 x ≤ normSq (v k).1 := fun k => by
        unfold normSq
        exact setIntegral_le_integral (v k).2.2.1 (Eventually.of_forall fun x => density_nonnegative _ x)
      exact le_of_tendsto_of_tendsto (hball_tend hR'_pos) hN_tot_tend (Eventually.of_forall hle_v)
    linarith
  have hN_lim_eq_tot : normSq fLim = N_tot := by
    refine le_antisymm hN_lim_le_tot ?_
    by_contra hlt
    rw [not_le] at hlt
    -- Split `v k` on a cheap annulus between `2^M` and `2^(2*M)`!
    let α := normSq fLim
    have hα_pos : 0 < α := hN_lim_pos
    have hN_tot_pos : 0 < N_tot := lt_trans hα_pos hlt
    let q := flatQc p * α / N_tot
    have hq_pos : 0 < q := by positivity
    have hq_lt : q < flatQc p := by
      dsimp [q]; rw [div_lt_iff₀ hN_tot_pos]
      exact mul_lt_mul_of_pos_left hlt hQc_pos
    have h_strict_q : p.m * q < flatFunctional p q fLim_dom := by
      have hinf := flatInfimum_eq_mQ_of_le_Qc p hq_pos hq_lt.le
      have hle_q : p.m * q ≤ flatFunctional p q fLim_dom := by
        rw [← hinf]; exact (flatInfimum_witness p hq_pos).1 fLim_dom
      refine lt_of_le_of_ne hle_q ?_
      intro heq
      have hmin_q : SSZPaper.GlobalMinimum (flatFunctional p q) fLim_dom := by
        intro g; rw [← heq, ← hinf]; exact (flatInfimum_witness p hq_pos).1 g
      exact flat_no_minimum_below_Qc p hq_pos hq_lt ⟨fLim_dom, hmin_q⟩
    let gap := flatFunctional p q fLim_dom - p.m * q
    have hgap : 0 < gap := sub_pos.mpr h_strict_q
    -- Construct sequence `M ↦ (k_M, R_M)` with `∫_{EuBall 0 (2^M)} density (v k_M) → α`,
    -- `∫_{EuBall 0 (2^(2*M))} density (v k_M) ≤ α + 1/(M+1)`, `∫_{annulus 0 R_M} shellData ≤ K / (M + 1)`.
    have hex_M : ∀ M : ℕ, ∃ (k : ℕ) (R : ℝ),
        M ≤ k ∧
        (2 : ℝ) ^ M ≤ R ∧ R ≤ (2 : ℝ) ^ (2 * M) ∧
        (∫ x in EuBall 0 ((2 : ℝ) ^ M), density fLim x) - 1 / ((M : ℝ) + 1) ≤
          ∫ x in EuBall 0 ((2 : ℝ) ^ M), density (v k).1 x ∧
        ∫ x in EuBall 0 ((2 : ℝ) ^ (2 * M)), density (v k).1 x ≤
          α + 1 / ((M : ℝ) + 1) ∧
        |normSq (v k).1 - N_tot| < 1 / ((M : ℝ) + 1) ∧
        flatFunctional p (flatQc p) (v k) ≤ p.m * flatQc p + 1 / ((M : ℝ) + 1) ∧
        ∫ x in annulus 0 R, shellData (flatToQuartic p (v k)) x ≤ (K + 1) / ((M : ℝ) + 1) := by
      intro M
      have hM1 : (0 : ℝ) < 1 / ((M : ℝ) + 1) := by positivity
      have h0 : ∀ᶠ k in atTop, M ≤ k := eventually_ge_atTop M
      have h1 := (hball_tend (by positivity : (0 : ℝ) < (2 : ℝ) ^ M)).eventually
        (lt_mem_nhds (by linarith :
          (∫ x in EuBall 0 ((2 : ℝ) ^ M), density fLim x) - 1 / ((M : ℝ) + 1) <
            ∫ x in EuBall 0 ((2 : ℝ) ^ M), density fLim x))
      have h2_lim : ∫ x in EuBall 0 ((2 : ℝ) ^ (2 * M)), density fLim x ≤ α :=
        setIntegral_le_integral hdens_lim_int (Eventually.of_forall fun x => density_nonnegative fLim x)
      have h2 := (hball_tend (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * M))).eventually
        (gt_mem_nhds (by linarith :
          ∫ x in EuBall 0 ((2 : ℝ) ^ (2 * M)), density fLim x < α + 1 / ((M : ℝ) + 1)))
      have h3 := hN_tot_tend.eventually (Metric.ball_mem_nhds N_tot hM1)
      have h4 := (hun_EQc_tend.comp hψ_mono.tendsto_atTop).eventually
        (gt_mem_nhds (by linarith : p.m * flatQc p < p.m * flatQc p + 1 / ((M : ℝ) + 1)))
      obtain ⟨k, hk0, hk1, hk2, hk3, hk4⟩ := (h0.and (h1.and (h2.and (h3.and h4)))).exists
      have hsh_int := flat_shell_integrable p (v k)
      have hsh_ub : ∫ x, shellData (flatToQuartic p (v k)) x ≤ K := hun_shell_ub (ψ k)
      have hlt_ann : K < ((M + 1 : ℕ) : ℝ) * ((K + 1) / ((M : ℝ) + 1)) := by
        have hm1_ne : ((M : ℝ) + 1) ≠ 0 := by positivity
        rw [Nat.cast_add, Nat.cast_one, mul_div_cancel₀ _ hm1_ne]
        linarith
      obtain ⟨j, hj_lt, hj_int⟩ := cheap_annulus (0 : Space) hsh_int
        (fun x => (shell_positive (flatToQuartic p (v k)) x).1)
        ((2 : ℝ) ^ M) hsh_ub (M + 1) hlt_ann
      have hj_le : j ≤ M := Nat.lt_succ_iff.mp hj_lt
      let R : ℝ := 2 ^ j * (2 : ℝ) ^ M
      have hR_lb : (2 : ℝ) ^ M ≤ R := by
        dsimp [R]; exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
      have hR_ub : R ≤ (2 : ℝ) ^ (2 * M) := by
        dsimp [R]
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) (by omega)
      refine ⟨k, R, hk0, hR_lb, hR_ub, hk1.le, hk2.le, ?_, hk4.le, hj_int⟩
      simpa [Real.dist_eq] using hk3
    choose kM RM hkM_ge hRM_lb hRM_ub hkM_1 hkM_2 hkM_N hkM_E hkM_ann using hex_M
    have hRM_pos : ∀ M, 0 < RM M := fun M => lt_of_lt_of_le (by positivity) (hRM_lb M)
    have hkM_tend : Tendsto kM atTop atTop :=
      tendsto_atTop_mono hkM_ge tendsto_id
    -- Masks & localized FlatDomains
    let mM (M : ℕ) : Mask := radialMask (0 : Space) (RM M) (hRM_pos M)
    let kM' (M : ℕ) : Mask := complementMask (mM M)
    let f1M_prof (M : ℕ) : MatterProfile := maskedMatter (mM M) (v (kM M)).1
    let f2M_prof (M : ℕ) : MatterProfile := maskedMatter (kM' M) (v (kM M)).1
    have hf1_adm : ∀ᶠ M in atTop, FlatAdmissible p (f1M_prof M) := by
      -- Since `normSq (f1M_prof M) → α > 0`, eventually `0 < normSq (f1M_prof M)`.
      -- And `Integrable` of density, gradSq, potential holds for all `M`!
      have hN1_lb : ∀ᶠ M in atTop, α / 2 ≤ normSq (f1M_prof M) := by
        have h1 : Tendsto (fun M => ∫ x in EuBall 0 ((2 : ℝ) ^ M), density fLim x) atTop (𝓝 α) := by
          have hext := exterior_tendsto_zero hdens_lim_int (0 : Space)
          have hpow : Tendsto (fun M : ℕ => ((2 ^ M : ℕ) : ℝ)) atTop atTop := by
            have : (fun M : ℕ => (2 ^ M : ℕ)) = fun M => Nat.pow 2 M := rfl
            exact tendsto_natCast_atTop_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
          have hsub : ∀ M : ℕ, ∫ x in EuBall 0 ((2 : ℝ) ^ M), density fLim x =
              α - ∫ x in (EuBall 0 ((2 : ℝ) ^ M))ᶜ, density fLim x := fun M => by
            have hsp : (∫ x in EuBall 0 ((2 : ℝ) ^ M), density fLim x) +
                (∫ x in (EuBall 0 ((2 : ℝ) ^ M))ᶜ, density fLim x) = α := by
              change _ + _ = normSq fLim
              unfold normSq; convert integral_add_compl (measurableSet_EuBall _ _) hdens_lim_int
            linarith
          have hsub_fun : (fun M : ℕ => ∫ x in EuBall 0 ((2 : ℝ) ^ M), density fLim x) = (fun M : ℕ => α - ∫ x in (EuBall 0 ((2 : ℝ) ^ M))ᶜ, density fLim x) := funext hsub
          rw [hsub_fun]
          have h0 : Tendsto (fun M : ℕ => ∫ x in (EuBall 0 ((2 : ℝ) ^ M))ᶜ, density fLim x) atTop (𝓝 0) := by
            have h0' := hext.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2))
            refine h0'.congr fun M => ?_
            simp
          simpa using (tendsto_const_nhds (x := α)).sub h0
        have hM_ev : ∀ᶠ M : ℕ in atTop, α / 2 ≤
            (∫ x in EuBall 0 ((2 : ℝ) ^ M), density fLim x) - 1 / ((M : ℝ) + 1) := by
          have ht := h1.sub tendsto_one_div_add_atTop_nhds_zero_nat
          exact ht.eventually (le_mem_nhds (by linarith [hα_pos] : α / 2 < α - 0))
        filter_upwards [hM_ev] with M hM
        have hle_R : ∫ x in EuBall 0 ((2 : ℝ) ^ M), density (v (kM M)).1 x ≤
            ∫ x in EuBall 0 (RM M), density (v (kM M)).1 x :=
          setIntegral_mono_set (v (kM M)).2.2.1.integrableOn
            (ae_of_all _ fun x => density_nonnegative _ x)
            (ae_of_all _ fun x hx => by
              simp only [EuBall, Esq, Set.mem_ofPred_eq] at hx ⊢
              have hsq : ((2 : ℝ) ^ M) ^ 2 ≤ (RM M) ^ 2 :=
                sq_le_sq' (by linarith [hRM_lb M, show (0 : ℝ) ≤ 2 ^ M by positivity]) (hRM_lb M)
              linarith)
        have h_in : ∫ x in EuBall 0 (RM M), density (v (kM M)).1 x ≤ normSq (f1M_prof M) := by
          have hsub : ∫ x in EuBall 0 (RM M), density (f1M_prof M) x ≤ normSq (f1M_prof M) :=
            setIntegral_le_integral (by
              exact Integrable.add
                (by simpa [Real.norm_eq_abs, sq_abs] using (f1M_prof M).re.fL2.integrable_sq)
                (by simpa [Real.norm_eq_abs, sq_abs] using (f1M_prof M).im.fL2.integrable_sq))
              (Eventually.of_forall fun x => density_nonnegative _ x)
          have heq : ∫ x in EuBall 0 (RM M), density (f1M_prof M) x =
              ∫ x in EuBall 0 (RM M), density (v (kM M)).1 x := by
            refine setIntegral_congr_ae (measurableSet_EuBall _ _) (Eventually.of_forall fun x hx => ?_)
            have h1 := (radialMask_inside (a := (0 : Space)) (hRM_pos M) hx).1
            simp [f1M_prof, maskedMatter, maskedReal, density, mM, h1]
          linarith
        linarith [hkM_1 M]
      filter_upwards [hN1_lb] with M hN1
      refine ⟨lt_of_lt_of_le (by positivity) hN1, ?_, ?_, ?_⟩
      · exact Integrable.add
          (by simpa [Real.norm_eq_abs, sq_abs] using (f1M_prof M).re.fL2.integrable_sq)
          (by simpa [Real.norm_eq_abs, sq_abs] using (f1M_prof M).im.fL2.integrable_sq)
      · exact integrable_finsetSum Finset.univ fun i _ => Integrable.add
          (by simpa [Real.norm_eq_abs, sq_abs] using ((f1M_prof M).re.gradL2 i).integrable_sq)
          (by simpa [Real.norm_eq_abs, sq_abs] using ((f1M_prof M).im.gradL2 i).integrable_sq)
      · have hd1 : Integrable (density (f1M_prof M)) := Integrable.add
          (by simpa [Real.norm_eq_abs, sq_abs] using (f1M_prof M).re.fL2.integrable_sq)
          (by simpa [Real.norm_eq_abs, sq_abs] using (f1M_prof M).im.fL2.integrable_sq)
        refine (hd1.const_mul (p.m ^ 2)).mono' ?_ (Eventually.of_forall fun x => ?_)
        · have hmeas_pot : Measurable (potential p) := by
            unfold potential SSZPaper.saturatingPotential
            exact (measurable_const.mul measurable_id).add
              (measurable_const.mul (Real.measurable_log.comp
                (measurable_const.add (measurable_const.mul measurable_id))))
          exact (hmeas_pot.comp_aemeasurable hd1.1.aemeasurable).aestronglyMeasurable
        · have hd0 := density_nonnegative (f1M_prof M) x
          rw [Real.norm_of_nonneg ((concrete_potential_lower p _ hd0).trans' (mul_nonneg (sq_nonneg _) hd0))]
          exact concrete_potential_upper p _ hd0
    -- Also `normSq (f1M_prof M) → α` and `normSq (f2M_prof M) → N_tot - α`!
    -- Wait: let's prove `normSq (f1M_prof M) → α` and `normSq (f2M_prof M) → N_tot - α` cleanly!
    have hN1_tend : Tendsto (fun M => normSq (f1M_prof M)) atTop (𝓝 α) := by
      have h_ball_tend : Tendsto (fun M => ∫ x in EuBall 0 (RM M), density (v (kM M)).1 x) atTop (𝓝 α) := by
        have hlow : Tendsto (fun M : ℕ => (∫ x in EuBall 0 ((2 : ℝ) ^ M), density fLim x) - 1 / ((M : ℝ) + 1))
            atTop (𝓝 α) := by
          have hext := exterior_tendsto_zero hdens_lim_int (0 : Space)
          have hsub : ∀ M : ℕ, ∫ x in EuBall 0 ((2 : ℝ) ^ M), density fLim x =
              α - ∫ x in (EuBall 0 ((2 : ℝ) ^ M))ᶜ, density fLim x := fun M => by
            have hsp : (∫ x in EuBall 0 ((2 : ℝ) ^ M), density fLim x) +
                (∫ x in (EuBall 0 ((2 : ℝ) ^ M))ᶜ, density fLim x) = α := by
              change _ + _ = normSq fLim
              unfold normSq; convert integral_add_compl (measurableSet_EuBall _ _) hdens_lim_int
            linarith
          have h0 : Tendsto (fun M : ℕ => ∫ x in (EuBall 0 ((2 : ℝ) ^ M))ᶜ, density fLim x) atTop (𝓝 0) := by
            have h0' := hext.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2))
            refine h0'.congr fun M => by simp
          have htarget : Tendsto (fun M : ℕ => (α - ∫ x in (EuBall 0 ((2 : ℝ) ^ M))ᶜ, density fLim x) - 1 / ((M : ℝ) + 1))
              atTop (𝓝 α) := by
            simpa using ((tendsto_const_nhds (x := α)).sub h0).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          exact htarget.congr fun M => by rw [hsub M]
        have hup : Tendsto (fun M : ℕ => α + 1 / ((M : ℝ) + 1)) atTop (𝓝 α) := by
          simpa using (tendsto_const_nhds (x := α)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun M => ?_) (fun M => ?_)
        · have hle_R : ∫ x in EuBall 0 ((2 : ℝ) ^ M), density (v (kM M)).1 x ≤
              ∫ x in EuBall 0 (RM M), density (v (kM M)).1 x :=
            setIntegral_mono_set (v (kM M)).2.2.1.integrableOn
              (ae_of_all _ fun x => density_nonnegative _ x)
              (ae_of_all _ fun x hx => by
                simp only [EuBall, Esq, Set.mem_ofPred_eq] at hx ⊢
                have hsq : ((2 : ℝ) ^ M) ^ 2 ≤ (RM M) ^ 2 :=
                  sq_le_sq' (by linarith [hRM_lb M, show (0 : ℝ) ≤ 2 ^ M by positivity]) (hRM_lb M)
                linarith)
          linarith [hkM_1 M]
        · have hle_R : ∫ x in EuBall 0 (RM M), density (v (kM M)).1 x ≤
              ∫ x in EuBall 0 ((2 : ℝ) ^ (2 * M)), density (v (kM M)).1 x :=
            setIntegral_mono_set (v (kM M)).2.2.1.integrableOn
              (ae_of_all _ fun x => density_nonnegative _ x)
              (ae_of_all _ fun x hx => by
                simp only [EuBall, Esq, Set.mem_ofPred_eq] at hx ⊢
                have hsq : (RM M) ^ 2 ≤ ((2 : ℝ) ^ (2 * M)) ^ 2 :=
                  sq_le_sq' (by linarith [hRM_pos M, show (0 : ℝ) ≤ (2 : ℝ) ^ (2 * M) by positivity]) (hRM_ub M)
                linarith)
          linarith [hkM_2 M]
      have hdiff : Tendsto (fun M => normSq (f1M_prof M) - ∫ x in EuBall 0 (RM M), density (v (kM M)).1 x)
          atTop (𝓝 0) := by
        have h0 : Tendsto (fun M : ℕ => (K + 1) / ((M : ℝ) + 1)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (K + 1)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun M => ?_) (fun M => ?_)
        · have h_in : ∫ x in EuBall 0 (RM M), density (v (kM M)).1 x ≤ normSq (f1M_prof M) := by
            have heq : ∫ x in EuBall 0 (RM M), density (f1M_prof M) x =
                ∫ x in EuBall 0 (RM M), density (v (kM M)).1 x := by
              refine setIntegral_congr_ae (measurableSet_EuBall _ _) (Eventually.of_forall fun x hx => ?_)
              have h1 := (radialMask_inside (a := (0 : Space)) (hRM_pos M) hx).1
              simp [f1M_prof, maskedMatter, maskedReal, density, mM, h1]
            rw [← heq]
            exact setIntegral_le_integral (Integrable.add
              (by simpa [Real.norm_eq_abs, sq_abs] using (f1M_prof M).re.fL2.integrable_sq)
              (by simpa [Real.norm_eq_abs, sq_abs] using (f1M_prof M).im.fL2.integrable_sq))
              (Eventually.of_forall fun x => density_nonnegative _ x)
          linarith
        · -- `normSq (f1M_prof M) - ∫_{B(0, RM)} density ≤ ∫_{annulus 0 RM} shellData`
          have h_split : normSq (f1M_prof M) =
              (∫ x in EuBall 0 (RM M), density (f1M_prof M) x) +
              (∫ x in (EuBall 0 (RM M))ᶜ, density (f1M_prof M) x) := by
            have hd1 : Integrable (density (f1M_prof M)) := Integrable.add
              (by simpa [Real.norm_eq_abs, sq_abs] using (f1M_prof M).re.fL2.integrable_sq)
              (by simpa [Real.norm_eq_abs, sq_abs] using (f1M_prof M).im.fL2.integrable_sq)
            exact (integral_add_compl (measurableSet_EuBall _ _) hd1).symm
          have heq_in : ∫ x in EuBall 0 (RM M), density (f1M_prof M) x =
              ∫ x in EuBall 0 (RM M), density (v (kM M)).1 x := by
            refine setIntegral_congr_ae (measurableSet_EuBall _ _) (Eventually.of_forall fun x hx => ?_)
            have h1 := (radialMask_inside (a := (0 : Space)) (hRM_pos M) hx).1
            simp [f1M_prof, maskedMatter, maskedReal, density, mM, h1]
          have h_out : ∫ x in (EuBall 0 (RM M))ᶜ, density (f1M_prof M) x ≤
              ∫ x in annulus 0 (RM M), shellData (flatToQuartic p (v (kM M))) x := by
            have h_sub : (EuBall 0 (RM M))ᶜ ∩ EuBall 0 (2 * RM M) = annulus 0 (RM M) := by
              ext x; simp [annulus, and_comm]
            have h_zero : ∫ x in (EuBall 0 (2 * RM M))ᶜ, density (f1M_prof M) x = 0 := by
              refine setIntegral_eq_zero_of_ae_eq_zero (Eventually.of_forall fun x hx => ?_)
              have h2 := (radialMask_outside (a := (0 : Space)) (hRM_pos M) hx).1
              simp [f1M_prof, maskedMatter, maskedReal, density, mM, h2]
            have h_le_sh : ∫ x in annulus 0 (RM M), density (f1M_prof M) x ≤
                ∫ x in annulus 0 (RM M), shellData (flatToQuartic p (v (kM M))) x := by
              refine setIntegral_mono_on
                ((Integrable.add
                  (by simpa [Real.norm_eq_abs, sq_abs] using (f1M_prof M).re.fL2.integrable_sq)
                  (by simpa [Real.norm_eq_abs, sq_abs] using (f1M_prof M).im.fL2.integrable_sq)).integrableOn)
                (flat_shell_integrable p (v (kM M))).integrableOn
                (annulus_measurable _ _) fun x _ => ?_
              have hm01 : (mM M).a x ^ 2 ≤ 1 := by
                have := ((mM M).bounds x).1; have := ((mM M).bounds x).2; nlinarith
              have hd_le : density (f1M_prof M) x ≤ density (v (kM M)).1 x := by
                change ((mM M).a x * (v (kM M)).1.re.f x) ^ 2 + ((mM M).a x * (v (kM M)).1.im.f x) ^ 2 ≤
                  (v (kM M)).1.re.f x ^ 2 + (v (kM M)).1.im.f x ^ 2
                have : ((mM M).a x * (v (kM M)).1.re.f x) ^ 2 + ((mM M).a x * (v (kM M)).1.im.f x) ^ 2 =
                    (mM M).a x ^ 2 * ((v (kM M)).1.re.f x ^ 2 + (v (kM M)).1.im.f x ^ 2) := by ring
                rw [this]; exact mul_le_of_le_one_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) hm01
              have hsh : shellData (flatToQuartic p (v (kM M))) x =
                  matterGradientSq (v (kM M)).1 x + density (v (kM M)).1 x := by
                simp [shellData, flatToQuartic, fieldGradientSq, vacuum]
              have hm_nn : 0 ≤ matterGradientSq (v (kM M)).1 x :=
                Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
              linarith
            have h_union : (∫ x in annulus 0 (RM M), density (f1M_prof M) x) +
                (∫ x in (EuBall 0 (2 * RM M))ᶜ, density (f1M_prof M) x) =
                ∫ x in (EuBall 0 (RM M))ᶜ, density (f1M_prof M) x := by
              have hdisj : Disjoint (annulus (0 : Space) (RM M)) (EuBall (0 : Space) (2 * RM M))ᶜ := by
                rw [Set.disjoint_iff]
                intro x ⟨hx1, hx2⟩
                exact hx2 hx1.1
              have hu : annulus (0 : Space) (RM M) ∪ (EuBall (0 : Space) (2 * RM M))ᶜ =
                  (EuBall (0 : Space) (RM M))ᶜ := by
                ext x; simp only [Set.mem_union, annulus, Set.mem_sdiff, Set.mem_compl_iff]
                constructor
                · rintro (⟨_, h2⟩ | h2)
                  · exact h2
                  · exact fun h1 => h2 (by simp only [EuBall, Esq, Set.mem_ofPred_eq] at h1 ⊢; nlinarith [hRM_pos M])
                · intro h; by_cases h2 : x ∈ EuBall (0 : Space) (2 * RM M)
                  · exact Or.inl ⟨h2, h⟩
                  · exact Or.inr h2
              have hi1 : Integrable (density (f1M_prof M)) volume := Integrable.add
                (by simpa [Real.norm_eq_abs, sq_abs] using (f1M_prof M).re.fL2.integrable_sq)
                (by simpa [Real.norm_eq_abs, sq_abs] using (f1M_prof M).im.fL2.integrable_sq)
              rw [← setIntegral_union hdisj (measurableSet_EuBall _ _).compl hi1.integrableOn hi1.integrableOn, hu]
            linarith
          linarith [hkM_ann M]
      simpa using h_ball_tend.add hdiff
    -- We have `hN1_tend : normSq (f1M_prof M) → α`, now get `hN2_tend : normSq (f2M_prof M) → N_tot - α`
    -- and energy contradiction!
    have hN2_tend : Tendsto (fun M => normSq (f2M_prof M)) atTop (𝓝 (N_tot - α)) := by
      have h_N_kM : Tendsto (fun M => normSq (v (kM M)).1) atTop (𝓝 N_tot) :=
        hN_tot_tend.comp hkM_tend
      have h_diff : Tendsto (fun M => normSq (f1M_prof M) + normSq (f2M_prof M) - normSq (v (kM M)).1)
          atTop (𝓝 0) := by
        have h0 : Tendsto (fun M : ℕ => -((K + 1) / ((M : ℝ) + 1))) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (K + 1)).neg
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 tendsto_const_nhds (fun M => ?_) (fun M => ?_)
        · -- `normSq (f1M_prof M) + normSq (f2M_prof M) - normSq (v (kM M)).1 ≥ - ∫_{annulus} shellData`
          have hd_int1 : Integrable (density (f1M_prof M)) := Integrable.add
            (by simpa [Real.norm_eq_abs, sq_abs] using (f1M_prof M).re.fL2.integrable_sq)
            (by simpa [Real.norm_eq_abs, sq_abs] using (f1M_prof M).im.fL2.integrable_sq)
          have hd_int2 : Integrable (density (f2M_prof M)) := Integrable.add
            (by simpa [Real.norm_eq_abs, sq_abs] using (f2M_prof M).re.fL2.integrable_sq)
            (by simpa [Real.norm_eq_abs, sq_abs] using (f2M_prof M).im.fL2.integrable_sq)
          have h_sub : normSq (v (kM M)).1 - (normSq (f1M_prof M) + normSq (f2M_prof M)) ≤
              ∫ x in annulus 0 (RM M), shellData (flatToQuartic p (v (kM M))) x := by
            have h_eq : normSq (v (kM M)).1 - (normSq (f1M_prof M) + normSq (f2M_prof M)) =
                ∫ x, (density (v (kM M)).1 x - (density (f1M_prof M) x + density (f2M_prof M) x)) := by
              unfold normSq
              rw [← integral_add hd_int1 hd_int2,
                ← integral_sub (g := fun x => density (f1M_prof M) x + density (f2M_prof M) x)
                  (v (kM M)).2.2.1 (hd_int1.add hd_int2)]
            rw [h_eq]
            have h_ann_eq : ∫ x, (density (v (kM M)).1 x - (density (f1M_prof M) x + density (f2M_prof M) x)) =
                ∫ x in annulus 0 (RM M),
                  (density (v (kM M)).1 x - (density (f1M_prof M) x + density (f2M_prof M) x)) := by
              rw [← integral_indicator (annulus_measurable _ _)]
              refine integral_congr_ae (Eventually.of_forall fun x => ?_)
              by_cases hx : x ∈ annulus (0 : Space) (RM M)
              · simp [hx]
              · simp only [Set.indicator_of_notMem hx]
                simp only [annulus, Set.mem_sdiff, not_and, not_not] at hx
                by_cases h1 : x ∈ EuBall (0 : Space) (RM M)
                · have hm1 := (radialMask_inside (a := (0 : Space)) (hRM_pos M) h1).1
                  simp [f1M_prof, f2M_prof, maskedMatter, maskedReal, complementMask, density, mM, kM', hm1]
                · have h2 : x ∈ (EuBall (0 : Space) (2 * RM M))ᶜ := fun h2' => h1 (hx h2')
                  have hm0 := (radialMask_outside (a := (0 : Space)) (hRM_pos M) h2).1
                  simp [f1M_prof, f2M_prof, maskedMatter, maskedReal, complementMask, density, mM, kM', hm0]
            rw [h_ann_eq]
            refine (setIntegral_mono_on ((v (kM M)).2.2.1.sub (hd_int1.add hd_int2)).integrableOn
              (flat_shell_integrable p (v (kM M))).integrableOn (annulus_measurable _ _) fun x _ => ?_).trans
              (le_refl _)
            have h_nn : 0 ≤ density (f1M_prof M) x + density (f2M_prof M) x :=
              add_nonneg (density_nonnegative _ x) (density_nonnegative _ x)
            have hsh : shellData (flatToQuartic p (v (kM M))) x =
                matterGradientSq (v (kM M)).1 x + density (v (kM M)).1 x := by
              simp [shellData, flatToQuartic, fieldGradientSq, vacuum]
            have hm_nn : 0 ≤ matterGradientSq (v (kM M)).1 x :=
              Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
            change density (v (kM M)).1 x - (density (f1M_prof M) x + density (f2M_prof M) x) ≤
              shellData (flatToQuartic p (v (kM M))) x
            rw [hsh]
            linarith
          linarith [hkM_ann M]
        · have hd_int1 : Integrable (density (f1M_prof M)) := Integrable.add
            (by simpa [Real.norm_eq_abs, sq_abs] using (f1M_prof M).re.fL2.integrable_sq)
            (by simpa [Real.norm_eq_abs, sq_abs] using (f1M_prof M).im.fL2.integrable_sq)
          have hd_int2 : Integrable (density (f2M_prof M)) := Integrable.add
            (by simpa [Real.norm_eq_abs, sq_abs] using (f2M_prof M).re.fL2.integrable_sq)
            (by simpa [Real.norm_eq_abs, sq_abs] using (f2M_prof M).im.fL2.integrable_sq)
          unfold normSq
          rw [← integral_add hd_int1 hd_int2, sub_nonpos]
          refine integral_mono (hd_int1.add hd_int2) (v (kM M)).2.2.1 fun x => ?_
          have h1 := ((mM M).bounds x).1; have h2 := ((mM M).bounds x).2
          have hsq : (mM M).a x ^ 2 + (1 - (mM M).a x) ^ 2 ≤ 1 := by nlinarith
          change ((mM M).a x * (v (kM M)).1.re.f x) ^ 2 + ((mM M).a x * (v (kM M)).1.im.f x) ^ 2 +
              (((1 - (mM M).a x) * (v (kM M)).1.re.f x) ^ 2 +
                ((1 - (mM M).a x) * (v (kM M)).1.im.f x) ^ 2) ≤
              (v (kM M)).1.re.f x ^ 2 + (v (kM M)).1.im.f x ^ 2
          have hid : ((mM M).a x * (v (kM M)).1.re.f x) ^ 2 + ((mM M).a x * (v (kM M)).1.im.f x) ^ 2 +
              (((1 - (mM M).a x) * (v (kM M)).1.re.f x) ^ 2 +
                ((1 - (mM M).a x) * (v (kM M)).1.im.f x) ^ 2) =
              ((mM M).a x ^ 2 + (1 - (mM M).a x) ^ 2) *
                ((v (kM M)).1.re.f x ^ 2 + (v (kM M)).1.im.f x ^ 2) := by ring
          rw [hid]; exact mul_le_of_le_one_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) hsq
      have hsum := h_diff.add h_N_kM
      have hsub := hsum.sub hN1_tend
      refine hsub.congr (fun M => by ring) |>.trans_eq (by ring)
    -- Strong L² convergence of `f1M_prof M → fLim` and weak L² convergence of gradients → `liminf E_qM(f1M) ≥ E_q(fLim)`
    have hf1_weak_re : ∀ w : Lp ℝ 2 (volume : Measure Space),
        Tendsto (fun M => inner ℝ ((f1M_prof M).re.fL2.toLp _) w) atTop (𝓝 (inner ℝ (fLim.re.fL2.toLp _) w)) := by
      intro w
      have hsplit : ∀ M, inner ℝ ((f1M_prof M).re.fL2.toLp _) w =
          inner ℝ ((v (kM M)).1.re.fL2.toLp _) w +
          ∫ x, ((mM M).a x - 1) * (v (kM M)).1.re.f x * w x := fun M => by
        have hm_sub : MemLp (fun x => ((mM M).a x - 1) * (v (kM M)).1.re.f x) 2 volume := by
          refine (v (kM M)).1.re.fL2.norm.mono' (((mM M).smooth.continuous.aestronglyMeasurable.sub aestronglyMeasurable_const).mul
            (v (kM M)).1.re.fL2.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
          simp only [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
            ⟨by linarith [((mM M).bounds x).1], by linarith [((mM M).bounds x).2]⟩)
        have hi1 : Integrable (fun x => (v (kM M)).1.re.f x * w x) volume :=
          (v (kM M)).1.re.fL2.integrable_mul (Lp.memLp w)
        have hi2 : Integrable (fun x => ((mM M).a x - 1) * (v (kM M)).1.re.f x * w x) volume :=
          hm_sub.integrable_mul (Lp.memLp w)
        have h_lhs : inner ℝ ((f1M_prof M).re.fL2.toLp _) w =
            ∫ x, (f1M_prof M).re.f x * w x := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(f1M_prof M).re.fL2.coeFn_toLp] with x h1
          simp only [RCLike.inner_apply, conj_trivial]; rw [h1]; ring
        have h_rhs : inner ℝ ((v (kM M)).1.re.fL2.toLp _) w =
            ∫ x, (v (kM M)).1.re.f x * w x := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(v (kM M)).1.re.fL2.coeFn_toLp] with x h2
          simp only [RCLike.inner_apply, conj_trivial]; rw [h2]; ring
        rw [h_lhs, h_rhs, ← integral_add hi1 hi2]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        change (mM M).a x * (v (kM M)).1.re.f x * w x =
          (v (kM M)).1.re.f x * w x + ((mM M).a x - 1) * (v (kM M)).1.re.f x * w x
        ring
      simp_rw [hsplit]
      have h1 : Tendsto (fun M => inner ℝ ((v (kM M)).1.re.fL2.toLp _) w) atTop
          (𝓝 (inner ℝ (fLim.re.fL2.toLp _) w)) := by
        have heq : fLim.re.fL2.toLp _ = fReLim := Lp.ext fLim.re.fL2.coeFn_toLp
        rw [heq]; exact (hw_re w).comp hkM_tend
      have h2 : Tendsto (fun M => ∫ x, ((mM M).a x - 1) * (v (kM M)).1.re.f x * w x) atTop (𝓝 0) := by
        have hw2 : Integrable (fun x => w x ^ 2) := by
          simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp w).integrable_sq
        have hext_w : Tendsto (fun M : ℕ => ∫ x in (EuBall (0 : Space) ((2 : ℝ) ^ M))ᶜ, w x ^ 2) atTop (𝓝 0) := by
          have h0' := (exterior_tendsto_zero hw2 (0 : Space)).comp
            (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2))
          exact h0'.congr fun M => by simp
        have hbd : ∀ M, |∫ x, ((mM M).a x - 1) * (v (kM M)).1.re.f x * w x| ≤
            Real.sqrt K * Real.sqrt (∫ x in (EuBall (0 : Space) ((2 : ℝ) ^ M))ᶜ, w x ^ 2) := fun M => by
          have hm_w : MemLp (fun x => ((mM M).a x - 1) * w x) 2 volume := by
            refine (Lp.memLp w).norm.mono' (((mM M).smooth.continuous.aestronglyMeasurable.sub aestronglyMeasurable_const).mul
              (Lp.memLp w).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
            simp only [Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
              ⟨by linarith [((mM M).bounds x).1], by linarith [((mM M).bounds x).2]⟩)
          have hcs := l2_inner_le_sqrt_mul_sqrt (v (kM M)).1.re.fL2 hm_w
          have heq_lhs : ∫ x, ((mM M).a x - 1) * (v (kM M)).1.re.f x * w x =
              ∫ x, (v (kM M)).1.re.f x * (((mM M).a x - 1) * w x) := by
            congr 1; ext x; ring
          have hw_le : ∫ x, (((mM M).a x - 1) * w x) ^ 2 ≤
              ∫ x in (EuBall (0 : Space) ((2 : ℝ) ^ M))ᶜ, w x ^ 2 := by
            have h_zero : ∀ x ∈ EuBall (0 : Space) ((2 : ℝ) ^ M), (((mM M).a x - 1) * w x) ^ 2 = 0 := by
              intro x hx
              have hx' : x ∈ EuBall (0 : Space) (RM M) := by
                simp only [EuBall, Esq, Set.mem_ofPred_eq] at hx ⊢
                have hsq : ((2 : ℝ) ^ M) ^ 2 ≤ (RM M) ^ 2 :=
                  sq_le_sq' (by linarith [hRM_lb M, show (0 : ℝ) ≤ 2 ^ M by positivity]) (hRM_lb M)
                linarith
              rw [(radialMask_inside (a := (0 : Space)) (hRM_pos M) hx').1]; ring
            have h_compl : ∫ x, (((mM M).a x - 1) * w x) ^ 2 =
                ∫ x in (EuBall (0 : Space) ((2 : ℝ) ^ M))ᶜ, (((mM M).a x - 1) * w x) ^ 2 := by
              rw [← integral_add_compl (measurableSet_EuBall _ _)
                (by simpa [Real.norm_eq_abs, sq_abs] using hm_w.integrable_sq)]
              have hz : ∫ x in EuBall (0 : Space) ((2 : ℝ) ^ M), (((mM M).a x - 1) * w x) ^ 2 = 0 :=
                setIntegral_eq_zero_of_ae_eq_zero (Eventually.of_forall h_zero)
              linarith
            rw [h_compl]
            refine setIntegral_mono_on
              (by simpa [Real.norm_eq_abs, sq_abs] using hm_w.integrable_sq.integrableOn)
              hw2.integrableOn (measurableSet_EuBall _ _).compl fun x _ => ?_
            rw [mul_pow]
            exact mul_le_of_le_one_left (sq_nonneg _) (by
              have := ((mM M).bounds x).1; have := ((mM M).bounds x).2; nlinarith)
          rw [heq_lhs]
          exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt (hv_re_bd (kM M)))
            (Real.sqrt_le_sqrt hw_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        have h0 : Tendsto (fun M => Real.sqrt K * Real.sqrt (∫ x in (EuBall (0 : Space) ((2 : ℝ) ^ M))ᶜ, w x ^ 2))
            atTop (𝓝 0) := by
          have hs : Tendsto (fun M => Real.sqrt (∫ x in (EuBall (0 : Space) ((2 : ℝ) ^ M))ᶜ, w x ^ 2))
              atTop (𝓝 0) := by
            simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hext_w
          simpa using hs.const_mul (Real.sqrt K)
        exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
          simp only [Real.norm_eq_abs]
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
            (fun _ => abs_nonneg _) hbd)
      simpa using h1.add h2
    have hf1_weak_im : ∀ w : Lp ℝ 2 (volume : Measure Space),
        Tendsto (fun M => inner ℝ ((f1M_prof M).im.fL2.toLp _) w) atTop (𝓝 (inner ℝ (fLim.im.fL2.toLp _) w)) := by
      intro w
      have hsplit : ∀ M, inner ℝ ((f1M_prof M).im.fL2.toLp _) w =
          inner ℝ ((v (kM M)).1.im.fL2.toLp _) w +
          ∫ x, ((mM M).a x - 1) * (v (kM M)).1.im.f x * w x := fun M => by
        have hm_sub : MemLp (fun x => ((mM M).a x - 1) * (v (kM M)).1.im.f x) 2 volume := by
          refine (v (kM M)).1.im.fL2.norm.mono' (((mM M).smooth.continuous.aestronglyMeasurable.sub aestronglyMeasurable_const).mul
            (v (kM M)).1.im.fL2.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
          simp only [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
            ⟨by linarith [((mM M).bounds x).1], by linarith [((mM M).bounds x).2]⟩)
        have hi1 : Integrable (fun x => (v (kM M)).1.im.f x * w x) volume :=
          (v (kM M)).1.im.fL2.integrable_mul (Lp.memLp w)
        have hi2 : Integrable (fun x => ((mM M).a x - 1) * (v (kM M)).1.im.f x * w x) volume :=
          hm_sub.integrable_mul (Lp.memLp w)
        have h_lhs : inner ℝ ((f1M_prof M).im.fL2.toLp _) w =
            ∫ x, (f1M_prof M).im.f x * w x := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(f1M_prof M).im.fL2.coeFn_toLp] with x h1
          simp only [RCLike.inner_apply, conj_trivial]; rw [h1]; ring
        have h_rhs : inner ℝ ((v (kM M)).1.im.fL2.toLp _) w =
            ∫ x, (v (kM M)).1.im.f x * w x := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(v (kM M)).1.im.fL2.coeFn_toLp] with x h2
          simp only [RCLike.inner_apply, conj_trivial]; rw [h2]; ring
        rw [h_lhs, h_rhs, ← integral_add hi1 hi2]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        change (mM M).a x * (v (kM M)).1.im.f x * w x =
          (v (kM M)).1.im.f x * w x + ((mM M).a x - 1) * (v (kM M)).1.im.f x * w x
        ring
      simp_rw [hsplit]
      have h1 : Tendsto (fun M => inner ℝ ((v (kM M)).1.im.fL2.toLp _) w) atTop
          (𝓝 (inner ℝ (fLim.im.fL2.toLp _) w)) := by
        have heq : fLim.im.fL2.toLp _ = fImLim := Lp.ext fLim.im.fL2.coeFn_toLp
        rw [heq]; exact (hw_im w).comp hkM_tend
      have h2 : Tendsto (fun M => ∫ x, ((mM M).a x - 1) * (v (kM M)).1.im.f x * w x) atTop (𝓝 0) := by
        have hw2 : Integrable (fun x => w x ^ 2) := by
          simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp w).integrable_sq
        have hext_w : Tendsto (fun M : ℕ => ∫ x in (EuBall (0 : Space) ((2 : ℝ) ^ M))ᶜ, w x ^ 2) atTop (𝓝 0) := by
          have h0' := (exterior_tendsto_zero hw2 (0 : Space)).comp
            (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2))
          exact h0'.congr fun M => by simp
        have hbd : ∀ M, |∫ x, ((mM M).a x - 1) * (v (kM M)).1.im.f x * w x| ≤
            Real.sqrt K * Real.sqrt (∫ x in (EuBall (0 : Space) ((2 : ℝ) ^ M))ᶜ, w x ^ 2) := fun M => by
          have hm_w : MemLp (fun x => ((mM M).a x - 1) * w x) 2 volume := by
            refine (Lp.memLp w).norm.mono' (((mM M).smooth.continuous.aestronglyMeasurable.sub aestronglyMeasurable_const).mul
              (Lp.memLp w).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
            simp only [Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
              ⟨by linarith [((mM M).bounds x).1], by linarith [((mM M).bounds x).2]⟩)
          have hcs := l2_inner_le_sqrt_mul_sqrt (v (kM M)).1.im.fL2 hm_w
          have heq_lhs : ∫ x, ((mM M).a x - 1) * (v (kM M)).1.im.f x * w x =
              ∫ x, (v (kM M)).1.im.f x * (((mM M).a x - 1) * w x) := by
            congr 1; ext x; ring
          have hw_le : ∫ x, (((mM M).a x - 1) * w x) ^ 2 ≤
              ∫ x in (EuBall (0 : Space) ((2 : ℝ) ^ M))ᶜ, w x ^ 2 := by
            have h_zero : ∀ x ∈ EuBall (0 : Space) ((2 : ℝ) ^ M), (((mM M).a x - 1) * w x) ^ 2 = 0 := by
              intro x hx
              have hx' : x ∈ EuBall (0 : Space) (RM M) := by
                simp only [EuBall, Esq, Set.mem_ofPred_eq] at hx ⊢
                have hsq : ((2 : ℝ) ^ M) ^ 2 ≤ (RM M) ^ 2 :=
                  sq_le_sq' (by linarith [hRM_lb M, show (0 : ℝ) ≤ 2 ^ M by positivity]) (hRM_lb M)
                linarith
              rw [(radialMask_inside (a := (0 : Space)) (hRM_pos M) hx').1]; ring
            have h_compl : ∫ x, (((mM M).a x - 1) * w x) ^ 2 =
                ∫ x in (EuBall (0 : Space) ((2 : ℝ) ^ M))ᶜ, (((mM M).a x - 1) * w x) ^ 2 := by
              rw [← integral_add_compl (measurableSet_EuBall _ _)
                (by simpa [Real.norm_eq_abs, sq_abs] using hm_w.integrable_sq)]
              have hz : ∫ x in EuBall (0 : Space) ((2 : ℝ) ^ M), (((mM M).a x - 1) * w x) ^ 2 = 0 :=
                setIntegral_eq_zero_of_ae_eq_zero (Eventually.of_forall h_zero)
              linarith
            rw [h_compl]
            refine setIntegral_mono_on
              (by simpa [Real.norm_eq_abs, sq_abs] using hm_w.integrable_sq.integrableOn)
              hw2.integrableOn (measurableSet_EuBall _ _).compl fun x _ => ?_
            rw [mul_pow]
            exact mul_le_of_le_one_left (sq_nonneg _) (by
              have := ((mM M).bounds x).1; have := ((mM M).bounds x).2; nlinarith)
          rw [heq_lhs]
          exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt (hv_im_bd (kM M)))
            (Real.sqrt_le_sqrt hw_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        have h0 : Tendsto (fun M => Real.sqrt K * Real.sqrt (∫ x in (EuBall (0 : Space) ((2 : ℝ) ^ M))ᶜ, w x ^ 2))
            atTop (𝓝 0) := by
          have hs : Tendsto (fun M => Real.sqrt (∫ x in (EuBall (0 : Space) ((2 : ℝ) ^ M))ᶜ, w x ^ 2))
              atTop (𝓝 0) := by
            simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hext_w
          simpa using hs.const_mul (Real.sqrt K)
        exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
          simp only [Real.norm_eq_abs]
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
            (fun _ => abs_nonneg _) hbd)
      simpa using h1.add h2
    -- From weak convergence + normSq → α, get strong L² convergence of `f1M_prof M` to `fLim`,
    -- hence `matterV p (f1M_prof M) → matterV p fLim`.
    have hf1_norm_re_lsc : ∀ ε > 0, ∀ᶠ M in atTop,
        ‖fLim.re.fL2.toLp _‖ ^ 2 - ε ≤ ‖(f1M_prof M).re.fL2.toLp _‖ ^ 2 :=
      flat_l2_norm_sq_lsc _ _ hf1_weak_re
    have hf1_norm_im_lsc : ∀ ε > 0, ∀ᶠ M in atTop,
        ‖fLim.im.fL2.toLp _‖ ^ 2 - ε ≤ ‖(f1M_prof M).im.fL2.toLp _‖ ^ 2 :=
      flat_l2_norm_sq_lsc _ _ hf1_weak_im
    have hnormSq_eq : ∀ f0 : MatterProfile,
        normSq f0 = ‖f0.re.fL2.toLp _‖ ^ 2 + ‖f0.im.fL2.toLp _‖ ^ 2 := fun f0 => by
      unfold normSq density
      rw [integral_add
        (by simpa [Real.norm_eq_abs, sq_abs] using f0.re.fL2.integrable_sq)
        (by simpa [Real.norm_eq_abs, sq_abs] using f0.im.fL2.integrable_sq)]
      congr 1
      · rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [f0.re.fL2.coeFn_toLp] with x hx
        simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; ring
      · rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [f0.im.fL2.coeFn_toLp] with x hx
        simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; ring
    have hf1_re_norm : Tendsto (fun M => ‖(f1M_prof M).re.fL2.toLp _‖) atTop (𝓝 ‖fLim.re.fL2.toLp _‖) := by
      have h2 := flat_tendsto_of_sum_and_lsc (by norm_num : 0 < 2)
        (fun i M => match i with | 0 => ‖(f1M_prof M).re.fL2.toLp _‖ ^ 2 | 1 => ‖(f1M_prof M).im.fL2.toLp _‖ ^ 2)
        (fun i => match i with | 0 => ‖fLim.re.fL2.toLp _‖ ^ 2 | 1 => ‖fLim.im.fL2.toLp _‖ ^ 2)
        (by
          simp_rw [Fin.sum_univ_two]
          exact (hN1_tend.congr fun M => hnormSq_eq (f1M_prof M)).trans_eq (by rw [show α = normSq fLim from rfl, hnormSq_eq fLim]))
        (fun i => by fin_cases i <;> [exact hf1_norm_re_lsc; exact hf1_norm_im_lsc])
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto _).comp (h2 0)
    have hf1_im_norm : Tendsto (fun M => ‖(f1M_prof M).im.fL2.toLp _‖) atTop (𝓝 ‖fLim.im.fL2.toLp _‖) := by
      have h2 := flat_tendsto_of_sum_and_lsc (by norm_num : 0 < 2)
        (fun i M => match i with | 0 => ‖(f1M_prof M).re.fL2.toLp _‖ ^ 2 | 1 => ‖(f1M_prof M).im.fL2.toLp _‖ ^ 2)
        (fun i => match i with | 0 => ‖fLim.re.fL2.toLp _‖ ^ 2 | 1 => ‖fLim.im.fL2.toLp _‖ ^ 2)
        (by
          simp_rw [Fin.sum_univ_two]
          exact (hN1_tend.congr fun M => hnormSq_eq (f1M_prof M)).trans_eq (by rw [show α = normSq fLim from rfl, hnormSq_eq fLim]))
        (fun i => by fin_cases i <;> [exact hf1_norm_re_lsc; exact hf1_norm_im_lsc])
      simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
        (Real.continuous_sqrt.tendsto _).comp (h2 1)
    have hf1_re_strong := flat_l2_sq_tendsto_of_weak_and_norm (fun M => (f1M_prof M).re.f) fLim.re.f
      (fun M => (f1M_prof M).re.fL2) fLim.re.fL2 hf1_weak_re hf1_re_norm
    have hf1_im_strong := flat_l2_sq_tendsto_of_weak_and_norm (fun M => (f1M_prof M).im.f) fLim.im.f
      (fun M => (f1M_prof M).im.fL2) fLim.im.fL2 hf1_weak_im hf1_im_norm
    have hf1_dens_L1 := flat_density_L1_tendsto_of_L2 f1M_prof fLim hf1_re_strong hf1_im_strong
    have hf1_V_tend : Tendsto (fun M => matterV p (f1M_prof M)) atTop (𝓝 (matterV p fLim)) := by
      let Lip := |p.m ^ 2 - p.lam| + p.lam
      have h0 : Tendsto (fun M => |matterV p (f1M_prof M) - matterV p fLim|) atTop (𝓝 0) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa using hf1_dens_L1.const_mul Lip) (fun _ => abs_nonneg _) (fun M => ?_)
        have hd1 : Integrable (density (f1M_prof M)) := Integrable.add
          (by simpa [Real.norm_eq_abs, sq_abs] using (f1M_prof M).re.fL2.integrable_sq)
          (by simpa [Real.norm_eq_abs, sq_abs] using (f1M_prof M).im.fL2.integrable_sq)
        have hp1 : Integrable (fun x => potential p (density (f1M_prof M) x)) := by
          refine (hd1.const_mul (p.m ^ 2)).mono' ?_ (Eventually.of_forall fun x => ?_)
          · have hmeas_pot : Measurable (potential p) := by
              unfold potential SSZPaper.saturatingPotential
              exact (measurable_const.mul measurable_id).add
                (measurable_const.mul (Real.measurable_log.comp
                  (measurable_const.add (measurable_const.mul measurable_id))))
            exact (hmeas_pot.comp_aemeasurable hd1.1.aemeasurable).aestronglyMeasurable
          · have hd0 := density_nonnegative (f1M_prof M) x
            rw [Real.norm_of_nonneg ((concrete_potential_lower p _ hd0).trans' (mul_nonneg (sq_nonneg _) hd0))]
            exact concrete_potential_upper p _ hd0
        unfold matterV
        rw [← integral_sub hp1 hpot_lim_int, ← integral_const_mul]
        refine abs_integral_le_integral_abs.trans (integral_mono (hp1.sub hpot_lim_int).norm
          ((hd1.sub hdens_lim_int).norm.const_mul Lip) fun x =>
          flat_potential_lipschitz p (density_nonnegative _ x) (density_nonnegative _ x))
      exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h0)
    -- Weak L² convergence of gradients of `f1M_prof M` to `fLim`!
    obtain ⟨C_W, hC_W, hW⟩ := radialWindow_bound
    have hf1_weak_gre : ∀ i w,
        Tendsto (fun M => inner ℝ (((f1M_prof M).re.gradL2 i).toLp _) w) atTop
          (𝓝 (inner ℝ ((fLim.re.gradL2 i).toLp _) w)) := by
      intro i w
      have hsplit : ∀ M, inner ℝ (((f1M_prof M).re.gradL2 i).toLp _) w =
          (inner ℝ (((v (kM M)).1.re.gradL2 i).toLp _) w +
          (∫ x, ((mM M).a x - 1) * (v (kM M)).1.re.grad i x * w x)) +
          (∫ x, partialD (mM M).a i x * (v (kM M)).1.re.f x * w x) := fun M => by
        have hm1 : MemLp (fun x => ((mM M).a x - 1) * (v (kM M)).1.re.grad i x) 2 volume := by
          refine ((v (kM M)).1.re.gradL2 i).norm.mono' (((mM M).smooth.continuous.aestronglyMeasurable.sub aestronglyMeasurable_const).mul
            ((v (kM M)).1.re.gradL2 i).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
          simp only [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
            ⟨by linarith [((mM M).bounds x).1], by linarith [((mM M).bounds x).2]⟩)
        have hm2 : MemLp (fun x => partialD (mM M).a i x * (v (kM M)).1.re.f x) 2 volume := by
          refine ((v (kM M)).1.re.fL2.const_mul (C_W / RM M)).norm.mono'
            (((((mM M).smooth.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable).mul (v (kM M)).1.re.fL2.aestronglyMeasurable)
            (Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (div_nonneg hC_W.le (hRM_pos M).le)]
          exact mul_le_mul_of_nonneg_right (radialMask_deriv hW (0 : Space) (hRM_pos M) i x) (abs_nonneg _)
        have hi0 : Integrable (fun x => (v (kM M)).1.re.grad i x * w x) volume :=
          ((v (kM M)).1.re.gradL2 i).integrable_mul (Lp.memLp w)
        have hi1 : Integrable (fun x => ((mM M).a x - 1) * (v (kM M)).1.re.grad i x * w x) volume :=
          hm1.integrable_mul (Lp.memLp w)
        have hi2 : Integrable (fun x => partialD (mM M).a i x * (v (kM M)).1.re.f x * w x) volume :=
          hm2.integrable_mul (Lp.memLp w)
        have h_lhs : inner ℝ (((f1M_prof M).re.gradL2 i).toLp _) w =
            ∫ x, (f1M_prof M).re.grad i x * w x := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [((f1M_prof M).re.gradL2 i).coeFn_toLp] with x h1
          simp only [RCLike.inner_apply, conj_trivial]; rw [h1]; ring
        have h_rhs : inner ℝ (((v (kM M)).1.re.gradL2 i).toLp _) w =
            ∫ x, (v (kM M)).1.re.grad i x * w x := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [((v (kM M)).1.re.gradL2 i).coeFn_toLp] with x h2
          simp only [RCLike.inner_apply, conj_trivial]; rw [h2]; ring
        rw [h_lhs, h_rhs, ← integral_add hi0 hi1,
          ← integral_add (f := fun x => (v (kM M)).1.re.grad i x * w x + ((mM M).a x - 1) * (v (kM M)).1.re.grad i x * w x) (hi0.add hi1) hi2]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        change ((mM M).a x * (v (kM M)).1.re.grad i x + partialD (mM M).a i x * (v (kM M)).1.re.f x) * w x =
          ((v (kM M)).1.re.grad i x * w x + ((mM M).a x - 1) * (v (kM M)).1.re.grad i x * w x) +
          partialD (mM M).a i x * (v (kM M)).1.re.f x * w x
        ring
      simp_rw [hsplit]
      have h1 : Tendsto (fun M => inner ℝ (((v (kM M)).1.re.gradL2 i).toLp _) w) atTop
          (𝓝 (inner ℝ ((fLim.re.gradL2 i).toLp _) w)) := by
        have heq : (fLim.re.gradL2 i).toLp _ = gReLim i := Lp.ext (fLim.re.gradL2 i).coeFn_toLp
        rw [heq]; exact (hw_gre i w).comp hkM_tend
      have h2 : Tendsto (fun M => ∫ x, ((mM M).a x - 1) * (v (kM M)).1.re.grad i x * w x) atTop (𝓝 0) := by
        have hw2 : Integrable (fun x => w x ^ 2) := by
          simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp w).integrable_sq
        have hext_w : Tendsto (fun M : ℕ => ∫ x in (EuBall (0 : Space) ((2 : ℝ) ^ M))ᶜ, w x ^ 2) atTop (𝓝 0) := by
          have h0' := (exterior_tendsto_zero hw2 (0 : Space)).comp
            (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2))
          exact h0'.congr fun M => by simp
        have hbd : ∀ M, |∫ x, ((mM M).a x - 1) * (v (kM M)).1.re.grad i x * w x| ≤
            Real.sqrt K * Real.sqrt (∫ x in (EuBall (0 : Space) ((2 : ℝ) ^ M))ᶜ, w x ^ 2) := fun M => by
          have hm_w : MemLp (fun x => ((mM M).a x - 1) * w x) 2 volume := by
            refine (Lp.memLp w).norm.mono' (((mM M).smooth.continuous.aestronglyMeasurable.sub aestronglyMeasurable_const).mul
              (Lp.memLp w).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
            simp only [Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
              ⟨by linarith [((mM M).bounds x).1], by linarith [((mM M).bounds x).2]⟩)
          have hcs := l2_inner_le_sqrt_mul_sqrt ((v (kM M)).1.re.gradL2 i) hm_w
          have heq_lhs : ∫ x, ((mM M).a x - 1) * (v (kM M)).1.re.grad i x * w x =
              ∫ x, (v (kM M)).1.re.grad i x * (((mM M).a x - 1) * w x) := by
            congr 1; ext x; ring
          have hw_le : ∫ x, (((mM M).a x - 1) * w x) ^ 2 ≤
              ∫ x in (EuBall (0 : Space) ((2 : ℝ) ^ M))ᶜ, w x ^ 2 := by
            have h_zero : ∀ x ∈ EuBall (0 : Space) ((2 : ℝ) ^ M), (((mM M).a x - 1) * w x) ^ 2 = 0 := by
              intro x hx
              have hx' : x ∈ EuBall (0 : Space) (RM M) := by
                simp only [EuBall, Esq, Set.mem_ofPred_eq] at hx ⊢
                have hsq : ((2 : ℝ) ^ M) ^ 2 ≤ (RM M) ^ 2 :=
                  sq_le_sq' (by linarith [hRM_lb M, show (0 : ℝ) ≤ 2 ^ M by positivity]) (hRM_lb M)
                linarith
              rw [(radialMask_inside (a := (0 : Space)) (hRM_pos M) hx').1]; ring
            have h_compl : ∫ x, (((mM M).a x - 1) * w x) ^ 2 =
                ∫ x in (EuBall (0 : Space) ((2 : ℝ) ^ M))ᶜ, (((mM M).a x - 1) * w x) ^ 2 := by
              rw [← integral_add_compl (measurableSet_EuBall _ _)
                (by simpa [Real.norm_eq_abs, sq_abs] using hm_w.integrable_sq)]
              have hz : ∫ x in EuBall (0 : Space) ((2 : ℝ) ^ M), (((mM M).a x - 1) * w x) ^ 2 = 0 :=
                setIntegral_eq_zero_of_ae_eq_zero (Eventually.of_forall h_zero)
              linarith
            rw [h_compl]
            refine setIntegral_mono_on
              (by simpa [Real.norm_eq_abs, sq_abs] using hm_w.integrable_sq.integrableOn)
              hw2.integrableOn (measurableSet_EuBall _ _).compl fun x _ => ?_
            rw [mul_pow]
            exact mul_le_of_le_one_left (sq_nonneg _) (by
              have := ((mM M).bounds x).1; have := ((mM M).bounds x).2; nlinarith)
          rw [heq_lhs]
          exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt (hv_gre_bd (kM M) i))
            (Real.sqrt_le_sqrt hw_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        have h0 : Tendsto (fun M => Real.sqrt K * Real.sqrt (∫ x in (EuBall (0 : Space) ((2 : ℝ) ^ M))ᶜ, w x ^ 2))
            atTop (𝓝 0) := by
          have hs : Tendsto (fun M => Real.sqrt (∫ x in (EuBall (0 : Space) ((2 : ℝ) ^ M))ᶜ, w x ^ 2))
              atTop (𝓝 0) := by
            simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hext_w
          simpa using hs.const_mul (Real.sqrt K)
        exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
          simp only [Real.norm_eq_abs]
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
            (fun _ => abs_nonneg _) hbd)
      have h3 : Tendsto (fun M => ∫ x, partialD (mM M).a i x * (v (kM M)).1.re.f x * w x) atTop (𝓝 0) := by
        have hbd : ∀ M, |∫ x, partialD (mM M).a i x * (v (kM M)).1.re.f x * w x| ≤
            (C_W / (2 : ℝ) ^ M) * Real.sqrt K * ‖w‖ := fun M => by
          have hm2 : MemLp (fun x => partialD (mM M).a i x * (v (kM M)).1.re.f x) 2 volume := by
            refine ((v (kM M)).1.re.fL2.const_mul (C_W / RM M)).norm.mono'
              (((((mM M).smooth.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable).mul (v (kM M)).1.re.fL2.aestronglyMeasurable)
              (Eventually.of_forall fun x => by
                rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
                  abs_of_nonneg (div_nonneg hC_W.le (hRM_pos M).le)]
                exact mul_le_mul_of_nonneg_right (radialMask_deriv hW (0 : Space) (hRM_pos M) i x) (abs_nonneg _))
          have hcs := l2_inner_le_sqrt_mul_sqrt hm2 (Lp.memLp w)
          have h_n2 : ∫ x, (partialD (mM M).a i x * (v (kM M)).1.re.f x) ^ 2 ≤
              (C_W / (2 : ℝ) ^ M) ^ 2 * K := by
            have h1 : ∫ x, (partialD (mM M).a i x * (v (kM M)).1.re.f x) ^ 2 ≤
                ∫ x, (C_W / (2 : ℝ) ^ M) ^ 2 * (v (kM M)).1.re.f x ^ 2 := by
              have hre_sq : Integrable (fun x => (v (kM M)).1.re.f x ^ 2) volume :=
                by simpa [Real.norm_eq_abs, sq_abs] using (v (kM M)).1.re.fL2.integrable_sq
              refine integral_mono
                (by simpa [Real.norm_eq_abs, sq_abs] using hm2.integrable_sq)
                (hre_sq.const_mul _)
                fun x => ?_
              rw [mul_pow]
              have hd := radialMask_deriv hW (0 : Space) (hRM_pos M) i x
              have hd2 : partialD (mM M).a i x ≤ C_W / (2 : ℝ) ^ M :=
                (le_abs_self _).trans (hd.trans (div_le_div_of_nonneg_left hC_W.le (by positivity) (hRM_lb M)))
              have hd3 : -(C_W / (2 : ℝ) ^ M) ≤ partialD (mM M).a i x := by
                have := (abs_le.mp (hd.trans (div_le_div_of_nonneg_left hC_W.le (by positivity) (hRM_lb M)))).1
                linarith
              exact mul_le_mul_of_nonneg_right (sq_le_sq' hd3 hd2) (sq_nonneg _)
            rw [integral_const_mul] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left (hv_re_bd (kM M)) (sq_nonneg _))
          have hw_sq : Real.sqrt (∫ x, w x ^ 2) = ‖w‖ := by
            rw [← Real.sqrt_sq (norm_nonneg w), ← real_inner_self_eq_norm_sq, L2.inner_def]
            congr 1; refine integral_congr_ae (Eventually.of_forall fun x => by simp [pow_two])
          rw [hw_sq] at hcs
          have heq_lhs : ∫ x, partialD (mM M).a i x * (v (kM M)).1.re.f x * w x =
              ∫ x, (partialD (mM M).a i x * (v (kM M)).1.re.f x) * w x := rfl
          rw [heq_lhs]
          refine hcs.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
          calc Real.sqrt (∫ x, (partialD (mM M).a i x * (v (kM M)).1.re.f x) ^ 2)
              ≤ Real.sqrt ((C_W / (2 : ℝ) ^ M) ^ 2 * K) := Real.sqrt_le_sqrt h_n2
            _ = (C_W / (2 : ℝ) ^ M) * Real.sqrt K := by
                rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hC_W.le (by positivity))]
        have h0 : Tendsto (fun M => (C_W / (2 : ℝ) ^ M) * Real.sqrt K * ‖w‖) atTop (𝓝 0) := by
          have hpow : Tendsto (fun M : ℕ => ((2 : ℝ) ^ M)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
          have h1' : Tendsto (fun M : ℕ => C_W * ((2 : ℝ) ^ M)⁻¹ * Real.sqrt K * ‖w‖) atTop (𝓝 0) := by
            simpa using (((hpow.const_mul C_W).mul_const (Real.sqrt K)).mul_const ‖w‖)
          refine h1'.congr fun M => by simp [div_eq_mul_inv]
        exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
          simp only [Real.norm_eq_abs]
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
            (fun _ => abs_nonneg _) hbd)
      simpa using (h1.add h2).add h3
    have hf1_weak_gim : ∀ i w,
        Tendsto (fun M => inner ℝ (((f1M_prof M).im.gradL2 i).toLp _) w) atTop
          (𝓝 (inner ℝ ((fLim.im.gradL2 i).toLp _) w)) := by
      intro i w
      have hsplit : ∀ M, inner ℝ (((f1M_prof M).im.gradL2 i).toLp _) w =
          (inner ℝ (((v (kM M)).1.im.gradL2 i).toLp _) w +
          (∫ x, ((mM M).a x - 1) * (v (kM M)).1.im.grad i x * w x)) +
          (∫ x, partialD (mM M).a i x * (v (kM M)).1.im.f x * w x) := fun M => by
        have hm1 : MemLp (fun x => ((mM M).a x - 1) * (v (kM M)).1.im.grad i x) 2 volume := by
          refine ((v (kM M)).1.im.gradL2 i).norm.mono' (((mM M).smooth.continuous.aestronglyMeasurable.sub aestronglyMeasurable_const).mul
            ((v (kM M)).1.im.gradL2 i).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
          simp only [Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
            ⟨by linarith [((mM M).bounds x).1], by linarith [((mM M).bounds x).2]⟩)
        have hm2 : MemLp (fun x => partialD (mM M).a i x * (v (kM M)).1.im.f x) 2 volume := by
          refine ((v (kM M)).1.im.fL2.const_mul (C_W / RM M)).norm.mono'
            (((((mM M).smooth.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable).mul (v (kM M)).1.im.fL2.aestronglyMeasurable)
            (Eventually.of_forall fun x => ?_)
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
            abs_of_nonneg (div_nonneg hC_W.le (hRM_pos M).le)]
          exact mul_le_mul_of_nonneg_right (radialMask_deriv hW (0 : Space) (hRM_pos M) i x) (abs_nonneg _)
        have hi0 : Integrable (fun x => (v (kM M)).1.im.grad i x * w x) volume :=
          ((v (kM M)).1.im.gradL2 i).integrable_mul (Lp.memLp w)
        have hi1 : Integrable (fun x => ((mM M).a x - 1) * (v (kM M)).1.im.grad i x * w x) volume :=
          hm1.integrable_mul (Lp.memLp w)
        have hi2 : Integrable (fun x => partialD (mM M).a i x * (v (kM M)).1.im.f x * w x) volume :=
          hm2.integrable_mul (Lp.memLp w)
        have h_lhs : inner ℝ (((f1M_prof M).im.gradL2 i).toLp _) w =
            ∫ x, (f1M_prof M).im.grad i x * w x := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [((f1M_prof M).im.gradL2 i).coeFn_toLp] with x h1
          simp only [RCLike.inner_apply, conj_trivial]; rw [h1]; ring
        have h_rhs : inner ℝ (((v (kM M)).1.im.gradL2 i).toLp _) w =
            ∫ x, (v (kM M)).1.im.grad i x * w x := by
          rw [L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [((v (kM M)).1.im.gradL2 i).coeFn_toLp] with x h2
          simp only [RCLike.inner_apply, conj_trivial]; rw [h2]; ring
        rw [h_lhs, h_rhs, ← integral_add hi0 hi1,
          ← integral_add (f := fun x => (v (kM M)).1.im.grad i x * w x + ((mM M).a x - 1) * (v (kM M)).1.im.grad i x * w x) (hi0.add hi1) hi2]
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        change ((mM M).a x * (v (kM M)).1.im.grad i x + partialD (mM M).a i x * (v (kM M)).1.im.f x) * w x =
          ((v (kM M)).1.im.grad i x * w x + ((mM M).a x - 1) * (v (kM M)).1.im.grad i x * w x) +
          partialD (mM M).a i x * (v (kM M)).1.im.f x * w x
        ring
      simp_rw [hsplit]
      have h1 : Tendsto (fun M => inner ℝ (((v (kM M)).1.im.gradL2 i).toLp _) w) atTop
          (𝓝 (inner ℝ ((fLim.im.gradL2 i).toLp _) w)) := by
        have heq : (fLim.im.gradL2 i).toLp _ = gImLim i := Lp.ext (fLim.im.gradL2 i).coeFn_toLp
        rw [heq]; exact (hw_gim i w).comp hkM_tend
      have h2 : Tendsto (fun M => ∫ x, ((mM M).a x - 1) * (v (kM M)).1.im.grad i x * w x) atTop (𝓝 0) := by
        have hw2 : Integrable (fun x => w x ^ 2) := by
          simpa [Real.norm_eq_abs, sq_abs] using (Lp.memLp w).integrable_sq
        have hext_w : Tendsto (fun M : ℕ => ∫ x in (EuBall (0 : Space) ((2 : ℝ) ^ M))ᶜ, w x ^ 2) atTop (𝓝 0) := by
          have h0' := (exterior_tendsto_zero hw2 (0 : Space)).comp
            (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < 2))
          exact h0'.congr fun M => by simp
        have hbd : ∀ M, |∫ x, ((mM M).a x - 1) * (v (kM M)).1.im.grad i x * w x| ≤
            Real.sqrt K * Real.sqrt (∫ x in (EuBall (0 : Space) ((2 : ℝ) ^ M))ᶜ, w x ^ 2) := fun M => by
          have hm_w : MemLp (fun x => ((mM M).a x - 1) * w x) 2 volume := by
            refine (Lp.memLp w).norm.mono' (((mM M).smooth.continuous.aestronglyMeasurable.sub aestronglyMeasurable_const).mul
              (Lp.memLp w).aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
            simp only [Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
              ⟨by linarith [((mM M).bounds x).1], by linarith [((mM M).bounds x).2]⟩)
          have hcs := l2_inner_le_sqrt_mul_sqrt ((v (kM M)).1.im.gradL2 i) hm_w
          have heq_lhs : ∫ x, ((mM M).a x - 1) * (v (kM M)).1.im.grad i x * w x =
              ∫ x, (v (kM M)).1.im.grad i x * (((mM M).a x - 1) * w x) := by
            congr 1; ext x; ring
          have hw_le : ∫ x, (((mM M).a x - 1) * w x) ^ 2 ≤
              ∫ x in (EuBall (0 : Space) ((2 : ℝ) ^ M))ᶜ, w x ^ 2 := by
            have h_zero : ∀ x ∈ EuBall (0 : Space) ((2 : ℝ) ^ M), (((mM M).a x - 1) * w x) ^ 2 = 0 := by
              intro x hx
              have hx' : x ∈ EuBall (0 : Space) (RM M) := by
                simp only [EuBall, Esq, Set.mem_ofPred_eq] at hx ⊢
                have hsq : ((2 : ℝ) ^ M) ^ 2 ≤ (RM M) ^ 2 :=
                  sq_le_sq' (by linarith [hRM_lb M, show (0 : ℝ) ≤ 2 ^ M by positivity]) (hRM_lb M)
                linarith
              rw [(radialMask_inside (a := (0 : Space)) (hRM_pos M) hx').1]; ring
            have h_compl : ∫ x, (((mM M).a x - 1) * w x) ^ 2 =
                ∫ x in (EuBall (0 : Space) ((2 : ℝ) ^ M))ᶜ, (((mM M).a x - 1) * w x) ^ 2 := by
              rw [← integral_add_compl (measurableSet_EuBall _ _)
                (by simpa [Real.norm_eq_abs, sq_abs] using hm_w.integrable_sq)]
              have hz : ∫ x in EuBall (0 : Space) ((2 : ℝ) ^ M), (((mM M).a x - 1) * w x) ^ 2 = 0 :=
                setIntegral_eq_zero_of_ae_eq_zero (Eventually.of_forall h_zero)
              linarith
            rw [h_compl]
            refine setIntegral_mono_on
              (by simpa [Real.norm_eq_abs, sq_abs] using hm_w.integrable_sq.integrableOn)
              hw2.integrableOn (measurableSet_EuBall _ _).compl fun x _ => ?_
            rw [mul_pow]
            exact mul_le_of_le_one_left (sq_nonneg _) (by
              have := ((mM M).bounds x).1; have := ((mM M).bounds x).2; nlinarith)
          rw [heq_lhs]
          exact hcs.trans (mul_le_mul (Real.sqrt_le_sqrt (hv_gim_bd (kM M) i))
            (Real.sqrt_le_sqrt hw_le) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        have h0 : Tendsto (fun M => Real.sqrt K * Real.sqrt (∫ x in (EuBall (0 : Space) ((2 : ℝ) ^ M))ᶜ, w x ^ 2))
            atTop (𝓝 0) := by
          have hs : Tendsto (fun M => Real.sqrt (∫ x in (EuBall (0 : Space) ((2 : ℝ) ^ M))ᶜ, w x ^ 2))
              atTop (𝓝 0) := by
            simpa [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hext_w
          simpa using hs.const_mul (Real.sqrt K)
        exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
          simp only [Real.norm_eq_abs]
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
            (fun _ => abs_nonneg _) hbd)
      have h3 : Tendsto (fun M => ∫ x, partialD (mM M).a i x * (v (kM M)).1.im.f x * w x) atTop (𝓝 0) := by
        have hbd : ∀ M, |∫ x, partialD (mM M).a i x * (v (kM M)).1.im.f x * w x| ≤
            (C_W / (2 : ℝ) ^ M) * Real.sqrt K * ‖w‖ := fun M => by
          have hm2 : MemLp (fun x => partialD (mM M).a i x * (v (kM M)).1.im.f x) 2 volume := by
            refine ((v (kM M)).1.im.fL2.const_mul (C_W / RM M)).norm.mono'
              (((((mM M).smooth.continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable).mul (v (kM M)).1.im.fL2.aestronglyMeasurable)
              (Eventually.of_forall fun x => by
                rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
                  abs_of_nonneg (div_nonneg hC_W.le (hRM_pos M).le)]
                exact mul_le_mul_of_nonneg_right (radialMask_deriv hW (0 : Space) (hRM_pos M) i x) (abs_nonneg _))
          have hcs := l2_inner_le_sqrt_mul_sqrt hm2 (Lp.memLp w)
          have h_n2 : ∫ x, (partialD (mM M).a i x * (v (kM M)).1.im.f x) ^ 2 ≤
              (C_W / (2 : ℝ) ^ M) ^ 2 * K := by
            have h1 : ∫ x, (partialD (mM M).a i x * (v (kM M)).1.im.f x) ^ 2 ≤
                ∫ x, (C_W / (2 : ℝ) ^ M) ^ 2 * (v (kM M)).1.im.f x ^ 2 := by
              have him_sq : Integrable (fun x => (v (kM M)).1.im.f x ^ 2) volume :=
                by simpa [Real.norm_eq_abs, sq_abs] using (v (kM M)).1.im.fL2.integrable_sq
              refine integral_mono
                (by simpa [Real.norm_eq_abs, sq_abs] using hm2.integrable_sq)
                (him_sq.const_mul _)
                fun x => ?_
              rw [mul_pow]
              have hd := radialMask_deriv hW (0 : Space) (hRM_pos M) i x
              have hd2 : partialD (mM M).a i x ≤ C_W / (2 : ℝ) ^ M :=
                (le_abs_self _).trans (hd.trans (div_le_div_of_nonneg_left hC_W.le (by positivity) (hRM_lb M)))
              have hd3 : -(C_W / (2 : ℝ) ^ M) ≤ partialD (mM M).a i x := by
                have := (abs_le.mp (hd.trans (div_le_div_of_nonneg_left hC_W.le (by positivity) (hRM_lb M)))).1
                linarith
              exact mul_le_mul_of_nonneg_right (sq_le_sq' hd3 hd2) (sq_nonneg _)
            rw [integral_const_mul] at h1
            exact h1.trans (mul_le_mul_of_nonneg_left (hv_im_bd (kM M)) (sq_nonneg _))
          have hw_sq : Real.sqrt (∫ x, w x ^ 2) = ‖w‖ := by
            rw [← Real.sqrt_sq (norm_nonneg w), ← real_inner_self_eq_norm_sq, L2.inner_def]
            congr 1; refine integral_congr_ae (Eventually.of_forall fun x => by simp [pow_two])
          rw [hw_sq] at hcs
          have heq_lhs : ∫ x, partialD (mM M).a i x * (v (kM M)).1.im.f x * w x =
              ∫ x, (partialD (mM M).a i x * (v (kM M)).1.im.f x) * w x := rfl
          rw [heq_lhs]
          refine hcs.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg w))
          calc Real.sqrt (∫ x, (partialD (mM M).a i x * (v (kM M)).1.im.f x) ^ 2)
              ≤ Real.sqrt ((C_W / (2 : ℝ) ^ M) ^ 2 * K) := Real.sqrt_le_sqrt h_n2
            _ = (C_W / (2 : ℝ) ^ M) * Real.sqrt K := by
                rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_nonneg hC_W.le (by positivity))]
        have h0 : Tendsto (fun M => (C_W / (2 : ℝ) ^ M) * Real.sqrt K * ‖w‖) atTop (𝓝 0) := by
          have hpow : Tendsto (fun M : ℕ => ((2 : ℝ) ^ M)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
          have h1' : Tendsto (fun M : ℕ => C_W * ((2 : ℝ) ^ M)⁻¹ * Real.sqrt K * ‖w‖) atTop (𝓝 0) := by
            simpa using (((hpow.const_mul C_W).mul_const (Real.sqrt K)).mul_const ‖w‖)
          refine h1'.congr fun M => by simp [div_eq_mul_inv]
        exact tendsto_zero_iff_norm_tendsto_zero.mpr (by
          simp only [Real.norm_eq_abs]
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
            (fun _ => abs_nonneg _) hbd)
      simpa using (h1.add h2).add h3
    -- `matterT` lsc for `f1M_prof M`
    have hT_eq_sum : ∀ f0 : MatterProfile, matterT f0 =
        ∑ i : Fin 3, (‖(f0.re.gradL2 i).toLp _‖ ^ 2 + ‖(f0.im.gradL2 i).toLp _‖ ^ 2) := fun f0 => by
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
    have hf1_T_lsc : ∀ ε > 0, ∀ᶠ M in atTop, matterT fLim - ε ≤ matterT (f1M_prof M) := fun ε hε => by
      have hre_ev : ∀ᶠ M in atTop, ∀ i : Fin 3,
          ‖(fLim.re.gradL2 i).toLp _‖ ^ 2 - ε / 6 ≤ ‖((f1M_prof M).re.gradL2 i).toLp _‖ ^ 2 :=
        eventually_all.mpr fun i => flat_l2_norm_sq_lsc _ _ (hf1_weak_gre i) (ε / 6) (by positivity)
      have him_ev : ∀ᶠ M in atTop, ∀ i : Fin 3,
          ‖(fLim.im.gradL2 i).toLp _‖ ^ 2 - ε / 6 ≤ ‖((f1M_prof M).im.gradL2 i).toLp _‖ ^ 2 :=
        eventually_all.mpr fun i => flat_l2_norm_sq_lsc _ _ (hf1_weak_gim i) (ε / 6) (by positivity)
      filter_upwards [hre_ev, him_ev] with M hre_M him_M
      rw [hT_eq_sum fLim, hT_eq_sum (f1M_prof M)]
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => add_le_add (hre_M i) (him_M i)
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
      simp only [Finset.sum_add_distrib]
      linarith
    -- Now pick `M` large enough that `E_{qM}(f1M) + E_{Qc - qM}(f2M) > p.m * Qc` AND `≤ p.m * Qc`!
    let qM (M : ℕ) := flatQc p * normSq (f1M_prof M) / (normSq (f1M_prof M) + normSq (f2M_prof M))
    have hqM_tend : Tendsto qM atTop (𝓝 q) := by
      have hden : Tendsto (fun M => normSq (f1M_prof M) + normSq (f2M_prof M)) atTop (𝓝 N_tot) := by
        simpa [add_sub_cancel] using hN1_tend.add hN2_tend
      have hnum : Tendsto (fun M => flatQc p * normSq (f1M_prof M)) atTop (𝓝 (flatQc p * α)) :=
        hN1_tend.const_mul (flatQc p)
      exact hnum.div hden hN_tot_pos.ne'
    have hf2_pos : ∀ᶠ M in atTop, 0 < normSq (f2M_prof M) :=
      hN2_tend.eventually (lt_mem_nhds (by linarith : 0 < N_tot - α))
    have hf1_pos : ∀ᶠ M in atTop, 0 < normSq (f1M_prof M) :=
      hN1_tend.eventually (lt_mem_nhds hα_pos)
    have hqM_bounds : ∀ᶠ M in atTop, 0 < qM M ∧ qM M < flatQc p := by
      filter_upwards [hf1_pos, hf2_pos] with M h1 h2
      refine ⟨by positivity, ?_⟩
      dsimp [qM]
      rw [div_lt_iff₀ (add_pos h1 h2)]
      nlinarith [hQc_pos]
    -- Lower bound on `E_{qM}(f1M) + E_{Qc - qM}(f2M)` for large `M`:
    have hlow_ev : ∀ᶠ M in atTop,
        p.m * flatQc p + gap / 2 ≤
          (qM M ^ 2 / (4 * normSq (f1M_prof M)) + matterT (f1M_prof M) + matterV p (f1M_prof M)) +
          ((flatQc p - qM M) ^ 2 / (4 * normSq (f2M_prof M)) + matterT (f2M_prof M) + matterV p (f2M_prof M)) := by
      have hQ1_tend : Tendsto (fun M => qM M ^ 2 / (4 * normSq (f1M_prof M))) atTop
          (𝓝 (q ^ 2 / (4 * normSq fLim))) :=
        (hqM_tend.pow 2).div (hN1_tend.const_mul 4) (by positivity)
      have h1 := hf1_T_lsc (gap / 8) (by positivity)
      have h2 := hf1_V_tend.eventually (lt_mem_nhds (by linarith : matterV p fLim - gap / 8 < matterV p fLim))
      have h3 := hQ1_tend.eventually (lt_mem_nhds (by
        linarith : q ^ 2 / (4 * normSq fLim) - gap / 8 < q ^ 2 / (4 * normSq fLim)))
      have h4 := (hqM_tend.const_mul p.m).eventually (gt_mem_nhds (by
        linarith : p.m * q < p.m * q + gap / 16))
      filter_upwards [h1, h2, h3, h4, hf2_pos, hqM_bounds] with M hm1 hm2 hm3 hm4 hf2p hqb
      have hf2_lb : p.m * (flatQc p - qM M) ≤
          (flatQc p - qM M) ^ 2 / (4 * normSq (f2M_prof M)) + matterT (f2M_prof M) + matterV p (f2M_prof M) := by
        -- AM-GM + `V ≥ m_*^2 N`? No, we need `p.m * (Qc - qM) ≤ E_{Qc - qM}(f2M)`!
        -- `p.m * (Qc - qM) = flatInfimum p (Qc - qM) ≤ flatFunctional p (Qc - qM) f2M`!
        have hhd2 : Integrable (density (f2M_prof M)) := Integrable.add
          (by simpa [Real.norm_eq_abs, sq_abs] using (f2M_prof M).re.fL2.integrable_sq)
          (by simpa [Real.norm_eq_abs, sq_abs] using (f2M_prof M).im.fL2.integrable_sq)
        have hgrad2 : Integrable (matterGradientSq (f2M_prof M)) := integrable_finsetSum Finset.univ fun i _ =>
          Integrable.add
            (by simpa [Real.norm_eq_abs, sq_abs] using ((f2M_prof M).re.gradL2 i).integrable_sq)
            (by simpa [Real.norm_eq_abs, sq_abs] using ((f2M_prof M).im.gradL2 i).integrable_sq)
        have hpot2 : Integrable (fun x => potential p (density (f2M_prof M) x)) := by
          refine (hhd2.const_mul (p.m ^ 2)).mono' ?_ (Eventually.of_forall fun x => ?_)
          · have hmeas_pot : Measurable (potential p) := by
              unfold potential SSZPaper.saturatingPotential
              exact (measurable_const.mul measurable_id).add
                (measurable_const.mul (Real.measurable_log.comp
                  (measurable_const.add (measurable_const.mul measurable_id))))
            exact (hmeas_pot.comp_aemeasurable hhd2.1.aemeasurable).aestronglyMeasurable
          · have hd0 := density_nonnegative (f2M_prof M) x
            rw [Real.norm_of_nonneg ((concrete_potential_lower p _ hd0).trans' (mul_nonneg (sq_nonneg _) hd0))]
            exact concrete_potential_upper p _ hd0
        let f2_dom : FlatDomain p := ⟨f2M_prof M, hf2p, hhd2, hgrad2, hpot2⟩
        have hqr_pos : 0 < flatQc p - qM M := sub_pos.mpr hqb.2
        rw [← flatInfimum_eq_mQ_of_le_Qc p hqr_pos (by linarith [hqb.1])]
        exact (flatInfimum_witness p hqr_pos).1 f2_dom
      have hE_q : flatFunctional p q fLim_dom =
          q ^ 2 / (4 * normSq fLim) + matterT fLim + matterV p fLim := rfl
      have hgap_eq : gap = flatFunctional p q fLim_dom - p.m * q := rfl
      linarith
    -- Upper bound on `E_{qM}(f1M) + E_{Qc - qM}(f2M) - E_{Qc}(v (kM M))` for large `M`:
    have hup_ev : ∀ᶠ M in atTop,
        (qM M ^ 2 / (4 * normSq (f1M_prof M)) + (flatQc p - qM M) ^ 2 / (4 * normSq (f2M_prof M)) -
          flatQc p ^ 2 / (4 * normSq (v (kM M)).1)) +
        (matterT (f1M_prof M) + matterT (f2M_prof M) - matterT (v (kM M)).1) +
        (matterV p (f1M_prof M) + matterV p (f2M_prof M) - matterV p (v (kM M)).1) ≤ gap / 4 := by
      -- Charge error → 0:
      have hQ_err : Tendsto (fun M =>
          qM M ^ 2 / (4 * normSq (f1M_prof M)) + (flatQc p - qM M) ^ 2 / (4 * normSq (f2M_prof M)) -
          flatQc p ^ 2 / (4 * normSq (v (kM M)).1)) atTop (𝓝 0) := by
        have hid : ∀ M, 0 < normSq (f1M_prof M) → 0 < normSq (f2M_prof M) →
            qM M ^ 2 / (4 * normSq (f1M_prof M)) + (flatQc p - qM M) ^ 2 / (4 * normSq (f2M_prof M)) =
            flatQc p ^ 2 / (4 * (normSq (f1M_prof M) + normSq (f2M_prof M))) := fun M h1 h2 => by
          dsimp [qM]
          have h1ne : normSq (f1M_prof M) ≠ 0 := h1.ne'
          have h2ne : normSq (f2M_prof M) ≠ 0 := h2.ne'
          have hsne : normSq (f1M_prof M) + normSq (f2M_prof M) ≠ 0 := (add_pos h1 h2).ne'
          field_simp
          ring
        have hlim1 : Tendsto (fun M => flatQc p ^ 2 / (4 * (normSq (f1M_prof M) + normSq (f2M_prof M))))
            atTop (𝓝 (flatQc p ^ 2 / (4 * N_tot))) :=
          tendsto_const_nhds.div (by simpa [add_sub_cancel] using (hN1_tend.add hN2_tend).const_mul 4)
            (by positivity)
        have hlim2 : Tendsto (fun M => flatQc p ^ 2 / (4 * normSq (v (kM M)).1))
            atTop (𝓝 (flatQc p ^ 2 / (4 * N_tot))) :=
          tendsto_const_nhds.div ((hN_tot_tend.comp hkM_tend).const_mul 4) (by positivity)
        have hdiff := hlim1.sub hlim2
        rw [sub_self] at hdiff
        refine hdiff.congr' ?_
        filter_upwards [hf1_pos, hf2_pos] with M h1 h2
        rw [hid M h1 h2]
      have hQ_ev : ∀ᶠ M in atTop,
          qM M ^ 2 / (4 * normSq (f1M_prof M)) + (flatQc p - qM M) ^ 2 / (4 * normSq (f2M_prof M)) -
          flatQc p ^ 2 / (4 * normSq (v (kM M)).1) ≤ gap / 8 :=
        hQ_err.eventually (ge_mem_nhds (by positivity))
      have hRM_large : ∀ᶠ M in atTop, C_W ≤ RM M := by
        have hpow : Tendsto (fun M : ℕ => (2 : ℝ) ^ M) atTop atTop :=
          tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
        filter_upwards [hpow.eventually (eventually_ge_atTop C_W)] with M hM
        exact hM.trans (hRM_lb M)
      have h_ann_small : ∀ᶠ M : ℕ in atTop,
          (15 + 2 * p.m ^ 2) * ((K + 1) / ((M : ℝ) + 1)) ≤ gap / 8 := by
        have h0 : Tendsto (fun M : ℕ => (15 + 2 * p.m ^ 2) * ((K + 1) / ((M : ℝ) + 1))) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using
            (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (K + 1)).const_mul (15 + 2 * p.m ^ 2)
        exact h0.eventually (ge_mem_nhds (by linarith [hgap] : 0 < gap / 8))
      filter_upwards [hQ_ev, hRM_large, h_ann_small] with M hQ hRM hAnn
      have hCW_le : (C_W / RM M) ^ 2 ≤ 1 := by
        have h1 : C_W / RM M ≤ 1 := (div_le_one (hRM_pos M)).mpr hRM
        have h0 : 0 ≤ C_W / RM M := div_nonneg hC_W.le (hRM_pos M).le
        nlinarith
      -- Outside `annulus 0 (RM M)`, mask is constant 0 or 1, so gradient and potential differences vanish.
      have h_mask_zero_out : ∀ x, x ∉ annulus (0 : Space) (RM M) →
          (matterGradientSq (f1M_prof M) x + matterGradientSq (f2M_prof M) x -
            matterGradientSq (v (kM M)).1 x = 0) ∧
          (potential p (density (f1M_prof M) x) + potential p (density (f2M_prof M) x) -
            potential p (density (v (kM M)).1 x) = 0) := fun x hx => by
        simp only [annulus, Set.mem_sdiff, not_and, not_not] at hx
        have hpot0 : potential p 0 = 0 := by
          simp [potential, SSZPaper.saturatingPotential]
        by_cases h1 : x ∈ EuBall (0 : Space) (RM M)
        · have hm := radialMask_inside (a := (0 : Space)) (hRM_pos M) h1
          have hm1 : (mM M).a x = 1 := hm.1
          have hdm : ∀ i : Fin 3, partialD (mM M).a i x = 0 := hm.2
          have hd1 : density (f1M_prof M) x = density (v (kM M)).1 x := by
            simp [f1M_prof, maskedMatter, maskedReal, density, hm1]
          have hd2 : density (f2M_prof M) x = 0 := by
            change ((1 - (mM M).a x) * (v (kM M)).1.re.f x) ^ 2 + ((1 - (mM M).a x) * (v (kM M)).1.im.f x) ^ 2 = 0; rw [hm1]; ring
          have hg1 : matterGradientSq (f1M_prof M) x = matterGradientSq (v (kM M)).1 x := by
            unfold matterGradientSq
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [f1M_prof, maskedMatter, maskedReal, hm1, hdm i]
          have hg2 : matterGradientSq (f2M_prof M) x = 0 := by
            unfold matterGradientSq
            refine Finset.sum_eq_zero fun i _ => ?_
            have hdk : partialD (kM' M).a i x = 0 := by
              change partialD (fun y => 1 - (mM M).a y) i x = 0
              have := (((mM M).smooth.differentiable (by simp) x).hasFDerivAt).sub_const 1
              have hsub : partialD (fun y => 1 - (mM M).a y) i x = -partialD (mM M).a i x := by
                have hd : HasFDerivAt (fun y => 1 - (mM M).a y) (0 - fderiv ℝ (mM M).a x) x :=
                  (hasFDerivAt_const (1 : ℝ) x).sub (((mM M).smooth.differentiable (by simp) x).hasFDerivAt)
                have h := congrArg (fun L => L (Pi.single i 1)) hd.fderiv
                simpa [partialD] using h
              rw [hsub, hdm i, neg_zero]
            change ((kM' M).a x * (v (kM M)).1.re.grad i x + partialD (kM' M).a i x * (v (kM M)).1.re.f x) ^ 2 + ((kM' M).a x * (v (kM M)).1.im.grad i x + partialD (kM' M).a i x * (v (kM M)).1.im.f x) ^ 2 = 0; rw [hdk]; change ((1 - (mM M).a x) * _ + 0 * _) ^ 2 + ((1 - (mM M).a x) * _ + 0 * _) ^ 2 = 0; rw [hm1]; ring
          exact ⟨by linarith, by rw [hd1, hd2, hpot0]; ring⟩
        · have h2 : x ∈ (EuBall (0 : Space) (2 * RM M))ᶜ := fun h2' => h1 (hx h2')
          have hm := radialMask_outside (a := (0 : Space)) (hRM_pos M) h2
          have hm0 : (mM M).a x = 0 := hm.1
          have hdm : ∀ i : Fin 3, partialD (mM M).a i x = 0 := hm.2
          have hd1 : density (f1M_prof M) x = 0 := by
            simp [f1M_prof, maskedMatter, maskedReal, density, hm0]
          have hd2 : density (f2M_prof M) x = density (v (kM M)).1 x := by
            change ((1 - (mM M).a x) * (v (kM M)).1.re.f x) ^ 2 + ((1 - (mM M).a x) * (v (kM M)).1.im.f x) ^ 2 = (v (kM M)).1.re.f x ^ 2 + (v (kM M)).1.im.f x ^ 2; rw [hm0]; ring
          have hg1 : matterGradientSq (f1M_prof M) x = 0 := by
            unfold matterGradientSq
            refine Finset.sum_eq_zero fun i _ => ?_
            simp [f1M_prof, maskedMatter, maskedReal, hm0, hdm i]
          have hg2 : matterGradientSq (f2M_prof M) x = matterGradientSq (v (kM M)).1 x := by
            unfold matterGradientSq
            refine Finset.sum_congr rfl fun i _ => ?_
            have hdk : partialD (kM' M).a i x = 0 := by
              change partialD (fun y => 1 - (mM M).a y) i x = 0
              have hd : HasFDerivAt (fun y => 1 - (mM M).a y) (0 - fderiv ℝ (mM M).a x) x :=
                (hasFDerivAt_const (1 : ℝ) x).sub (((mM M).smooth.differentiable (by simp) x).hasFDerivAt)
              have h := congrArg (fun L => L (Pi.single i 1)) hd.fderiv
              have hsub : partialD (fun y => 1 - (mM M).a y) i x = -partialD (mM M).a i x := by
                simpa [partialD] using h
              rw [hsub, hdm i, neg_zero]
            change ((kM' M).a x * (v (kM M)).1.re.grad i x + partialD (kM' M).a i x * (v (kM M)).1.re.f x) ^ 2 + ((kM' M).a x * (v (kM M)).1.im.grad i x + partialD (kM' M).a i x * (v (kM M)).1.im.f x) ^ 2 = (v (kM M)).1.re.grad i x ^ 2 + (v (kM M)).1.im.grad i x ^ 2; rw [hdk]; change ((1 - (mM M).a x) * _ + 0 * _) ^ 2 + ((1 - (mM M).a x) * _ + 0 * _) ^ 2 = _; rw [hm0]; ring
          exact ⟨by linarith, by rw [hd1, hd2, hpot0]; ring⟩
      have hg_int1 : Integrable (matterGradientSq (f1M_prof M)) := integrable_finsetSum Finset.univ fun i _ =>
        Integrable.add
          (by simpa [Real.norm_eq_abs, sq_abs] using ((f1M_prof M).re.gradL2 i).integrable_sq)
          (by simpa [Real.norm_eq_abs, sq_abs] using ((f1M_prof M).im.gradL2 i).integrable_sq)
      have hg_int2 : Integrable (matterGradientSq (f2M_prof M)) := integrable_finsetSum Finset.univ fun i _ =>
        Integrable.add
          (by simpa [Real.norm_eq_abs, sq_abs] using ((f2M_prof M).re.gradL2 i).integrable_sq)
          (by simpa [Real.norm_eq_abs, sq_abs] using ((f2M_prof M).im.gradL2 i).integrable_sq)
      have hp_int1 : Integrable (fun x => potential p (density (f1M_prof M) x)) := by
        have hd1 : Integrable (density (f1M_prof M)) := Integrable.add
          (by simpa [Real.norm_eq_abs, sq_abs] using (f1M_prof M).re.fL2.integrable_sq)
          (by simpa [Real.norm_eq_abs, sq_abs] using (f1M_prof M).im.fL2.integrable_sq)
        refine (hd1.const_mul (p.m ^ 2)).mono' ?_ (Eventually.of_forall fun x => ?_)
        · have hmeas_pot : Measurable (potential p) := by
            unfold potential SSZPaper.saturatingPotential
            exact (measurable_const.mul measurable_id).add
              (measurable_const.mul (Real.measurable_log.comp
                (measurable_const.add (measurable_const.mul measurable_id))))
          exact (hmeas_pot.comp_aemeasurable hd1.1.aemeasurable).aestronglyMeasurable
        · have hd0 := density_nonnegative (f1M_prof M) x
          rw [Real.norm_of_nonneg ((concrete_potential_lower p _ hd0).trans' (mul_nonneg (sq_nonneg _) hd0))]
          exact concrete_potential_upper p _ hd0
      have hp_int2 : Integrable (fun x => potential p (density (f2M_prof M) x)) := by
        have hd2 : Integrable (density (f2M_prof M)) := Integrable.add
          (by simpa [Real.norm_eq_abs, sq_abs] using (f2M_prof M).re.fL2.integrable_sq)
          (by simpa [Real.norm_eq_abs, sq_abs] using (f2M_prof M).im.fL2.integrable_sq)
        refine (hd2.const_mul (p.m ^ 2)).mono' ?_ (Eventually.of_forall fun x => ?_)
        · have hmeas_pot : Measurable (potential p) := by
            unfold potential SSZPaper.saturatingPotential
            exact (measurable_const.mul measurable_id).add
              (measurable_const.mul (Real.measurable_log.comp
                (measurable_const.add (measurable_const.mul measurable_id))))
          exact (hmeas_pot.comp_aemeasurable hd2.1.aemeasurable).aestronglyMeasurable
        · have hd0 := density_nonnegative (f2M_prof M) x
          rw [Real.norm_of_nonneg ((concrete_potential_lower p _ hd0).trans' (mul_nonneg (sq_nonneg _) hd0))]
          exact concrete_potential_upper p _ hd0
      have hT_le : matterT (f1M_prof M) + matterT (f2M_prof M) - matterT (v (kM M)).1 ≤
          15 * ∫ x in annulus 0 (RM M), shellData (flatToQuartic p (v (kM M))) x := by
        unfold matterT
        have hcomb : (∫ x, matterGradientSq (f1M_prof M) x) + (∫ x, matterGradientSq (f2M_prof M) x) -
            (∫ x, matterGradientSq (v (kM M)).1 x) =
            ∫ x, (matterGradientSq (f1M_prof M) x + matterGradientSq (f2M_prof M) x -
              matterGradientSq (v (kM M)).1 x) := by
          rw [← integral_add hg_int1 hg_int2, ← integral_sub (f := fun x => matterGradientSq (f1M_prof M) x + matterGradientSq (f2M_prof M) x) (hg_int1.add hg_int2) (v (kM M)).2.2.2.1]
        rw [hcomb]
        have h_ann_eq : ∫ x, (matterGradientSq (f1M_prof M) x + matterGradientSq (f2M_prof M) x -
              matterGradientSq (v (kM M)).1 x) =
            ∫ x in annulus 0 (RM M), (matterGradientSq (f1M_prof M) x + matterGradientSq (f2M_prof M) x -
              matterGradientSq (v (kM M)).1 x) := by
          rw [← integral_indicator (annulus_measurable _ _)]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          by_cases hx : x ∈ annulus (0 : Space) (RM M)
          · simp [hx]
          · simp only [Set.indicator_of_notMem hx]
            exact (h_mask_zero_out x hx).1
        rw [h_ann_eq, ← integral_const_mul]
        refine setIntegral_mono_on
          ((hg_int1.add hg_int2).sub (v (kM M)).2.2.2.1).integrableOn
          ((flat_shell_integrable p (v (kM M))).const_mul 15).integrableOn
          (annulus_measurable _ _) fun x _ => ?_
        have hma : (mM M).a x ^ 2 ≤ 1 := by
          have := ((mM M).bounds x).1; have := ((mM M).bounds x).2; nlinarith
        have hka : (1 - (mM M).a x) ^ 2 ≤ 1 := by
          have := ((mM M).bounds x).1; have := ((mM M).bounds x).2; nlinarith
        have hdm_sq : ∀ i : Fin 3, (partialD (mM M).a i x) ^ 2 ≤ 1 := fun i => by
          have hd := radialMask_deriv hW (0 : Space) (hRM_pos M) i x
          have hsq : (partialD (mM M).a i x) ^ 2 ≤ (C_W / RM M) ^ 2 := by
            rw [← sq_abs (partialD (mM M).a i x)]
            exact sq_le_sq' (by linarith [abs_nonneg (partialD (mM M).a i x), div_nonneg hC_W.le (hRM_pos M).le]) hd
          exact hsq.trans hCW_le
        have h_comp : ∀ (r : RealProfile) (i : Fin 3),
            ((mM M).a x * r.grad i x + partialD (mM M).a i x * r.f x) ^ 2 +
            ((1 - (mM M).a x) * r.grad i x + (-partialD (mM M).a i x) * r.f x) ^ 2 ≤
            4 * r.grad i x ^ 2 + 4 * r.f x ^ 2 := fun r i => by
          have h1 : ((mM M).a x * r.grad i x + partialD (mM M).a i x * r.f x) ^ 2 ≤
              2 * ((mM M).a x ^ 2 * r.grad i x ^ 2) + 2 * ((partialD (mM M).a i x) ^ 2 * r.f x ^ 2) := by
            nlinarith [sq_nonneg ((mM M).a x * r.grad i x - partialD (mM M).a i x * r.f x)]
          have h2 : ((1 - (mM M).a x) * r.grad i x + (-partialD (mM M).a i x) * r.f x) ^ 2 ≤
              2 * ((1 - (mM M).a x) ^ 2 * r.grad i x ^ 2) + 2 * ((partialD (mM M).a i x) ^ 2 * r.f x ^ 2) := by
            nlinarith [sq_nonneg ((1 - (mM M).a x) * r.grad i x - (-partialD (mM M).a i x) * r.f x)]
          have h3 := hdm_sq i
          nlinarith [sq_nonneg (r.grad i x), sq_nonneg (r.f x)]
        have hg_le : matterGradientSq (f1M_prof M) x + matterGradientSq (f2M_prof M) x ≤
            4 * matterGradientSq (v (kM M)).1 x + 12 * density (v (kM M)).1 x := by
          have hsum_eq : matterGradientSq (f1M_prof M) x + matterGradientSq (f2M_prof M) x =
              ∑ i : Fin 3,
                ((((mM M).a x * (v (kM M)).1.re.grad i x + partialD (mM M).a i x * (v (kM M)).1.re.f x) ^ 2 +
                  ((1 - (mM M).a x) * (v (kM M)).1.re.grad i x + (-partialD (mM M).a i x) * (v (kM M)).1.re.f x) ^ 2) +
                 (((mM M).a x * (v (kM M)).1.im.grad i x + partialD (mM M).a i x * (v (kM M)).1.im.f x) ^ 2 +
                  ((1 - (mM M).a x) * (v (kM M)).1.im.grad i x + (-partialD (mM M).a i x) * (v (kM M)).1.im.f x) ^ 2)) := by
            unfold matterGradientSq
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hdk : partialD (kM' M).a i x = -partialD (mM M).a i x := by
              change partialD (fun y => 1 - (mM M).a y) i x = -partialD (mM M).a i x
              have hd : HasFDerivAt (fun y => 1 - (mM M).a y) (0 - fderiv ℝ (mM M).a x) x :=
                (hasFDerivAt_const (1 : ℝ) x).sub (((mM M).smooth.differentiable (by simp) x).hasFDerivAt)
              have h := congrArg (fun L => L (Pi.single i 1)) hd.fderiv
              simpa [partialD] using h
            simp only [f1M_prof, f2M_prof, maskedMatter, maskedReal]
            rw [hdk]
            simp only [kM', complementMask]
            ring
          rw [hsum_eq]
          have hbd := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
            add_le_add (h_comp (v (kM M)).1.re i) (h_comp (v (kM M)).1.im i)
          calc _ ≤ ∑ i : Fin 3,
                (4 * ((v (kM M)).1.re.grad i x ^ 2 + (v (kM M)).1.im.grad i x ^ 2) +
                 4 * ((v (kM M)).1.re.f x ^ 2 + (v (kM M)).1.im.f x ^ 2)) := by
                  refine hbd.trans_eq (Finset.sum_congr rfl fun i _ => by ring)
            _ = 4 * matterGradientSq (v (kM M)).1 x + 12 * density (v (kM M)).1 x := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin]
                  simp [matterGradientSq, density]; ring
        have hsh : shellData (flatToQuartic p (v (kM M))) x =
            matterGradientSq (v (kM M)).1 x + density (v (kM M)).1 x := by
          simp [shellData, flatToQuartic, fieldGradientSq, vacuum]
        have hm_nn : 0 ≤ matterGradientSq (v (kM M)).1 x :=
          Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
        have hd_nn : 0 ≤ density (v (kM M)).1 x := density_nonnegative _ x
        linarith
      have hV_le : matterV p (f1M_prof M) + matterV p (f2M_prof M) - matterV p (v (kM M)).1 ≤
          2 * p.m ^ 2 * ∫ x in annulus 0 (RM M), shellData (flatToQuartic p (v (kM M))) x := by
        unfold matterV
        have hcomb : (∫ x, potential p (density (f1M_prof M) x)) + (∫ x, potential p (density (f2M_prof M) x)) -
            (∫ x, potential p (density (v (kM M)).1 x)) =
            ∫ x, (potential p (density (f1M_prof M) x) + potential p (density (f2M_prof M) x) -
              potential p (density (v (kM M)).1 x)) := by
          rw [← integral_add hp_int1 hp_int2, ← integral_sub (f := fun x => potential p (density (f1M_prof M) x) + potential p (density (f2M_prof M) x)) (hp_int1.add hp_int2) (v (kM M)).2.2.2.2]
        rw [hcomb]
        have h_ann_eq : ∫ x, (potential p (density (f1M_prof M) x) + potential p (density (f2M_prof M) x) -
              potential p (density (v (kM M)).1 x)) =
            ∫ x in annulus 0 (RM M), (potential p (density (f1M_prof M) x) + potential p (density (f2M_prof M) x) -
              potential p (density (v (kM M)).1 x)) := by
          rw [← integral_indicator (annulus_measurable _ _)]
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          by_cases hx : x ∈ annulus (0 : Space) (RM M)
          · simp [hx]
          · simp only [Set.indicator_of_notMem hx]
            exact (h_mask_zero_out x hx).2
        rw [h_ann_eq, ← integral_const_mul]
        refine setIntegral_mono_on
          ((hp_int1.add hp_int2).sub (v (kM M)).2.2.2.2).integrableOn
          ((flat_shell_integrable p (v (kM M))).const_mul (2 * p.m ^ 2)).integrableOn
          (annulus_measurable _ _) fun x _ => ?_
        have hma : (mM M).a x ^ 2 ≤ 1 := by
          have := ((mM M).bounds x).1; have := ((mM M).bounds x).2; nlinarith
        have hka : (1 - (mM M).a x) ^ 2 ≤ 1 := by
          have := ((mM M).bounds x).1; have := ((mM M).bounds x).2; nlinarith
        have hd1_le : density (f1M_prof M) x ≤ density (v (kM M)).1 x := by
          change ((mM M).a x * (v (kM M)).1.re.f x) ^ 2 + ((mM M).a x * (v (kM M)).1.im.f x) ^ 2 ≤
            (v (kM M)).1.re.f x ^ 2 + (v (kM M)).1.im.f x ^ 2
          nlinarith [sq_nonneg ((v (kM M)).1.re.f x), sq_nonneg ((v (kM M)).1.im.f x)]
        have hd2_le : density (f2M_prof M) x ≤ density (v (kM M)).1 x := by
          change ((1 - (mM M).a x) * (v (kM M)).1.re.f x) ^ 2 + ((1 - (mM M).a x) * (v (kM M)).1.im.f x) ^ 2 ≤
            (v (kM M)).1.re.f x ^ 2 + (v (kM M)).1.im.f x ^ 2
          nlinarith [sq_nonneg ((v (kM M)).1.re.f x), sq_nonneg ((v (kM M)).1.im.f x)]
        have hp1 : potential p (density (f1M_prof M) x) ≤ p.m ^ 2 * density (v (kM M)).1 x :=
          (concrete_potential_upper p _ (density_nonnegative _ x)).trans
            (mul_le_mul_of_nonneg_left hd1_le (sq_nonneg _))
        have hp2 : potential p (density (f2M_prof M) x) ≤ p.m ^ 2 * density (v (kM M)).1 x :=
          (concrete_potential_upper p _ (density_nonnegative _ x)).trans
            (mul_le_mul_of_nonneg_left hd2_le (sq_nonneg _))
        have hp0 : 0 ≤ potential p (density (v (kM M)).1 x) :=
          (concrete_potential_lower p _ (density_nonnegative _ x)).trans'
            (mul_nonneg (sq_nonneg _) (density_nonnegative _ x))
        have hsh : shellData (flatToQuartic p (v (kM M))) x =
            matterGradientSq (v (kM M)).1 x + density (v (kM M)).1 x := by
          simp [shellData, flatToQuartic, fieldGradientSq, vacuum]
        have hm_nn : 0 ≤ matterGradientSq (v (kM M)).1 x :=
          Finset.sum_nonneg fun _ _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
        nlinarith
      have hsum_ann : (15 + 2 * p.m ^ 2) *
          ∫ x in annulus 0 (RM M), shellData (flatToQuartic p (v (kM M))) x ≤ gap / 8 :=
        (mul_le_mul_of_nonneg_left (hkM_ann M) (by positivity)).trans hAnn
      linarith
    have hM_small : ∀ᶠ M : ℕ in atTop, 1 / ((M : ℝ) + 1) < gap / 4 :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (by positivity))
    obtain ⟨M, hlowM, hupM, hMs⟩ := (hlow_ev.and (hup_ev.and hM_small)).exists
    have hEM : flatQc p ^ 2 / (4 * normSq (v (kM M)).1) + matterT (v (kM M)).1 +
        matterV p (v (kM M)).1 ≤ p.m * flatQc p + 1 / ((M : ℝ) + 1) := hkM_E M
    linarith
  -- Now `normSq fLim = N_tot`!
  -- By `flat_l2_norm_sq_lsc` + `flat_tendsto_of_sum_and_lsc` on `re.f` and `im.f`, `v k → fLim` strongly in `L^2`!
  have hre_weak' : ∀ w, Tendsto (fun k => inner ℝ ((v k).1.re.fL2.toLp _) w) atTop (𝓝 (inner ℝ (fLim.re.fL2.toLp _) w)) :=
    fun w => by simpa [fLim, Lp.toLp_coeFn] using hw_re w
  have him_weak' : ∀ w, Tendsto (fun k => inner ℝ ((v k).1.im.fL2.toLp _) w) atTop (𝓝 (inner ℝ (fLim.im.fL2.toLp _) w)) :=
    fun w => by simpa [fLim, Lp.toLp_coeFn] using hw_im w
  have hre_lsc := flat_l2_norm_sq_lsc (fun k => (v k).1.re.fL2.toLp _) (fLim.re.fL2.toLp _) hre_weak'
  have him_lsc := flat_l2_norm_sq_lsc (fun k => (v k).1.im.fL2.toLp _) (fLim.im.fL2.toLp _) him_weak'
  have hnormSq_eq : ∀ f0 : MatterProfile,
      normSq f0 = ‖f0.re.fL2.toLp _‖ ^ 2 + ‖f0.im.fL2.toLp _‖ ^ 2 := fun f0 => by
    unfold normSq density
    rw [integral_add
      (by simpa [Real.norm_eq_abs, sq_abs] using f0.re.fL2.integrable_sq)
      (by simpa [Real.norm_eq_abs, sq_abs] using f0.im.fL2.integrable_sq)]
    congr 1
    · rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [f0.re.fL2.coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; ring
    · rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [f0.im.fL2.coeFn_toLp] with x hx
      simp only [RCLike.inner_apply, conj_trivial]; rw [hx]; ring
  have hN_lim_tend : Tendsto (fun k => normSq (v k).1) atTop (𝓝 (normSq fLim)) := by
    rwa [hN_lim_eq_tot]
  have hre_norm : Tendsto (fun k => ‖(v k).1.re.fL2.toLp _‖) atTop (𝓝 ‖fLim.re.fL2.toLp _‖) := by
    have h2 := flat_tendsto_of_sum_and_lsc (by norm_num : 0 < 2)
      (fun i k => match i with | 0 => ‖(v k).1.re.fL2.toLp _‖ ^ 2 | 1 => ‖(v k).1.im.fL2.toLp _‖ ^ 2)
      (fun i => match i with | 0 => ‖fLim.re.fL2.toLp _‖ ^ 2 | 1 => ‖fLim.im.fL2.toLp _‖ ^ 2)
      (by
        simp_rw [Fin.sum_univ_two]
        exact (hN_lim_tend.congr fun k => hnormSq_eq (v k).1).trans_eq (by rw [hnormSq_eq fLim]))
      (fun i => by fin_cases i <;> [exact hre_lsc; exact him_lsc])
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using (Real.continuous_sqrt.tendsto _).comp (h2 0)
  have him_norm : Tendsto (fun k => ‖(v k).1.im.fL2.toLp _‖) atTop (𝓝 ‖fLim.im.fL2.toLp _‖) := by
    have h2 := flat_tendsto_of_sum_and_lsc (by norm_num : 0 < 2)
      (fun i k => match i with | 0 => ‖(v k).1.re.fL2.toLp _‖ ^ 2 | 1 => ‖(v k).1.im.fL2.toLp _‖ ^ 2)
      (fun i => match i with | 0 => ‖fLim.re.fL2.toLp _‖ ^ 2 | 1 => ‖fLim.im.fL2.toLp _‖ ^ 2)
      (by
        simp_rw [Fin.sum_univ_two]
        exact (hN_lim_tend.congr fun k => hnormSq_eq (v k).1).trans_eq (by rw [hnormSq_eq fLim]))
      (fun i => by fin_cases i <;> [exact hre_lsc; exact him_lsc])
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using (Real.continuous_sqrt.tendsto _).comp (h2 1)
  have hre_strong : Tendsto (fun k => ∫ x, ((v k).1.re.f x - fLim.re.f x) ^ 2) atTop (𝓝 0) := by
    have h0 := hilbert_strong_of_weak_and_norm hre_weak' hre_norm
    have hsq : Tendsto (fun k => ‖(v k).1.re.fL2.toLp _ - fLim.re.fL2.toLp _‖ ^ 2) atTop (𝓝 0) := by
      simpa using h0.pow 2
    refine hsq.congr fun k => ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((v k).1.re.fL2.toLp _) (fLim.re.fL2.toLp _),
      (v k).1.re.fL2.coeFn_toLp, fLim.re.fL2.coeFn_toLp] with x hsub h1 h2
    simp only [RCLike.inner_apply, conj_trivial, Pi.sub_apply] at hsub ⊢
    rw [hsub, h1, h2]; ring
  have him_strong : Tendsto (fun k => ∫ x, ((v k).1.im.f x - fLim.im.f x) ^ 2) atTop (𝓝 0) := by
    have h0 := hilbert_strong_of_weak_and_norm him_weak' him_norm
    have hsq : Tendsto (fun k => ‖(v k).1.im.fL2.toLp _ - fLim.im.fL2.toLp _‖ ^ 2) atTop (𝓝 0) := by
      simpa using h0.pow 2
    refine hsq.congr fun k => ?_
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub ((v k).1.im.fL2.toLp _) (fLim.im.fL2.toLp _),
      (v k).1.im.fL2.coeFn_toLp, fLim.im.fL2.coeFn_toLp] with x hsub h1 h2
    simp only [RCLike.inner_apply, conj_trivial, Pi.sub_apply] at hsub ⊢
    rw [hsub, h1, h2]; ring
  have hdens_L1 := flat_density_L1_tendsto_of_L2 (fun k => (v k).1) fLim hre_strong him_strong
  have hV_tend : Tendsto (fun k => matterV p (v k).1) atTop (𝓝 (matterV p fLim)) := by
    let Lip := |p.m ^ 2 - p.lam| + p.lam
    have h0 : Tendsto (fun k => |matterV p (v k).1 - matterV p fLim|) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hdens_L1.const_mul Lip) (fun _ => abs_nonneg _) (fun k => ?_)
      unfold matterV
      rw [← integral_sub (v k).2.2.2.2 hpot_lim_int, ← integral_const_mul]
      refine abs_integral_le_integral_abs.trans (integral_mono ((v k).2.2.2.2.sub hpot_lim_int).norm
        (((v k).2.2.1.sub hdens_lim_int).norm.const_mul Lip) fun x =>
        flat_potential_lipschitz p (density_nonnegative _ x) (density_nonnegative _ x))
    exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using h0)
  have hQ_tend : Tendsto (fun k => flatQc p ^ 2 / (4 * normSq (v k).1)) atTop
      (𝓝 (flatQc p ^ 2 / (4 * normSq fLim))) :=
    tendsto_const_nhds.div (hN_lim_tend.const_mul 4) (by positivity)
  have hT_eq_sum : ∀ f0 : MatterProfile, matterT f0 =
      ∑ i : Fin 3, (‖(f0.re.gradL2 i).toLp _‖ ^ 2 + ‖(f0.im.gradL2 i).toLp _‖ ^ 2) := fun f0 => by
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
  have hT_lsc : ∀ ε > 0, ∀ᶠ k in atTop, matterT fLim - ε ≤ matterT (v k).1 := fun ε hε => by
    have hre_ev : ∀ᶠ k in atTop, ∀ i : Fin 3,
        ‖(fLim.re.gradL2 i).toLp _‖ ^ 2 - ε / 6 ≤ ‖((v k).1.re.gradL2 i).toLp _‖ ^ 2 :=
      eventually_all.mpr fun i => flat_l2_norm_sq_lsc _ _
        (fun w => by simpa [fLim, Lp.toLp_coeFn] using hw_gre i w) (ε / 6) (by positivity)
    have him_ev : ∀ᶠ k in atTop, ∀ i : Fin 3,
        ‖(fLim.im.gradL2 i).toLp _‖ ^ 2 - ε / 6 ≤ ‖((v k).1.im.gradL2 i).toLp _‖ ^ 2 :=
      eventually_all.mpr fun i => flat_l2_norm_sq_lsc _ _
        (fun w => by simpa [fLim, Lp.toLp_coeFn] using hw_gim i w) (ε / 6) (by positivity)
    filter_upwards [hre_ev, him_ev] with k hre_k him_k
    rw [hT_eq_sum fLim, hT_eq_sum (v k).1]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => add_le_add (hre_k i) (him_k i)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum
    simp only [Finset.sum_add_distrib]
    linarith
  have hE_le : flatFunctional p (flatQc p) fLim_dom ≤ p.m * flatQc p := by
    by_contra hgt
    rw [not_le] at hgt
    set δ := flatFunctional p (flatQc p) fLim_dom - p.m * flatQc p
    have hδ : 0 < δ := sub_pos.mpr hgt
    have h1 := hT_lsc (δ / 4) (by positivity)
    have h2 := hQ_tend.eventually (lt_mem_nhds (by
      linarith : flatQc p ^ 2 / (4 * normSq fLim) - δ / 4 < flatQc p ^ 2 / (4 * normSq fLim)))
    have h3 := hV_tend.eventually (lt_mem_nhds (by linarith : matterV p fLim - δ / 4 < matterV p fLim))
    have h4 := (hun_EQc_tend.comp hψ_mono.tendsto_atTop).eventually
      (gt_mem_nhds (by linarith : p.m * flatQc p < p.m * flatQc p + δ / 4))
    obtain ⟨k, hk1, hk2, hk3, hk4⟩ := (h1.and (h2.and (h3.and h4))).exists
    change flatQc p ^ 2 / (4 * normSq (v k).1) + matterT (v k).1 + matterV p (v k).1 <
      p.m * flatQc p + δ / 4 at hk4
    have hE_lim : flatFunctional p (flatQc p) fLim_dom =
        flatQc p ^ 2 / (4 * normSq fLim) + matterT fLim + matterV p fLim := rfl
    linarith
  refine ⟨fLim_dom, fun g => ?_⟩
  have hinf : p.m * flatQc p ≤ flatFunctional p (flatQc p) g := by
    rw [← flatInfimum_eq_mQ_of_le_Qc p hQc_pos le_rfl]
    exact (flatInfimum_witness p hQc_pos).1 g
  linarith

theorem flat_threshold_target (p : Parameters) : FlatThresholdTarget p := by
  refine ⟨flatQc p, flatQc_pos p, flatInfimum p, ?_, ?_, ?_, ?_, ?_⟩
  · intro Q hQ; exact flatInfimum_witness p hQ
  · intro Q hQ hle; exact flatInfimum_eq_mQ_of_le_Qc p hQ hle
  · intro Q hlt; exact flatInfimum_lt_mQ_of_Qc_lt p hlt
  · intro Q hQ hlt; exact flat_no_minimum_below_Qc p hQ hlt
  · intro Q hle
    rcases hle.eq_or_lt with heq | hlt
    · rw [← heq]; exact flat_endpoint_minimum p
    · exact flat_minimum_above_Qc p hlt

end

end SSZ.M1
