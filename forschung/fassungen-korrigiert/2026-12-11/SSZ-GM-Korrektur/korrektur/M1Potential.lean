import korrektur.M1Kern

/-! T06, Stufe N (Teil 1): Kegelkern und Potentialfeld.

    Für ε > 0 sei s(y) = |y|²/ε² (euklidisch, `Esq`), und
        ψ(s)  = (5 − 3s)/2 für s ≤ 1,   ψ(s) = s^{-3/2} für s ≥ 1,
        G_{ε,i}(y) = ψ(s(y))·y_i/(4π ε³),   κ_ε(y) = 15(ε² − |y|²)/(8π ε⁵) für |y| ≤ ε, sonst 0.
    ψ ist an der Stelle 1 stetig differenzierbar (ψ(1) = 1, ψ′(1) = −3/2 von beiden Seiten), also ist
    G_ε überall differenzierbar, und es gilt Σ_i ∂_i G_{ε,i} = κ_ε (innen 2sψ′ + 3ψ = (15/2)(1 − s),
    außen 0), |G_ε(y)|²·|y|⁴ ≤ (1/4π)² (innen (5 − 3s)²s³ ≤ 4), κ_ε ≥ 0 und ∫κ_ε = 1.
    Herleitung: HERLEITUNGEN/M1_T06_MorreyMixed.md, Abschnitt 3. Kein sorry, kein Axiom. -/

set_option autoImplicit false

noncomputable section

open MeasureTheory Set Filter Metric ContinuousLinearMap SSZPaper.Korrektur.Analytic
open scoped ContDiff Topology NNReal ENNReal

namespace SSZ.M1

/-! ### Auswertung stetiger linearer Funktionale (per rfl) -/

theorem clm_smul_apply (c : ℝ) (T : Space →L[ℝ] ℝ) (v : Space) : (c • T) v = c * T v := rfl

theorem clm_add_apply (T₁ T₂ : Space →L[ℝ] ℝ) (v : Space) : (T₁ + T₂) v = T₁ v + T₂ v := rfl

theorem clm_comp_apply (M : ContinuousLinearMap (RingHom.id ℝ) ℝ ℝ) (T : Space →L[ℝ] ℝ) (v : Space) :
    (M.comp T) v = M (T v) := rfl

theorem clm_toSpanSingleton_apply (c : ℝ) (v : ℝ) :
    (ContinuousLinearMap.toSpanSingleton ℝ c) v = c * v := by
  rw [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm]

theorem clm_proj_apply (i : Fin 3) (v : Space) :
    (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ) v = v i := rfl

theorem clm_projSum_apply (c : Fin 3 → ℝ) (v : Space) :
    (∑ j, c j • (ContinuousLinearMap.proj j : Space →L[ℝ] ℝ)) v = ∑ j, c j * v j := by simp

/-! ### Der Profilfaktor ψ -/

/-- ψ(s) = (5 − 3s)/2 für s ≤ 1, ψ(s) = s^{-3/2} für s ≥ 1. -/
def psi (s : ℝ) : ℝ := if s ≤ 1 then (5 - 3 * s) / 2 else s ^ (-((3:ℝ) / 2))

/-- ψ′(s) = −3/2 für s ≤ 1, ψ′(s) = −(3/2)·s^{-5/2} für s ≥ 1 (an der Stelle 1 übereinstimmend). -/
def psiDer (s : ℝ) : ℝ := if s ≤ 1 then -(3:ℝ) / 2 else -((3:ℝ) / 2) * s ^ (-((5:ℝ) / 2))

/-- ψ ist überall differenzierbar; an der Übergangsstelle 1 wird von links und rechts geklebt
    (Mathlib: `HasDerivWithinAt.union`, `hasDerivWithinAt_univ`). -/
theorem hasDerivAt_psi (s : ℝ) : HasDerivAt psi (psiDer s) s := by
  have hA : ∀ t : ℝ, HasDerivAt (fun t => (5 - 3 * t) / 2) (-(3:ℝ) / 2) t := by
    intro t
    have h := ((hasDerivAt_id t).const_mul (-3)).const_add 5 |>.div_const 2
    convert h.congr_of_eventuallyEq (f₁ := fun u => (5 - 3 * u) / 2)
      (Filter.Eventually.of_forall fun u => by simp only [id_eq]; ring) using 1
    ring
  have hB : ∀ t : ℝ, t ≠ 0 →
      HasDerivAt (fun t => t ^ (-((3:ℝ) / 2))) (-((3:ℝ) / 2) * t ^ (-((5:ℝ) / 2))) t := by
    intro t ht
    convert Real.hasDerivAt_rpow_const (x := t) (p := -((3:ℝ) / 2)) (Or.inl ht) using 1
    congr 2
    ring
  show HasDerivAt (fun t => if t ≤ 1 then (5 - 3 * t) / 2 else t ^ (-((3:ℝ) / 2))) (psiDer s) s
  by_cases h1 : s = 1
  · subst h1
    have hB1 : HasDerivAt (fun t => t ^ (-((3:ℝ) / 2))) (-(3:ℝ) / 2) 1 := by
      convert hB 1 one_ne_zero using 1
      rw [Real.one_rpow]
      ring
    have hl : HasDerivWithinAt (fun t => if t ≤ 1 then (5 - 3 * t) / 2 else t ^ (-((3:ℝ) / 2)))
        (-(3:ℝ) / 2) (Iic (1:ℝ)) 1 :=
      (hA 1).hasDerivWithinAt.congr
        (f₁ := fun t => if t ≤ 1 then (5 - 3 * t) / 2 else t ^ (-((3:ℝ) / 2)))
        (fun t ht => ite_eq_left ht) (ite_eq_left le_rfl)
    have hr : HasDerivWithinAt (fun t => if t ≤ 1 then (5 - 3 * t) / 2 else t ^ (-((3:ℝ) / 2)))
        (-(3:ℝ) / 2) (Ici (1:ℝ)) 1 :=
      (hB1.hasDerivWithinAt).congr
        (f₁ := fun t => if t ≤ 1 then (5 - 3 * t) / 2 else t ^ (-((3:ℝ) / 2)))
        (fun t ht => by
          by_cases hle : t ≤ 1
          · rw [ite_eq_left hle]
            have ht1 : t = 1 := le_antisymm hle ht
            subst ht1
            rw [Real.one_rpow]
            norm_num
          · rw [ite_eq_right hle])
        (by rw [ite_eq_left le_rfl, Real.one_rpow]; norm_num)
    have hu := hl.union hr
    rw [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hu
    convert hu using 1
    unfold psiDer
    exact ite_eq_left le_rfl
  · by_cases h : s < 1
    · have hf : (fun t => if t ≤ 1 then (5 - 3 * t) / 2 else t ^ (-((3:ℝ) / 2)))
          =ᶠ[𝓝 s] (fun t => (5 - 3 * t) / 2) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ioo (s - 1) 1, Ioo_mem_nhds (by linarith) h, fun t ht => ite_eq_left (le_of_lt ht.2)⟩
      unfold psiDer
      rw [ite_eq_left (le_of_lt h)]
      exact (hA s).congr_of_eventuallyEq hf
    · have hs1 : 1 < s := lt_of_le_of_ne (not_lt.1 h) (Ne.symm h1)
      have hf : (fun t => if t ≤ 1 then (5 - 3 * t) / 2 else t ^ (-((3:ℝ) / 2)))
          =ᶠ[𝓝 s] (fun t => t ^ (-((3:ℝ) / 2))) :=
        Filter.eventuallyEq_iff_exists_mem.mpr
          ⟨Ioo 1 (s + 1), Ioo_mem_nhds hs1 (by linarith), fun t ht => ite_eq_right (not_le.2 ht.1)⟩
      unfold psiDer
      rw [ite_eq_right (not_le.2 hs1)]
      exact (hB s (ne_of_gt (lt_trans zero_lt_one hs1))).congr_of_eventuallyEq hf

/-- Innen und außen gilt ψ(s)²·s³ ≤ 1: innen ist (5 − 3s)²s³ − 4 = (s − 1)²·q(s) mit
    q(s) = 9s³ − 12s² − 8s − 4 ≤ 0 auf [0,1]; außen steht Gleichheit. -/
theorem psi_sq_mul_cube_le_one {s : ℝ} (hs : 0 ≤ s) : (psi s)^2 * s ^ 3 ≤ 1 := by
  unfold psi
  by_cases h : s ≤ 1
  · rw [ite_eq_left h]
    have hq : 9 * s ^ 3 - 12 * s ^ 2 - 8 * s - 4 ≤ 0 := by
      have h3 : (0:ℝ) ≤ s ^ 2 * -(3 * s - 4) :=
        mul_nonneg (sq_nonneg s) (show (0:ℝ) ≤ -(3 * s - 4) by linarith)
      nlinarith
    have key : (0:ℝ) ≤ (s - 1) ^ 2 * -(9 * s ^ 3 - 12 * s ^ 2 - 8 * s - 4) :=
      mul_nonneg (sq_nonneg _) (show (0:ℝ) ≤ -(9 * s ^ 3 - 12 * s ^ 2 - 8 * s - 4) by linarith)
    nlinarith [key]
  · rw [ite_eq_right h]
    have hs1 : 1 ≤ s := (lt_of_not_ge h).le
    have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs1
    rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hs0.le,
      show (-((3:ℝ) / 2) * ((2:ℕ) : ℝ)) = -(3:ℝ) from by ring, ← Real.rpow_add hs0,
      show (-(3:ℝ) + ((3:ℕ) : ℝ)) = (0:ℝ) from by ring, Real.rpow_zero]

/-! ### Der Feldgradient G_ε -/

/-- Die Ableitung von y ↦ |y|². -/
theorem hasFDerivAt_Esq (y : Space) :
    HasFDerivAt Esq (∑ j, (2 * y j) • (ContinuousLinearMap.proj j : Space →L[ℝ] ℝ)) y := by
  have hsum : HasFDerivAt (∑ j : Fin 3, fun z : Space => (z j) ^ (2:ℕ))
      (∑ j, (2 * y j) • (ContinuousLinearMap.proj j : Space →L[ℝ] ℝ)) y := by
    refine HasFDerivAt.sum (fun j _ => ?_)
    refine ((hasDerivAt_pow 2 (y j)).hasFDerivAt.comp y
      (ContinuousLinearMap.proj j : Space →L[ℝ] ℝ).hasFDerivAt).congr_fderiv ?_
      |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => rfl)
    ext v
    simp [mul_comm]
  refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)
  simp only [Esq]
  rw [Finset.sum_apply]

/-- Skaliertes Quadrat des euklidischen Abstands s(y) = |y|²/ε². -/
def EsqS (ε : ℝ) (y : Space) : ℝ := (ε ^ 2)⁻¹ * Esq y

theorem EsqS_eq (ε : ℝ) (y : Space) : EsqS ε y = Esq y / ε ^ 2 := by
  unfold EsqS
  rw [div_eq_inv_mul]

theorem continuous_EsqS (ε : ℝ) : Continuous (EsqS ε) := continuous_Esq.const_mul _

/-- i-te Komponente des Feldgradienten G_ε(y) = ψ(|y|²/ε²)·y_i/(4π ε³). -/
def Gpot (ε : ℝ) (i : Fin 3) (y : Space) : ℝ :=
  (4 * Real.pi * ε ^ 3)⁻¹ * (psi (EsqS ε y) * y i)

/-- i-te Zeile der Jacobimatrix von G_{ε,i}, ausgewertet in Richtung v. -/
def Grow (ε : ℝ) (i : Fin 3) (y v : Space) : ℝ :=
  (4 * Real.pi * ε ^ 3)⁻¹ *
    (psi (EsqS ε y) * v i + y i * (psiDer (EsqS ε y) * ((ε ^ 2)⁻¹ * ∑ j, 2 * y j * v j)))

/-- Dieselbe Zeile als stetiges lineares Funktional. -/
def GrowCLM (ε : ℝ) (i : Fin 3) (y : Space) : Space →L[ℝ] ℝ :=
  (4 * Real.pi * ε ^ 3)⁻¹ •
    (psi (EsqS ε y) • (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ) +
      y i • ((ContinuousLinearMap.toSpanSingleton ℝ (psiDer (EsqS ε y))).comp
        ((ε ^ 2)⁻¹ • (∑ j, (2 * y j) • (ContinuousLinearMap.proj j : Space →L[ℝ] ℝ)))))

/-- G_{ε,i} ist überall differenzierbar (Kettenregel und Produktregel; Mathlib:
    `HasFDerivAt.comp`, `HasFDerivAt.mul`, `HasFDerivAt.const_mul`). -/
theorem hasFDerivAt_Gpot (ε : ℝ) (i : Fin 3) (y : Space) : HasFDerivAt (Gpot ε i) (GrowCLM ε i y) y := by
  have hp : HasFDerivAt (fun y => psi (EsqS ε y))
      ((ContinuousLinearMap.toSpanSingleton ℝ (psiDer (EsqS ε y))).comp
        ((ε ^ 2)⁻¹ • (∑ j, (2 * y j) • (ContinuousLinearMap.proj j : Space →L[ℝ] ℝ)))) y :=
    (hasDerivAt_psi _).hasFDerivAt.comp y ((hasFDerivAt_Esq y).const_mul _)
  have hd : HasFDerivAt (fun y : Space => y i) (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ) y :=
    (ContinuousLinearMap.proj i : Space →L[ℝ] ℝ).hasFDerivAt
  exact (hp.mul hd).const_mul _

theorem differentiable_Gpot (ε : ℝ) (i : Fin 3) : Differentiable ℝ (Gpot ε i) :=
  fun y => (hasFDerivAt_Gpot ε i y).differentiableAt

theorem GrowCLM_apply (ε : ℝ) (i : Fin 3) (y v : Space) : GrowCLM ε i y v = Grow ε i y v := by
  simp only [GrowCLM, Grow, clm_smul_apply, clm_add_apply, clm_comp_apply,
    clm_toSpanSingleton_apply, clm_proj_apply, clm_projSum_apply]

theorem fderiv_Gpot (ε : ℝ) (i : Fin 3) (y v : Space) : fderiv ℝ (Gpot ε i) y v = Grow ε i y v := by
  rw [(hasFDerivAt_Gpot ε i y).fderiv, GrowCLM_apply]

/-- Summe der Diagonalelemente der Jacobimatrix von G_ε. -/
theorem sum_Grow_diag (ε : ℝ) (y : Space) :
    (∑ i, Grow ε i y (Pi.single i (1:ℝ))) =
      (4 * Real.pi * ε ^ 3)⁻¹ * (3 * psi (EsqS ε y) + (EsqS ε y) * (2 * psiDer (EsqS ε y))) := by
  have key : ∀ i : Fin 3, Grow ε i y (Pi.single i (1:ℝ)) =
      (4 * Real.pi * ε ^ 3)⁻¹ *
        (psi (EsqS ε y) + y i * (psiDer (EsqS ε y) * ((ε ^ 2)⁻¹ * (2 * y i)))) := by
    intro i
    unfold Grow
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true]
  have hs3 : (∑ _i : Fin 3, psi (EsqS ε y)) = 3 * psi (EsqS ε y) := by simp
  have hterm : (∑ i, y i * (psiDer (EsqS ε y) * ((ε ^ 2)⁻¹ * (2 * y i)))) =
      (EsqS ε y) * (2 * psiDer (EsqS ε y)) := by
    have hcongr : ∀ i : Fin 3, y i * (psiDer (EsqS ε y) * ((ε ^ 2)⁻¹ * (2 * y i))) =
        psiDer (EsqS ε y) * ((ε ^ 2)⁻¹ * 2) * (y i * y i) := fun i => by ring
    rw [Finset.sum_congr rfl fun i _ => hcongr i, ← Finset.mul_sum]
    have hsq : (∑ i, (y i) * y i) = Esq y := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (pow_two _).symm
    rw [hsq]
    unfold EsqS
    ring
  simp only [key, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hs3, hterm]

/-- Kegelkern κ_ε(y) = 15(ε² − |y|²)/(8π ε⁵) für |y| ≤ ε, sonst 0. -/
def coneK (ε : ℝ) (y : Space) : ℝ :=
  if EsqS ε y ≤ 1 then (15 / (8 * Real.pi)) * (ε ^ 5)⁻¹ * (ε ^ 2 - Esq y) else 0

/-- Divergenz von G_ε gleich Kegelkern. -/
theorem div_Gpot (ε : ℝ) (hε : 0 < ε) (y : Space) :
    (∑ i, fderiv ℝ (Gpot ε i) y (Pi.single i (1:ℝ))) = coneK ε y := by
  simp_rw [fderiv_Gpot]
  rw [sum_Grow_diag]
  by_cases h : EsqS ε y ≤ 1
  · have hp : psi (EsqS ε y) = (5 - 3 * EsqS ε y) / 2 := ite_eq_left h
    have hpD : psiDer (EsqS ε y) = -(3:ℝ) / 2 := ite_eq_left h
    have hk : coneK ε y = (15 / (8 * Real.pi)) * (ε ^ 5)⁻¹ * (ε ^ 2 - Esq y) := ite_eq_left h
    rw [hp, hpD, hk, EsqS_eq]
    have h4p3 : (4:ℝ) * Real.pi * ε ^ 3 ≠ 0 := by positivity
    have h8p5 : (8:ℝ) * Real.pi * ε ^ 5 ≠ 0 := by positivity
    have h2 : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε.ne'
    have h5 : ε ^ 5 ≠ 0 := pow_ne_zero 5 hε.ne'
    field_simp [Real.pi_pos.ne', hε.ne', h2, h5, h4p3, h8p5]
    ring
  · have hs1 : 1 < EsqS ε y := lt_of_not_ge h
    have hs0 : 0 < EsqS ε y := lt_trans zero_lt_one hs1
    have hp : psi (EsqS ε y) = (EsqS ε y) ^ (-((3:ℝ) / 2)) := ite_eq_right h
    have hpD : psiDer (EsqS ε y) = -((3:ℝ) / 2) * (EsqS ε y) ^ (-((5:ℝ) / 2)) := ite_eq_right h
    have hk : coneK ε y = 0 := ite_eq_right h
    rw [hp, hpD, hk]
    have hrp : EsqS ε y * (EsqS ε y) ^ (-((5:ℝ) / 2)) = EsqS ε y ^ (-((3:ℝ) / 2)) := by
      rw [Real.rpow_neg hs0.le, ← div_eq_mul_inv]
      have e : (-((3:ℝ) / 2)) = (1:ℝ) - (5:ℝ) / 2 := by ring
      rw [e, Real.rpow_sub hs0, Real.rpow_one]
    have hz : EsqS ε y * (2 * (-((3:ℝ) / 2) * (EsqS ε y) ^ (-((5:ℝ) / 2)))) =
        -(3:ℝ) * (EsqS ε y) ^ (-((3:ℝ) / 2)) := by
      calc EsqS ε y * (2 * (-((3:ℝ) / 2) * (EsqS ε y) ^ (-((5:ℝ) / 2)))) =
          -(3:ℝ) * (EsqS ε y * (EsqS ε y) ^ (-((5:ℝ) / 2))) := by ring
        _ = -(3:ℝ) * (EsqS ε y) ^ (-((3:ℝ) / 2)) := by rw [hrp]
    rw [hz]
    ring

/-- Betrag des Feldes: |G_ε(y)|²·|y|⁴ ≤ (1/4π)². -/
theorem Gpot_sq_mul (ε : ℝ) (hε : 0 < ε) (y : Space) :
    (∑ i, (Gpot ε i y)^2) * (Esq y)^2 ≤ (1 / (4 * Real.pi))^2 := by
  have hs : 0 ≤ EsqS ε y := mul_nonneg (inv_nonneg.2 (sq_nonneg ε)) (Esq_nonneg y)
  have key := psi_sq_mul_cube_le_one (s := EsqS ε y) hs
  have hEsq : Esq y = ε ^ 2 * EsqS ε y := by
    unfold EsqS
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hε.ne'), one_mul]
  have hsum : (∑ i, (Gpot ε i y)^2) =
      ((4 * Real.pi * ε ^ 3)⁻¹)^2 * ((psi (EsqS ε y))^2 * Esq y) := by
    have h1 : ∀ i, (Gpot ε i y)^2 =
        ((4 * Real.pi * ε ^ 3)⁻¹)^2 * ((psi (EsqS ε y))^2 * (y i) ^ (2:ℕ)) := by
      intro i
      unfold Gpot
      ring
    rw [Finset.sum_congr rfl fun i _ => h1 i, ← Finset.mul_sum, ← Finset.mul_sum]
    rfl
  rw [hsum, hEsq]
  have hA : ((4 * Real.pi * ε ^ 3)⁻¹)^2 * ε ^ 6 = (1 / (4 * Real.pi))^2 := by
    have h4p : (4:ℝ) * Real.pi ≠ 0 := by positivity
    have h4p3 : (4:ℝ) * Real.pi * ε ^ 3 ≠ 0 := by positivity
    field_simp [h4p, h4p3]
  have hsplit : ((4 * Real.pi * ε ^ 3)⁻¹)^2 * ((psi (EsqS ε y))^2 * (ε ^ 2 * EsqS ε y)) *
      (ε ^ 2 * EsqS ε y)^2 =
      (((4 * Real.pi * ε ^ 3)⁻¹)^2 * ε ^ 6) * ((psi (EsqS ε y))^2 * (EsqS ε y) ^ 3) := by ring
  rw [hsplit, hA]
  have := mul_le_mul_of_nonneg_left key (sq_nonneg (1 / (4 * Real.pi)))
  rwa [mul_one] at this

/-! ### Eigenschaften des Kegelkerns -/

theorem coneK_nonneg (ε : ℝ) (hε : 0 < ε) (y : Space) : 0 ≤ coneK ε y := by
  unfold coneK
  by_cases h : EsqS ε y ≤ 1
  · rw [ite_eq_left h]
    have hle : Esq y ≤ ε ^ 2 := (div_le_one (sq_pos_of_pos hε)).1 ((EsqS_eq ε y) ▸ h)
    exact mul_nonneg (mul_nonneg (by positivity) (by positivity)) (sub_nonneg.2 hle)
  · rw [ite_eq_right h]

/-- Liegt y außerhalb der Kugel mit Radius ε (Supremumsnorm), so ist |y|² (euklidisch) > ε². -/
theorem esq_gt_of_norm_gt {ε : ℝ} {y : Space} (h : |ε| < ‖y‖) : ε ^ 2 < Esq y := by
  by_contra hcon
  have hle := not_lt.1 hcon
  have hall : ∀ i : Fin 3, ‖y i‖ ≤ |ε| := by
    intro i
    by_contra hi
    have hlt : ε ^ 2 < (y i) ^ 2 := sq_lt_sq.2 (by simpa only [Real.norm_eq_abs] using lt_of_not_ge hi : |ε| < |y i|)
    have h2 : (y i) ^ 2 ≤ Esq y :=
      Finset.single_le_sum (fun j _ => sq_nonneg (y j)) (Finset.mem_univ i)
    exact absurd (lt_of_lt_of_le hlt h2) (not_lt.2 hle)
  exact (not_le.2 h) ((pi_norm_le_iff_of_nonneg (abs_nonneg ε)).2 hall)

theorem coneK_eq_zero_of_norm_gt {ε : ℝ} (hε : 0 < ε) {y : Space} (h : ε < ‖y‖) : coneK ε y = 0 := by
  have hEsq : ε ^ 2 < Esq y := esq_gt_of_norm_gt (by rwa [abs_of_pos hε])
  unfold coneK
  rw [EsqS_eq]
  exact ite_eq_right (not_le.2 ((lt_div_iff₀ (sq_pos_of_pos hε)).2 (by linarith)))

theorem coneK_hasCompactSupport (ε : ℝ) (hε : 0 < ε) : HasCompactSupport (coneK ε) := by
  refine HasCompactSupport.intro' (isCompact_closedBall (0:Space) ε) isClosed_closedBall ?_
  intro y hy
  exact coneK_eq_zero_of_norm_gt hε
    (by simpa only [zero_sub, norm_neg] using norm_sub_lt_of_not_mem_closedBall hy)

theorem continuous_coneK (ε : ℝ) (hε : 0 < ε) : Continuous (coneK ε) := by
  unfold coneK
  refine Continuous.if (f := fun y : Space => (15 / (8 * Real.pi)) * (ε ^ 5)⁻¹ * (ε ^ 2 - Esq y))
    (g := fun _ : Space => (0:ℝ)) ?_
    ((continuous_const.mul continuous_const).mul (continuous_const.sub continuous_Esq)) continuous_const
  intro y hy
  have hy1 : EsqS ε y = 1 := frontier_le_subset_eq (continuous_EsqS ε) continuous_const hy
  have hEsq : Esq y = ε ^ 2 := by
    have h2 := congrArg (fun t : ℝ => ε ^ 2 * t) hy1
    unfold EsqS at h2
    rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hε.ne'), one_mul, mul_one] at h2
    exact h2
  rw [hEsq]
  ring

/-- Stammfunktion von t²(E − t²) (Mathlib: `hasDerivAt_pow`). -/
theorem hasDerivAt_antideriv_poly (E t : ℝ) :
    HasDerivAt (fun t => E * t ^ (3:ℕ) / 3 - t ^ (5:ℕ) / 5) (t ^ (2:ℕ) * (E - t ^ (2:ℕ))) t := by
  have h1 := ((hasDerivAt_const (c := E) (x := t)).mul (hasDerivAt_pow 3 t)).div_const (3:ℝ)
  have h2 := (hasDerivAt_pow 5 t).div_const (5:ℝ)
  convert h1.sub h2 using 1
  ring

theorem integral_scaled_cone_mass (ε : ℝ) :
    ∫ t in (0:ℝ)..ε, t ^ (2:ℕ) * (ε ^ 2 - t ^ (2:ℕ)) ∂volume = 2 * ε ^ 5 / 15 := by
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) ε, HasDerivAt (fun t => ε ^ 2 * t ^ (3:ℕ) / 3 - t ^ (5:ℕ) / 5)
      (t ^ (2:ℕ) * (ε ^ 2 - t ^ (2:ℕ))) t :=
    fun t _ => hasDerivAt_antideriv_poly (ε ^ 2) t
  have hcont : Continuous (fun t : ℝ => t ^ (2:ℕ) * (ε ^ 2 - t ^ (2:ℕ))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable (μ := volume) 0 ε)]
  ring

/-- Der Kegelkern hat die Masse 1: ∫κ_ε = 4π·(15/(8π ε⁵))·∫₀^ε ρ²(ε² − ρ²) dρ = 4π·(15/(8π ε⁵))·(2ε⁵/15). -/
theorem integral_coneK (ε : ℝ) (hε : 0 < ε) : ∫ y, coneK ε y ∂volume = 1 := by
  have he2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have hrepr : ∀ y : Space, coneK ε y = (fun ρ : ℝ => if ρ ≤ ε then
      (15 / (8 * Real.pi)) * (ε ^ 5)⁻¹ * (ε ^ 2 - ρ ^ (2:ℕ)) else 0) (Real.sqrt (Esq y)) := by
    intro y
    unfold coneK
    rw [EsqS_eq]
    change (if Esq y / ε ^ 2 ≤ 1 then 15 / (8 * Real.pi) * (ε ^ 5)⁻¹ * (ε ^ 2 - Esq y) else 0) =
      (if Real.sqrt (Esq y) ≤ ε then
        15 / (8 * Real.pi) * (ε ^ 5)⁻¹ * (ε ^ 2 - Real.sqrt (Esq y) ^ (2:ℕ)) else 0)
    by_cases h : Real.sqrt (Esq y) ≤ ε
    · rw [ite_eq_left ((div_le_one he2).2 (Real.sqrt_le_iff.1 h).2), ite_eq_left h,
        Real.sq_sqrt (Esq_nonneg y)]
    · rw [ite_eq_right (fun hc => h (Real.sqrt_le_iff.2 ⟨hε.le, (div_le_one he2).1 hc⟩)),
        ite_eq_right h]
  rw [show (∫ y, coneK ε y ∂volume) = ∫ y, (fun ρ : ℝ => if ρ ≤ ε then
      (15 / (8 * Real.pi)) * (ε ^ 5)⁻¹ * (ε ^ 2 - ρ ^ (2:ℕ)) else 0) (Real.sqrt (Esq (y - 0))) ∂volume from
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => by
      simp only [hrepr y, sub_zero])]
  rw [integral_radial (0:Space) (fun ρ : ℝ => if ρ ≤ ε then
      (15 / (8 * Real.pi)) * (ε ^ 5)⁻¹ * (ε ^ 2 - ρ ^ (2:ℕ)) else 0)]
  show (4 * Real.pi) • ∫ t in Ioi (0:ℝ), t ^ (2:ℝ) • (if t ≤ ε then
      (15 / (8 * Real.pi)) * (ε ^ 5)⁻¹ * (ε ^ 2 - t ^ (2:ℕ)) else 0) ∂volume = 1
  rw [← MeasureTheory.integral_indicator (measurableSet_Ioi (a := (0:ℝ)))]
  have hif : ∀ t : ℝ, (if t ≤ ε then (15 / (8 * Real.pi)) * (ε ^ 5)⁻¹ * (ε ^ 2 - t ^ (2:ℕ)) else 0) =
      (Iic ε).indicator (fun s : ℝ => (15 / (8 * Real.pi)) * (ε ^ 5)⁻¹ * (ε ^ 2 - s ^ (2:ℕ))) t := by
    intro t
    by_cases h : t ≤ ε
    · rw [ite_eq_left h]
      exact (Set.indicator_of_mem ((mem_Iic (x := t)).2 h)
        (fun s : ℝ => 15 / (8 * Real.pi) * (ε ^ 5)⁻¹ * (ε ^ 2 - s ^ (2:ℕ)))).symm
    · rw [ite_eq_right h]
      exact (Set.indicator_of_notMem (fun hm => h (mem_Iic.1 hm))
        (fun s : ℝ => 15 / (8 * Real.pi) * (ε ^ 5)⁻¹ * (ε ^ 2 - s ^ (2:ℕ)))).symm
  simp only [hif, ← indicator_inter_smul (Ioi (0:ℝ)) (Iic ε) (fun t : ℝ => t ^ (2:ℝ))
      (fun s : ℝ => (15 / (8 * Real.pi)) * (ε ^ 5)⁻¹ * (ε ^ 2 - s ^ (2:ℕ))),
    Set.Ioi_inter_Iic, MeasureTheory.integral_indicator (measurableSet_Ioc (a := (0:ℝ)) (b := ε))]
  have hd : ∀ t ∈ Set.uIcc (0:ℝ) ε, HasDerivAt
      (fun t => ((15 / (8 * Real.pi)) * (ε ^ 5)⁻¹) * (ε ^ 2 * t ^ (3:ℕ) / 3 - t ^ (5:ℕ) / 5))
      (t ^ (2:ℝ) • ((15 / (8 * Real.pi)) * (ε ^ 5)⁻¹ * (ε ^ 2 - t ^ (2:ℕ)))) t := by
    intro t _
    convert (hasDerivAt_antideriv_poly (ε ^ 2) t).const_mul ((15 / (8 * Real.pi)) * (ε ^ 5)⁻¹) using 1
    rw [Real.rpow_two, smul_eq_mul]
    ring
  have hcont : Continuous (fun t : ℝ => t ^ (2:ℝ) • ((15 / (8 * Real.pi)) * (ε ^ 5)⁻¹ *
      (ε ^ 2 - t ^ (2:ℕ)))) :=
    Continuous.smul (f := fun t : ℝ => t ^ (2:ℝ))
      (g := fun t : ℝ => (15 / (8 * Real.pi)) * (ε ^ 5)⁻¹ * (ε ^ 2 - t ^ (2:ℕ)))
      ((continuous_pow 2).congr fun t => (Real.rpow_two t).symm)
      (continuous_const.mul (continuous_const.sub (continuous_pow 2)))
  rw [integral_Ioc_eq_integral_Ioo, ← intervalIntegral_eq_integral_Ioo hε,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable (μ := volume) 0 ε)]
  rw [smul_eq_mul]
  have h5 : ε ^ 5 ≠ 0 := pow_ne_zero 5 hε.ne'
  have h3 : ε ^ 3 ≠ 0 := pow_ne_zero 3 hε.ne'
  field_simp [Real.pi_pos.ne', hε.ne', h3, h5]
  ring

/-! ### Lokale Mollifikation für Funktionen aus L⁶ -/

/-- Lokale Fassung von `abs_moll_sub_le_of_uniform` (M1Moll) für Funktionen aus L⁶: Ist der Kern κ nichtnegativ,
    stetig und kompakt getragen mit Masse 1, getragen in der Kugel um 0 mit Radius r, und ist
    |F(y) − F(x)| ≤ η für alle y mit ‖x − y‖ ≤ r, so ist |M_κ F(x) − F(x)| ≤ η.
    (Die Integrierbarkeit von F·κ(x − ·) stammt aus `integrable_memLp_six_mul_compact`.) -/
theorem abs_moll_sub_le_of_memLp_six {F : Space → ℝ} {κ : Space → ℝ} (hκc : Continuous κ)
    (hks : HasCompactSupport κ) (hκn : ∀ z, 0 ≤ κ z) (hint : ∫ z, κ z ∂volume = 1)
    {r : ℝ} (hsup : ∀ z, r < ‖z‖ → κ z = 0) (hF : MemLp F 6 volume) (x : Space)
    {η : ℝ} (hη : ∀ y : Space, ‖x - y‖ ≤ r → |F y - F x| ≤ η) :
    |moll F κ x - F x| ≤ η := by
  obtain ⟨rκ, hrκ⟩ := exists_radius_of_compactSupport hks
  have hκx : Integrable (fun z => κ (x - z)) :=
    (kern_shift_continuous hκc x).integrable_of_hasCompactSupport (kern_shift_hasCompactSupport hrκ x)
  have hintw : ∫ z, κ (x - z) ∂volume = 1 := by rw [integral_sub_left_eq x κ]; exact hint
  have hiF : Integrable (fun z => F z * κ (x - z)) := integrable_memLp_six_mul_compact hF
    (kern_shift_continuous hκc x) (kern_shift_hasCompactSupport hrκ x)
  have hiconst : Integrable (fun z => F x * κ (x - z)) := hκx.const_mul (F x)
  have hinteg : Integrable (fun z => (F z - F x) * κ (x - z)) := by
    have h1 : Integrable (fun z => F z * κ (x - z) - F x * κ (x - z)) := hiF.sub hiconst
    exact (integrable_congr (Filter.Eventually.of_forall fun z =>
      (sub_mul (F z) (F x) (κ (x - z))).symm)).mp h1
  have hEq : moll F κ x - F x = ∫ z, (F z - F x) * κ (x - z) ∂volume := by
    have h2 : F x = ∫ z, F x * κ (x - z) ∂volume := by rw [integral_const_mul, hintw, mul_one]
    unfold moll
    simp only [sub_mul]
    rw [integral_sub hiF hiconst, h2.symm]
  have hpt : ∀ z, ‖(F z - F x) * κ (x - z)‖ ≤ η * κ (x - z) := by
    intro z
    by_cases hz : κ (x - z) = 0
    · simp [hz]
    · have h1 : ‖x - z‖ ≤ r := by
        by_contra hlt
        exact hz (hsup (x - z) (not_le.mp hlt))
      have h2 : |F z - F x| ≤ η := hη z h1
      simp only [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hκn (x - z))]
      exact mul_le_mul_of_nonneg_right h2 (hκn (x - z))
  rw [hEq, ← Real.norm_eq_abs]
  calc ‖∫ z, (F z - F x) * κ (x - z) ∂volume‖
      ≤ ∫ z, ‖(F z - F x) * κ (x - z)‖ ∂volume := MeasureTheory.norm_integral_le_integral_norm _
    _ ≤ ∫ z, η * κ (x - z) ∂volume :=
        integral_mono_ae hinteg.norm (hκx.const_mul η) (Filter.Eventually.of_forall hpt)
    _ = η := by rw [integral_const_mul, hintw, mul_one]

end SSZ.M1

#print axioms SSZ.M1.clm_smul_apply
#print axioms SSZ.M1.clm_add_apply
#print axioms SSZ.M1.clm_comp_apply
#print axioms SSZ.M1.clm_toSpanSingleton_apply
#print axioms SSZ.M1.clm_proj_apply
#print axioms SSZ.M1.clm_projSum_apply
#print axioms SSZ.M1.hasDerivAt_psi
#print axioms SSZ.M1.psi_sq_mul_cube_le_one
#print axioms SSZ.M1.hasFDerivAt_Esq
#print axioms SSZ.M1.EsqS_eq
#print axioms SSZ.M1.continuous_EsqS
#print axioms SSZ.M1.hasFDerivAt_Gpot
#print axioms SSZ.M1.differentiable_Gpot
#print axioms SSZ.M1.GrowCLM_apply
#print axioms SSZ.M1.fderiv_Gpot
#print axioms SSZ.M1.sum_Grow_diag
#print axioms SSZ.M1.div_Gpot
#print axioms SSZ.M1.Gpot_sq_mul
#print axioms SSZ.M1.coneK_nonneg
#print axioms SSZ.M1.esq_gt_of_norm_gt
#print axioms SSZ.M1.coneK_eq_zero_of_norm_gt
#print axioms SSZ.M1.coneK_hasCompactSupport
#print axioms SSZ.M1.continuous_coneK
#print axioms SSZ.M1.hasDerivAt_antideriv_poly
#print axioms SSZ.M1.integral_scaled_cone_mass
#print axioms SSZ.M1.integral_coneK
#print axioms SSZ.M1.abs_moll_sub_le_of_memLp_six
