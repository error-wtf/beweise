import korrektur.M1PlateauCore
import korrektur.M1Grund
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Calculus.BumpFunction.Basic

/-!
# M1PlateauRecovery — Glatte radiale Recovery-Sequenz und gleichmäßige obere Schranke (T09)

Dieses Modul konstruiert für jedes `ε > 0`:
1. das glatte radiale Feldprofil
   `y_ε(x) = (1/2) * log((|x|² + ε²) / (|x|² + ε² + ℓ²))` (entsprechend
   `w_ε(r) = ((r² + ε²) / (r² + ε² + ℓ²))^(1/4)`),
   mit exakter gleichmäßiger Feldschranke
   `W₂(y_ε) + W₄(y_ε) ≤ (72 + 2 * π³) * ℓ / (4 * π * G)` (unabhängig von `ε`!),
2. eine skalierte kompakt getragene Materiebeule `f_ε(x) = ε^(3/2) · φ(x / ε)`
   auf `[-ε, ε]³`, für die alle drei Materiebeiträge `Q² / (4 J₄)`, `T` und `V`
   wie `O(ε) → 0` verschwinden.

Daraus folgt unbedingt:
`∀ Q > 0, quarticInfimum p Q ≤ (72 + 2 * Real.pi ^ 3) * p.ell / (4 * Real.pi * p.G)`.
-/

set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic SSZPaper.Korrektur.Plateau Filter Set
open scoped BigOperators ContDiff Topology

namespace SSZ.M1

noncomputable section

/-! ## 1. Elementare 3D-Integrierbarkeits- und AM-GM-Schranken -/

private theorem integrable_lorentz1D {ell : ℝ} (hell : 0 < ell) :
    Integrable (fun t : ℝ => (1 + (t / ell) ^ 2)⁻¹) volume := by
  have h := integrable_inv_one_add_sq.comp_div hell.ne'
  simpa only [div_eq_mul_inv] using h

private theorem integral_lorentz1D {ell : ℝ} (hell : 0 < ell) :
    ∫ t : ℝ, (1 + (t / ell) ^ 2)⁻¹ = Real.pi * ell := by
  have h : ∫ t : ℝ, (1 + (t / ell) ^ 2)⁻¹ =
      |ell| * ∫ u : ℝ, (1 + u ^ 2)⁻¹ :=
    Measure.integral_comp_div (fun u => (1 + u ^ 2)⁻¹) ell
  rw [h, abs_of_pos hell, integral_univ_inv_one_add_sq, mul_comm]

/-- 3D-Produkt-Majorante `(|x|² + ℓ²)⁻³ ≤ ℓ⁻⁶ ∏ᵢ (1 + (xᵢ/ℓ)²)⁻¹`. -/
private theorem inv_cube_le_prod_lorentz {ell : ℝ} (hell : 0 < ell) (x : Space) :
    ((∑ i : Fin 3, x i ^ 2) + ell ^ 2)⁻¹ ^ 3 ≤
      ell ^ (-6 : ℤ) * ∏ i : Fin 3, (1 + (x i / ell) ^ 2)⁻¹ := by
  have hsum_pos : 0 < (∑ i : Fin 3, x i ^ 2) + ell ^ 2 := by
    have : 0 ≤ ∑ i : Fin 3, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    positivity
  have hfac : ∀ i : Fin 3, 1 + (x i / ell) ^ 2 ≤ ((∑ j : Fin 3, x j ^ 2) + ell ^ 2) / ell ^ 2 := by
    intro i
    have hle : x i ^ 2 ≤ ∑ j : Fin 3, x j ^ 2 :=
      Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    rw [div_pow, one_add_div (pow_ne_zero 2 hell.ne')]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg ell)
  have hprod_le : (∏ i : Fin 3, (1 + (x i / ell) ^ 2)) ≤
      (((∑ j : Fin 3, x j ^ 2) + ell ^ 2) / ell ^ 2) ^ 3 := by
    rw [Fin.prod_univ_three]
    have h0 := hfac 0; have h1 := hfac 1; have h2 := hfac 2
    have p0 : 0 ≤ 1 + (x 0 / ell) ^ 2 := by positivity
    have p1 : 0 ≤ 1 + (x 1 / ell) ^ 2 := by positivity
    have p2 : 0 ≤ 1 + (x 2 / ell) ^ 2 := by positivity
    have p3 : 0 ≤ ((∑ j : Fin 3, x j ^ 2) + ell ^ 2) / ell ^ 2 := by positivity
    nlinarith [mul_le_mul h0 h1 p1 p3, mul_le_mul_of_nonneg_right h2 (mul_nonneg p3 p3)]
  have hprod_pos : 0 < ∏ i : Fin 3, (1 + (x i / ell) ^ 2) :=
    Finset.prod_pos fun _ _ => by positivity
  have hinv := inv_anti₀ hprod_pos hprod_le
  rw [Finset.prod_inv_distrib]
  have hrhs_eq : ((((∑ j : Fin 3, x j ^ 2) + ell ^ 2) / ell ^ 2) ^ 3)⁻¹ =
      ell ^ 6 * ((∑ j : Fin 3, x j ^ 2) + ell ^ 2)⁻¹ ^ 3 := by
    rw [div_pow, inv_div, div_eq_mul_inv, ← inv_pow]; ring
  rw [hrhs_eq] at hinv
  have hmul := mul_le_mul_of_nonneg_left hinv (by positivity : (0 : ℝ) ≤ ell ^ (-6 : ℤ))
  have hl : ell ^ (-6 : ℤ) * (ell ^ 6 * ((∑ j : Fin 3, x j ^ 2) + ell ^ 2)⁻¹ ^ 3) =
      ((∑ j : Fin 3, x j ^ 2) + ell ^ 2)⁻¹ ^ 3 := by
    rw [show ell ^ (-6 : ℤ) = (ell ^ 6)⁻¹ by norm_cast]
    field_simp [hell.ne']
  linarith

private theorem integrable_inv_cube_shift {ell : ℝ} (hell : 0 < ell) :
    Integrable (fun x : Space => ((∑ i : Fin 3, x i ^ 2) + ell ^ 2)⁻¹ ^ 3) volume := by
  have hdom : Integrable (fun x : Space =>
      ell ^ (-6 : ℤ) * ∏ i : Fin 3, (1 + (x i / ell) ^ 2)⁻¹) volume :=
    (Integrable.fintype_prod fun _ => integrable_lorentz1D hell).const_mul _
  refine hdom.mono' ?_ (Eventually.of_forall fun x => ?_)
  · have hcont : Continuous (fun x : Space => ((∑ i : Fin 3, x i ^ 2) + ell ^ 2)⁻¹ ^ 3) :=
      (((continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).add continuous_const).inv₀
        (fun x => by
          have hnn : 0 ≤ ∑ i : Fin 3, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
          change (∑ i : Fin 3, x i ^ 2) + ell ^ 2 ≠ 0
          linarith [sq_pos_of_pos hell])).pow 3
    exact hcont.aestronglyMeasurable
  · have hnn : 0 ≤ ((∑ i : Fin 3, x i ^ 2) + ell ^ 2)⁻¹ ^ 3 := by
      have : 0 ≤ ∑ i : Fin 3, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      positivity
    rw [Real.norm_of_nonneg hnn]
    exact inv_cube_le_prod_lorentz hell x

private theorem integral_inv_cube_shift_le {ell : ℝ} (hell : 0 < ell) :
    ∫ x : Space, ((∑ i : Fin 3, x i ^ 2) + ell ^ 2)⁻¹ ^ 3 ≤
      Real.pi ^ 3 / ell ^ 3 := by
  have hdom : Integrable (fun x : Space =>
      ell ^ (-6 : ℤ) * ∏ i : Fin 3, (1 + (x i / ell) ^ 2)⁻¹) volume :=
    (Integrable.fintype_prod fun _ => integrable_lorentz1D hell).const_mul _
  have hle := integral_mono (integrable_inv_cube_shift hell) hdom (inv_cube_le_prod_lorentz hell)
  rw [integral_const_mul] at hle
  have hprod_int : ∫ a : Space, ∏ i : Fin 3, (1 + (a i / ell) ^ 2)⁻¹ ∂(Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)) =
      (Real.pi * ell) ^ 3 := by
    rw [MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (_ : Fin 3) (t : ℝ) => (1 + (t / ell) ^ 2)⁻¹)]
    simp only [integral_lorentz1D hell, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hvol : (volume : Measure Space) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) := rfl
  rw [hvol] at hle
  rw [hprod_int] at hle
  calc ∫ x : Space, ((∑ i : Fin 3, x i ^ 2) + ell ^ 2)⁻¹ ^ 3 ∂(Measure.pi fun _ : Fin 3 => (volume : Measure ℝ))
      ≤ ell ^ (-6 : ℤ) * (Real.pi * ell) ^ 3 := hle
    _ = Real.pi ^ 3 / ell ^ 3 := by
        rw [show ell ^ (-6 : ℤ) = (ell ^ 6)⁻¹ by norm_cast, mul_pow]
        field_simp [hell.ne']

/-- AM-GM in 3 Dimensionen: `3 (|x₀||x₁||x₂|)^(2/3) ≤ x₀² + x₁² + x₂²`. -/
private theorem amgm_three_sq (x : Space) :
    3 * (∏ i : Fin 3, |x i| ^ ((2 : ℝ) / 3)) ≤ ∑ i : Fin 3, x i ^ 2 := by
  have h := Real.geom_mean_le_arith_mean3_weighted
    (w₁ := (1 : ℝ) / 3) (w₂ := 1 / 3) (w₃ := 1 / 3)
    (p₁ := x 0 ^ 2) (p₂ := x 1 ^ 2) (p₃ := x 2 ^ 2)
    (by norm_num) (by norm_num) (by norm_num)
    (sq_nonneg (x 0)) (sq_nonneg (x 1)) (sq_nonneg (x 2))
    (by norm_num)
  have hpow : ∀ i : Fin 3, (x i ^ 2) ^ ((1 : ℝ) / 3) = |x i| ^ ((2 : ℝ) / 3) := fun i => by
    rw [← sq_abs (x i), ← Real.rpow_natCast |x i| 2, ← Real.rpow_mul (abs_nonneg _)]
    norm_num
  rw [hpow 0, hpow 1, hpow 2] at h
  rw [Fin.prod_univ_three, Fin.sum_univ_three]
  linarith

private theorem integrable_abs_rpow_neg_two_thirds_Icc {ell : ℝ} (hell : 0 < ell) :
    Integrable (fun t : ℝ => (Set.Icc (-ell) ell).indicator (fun s => |s| ^ (-(2 : ℝ) / 3)) t)
      volume := by
  have hint_pos : IntervalIntegrable (fun s : ℝ => s ^ (-(2 : ℝ) / 3)) volume 0 ell :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(2 : ℝ) / 3)
  have hIoc_pos : IntegrableOn (fun s : ℝ => s ^ (-(2 : ℝ) / 3)) (Set.Ioc 0 ell) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hell.le).mp hint_pos
  have hIoc_abs : IntegrableOn (fun s : ℝ => |s| ^ (-(2 : ℝ) / 3)) (Set.Ioc 0 ell) volume :=
    hIoc_pos.congr_fun (fun s hs => by rw [abs_of_pos hs.1]) measurableSet_Ioc
  have hIco_abs : IntegrableOn (fun s : ℝ => |s| ^ (-(2 : ℝ) / 3)) (Set.Ico (-ell) 0) volume := by
    have hcomp : IntegrableOn (fun s : ℝ => |-s| ^ (-(2 : ℝ) / 3)) (-Set.Ioc 0 ell) volume :=
      hIoc_abs.comp_neg
    have hset : (-Set.Ioc (0 : ℝ) ell : Set ℝ) = Set.Ico (-ell) 0 := by
      ext s; simp only [Set.mem_neg, Set.mem_Ioc, Set.mem_Ico]
      constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hset] at hcomp
    exact hcomp.congr_fun (fun s _ => by simp [abs_neg]) measurableSet_Ico
  have hzero : IntegrableOn (fun s : ℝ => |s| ^ (-(2 : ℝ) / 3)) ({0} : Set ℝ) volume := by
    rw [IntegrableOn, Measure.restrict_singleton (μ := volume) (0 : ℝ), Real.volume_singleton]
    simp
  have hunion : Set.Icc (-ell) ell = Set.Ico (-ell) 0 ∪ ({0} : Set ℝ) ∪ Set.Ioc 0 ell := by
    ext s; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ico, Set.mem_singleton_iff, Set.mem_Ioc]
    constructor
    · intro ⟨h1, h2⟩
      rcases lt_trichotomy s 0 with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨h1, hlt⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨hgt, h2⟩
    · rintro ((⟨h1, h2⟩ | rfl) | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
  have hIcc : IntegrableOn (fun s : ℝ => |s| ^ (-(2 : ℝ) / 3)) (Set.Icc (-ell) ell) volume := by
    rw [hunion]
    exact (hIco_abs.union hzero).union hIoc_abs
  exact hIcc.integrable_indicator measurableSet_Icc

private theorem integral_abs_rpow_neg_two_thirds_Icc {ell : ℝ} (hell : 0 < ell) :
    ∫ t : ℝ, (Set.Icc (-ell) ell).indicator (fun s => |s| ^ (-(2 : ℝ) / 3)) t =
      6 * ell ^ ((1 : ℝ) / 3) := by
  rw [integral_indicator measurableSet_Icc]
  have heq : ∫ t in Set.Icc (-ell) ell, |t| ^ (-(2 : ℝ) / 3) =
      ∫ t in (-ell)..ell, |t| ^ (-(2 : ℝ) / 3) := by
    rw [intervalIntegral.integral_of_le (by linarith : -ell ≤ ell),
      MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [heq]
  have hpos : ∫ t in (0 : ℝ)..ell, |t| ^ (-(2 : ℝ) / 3) = 3 * ell ^ ((1 : ℝ) / 3) := by
    have hc : ∫ t in (0 : ℝ)..ell, |t| ^ (-(2 : ℝ) / 3) =
        ∫ t in (0 : ℝ)..ell, t ^ (-(2 : ℝ) / 3) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with t ht
      rw [Set.uIoc_of_le hell.le] at ht
      rw [abs_of_pos ht.1]
    rw [hc, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(2 : ℝ) / 3))]
    norm_num
    ring
  have hneg : ∫ t in (-ell)..(0 : ℝ), |t| ^ (-(2 : ℝ) / 3) = 3 * ell ^ ((1 : ℝ) / 3) := by
    have hcomp := intervalIntegral.integral_comp_neg (a := -ell) (b := 0)
      (fun t => |t| ^ (-(2 : ℝ) / 3))
    simp only [neg_neg, neg_zero, abs_neg] at hcomp
    linarith [hpos]
  have hi2 : IntervalIntegrable (fun t : ℝ => |t| ^ (-(2 : ℝ) / 3)) volume 0 ell := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hell.le]
    have h : IntegrableOn (fun t : ℝ => t ^ (-(2 : ℝ) / 3)) (Set.Ioc 0 ell) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hell.le).mp
        (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(2 : ℝ) / 3))
    exact h.congr_fun (fun t ht => by rw [abs_of_pos ht.1]) measurableSet_Ioc
  have hi1 : IntervalIntegrable (fun t : ℝ => |t| ^ (-(2 : ℝ) / 3)) volume (-ell) 0 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith : -ell ≤ 0)]
    have h2 : IntegrableOn (fun t : ℝ => |t| ^ (-(2 : ℝ) / 3)) (Set.Ioc 0 ell) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hell.le).mp hi2
    have hcomp : IntegrableOn (fun t : ℝ => |-t| ^ (-(2 : ℝ) / 3)) (-Set.Ioc 0 ell) volume :=
      h2.comp_neg
    have hset : (-Set.Ioc (0 : ℝ) ell : Set ℝ) = Set.Ico (-ell) 0 := by
      ext s; simp only [Set.mem_neg, Set.mem_Ioc, Set.mem_Ico]
      constructor <;> intro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
    rw [hset] at hcomp
    have hIco : IntegrableOn (fun t : ℝ => |t| ^ (-(2 : ℝ) / 3)) (Set.Ico (-ell) 0) volume :=
      hcomp.congr_fun (fun s _ => by simp [abs_neg]) measurableSet_Ico
    have hset_ae : (Set.Ico (-ell) 0 : Set ℝ) =ᵐ[volume] Set.Ioc (-ell) 0 :=
      (Ioo_ae_eq_Ico (μ := volume)).symm.trans (Ioo_ae_eq_Ioc (μ := volume))
    exact hIco.congr_set_ae hset_ae.symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, hneg, hpos]
  ring

private def cubeEll (ell : ℝ) : Set Space :=
  Set.univ.pi fun _ : Fin 3 => Set.Icc (-ell) ell

private theorem measurableSet_cubeEll (ell : ℝ) : MeasurableSet (cubeEll ell) :=
  MeasurableSet.univ_pi fun _ => measurableSet_Icc

private theorem ae_coord_ne_zero (i : Fin 3) : ∀ᵐ x : Space ∂volume, x i ≠ 0 := by
  have hzero : volume { x : Space | x i = 0 } = 0 := by
    have heq : { x : Space | x i = 0 } =
        Set.univ.pi (fun j : Fin 3 => if j = i then ({0} : Set ℝ) else Set.univ) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ_pi]
      constructor
      · intro hx j; by_cases hj : j = i <;> simp [hj, hx]
      · intro h; simpa using h i
    rw [heq, show (volume : Measure Space) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) from rfl,
      Measure.pi_pi]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  rw [ae_iff]
  convert hzero using 2
  ext x
  simp

private theorem integrable_inv_r2_cubeEll {ell : ℝ} (hell : 0 < ell) :
    IntegrableOn (fun x : Space => (∑ i : Fin 3, x i ^ 2)⁻¹) (cubeEll ell) volume := by
  let g : ℝ → ℝ := (Set.Icc (-ell) ell).indicator (fun s => |s| ^ (-(2 : ℝ) / 3))
  have hdom : Integrable (fun x : Space => (1 / 3 : ℝ) * ∏ i : Fin 3, g (x i)) volume :=
    (Integrable.fintype_prod fun _ => integrable_abs_rpow_neg_two_thirds_Icc hell).const_mul _
  refine hdom.integrableOn.mono' ?_ ?_
  · have hmeas : Measurable (fun x : Space => (∑ i : Fin 3, x i ^ 2)⁻¹) :=
      (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).measurable.inv
    exact hmeas.aestronglyMeasurable
  · have hae : ∀ᵐ x : Space ∂volume, ∀ i : Fin 3, x i ≠ 0 :=
      ae_all_iff.mpr ae_coord_ne_zero
    filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem (measurableSet_cubeEll ell)]
      with x hx_ne hx_mem
    have hnn : 0 ≤ (∑ i : Fin 3, x i ^ 2)⁻¹ :=
      inv_nonneg.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [Real.norm_of_nonneg hnn]
    have hprod_pos : 0 < ∏ i : Fin 3, |x i| ^ ((2 : ℝ) / 3) :=
      Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (abs_pos.mpr (hx_ne i)) _
    have hinv := inv_anti₀ (by positivity : 0 < 3 * ∏ i : Fin 3, |x i| ^ ((2 : ℝ) / 3))
      (amgm_three_sq x)
    have hgi : ∀ i : Fin 3, g (x i) = (|x i| ^ ((2 : ℝ) / 3))⁻¹ := fun i => by
      dsimp only [g]
      rw [Set.indicator_of_mem (hx_mem i (Set.mem_univ i))]
      rw [← Real.rpow_neg (abs_nonneg _), show -((2 : ℝ) / 3) = -(2 : ℝ) / 3 by ring]
    calc (∑ i : Fin 3, x i ^ 2)⁻¹
        ≤ (3 * ∏ i : Fin 3, |x i| ^ ((2 : ℝ) / 3))⁻¹ := hinv
      _ = (1 / 3 : ℝ) * ∏ i : Fin 3, (|x i| ^ ((2 : ℝ) / 3))⁻¹ := by
          rw [mul_inv, Finset.prod_inv_distrib, one_div]
      _ = (1 / 3 : ℝ) * ∏ i : Fin 3, g (x i) := by
          congr 1; exact Finset.prod_congr rfl fun i _ => (hgi i).symm

private theorem integral_inv_r2_cubeEll_le {ell : ℝ} (hell : 0 < ell) :
    ∫ x in cubeEll ell, (∑ i : Fin 3, x i ^ 2)⁻¹ ≤ 72 * ell := by
  let g : ℝ → ℝ := (Set.Icc (-ell) ell).indicator (fun s => |s| ^ (-(2 : ℝ) / 3))
  have hdom : Integrable (fun x : Space => (1 / 3 : ℝ) * ∏ i : Fin 3, g (x i)) volume :=
    (Integrable.fintype_prod fun _ => integrable_abs_rpow_neg_two_thirds_Icc hell).const_mul _
  have hdom_nn : ∀ x : Space, 0 ≤ (1 / 3 : ℝ) * ∏ i : Fin 3, g (x i) := fun x =>
    mul_nonneg (by norm_num) (Finset.prod_nonneg fun i _ =>
      Set.indicator_nonneg (fun s _ => Real.rpow_nonneg (abs_nonneg s) _) _)
  have hle : ∫ x in cubeEll ell, (∑ i : Fin 3, x i ^ 2)⁻¹ ≤
      ∫ x in cubeEll ell, (1 / 3 : ℝ) * ∏ i : Fin 3, g (x i) := by
    refine integral_mono_ae (integrable_inv_r2_cubeEll hell) hdom.integrableOn ?_
    filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr ae_coord_ne_zero),
      ae_restrict_mem (measurableSet_cubeEll ell)] with x hx_ne hx_mem
    have hprod_pos : 0 < ∏ i : Fin 3, |x i| ^ ((2 : ℝ) / 3) :=
      Finset.prod_pos fun i _ => Real.rpow_pos_of_pos (abs_pos.mpr (hx_ne i)) _
    have hinv := inv_anti₀ (by positivity : 0 < 3 * ∏ i : Fin 3, |x i| ^ ((2 : ℝ) / 3))
      (amgm_three_sq x)
    have hgi : ∀ i : Fin 3, g (x i) = (|x i| ^ ((2 : ℝ) / 3))⁻¹ := fun i => by
      dsimp only [g]
      rw [Set.indicator_of_mem (hx_mem i (Set.mem_univ i))]
      rw [← Real.rpow_neg (abs_nonneg _), show -((2 : ℝ) / 3) = -(2 : ℝ) / 3 by ring]
    calc (∑ i : Fin 3, x i ^ 2)⁻¹
        ≤ (3 * ∏ i : Fin 3, |x i| ^ ((2 : ℝ) / 3))⁻¹ := hinv
      _ = (1 / 3 : ℝ) * ∏ i : Fin 3, (|x i| ^ ((2 : ℝ) / 3))⁻¹ := by
          rw [mul_inv, Finset.prod_inv_distrib, one_div]
      _ = (1 / 3 : ℝ) * ∏ i : Fin 3, g (x i) := by
          congr 1; exact Finset.prod_congr rfl fun i _ => (hgi i).symm
  have hle_univ : ∫ x in cubeEll ell, (1 / 3 : ℝ) * ∏ i : Fin 3, g (x i) ≤
      ∫ x : Space, (1 / 3 : ℝ) * ∏ i : Fin 3, g (x i) :=
    setIntegral_le_integral hdom (Eventually.of_forall hdom_nn)
  have heval : ∫ x : Space, (1 / 3 : ℝ) * ∏ i : Fin 3, g (x i) = 72 * ell := by
    rw [integral_const_mul]
    have hprod_int : ∫ a : Space, ∏ i : Fin 3, g (a i) = (6 * ell ^ ((1 : ℝ) / 3)) ^ 3 := by
      have hvol : (volume : Measure Space) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) := rfl
      rw [hvol, MeasureTheory.integral_fintype_prod_eq_prod]
      simp only [g, integral_abs_rpow_neg_two_thirds_Icc hell, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
    rw [hprod_int, mul_pow, ← Real.rpow_natCast (ell ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_mul hell.le]
    norm_num
    ring
  linarith

/-! ## 2. Glattes radiales Feldprofil `smoothCoreY` -/

def smoothCoreY (ell ε : ℝ) (x : Space) : ℝ :=
  (1 / 2 : ℝ) * Real.log (((∑ i : Fin 3, x i ^ 2) + ε ^ 2) /
    ((∑ i : Fin 3, x i ^ 2) + ε ^ 2 + ell ^ 2))

def smoothCoreGrad (ell ε : ℝ) (i : Fin 3) (x : Space) : ℝ :=
  ell ^ 2 * x i / (((∑ j : Fin 3, x j ^ 2) + ε ^ 2) *
    ((∑ j : Fin 3, x j ^ 2) + ε ^ 2 + ell ^ 2))

theorem smoothCoreY_contDiff {ell ε : ℝ} (hell : 0 < ell) (hε : 0 < ε) :
    ContDiff ℝ ∞ (smoothCoreY ell ε) := by
  unfold smoothCoreY
  have hr2 : ContDiff ℝ ∞ (fun x : Space => ∑ i : Fin 3, x i ^ 2) :=
    ContDiff.sum fun i _ => (contDiff_apply ℝ ℝ i).pow 2
  have hs : ContDiff ℝ ∞ (fun x : Space => (∑ i : Fin 3, x i ^ 2) + ε ^ 2) :=
    hr2.add contDiff_const
  have ht : ContDiff ℝ ∞ (fun x : Space => (∑ i : Fin 3, x i ^ 2) + ε ^ 2 + ell ^ 2) :=
    hs.add contDiff_const
  have hs_ne : ∀ x : Space, (∑ i : Fin 3, x i ^ 2) + ε ^ 2 ≠ 0 := fun x => by
    have : 0 ≤ ∑ i : Fin 3, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [sq_pos_of_pos hε]
  have ht_ne : ∀ x : Space, (∑ i : Fin 3, x i ^ 2) + ε ^ 2 + ell ^ 2 ≠ 0 := fun x => by
    have : 0 ≤ ∑ i : Fin 3, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [sq_pos_of_pos hε, sq_pos_of_pos hell]
  exact contDiff_const.mul ((hs.div ht ht_ne).log fun x => div_ne_zero (hs_ne x) (ht_ne x))

theorem smoothCoreY_partialD_eq {ell ε : ℝ} (hell : 0 < ell) (hε : 0 < ε) (i : Fin 3) (x : Space) :
    partialD (smoothCoreY ell ε) i x = smoothCoreGrad ell ε i x := by
  unfold partialD smoothCoreY smoothCoreGrad
  let s : Space → ℝ := fun z => (∑ j : Fin 3, z j ^ 2) + ε ^ 2
  let t : Space → ℝ := fun z => s z + ell ^ 2
  have hs_pos : 0 < s x := by
    dsimp only [s]; have : 0 ≤ ∑ j : Fin 3, x j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [sq_pos_of_pos hε]
  have ht_pos : 0 < t x := by dsimp only [t]; linarith [sq_pos_of_pos hell]
  let L : Space →L[ℝ] ℝ := ∑ j : Fin 3, (2 * x j) •
    ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ : Fin 3 => ℝ) j) : Space →L[ℝ] ℝ)
  have hds : HasFDerivAt s L x := by
    have hsum : HasFDerivAt (fun z : Space => ∑ j : Fin 3, z j ^ 2) L x := by
      have hterm : ∀ j : Fin 3, HasFDerivAt (fun z : Space => z j ^ 2)
          ((2 * x j) • ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ : Fin 3 => ℝ) j) : Space →L[ℝ] ℝ)) x := by
        intro j
        have hj : HasFDerivAt (fun z : Space => z j)
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ : Fin 3 => ℝ) j) x :=
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ : Fin 3 => ℝ) j).hasFDerivAt
        exact (hj.pow 2).congr_fderiv (by ext v; simp)
      have heq_f : (fun z : Space => ∑ j : Fin 3, z j ^ 2) =
          fun z : Space => z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 := by
        ext z; rw [Fin.sum_univ_three]
      have heq_L : L =
          (2 * x 0) • (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ : Fin 3 => ℝ) 0) +
          (2 * x 1) • (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ : Fin 3 => ℝ) 1) +
          (2 * x 2) • (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ : Fin 3 => ℝ) 2) := by
        dsimp only [L]; rw [Fin.sum_univ_three]
      rw [heq_f, heq_L]
      exact ((hterm 0).add (hterm 1)).add (hterm 2)
    exact (hsum.add_const (ε ^ 2)).congr_fderiv rfl
  have hdt : HasFDerivAt t L x :=
    (hds.add_const (ell ^ 2)).congr_fderiv rfl
  have hlog : HasFDerivAt (fun z => Real.log (s z / t z)) ((s x)⁻¹ • L - (t x)⁻¹ • L) x := by
    have heq : (fun z => Real.log (s z / t z)) = fun z => Real.log (s z) - Real.log (t z) := by
      ext z
      have hsz : 0 < s z := by
        dsimp only [s]; have : 0 ≤ ∑ j : Fin 3, z j ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith [sq_pos_of_pos hε]
      have htz : 0 < t z := by dsimp only [t]; linarith [sq_pos_of_pos hell]
      exact Real.log_div hsz.ne' htz.ne'
    rw [heq]
    exact (hds.log hs_pos.ne').sub (hdt.log ht_pos.ne')
  have hfinal : HasFDerivAt (fun z => (1 / 2 : ℝ) * Real.log (s z / t z))
      ((1 / 2 : ℝ) • ((s x)⁻¹ • L - (t x)⁻¹ • L)) x :=
    hlog.const_mul (1 / 2 : ℝ)
  change (fderiv ℝ (fun z => (1 / 2 : ℝ) * Real.log (s z / t z)) x) (Pi.single i 1) =
    ell ^ 2 * x i / (s x * t x)
  rw [hfinal.fderiv]
  simp only [FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_sum,
    Pi.smul_apply, Pi.sub_apply, Finset.sum_apply,
    ContinuousLinearMap.proj_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, L]
  have ht_eq : t x = s x + ell ^ 2 := rfl
  rw [ht_eq]
  field_simp [hs_pos.ne', (show s x + ell ^ 2 ≠ 0 by linarith)]
  ring

theorem smoothCoreY_weak {ell ε : ℝ} (hell : 0 < ell) (hε : 0 < ε) :
    WeakGradient (smoothCoreY ell ε) (smoothCoreGrad ell ε) := by
  have h := classical_weak (smoothCoreY_contDiff hell hε)
  exact weakGradient_congr_ae h fun i => Eventually.of_forall fun x =>
    smoothCoreY_partialD_eq hell hε i x

/-! ## 3. Zugehörigkeit zu `SegmentProfile` und gleichmäßige `W₂ + W₄`-Schranke -/

private theorem smoothCoreY_abs_le {ell ε : ℝ} (hell : 0 < ell) (hε : 0 < ε) (x : Space) :
    |smoothCoreY ell ε x| ≤ ell ^ 2 / (2 * ((∑ i : Fin 3, x i ^ 2) + ε ^ 2)) := by
  unfold smoothCoreY
  set r2 := ∑ i : Fin 3, x i ^ 2
  set s := r2 + ε ^ 2
  have hr2_nn : 0 ≤ r2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs_pos : 0 < s := by dsimp only [s]; linarith [sq_pos_of_pos hε]
  have ht_pos : 0 < s + ell ^ 2 := by linarith [sq_pos_of_pos hell]
  have hneg : Real.log (s / (s + ell ^ 2)) = -Real.log (1 + ell ^ 2 / s) := by
    rw [← Real.log_inv]
    congr 1; field_simp [hs_pos.ne', ht_pos.ne']
  rw [hneg, mul_neg, abs_neg, abs_of_nonneg (mul_nonneg (by norm_num)
    (Real.log_nonneg (by
      have : 0 ≤ ell ^ 2 / s := div_nonneg (sq_nonneg ell) hs_pos.le
      linarith)))]
  have hlog := Real.log_le_sub_one_of_pos (by
    have : 0 < ell ^ 2 / s := div_pos (sq_pos_of_pos hell) hs_pos
    linarith : 0 < 1 + ell ^ 2 / s)
  have h1 : Real.log (1 + ell ^ 2 / s) ≤ ell ^ 2 / s := by linarith
  calc (1 / 2 : ℝ) * Real.log (1 + ell ^ 2 / s)
      ≤ (1 / 2 : ℝ) * (ell ^ 2 / s) := mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = ell ^ 2 / (2 * s) := by ring

theorem smoothCoreY_memLp6 {ell ε : ℝ} (hell : 0 < ell) (hε : 0 < ε) :
    MemLp (smoothCoreY ell ε) 6 volume := by
  let a := min ε ell
  have ha_pos : 0 < a := lt_min hε hell
  have hdom : Integrable (fun x : Space =>
      (ell ^ 2 / (2 * a)) ^ 6 * ((∑ i : Fin 3, x i ^ 2) + a ^ 2)⁻¹ ^ 3) volume :=
    (integrable_inv_cube_shift ha_pos).const_mul _
  have hmeas : AEStronglyMeasurable (smoothCoreY ell ε) volume :=
    (smoothCoreY_contDiff hell hε).continuous.aestronglyMeasurable
  have hint : Integrable (fun x : Space => |smoothCoreY ell ε x| ^ 6) volume := by
    refine hdom.mono' (hmeas.norm.pow 6) (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have hr2_nn : 0 ≤ ∑ i : Fin 3, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hs_ge : (∑ i : Fin 3, x i ^ 2) + a ^ 2 ≤ (∑ i : Fin 3, x i ^ 2) + ε ^ 2 := by
      have : a ^ 2 ≤ ε ^ 2 := sq_le_sq' (by linarith) (min_le_left ε ell)
      linarith
    have ha_sum_pos : 0 < (∑ i : Fin 3, x i ^ 2) + a ^ 2 := by linarith [sq_pos_of_pos ha_pos]
    have hinv_le : ((∑ i : Fin 3, x i ^ 2) + a ^ 2)⁻¹ ≤ (a ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos ha_pos) (by linarith)
    have hinv_cube : ((∑ i : Fin 3, x i ^ 2) + a ^ 2)⁻¹ ^ 3 ≤ a ^ (-6 : ℤ) := by
      calc ((∑ i : Fin 3, x i ^ 2) + a ^ 2)⁻¹ ^ 3
          ≤ ((a ^ 2)⁻¹) ^ 3 := pow_le_pow_left₀ (by positivity) hinv_le 3
        _ = a ^ (-6 : ℤ) := by rw [inv_pow, ← pow_mul, show a ^ (-6 : ℤ) = (a ^ 6)⁻¹ by norm_cast]
    have hbd1 : |smoothCoreY ell ε x| ≤
        (ell ^ 2 / 2) * ((∑ i : Fin 3, x i ^ 2) + a ^ 2)⁻¹ := by
      calc |smoothCoreY ell ε x|
          ≤ ell ^ 2 / (2 * ((∑ i : Fin 3, x i ^ 2) + ε ^ 2)) := smoothCoreY_abs_le hell hε x
        _ = (ell ^ 2 / 2) * ((∑ i : Fin 3, x i ^ 2) + ε ^ 2)⁻¹ := by
            rw [div_eq_mul_inv, mul_inv]; ring
        _ ≤ (ell ^ 2 / 2) * ((∑ i : Fin 3, x i ^ 2) + a ^ 2)⁻¹ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ ha_sum_pos hs_ge) (by positivity)
    calc |smoothCoreY ell ε x| ^ 6
        ≤ ((ell ^ 2 / 2) * ((∑ i : Fin 3, x i ^ 2) + a ^ 2)⁻¹) ^ 6 :=
          pow_le_pow_left₀ (abs_nonneg _) hbd1 6
      _ = (ell ^ 2 / 2) ^ 6 * (((∑ i : Fin 3, x i ^ 2) + a ^ 2)⁻¹ ^ 3 *
            ((∑ i : Fin 3, x i ^ 2) + a ^ 2)⁻¹ ^ 3) := by rw [mul_pow]; ring
      _ ≤ (ell ^ 2 / 2) ^ 6 * (a ^ (-6 : ℤ) * ((∑ i : Fin 3, x i ^ 2) + a ^ 2)⁻¹ ^ 3) := by
          gcongr
      _ = (ell ^ 2 / (2 * a)) ^ 6 * ((∑ i : Fin 3, x i ^ 2) + a ^ 2)⁻¹ ^ 3 := by
          rw [show a ^ (-6 : ℤ) = (a ^ 6)⁻¹ by norm_cast]
          field_simp [ha_pos.ne']
  have h_enorm : (fun x : Space => ‖smoothCoreY ell ε x‖ₑ ^ (6 : ℝ)) =
      fun x => ENNReal.ofReal (|smoothCoreY ell ε x| ^ 6) := by
    ext x
    rw [Real.enorm_eq_ofReal_abs, ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.rpow_natCast]
    norm_num
  have hfin : ∫⁻ x : Space, ENNReal.ofReal (|smoothCoreY ell ε x| ^ 6) < ⊤ := by
    simpa [HasFiniteIntegral, Real.enorm_eq_ofReal_abs,
      abs_of_nonneg (show 0 ≤ |smoothCoreY ell ε _| ^ 6 by positivity)] using hint.hasFiniteIntegral
  exact (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := 6) (by norm_num) (by norm_num)
    hmeas).mpr (by
      rw [show (6 : ENNReal).toReal = (6 : ℝ) by norm_num, h_enorm]
      exact hfin)

/-! ## 4. Gleichmäßige `W₂`- und `W₄`-Schranken für `smoothCoreY` -/

private theorem smoothCore_gradSq_eq {ell ε : ℝ} (x : Space) :
    ∑ i : Fin 3, smoothCoreGrad ell ε i x ^ 2 =
      ell ^ 4 * (∑ i : Fin 3, x i ^ 2) /
        (((∑ j : Fin 3, x j ^ 2) + ε ^ 2) ^ 2 *
          ((∑ j : Fin 3, x j ^ 2) + ε ^ 2 + ell ^ 2) ^ 2) := by
  unfold smoothCoreGrad
  simp only [div_pow, mul_pow, ← Finset.sum_div, ← Finset.mul_sum]
  ring

private theorem smoothCore_exp2y_eq {ell ε : ℝ} (hell : 0 < ell) (hε : 0 < ε) (x : Space) :
    Real.exp (2 * smoothCoreY ell ε x) =
      ((∑ i : Fin 3, x i ^ 2) + ε ^ 2) /
        ((∑ i : Fin 3, x i ^ 2) + ε ^ 2 + ell ^ 2) := by
  unfold smoothCoreY
  have hr2 : 0 ≤ ∑ i : Fin 3, x i ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs : 0 < (∑ i : Fin 3, x i ^ 2) + ε ^ 2 := by linarith [sq_pos_of_pos hε]
  have ht : 0 < (∑ i : Fin 3, x i ^ 2) + ε ^ 2 + ell ^ 2 := by linarith [sq_pos_of_pos hell]
  rw [← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
    Real.exp_log (div_pos hs ht)]

private theorem r2_ge_ell_sq_of_not_mem_cubeEll {ell : ℝ} (hell : 0 < ell) {x : Space}
    (hx : x ∉ cubeEll ell) : ell ^ 2 ≤ ∑ i : Fin 3, x i ^ 2 := by
  unfold cubeEll at hx
  simp only [Set.mem_univ_pi, Set.mem_Icc, not_forall, not_and_or, not_le] at hx
  obtain ⟨i, hi⟩ := hx
  have hi2 : ell ^ 2 ≤ x i ^ 2 := by
    rcases hi with hlt | hgt
    · nlinarith
    · nlinarith
  exact hi2.trans (Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _)
    (Finset.mem_univ i))

private theorem smoothCore_gradSq_dom {ell ε : ℝ} (hell : 0 < ell) (hε : 0 < ε) (x : Space) :
    ∑ i : Fin 3, smoothCoreGrad ell ε i x ^ 2 ≤
      (cubeEll ell).indicator (fun z => (∑ i : Fin 3, z i ^ 2)⁻¹) x +
      2 * ell ^ 4 * ((∑ i : Fin 3, x i ^ 2) + ell ^ 2)⁻¹ ^ 3 := by
  rw [smoothCore_gradSq_eq]
  set r2 := ∑ i : Fin 3, x i ^ 2
  set s := r2 + ε ^ 2
  set t := s + ell ^ 2
  have hr2_nn : 0 ≤ r2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs_pos : 0 < s := by dsimp only [s]; linarith [sq_pos_of_pos hε]
  have ht_pos : 0 < t := by dsimp only [t]; linarith [sq_pos_of_pos hell]
  have hr2_le_s : r2 ≤ s := by dsimp only [s]; linarith [sq_nonneg ε]
  have hell2_le_t : ell ^ 2 ≤ t := by dsimp only [t]; linarith
  have h1_nn : 0 ≤ (cubeEll ell).indicator (fun z => (∑ i : Fin 3, z i ^ 2)⁻¹) x :=
    Set.indicator_nonneg (fun z _ => inv_nonneg.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)) x
  have h2_nn : 0 ≤ 2 * ell ^ 4 * (r2 + ell ^ 2)⁻¹ ^ 3 := by positivity
  by_cases hmem : x ∈ cubeEll ell
  · rw [Set.indicator_of_mem hmem]
    by_cases hr0 : r2 = 0
    · simp only [hr0, mul_zero, zero_div]; positivity
    · have hr2_pos : 0 < r2 := lt_of_le_of_ne hr2_nn (Ne.symm hr0)
      have hden : ell ^ 4 * r2 ^ 2 ≤ s ^ 2 * t ^ 2 := by
        have h1 : r2 ^ 2 ≤ s ^ 2 := sq_le_sq' (by linarith) hr2_le_s
        have h2 : ell ^ 4 ≤ t ^ 2 := by
          have := sq_le_sq' (by linarith [sq_pos_of_pos hell]) hell2_le_t; linarith
        nlinarith [sq_nonneg s, sq_nonneg t]
      have hle : ell ^ 4 * r2 / (s ^ 2 * t ^ 2) ≤ r2⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        calc ell ^ 4 * r2 = (ell ^ 4 * r2 ^ 2) * r2⁻¹ := by field_simp [hr2_pos.ne']
          _ ≤ (s ^ 2 * t ^ 2) * r2⁻¹ := mul_le_mul_of_nonneg_right hden (by positivity)
          _ = r2⁻¹ * (s ^ 2 * t ^ 2) := mul_comm _ _
      linarith
  · rw [Set.indicator_of_notMem hmem, zero_add]
    have hr2_ge : ell ^ 2 ≤ r2 := r2_ge_ell_sq_of_not_mem_cubeEll hell hmem
    have ht_le_2s : t ≤ 2 * s := by dsimp only [t, s]; linarith
    have ht_ge : r2 + ell ^ 2 ≤ t := by dsimp only [t, s]; linarith [sq_nonneg ε]
    have hstep1 : ell ^ 4 * r2 / (s ^ 2 * t ^ 2) ≤ ell ^ 4 / (s * t ^ 2) := by
      have : ell ^ 4 * r2 ≤ ell ^ 4 * s := mul_le_mul_of_nonneg_left hr2_le_s (by positivity)
      calc ell ^ 4 * r2 / (s ^ 2 * t ^ 2)
          ≤ ell ^ 4 * s / (s ^ 2 * t ^ 2) := div_le_div_of_nonneg_right this (by positivity)
        _ = ell ^ 4 / (s * t ^ 2) := by field_simp [hs_pos.ne', ht_pos.ne']
    have hstep2 : ell ^ 4 / (s * t ^ 2) ≤ 2 * ell ^ 4 / t ^ 3 := by
      have hden : t ^ 3 ≤ 2 * (s * t ^ 2) := by nlinarith [sq_nonneg t]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hell 4]
    have hstep3 : 2 * ell ^ 4 / t ^ 3 ≤ 2 * ell ^ 4 * (r2 + ell ^ 2)⁻¹ ^ 3 := by
      rw [div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith [sq_pos_of_pos hell]) ht_ge) 3)
        (by positivity)
    exact hstep1.trans (hstep2.trans hstep3)

private theorem smoothCore_quartic_dom {ell ε : ℝ} (hell : 0 < ell) (hε : 0 < ε) (x : Space) :
    Real.exp (2 * smoothCoreY ell ε x) * (∑ i : Fin 3, smoothCoreGrad ell ε i x ^ 2) ^ 2 ≤
      ell ^ (-2 : ℤ) * (cubeEll ell).indicator (fun z => (∑ i : Fin 3, z i ^ 2)⁻¹) x +
      2 * ell ^ 2 * ((∑ i : Fin 3, x i ^ 2) + ell ^ 2)⁻¹ ^ 3 := by
  rw [smoothCore_exp2y_eq hell hε x, smoothCore_gradSq_eq]
  set r2 := ∑ i : Fin 3, x i ^ 2
  set s := r2 + ε ^ 2
  set t := s + ell ^ 2
  have hr2_nn : 0 ≤ r2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs_pos : 0 < s := by dsimp only [s]; linarith [sq_pos_of_pos hε]
  have ht_pos : 0 < t := by dsimp only [t]; linarith [sq_pos_of_pos hell]
  have hr2_le_s : r2 ≤ s := by dsimp only [s]; linarith [sq_nonneg ε]
  have hell2_le_t : ell ^ 2 ≤ t := by dsimp only [t]; linarith
  have heq_lhs : (s / t) * (ell ^ 4 * r2 / (s ^ 2 * t ^ 2)) ^ 2 =
      ell ^ 8 * r2 ^ 2 / (s ^ 3 * t ^ 5) := by
    field_simp [hs_pos.ne', ht_pos.ne']
  rw [heq_lhs]
  have h1_nn : 0 ≤ ell ^ (-2 : ℤ) * (cubeEll ell).indicator (fun z => (∑ i : Fin 3, z i ^ 2)⁻¹) x :=
    mul_nonneg (by positivity) (Set.indicator_nonneg
      (fun z _ => inv_nonneg.mpr (Finset.sum_nonneg fun _ _ => sq_nonneg _)) x)
  have h2_nn : 0 ≤ 2 * ell ^ 2 * (r2 + ell ^ 2)⁻¹ ^ 3 := by positivity
  by_cases hmem : x ∈ cubeEll ell
  · rw [Set.indicator_of_mem hmem]
    by_cases hr0 : r2 = 0
    · simp only [hr0, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div]
      positivity
    · have hr2_pos : 0 < r2 := lt_of_le_of_ne hr2_nn (Ne.symm hr0)
      have hs3 : r2 ^ 3 ≤ s ^ 3 := pow_le_pow_left₀ hr2_nn hr2_le_s 3
      have ht5 : ell ^ 10 ≤ t ^ 5 := by
        calc ell ^ 10 = (ell ^ 2) ^ 5 := by ring
          _ ≤ t ^ 5 := pow_le_pow_left₀ (by positivity) hell2_le_t 5
      have hden : r2 ^ 3 * ell ^ 10 ≤ s ^ 3 * t ^ 5 :=
        mul_le_mul hs3 ht5 (by positivity) (by positivity)
      have hle : ell ^ 8 * r2 ^ 2 / (s ^ 3 * t ^ 5) ≤ ell ^ (-2 : ℤ) * r2⁻¹ := by
        rw [div_le_iff₀ (by positivity)]
        have hl : ell ^ 8 * r2 ^ 2 = (ell ^ (-2 : ℤ) * r2⁻¹) * (r2 ^ 3 * ell ^ 10) := by
          rw [show ell ^ (-2 : ℤ) = (ell ^ 2)⁻¹ by norm_cast]
          field_simp [hell.ne', hr2_pos.ne']
        rw [hl]
        exact mul_le_mul_of_nonneg_left hden (by positivity)
      linarith
  · rw [Set.indicator_of_notMem hmem, mul_zero, zero_add]
    have hr2_ge : ell ^ 2 ≤ r2 := r2_ge_ell_sq_of_not_mem_cubeEll hell hmem
    have ht_le_2s : t ≤ 2 * s := by dsimp only [t, s]; linarith
    have ht_ge : r2 + ell ^ 2 ≤ t := by dsimp only [t, s]; linarith [sq_nonneg ε]
    have hstep1 : ell ^ 8 * r2 ^ 2 / (s ^ 3 * t ^ 5) ≤ ell ^ 8 / (s * t ^ 5) := by
      have : ell ^ 8 * r2 ^ 2 ≤ ell ^ 8 * s ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr2_nn hr2_le_s 2) (by positivity)
      calc ell ^ 8 * r2 ^ 2 / (s ^ 3 * t ^ 5)
          ≤ ell ^ 8 * s ^ 2 / (s ^ 3 * t ^ 5) := div_le_div_of_nonneg_right this (by positivity)
        _ = ell ^ 8 / (s * t ^ 5) := by field_simp [hs_pos.ne', ht_pos.ne']
    have hstep2 : ell ^ 8 / (s * t ^ 5) ≤ 2 * ell ^ 8 / t ^ 6 := by
      have hden : t ^ 6 ≤ 2 * (s * t ^ 5) := by nlinarith [pow_nonneg ht_pos.le 5]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos hell 8]
    have hstep3 : 2 * ell ^ 8 / t ^ 6 ≤ 2 * ell ^ 2 / t ^ 3 := by
      have ht3 : ell ^ 6 ≤ t ^ 3 := by
        calc ell ^ 6 = (ell ^ 2) ^ 3 := by ring
          _ ≤ t ^ 3 := pow_le_pow_left₀ (by positivity) hell2_le_t 3
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 2 * ell ^ 8 * t ^ 3 = (2 * ell ^ 2 * t ^ 3) * ell ^ 6 := by ring
        _ ≤ (2 * ell ^ 2 * t ^ 3) * t ^ 3 := mul_le_mul_of_nonneg_left ht3 (by positivity)
        _ = 2 * ell ^ 2 * t ^ 6 := by ring
    have hstep4 : 2 * ell ^ 2 / t ^ 3 ≤ 2 * ell ^ 2 * (r2 + ell ^ 2)⁻¹ ^ 3 := by
      rw [div_eq_mul_inv, ← inv_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by linarith [sq_pos_of_pos hell]) ht_ge) 3)
        (by positivity)
    exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

theorem smoothCore_gradSq_integrable {ell ε : ℝ} (hell : 0 < ell) (hε : 0 < ε) :
    Integrable (fun x : Space => ∑ i : Fin 3, smoothCoreGrad ell ε i x ^ 2) volume := by
  have hdom : Integrable (fun x : Space =>
      (cubeEll ell).indicator (fun z => (∑ i : Fin 3, z i ^ 2)⁻¹) x +
      2 * ell ^ 4 * ((∑ i : Fin 3, x i ^ 2) + ell ^ 2)⁻¹ ^ 3) volume :=
    ((integrable_inv_r2_cubeEll hell).integrable_indicator (measurableSet_cubeEll ell)).add
      ((integrable_inv_cube_shift hell).const_mul _)
  have hcont : Continuous (fun x : Space => ∑ i : Fin 3, smoothCoreGrad ell ε i x ^ 2) := by
    refine continuous_finsetSum _ fun i _ => ?_
    have hpi : Continuous (smoothCoreGrad ell ε i) := by
      have h := partial_cont (smoothCoreY_contDiff hell hε) i
      exact h.congr fun x => smoothCoreY_partialD_eq hell hε i x
    exact hpi.pow 2
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  exact smoothCore_gradSq_dom hell hε x

theorem smoothCore_gradSq_integral_le {ell ε : ℝ} (hell : 0 < ell) (hε : 0 < ε) :
    ∫ x : Space, (∑ i : Fin 3, smoothCoreGrad ell ε i x ^ 2) ≤
      (72 + 2 * Real.pi ^ 3) * ell := by
  have h1 := (integrable_inv_r2_cubeEll hell).integrable_indicator (measurableSet_cubeEll ell)
  have h2 := (integrable_inv_cube_shift hell).const_mul (2 * ell ^ 4)
  have hle := integral_mono (smoothCore_gradSq_integrable hell hε) (h1.add h2)
    (smoothCore_gradSq_dom hell hε)
  change ∫ x : Space, (∑ i : Fin 3, smoothCoreGrad ell ε i x ^ 2) ≤
    ∫ x : Space, (cubeEll ell).indicator (fun z => (∑ i : Fin 3, z i ^ 2)⁻¹) x +
      2 * ell ^ 4 * ((∑ i : Fin 3, x i ^ 2) + ell ^ 2)⁻¹ ^ 3 at hle
  rw [integral_add h1 h2, integral_indicator (measurableSet_cubeEll ell),
    integral_const_mul] at hle
  have hb1 := integral_inv_r2_cubeEll_le hell
  have hb2 : 2 * ell ^ 4 * ∫ x : Space, ((∑ i : Fin 3, x i ^ 2) + ell ^ 2)⁻¹ ^ 3 ≤
      2 * Real.pi ^ 3 * ell := by
    have h := mul_le_mul_of_nonneg_left (integral_inv_cube_shift_le hell) (by positivity : (0 : ℝ) ≤ 2 * ell ^ 4)
    have hr : 2 * ell ^ 4 * (Real.pi ^ 3 / ell ^ 3) = 2 * Real.pi ^ 3 * ell := by
      field_simp [hell.ne']
    linarith
  linarith

theorem smoothCore_quartic_integrable {ell ε : ℝ} (hell : 0 < ell) (hε : 0 < ε) :
    Integrable (fun x : Space =>
      Real.exp (2 * smoothCoreY ell ε x) * (∑ i : Fin 3, smoothCoreGrad ell ε i x ^ 2) ^ 2) volume := by
  have hdom : Integrable (fun x : Space =>
      ell ^ (-2 : ℤ) * (cubeEll ell).indicator (fun z => (∑ i : Fin 3, z i ^ 2)⁻¹) x +
      2 * ell ^ 2 * ((∑ i : Fin 3, x i ^ 2) + ell ^ 2)⁻¹ ^ 3) volume :=
    (((integrable_inv_r2_cubeEll hell).integrable_indicator (measurableSet_cubeEll ell)).const_mul _).add
      ((integrable_inv_cube_shift hell).const_mul _)
  have hcont_g : Continuous (fun x : Space => ∑ i : Fin 3, smoothCoreGrad ell ε i x ^ 2) := by
    refine continuous_finsetSum _ fun i _ => ?_
    exact ((partial_cont (smoothCoreY_contDiff hell hε) i).congr fun x =>
      smoothCoreY_partialD_eq hell hε i x).pow 2
  have hcont : Continuous (fun x : Space =>
      Real.exp (2 * smoothCoreY ell ε x) * (∑ i : Fin 3, smoothCoreGrad ell ε i x ^ 2) ^ 2) :=
    (Real.continuous_exp.comp (continuous_const.mul (smoothCoreY_contDiff hell hε).continuous)).mul
      (hcont_g.pow 2)
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
  exact smoothCore_quartic_dom hell hε x

theorem smoothCore_quartic_integral_le {ell ε : ℝ} (hell : 0 < ell) (hε : 0 < ε) :
    ∫ x : Space,
      Real.exp (2 * smoothCoreY ell ε x) * (∑ i : Fin 3, smoothCoreGrad ell ε i x ^ 2) ^ 2 ≤
      (72 + 2 * Real.pi ^ 3) / ell := by
  have h1 := ((integrable_inv_r2_cubeEll hell).integrable_indicator (measurableSet_cubeEll ell)).const_mul
    (ell ^ (-2 : ℤ))
  have h2 := (integrable_inv_cube_shift hell).const_mul (2 * ell ^ 2)
  have hle := integral_mono (smoothCore_quartic_integrable hell hε) (h1.add h2)
    (smoothCore_quartic_dom hell hε)
  change ∫ x : Space,
      Real.exp (2 * smoothCoreY ell ε x) * (∑ i : Fin 3, smoothCoreGrad ell ε i x ^ 2) ^ 2 ≤
    ∫ x : Space,
      ell ^ (-2 : ℤ) * (cubeEll ell).indicator (fun z => (∑ i : Fin 3, z i ^ 2)⁻¹) x +
      2 * ell ^ 2 * ((∑ i : Fin 3, x i ^ 2) + ell ^ 2)⁻¹ ^ 3 at hle
  rw [integral_add h1 h2, integral_const_mul, integral_indicator (measurableSet_cubeEll ell),
    integral_const_mul] at hle
  have hb1 : ell ^ (-2 : ℤ) * ∫ x in cubeEll ell, (∑ i : Fin 3, x i ^ 2)⁻¹ ≤ 72 / ell := by
    have h := mul_le_mul_of_nonneg_left (integral_inv_r2_cubeEll_le hell) (by positivity : (0 : ℝ) ≤ ell ^ (-2 : ℤ))
    have hr : ell ^ (-2 : ℤ) * (72 * ell) = 72 / ell := by
      rw [show ell ^ (-2 : ℤ) = (ell ^ 2)⁻¹ by norm_cast]; field_simp [hell.ne']
    linarith
  have hb2 : 2 * ell ^ 2 * ∫ x : Space, ((∑ i : Fin 3, x i ^ 2) + ell ^ 2)⁻¹ ^ 3 ≤
      2 * Real.pi ^ 3 / ell := by
    have h := mul_le_mul_of_nonneg_left (integral_inv_cube_shift_le hell) (by positivity : (0 : ℝ) ≤ 2 * ell ^ 2)
    have hr : 2 * ell ^ 2 * (Real.pi ^ 3 / ell ^ 3) = 2 * Real.pi ^ 3 / ell := by
      field_simp [hell.ne']
    linarith
  have hrhs : 72 / ell + 2 * Real.pi ^ 3 / ell = (72 + 2 * Real.pi ^ 3) / ell := by ring
  linarith

theorem smoothCoreGrad_memLp2 {ell ε : ℝ} (hell : 0 < ell) (hε : 0 < ε) (i : Fin 3) :
    MemLp (smoothCoreGrad ell ε i) 2 volume := by
  have hcont : Continuous (smoothCoreGrad ell ε i) :=
    (partial_cont (smoothCoreY_contDiff hell hε) i).congr fun x =>
      smoothCoreY_partialD_eq hell hε i x
  have hint_sq : Integrable (fun x : Space => smoothCoreGrad ell ε i x ^ 2) volume :=
    (smoothCore_gradSq_integrable hell hε).mono' (hcont.aestronglyMeasurable.pow 2)
      (Eventually.of_forall fun x => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact Finset.single_le_sum (f := fun j => smoothCoreGrad ell ε j x ^ 2)
          (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  have h_enorm : (fun x : Space => ‖smoothCoreGrad ell ε i x‖ₑ ^ (2 : ℝ)) =
      fun x => ENNReal.ofReal (smoothCoreGrad ell ε i x ^ 2) := by
    ext x
    rw [Real.enorm_eq_ofReal_abs, ← sq_abs (smoothCoreGrad ell ε i x),
      ENNReal.ofReal_pow (abs_nonneg _), ← ENNReal.rpow_natCast]
    norm_num
  have hfin : ∫⁻ x : Space, ENNReal.ofReal (smoothCoreGrad ell ε i x ^ 2) < ⊤ := by
    have heq : (fun x : Space => ENNReal.ofReal (smoothCoreGrad ell ε i x ^ 2)) =
        fun x => ‖smoothCoreGrad ell ε i x ^ 2‖ₑ := by
      ext x; exact (Real.enorm_eq_ofReal (sq_nonneg _)).symm
    rw [heq]; exact hint_sq.hasFiniteIntegral
  exact (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (p := 2) (by norm_num) (by norm_num)
    hcont.aestronglyMeasurable).mpr (by
      rw [show (2 : ENNReal).toReal = (2 : ℝ) by norm_num, h_enorm]
      exact hfin)

def smoothCoreSeg (p : Parameters) {ε : ℝ} (hε : 0 < ε) : SegmentProfile where
  y := smoothCoreY p.ell ε
  grad := smoothCoreGrad p.ell ε
  yL6 := smoothCoreY_memLp6 p.ellPos hε
  gradL2 i := smoothCoreGrad_memLp2 p.ellPos hε i
  weak := smoothCoreY_weak p.ellPos hε

/-- Gleichmäßige Feldschranke für die glatte radiale Kernfamilie `smoothCoreSeg`:
    `W₂(y_ε) + W₄(y_ε) ≤ (72 + 2π³) ℓ / (4π G)` für alle `ε > 0`. -/
theorem smoothCoreSeg_W2_add_W4_le (p : Parameters) {ε : ℝ} (hε : 0 < ε) :
    W2 p (smoothCoreSeg p hε) + W4 p (smoothCoreSeg p hε) ≤
      (72 + 2 * Real.pi ^ 3) * p.ell / (4 * Real.pi * p.G) := by
  have hG := p.GPos; have hell := p.ellPos; have hpi := Real.pi_pos
  have hW2 : W2 p (smoothCoreSeg p hε) ≤ (72 + 2 * Real.pi ^ 3) * p.ell / (8 * Real.pi * p.G) := by
    unfold W2 fieldGradientSq smoothCoreSeg
    exact div_le_div_of_nonneg_right (smoothCore_gradSq_integral_le hell hε) (by positivity)
  have hW4 : W4 p (smoothCoreSeg p hε) ≤ (72 + 2 * Real.pi ^ 3) * p.ell / (8 * Real.pi * p.G) := by
    unfold W4 fieldGradientSq smoothCoreSeg
    have hmul := mul_le_mul_of_nonneg_left (smoothCore_quartic_integral_le hell hε)
      (by positivity : 0 ≤ p.ell ^ 2 / (8 * Real.pi * p.G))
    have hr : p.ell ^ 2 / (8 * Real.pi * p.G) * ((72 + 2 * Real.pi ^ 3) / p.ell) =
        (72 + 2 * Real.pi ^ 3) * p.ell / (8 * Real.pi * p.G) := by
      field_simp [hell.ne', hpi.ne', hG.ne']
    linarith
  calc W2 p (smoothCoreSeg p hε) + W4 p (smoothCoreSeg p hε)
      ≤ (72 + 2 * Real.pi ^ 3) * p.ell / (8 * Real.pi * p.G) +
        (72 + 2 * Real.pi ^ 3) * p.ell / (8 * Real.pi * p.G) := add_le_add hW2 hW4
    _ = (72 + 2 * Real.pi ^ 3) * p.ell / (4 * Real.pi * p.G) := by ring

/-! ## 5. Skalierte Materiebeule und unbedingte gleichmäßige obere Schranke für `quarticInfimum` -/

/-- Glatte 1D-Bump-Funktion mit Träger in `(-1, 1)` und Wert `1` auf `[-1/2, 1/2]`. -/
private def bump1D : ContDiffBump (0 : ℝ) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private def recoveryPhi (x : Space) : ℝ :=
  ∏ i : Fin 3, bump1D (x i)

private theorem recoveryPhi_contDiff : ContDiff ℝ ∞ recoveryPhi := by
  have heq : recoveryPhi = fun x : Space => bump1D (x 0) * bump1D (x 1) * bump1D (x 2) := by
    ext x; unfold recoveryPhi; rw [Fin.prod_univ_three]
  rw [heq]
  exact ((bump1D.contDiff.comp (contDiff_apply ℝ ℝ 0)).mul
    (bump1D.contDiff.comp (contDiff_apply ℝ ℝ 1))).mul
    (bump1D.contDiff.comp (contDiff_apply ℝ ℝ 2))

private theorem recoveryPhi_support_subset_cube :
    Function.support recoveryPhi ⊆ cubeEll 1 := by
  intro x hx
  simp only [Function.mem_support, recoveryPhi, Finset.prod_ne_zero_iff] at hx
  intro i _
  have hi : x i ∈ Function.support bump1D := hx i (Finset.mem_univ i)
  rw [bump1D.support_eq] at hi
  simp only [Metric.mem_ball, Real.dist_eq, sub_zero, bump1D] at hi
  exact abs_le.mp hi.le

private theorem recoveryPhi_hasCompactSupport : HasCompactSupport recoveryPhi := by
  refine HasCompactSupport.of_support_subset_isCompact ?_ recoveryPhi_support_subset_cube
  exact isCompact_univ_pi fun _ => isCompact_Icc

private theorem hasCompactSupport_sq {f : Space → ℝ} (hf : HasCompactSupport f) :
    HasCompactSupport (fun x => f x ^ 2) :=
  HasCompactSupport.of_support_subset_isCompact hf.isCompact fun x hx =>
    subset_tsupport f fun h0 => by simp [h0] at hx

private theorem recoveryPhi_normSq_pos : 0 < ∫ x : Space, recoveryPhi x ^ 2 := by
  have hint : Integrable (fun x : Space => recoveryPhi x ^ 2) volume :=
    (recoveryPhi_contDiff.continuous.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_sq recoveryPhi_hasCompactSupport)
  have hge : ∀ x : Space, (Set.univ.pi fun _ : Fin 3 => Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator
      (fun _ => (1 : ℝ)) x ≤ recoveryPhi x ^ 2 := by
    intro x
    by_cases hx : x ∈ Set.univ.pi fun _ : Fin 3 => Set.Icc (-(1 / 2 : ℝ)) (1 / 2)
    · rw [Set.indicator_of_mem hx]
      have h1 : recoveryPhi x = 1 := by
        unfold recoveryPhi
        refine Finset.prod_eq_one fun i _ => bump1D.one_of_mem_closedBall ?_
        have hi := hx i (Set.mem_univ i)
        simp only [Metric.mem_closedBall, Real.dist_eq, sub_zero, bump1D]
        exact abs_le.mpr hi
      rw [h1]; norm_num
    · rw [Set.indicator_of_notMem hx]; exact sq_nonneg _
  have hset_meas : MeasurableSet (Set.univ.pi fun _ : Fin 3 => Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :=
    MeasurableSet.univ_pi fun _ => measurableSet_Icc
  have hvol_eq : volume (Set.univ.pi fun _ : Fin 3 => Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) = 1 := by
    rw [show (volume : Measure Space) = Measure.pi (fun _ : Fin 3 => (volume : Measure ℝ)) from rfl,
      Measure.pi_pi]
    simp [Real.volume_Icc]; norm_num
  have hlow_int : Integrable ((Set.univ.pi fun _ : Fin 3 => Set.Icc (-(1 / 2 : ℝ)) (1 / 2)).indicator
      (fun _ => (1 : ℝ))) volume :=
    (integrableOn_const (C := (1 : ℝ)) (by rw [hvol_eq]; exact ENNReal.one_ne_top)).integrable_indicator
      hset_meas
  have hmono := integral_mono hlow_int hint hge
  rw [integral_indicator hset_meas, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real_def, hvol_eq, ENNReal.toReal_one] at hmono
  linarith

private theorem recoveryPhi_scaled_partialD {ε : ℝ} (_hε : 0 < ε) (i : Fin 3) (x : Space) :
    partialD (fun z : Space => recoveryPhi (ε⁻¹ • z)) i x =
      ε⁻¹ * partialD recoveryPhi i (ε⁻¹ • x) := by
  unfold partialD
  have hf1 : HasFDerivAt recoveryPhi (fderiv ℝ recoveryPhi (ε⁻¹ • x)) (ε⁻¹ • x) :=
    (recoveryPhi_contDiff.differentiable (by simp) _).hasFDerivAt
  have hf2 : HasFDerivAt (fun z : Space => ε⁻¹ • z) (ε⁻¹ • ContinuousLinearMap.id ℝ Space) x :=
    (ContinuousLinearMap.id ℝ Space).hasFDerivAt.const_smul ε⁻¹
  have hcomp := hf1.comp x hf2
  change (fderiv ℝ (recoveryPhi ∘ fun z : Space => ε⁻¹ • z) x) (Pi.single i 1) = _
  rw [hcomp.fderiv]
  simp [smul_eq_mul]

private theorem recoveryMatter_support_subset {ε : ℝ} (hε : 0 < ε) :
    Function.support (fun x : Space => recoveryPhi (ε⁻¹ • x)) ⊆ cubeEll ε := by
  intro x hx
  have hmem := recoveryPhi_support_subset_cube hx
  intro i _
  have hi := hmem i (Set.mem_univ i)
  simp only [Pi.smul_apply, smul_eq_mul, Set.mem_Icc] at hi ⊢
  constructor
  · have := mul_le_mul_of_nonneg_left hi.1 hε.le
    rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at this; linarith
  · have := mul_le_mul_of_nonneg_left hi.2 hε.le
    rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul] at this; linarith

private theorem smoothCore_bounds_on_cubeEll {ell ε : ℝ} (hell : 0 < ell) (hε : 0 < ε)
    (hε_le : ε ≤ ell) {x : Space} (hx : x ∈ cubeEll ε) :
    ell ^ 4 / (16 * ε ^ 4) ≤ Real.exp (-4 * smoothCoreY ell ε x) ∧
    Real.exp (-2 * smoothCoreY ell ε x) ≤ 5 * ell ^ 2 / ε ^ 2 := by
  set r2 := ∑ i : Fin 3, x i ^ 2
  set s := r2 + ε ^ 2
  set t := s + ell ^ 2
  have hr2_nn : 0 ≤ r2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hr2_le : r2 ≤ 3 * ε ^ 2 := by
    have hcoord : ∀ i : Fin 3, x i ^ 2 ≤ ε ^ 2 := fun i => by
      have hi := hx i (Set.mem_univ i)
      nlinarith [hi.1, hi.2]
    calc r2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := Fin.sum_univ_three _
      _ ≤ ε ^ 2 + ε ^ 2 + ε ^ 2 := by linarith [hcoord 0, hcoord 1, hcoord 2]
      _ = 3 * ε ^ 2 := by ring
  have hs_lo : ε ^ 2 ≤ s := by dsimp only [s]; linarith
  have hs_hi : s ≤ 4 * ε ^ 2 := by dsimp only [s]; linarith
  have hs_pos : 0 < s := by linarith [sq_pos_of_pos hε]
  have ht_lo : ell ^ 2 ≤ t := by dsimp only [t]; linarith
  have ht_hi : t ≤ 5 * ell ^ 2 := by
    dsimp only [t]; nlinarith [sq_le_sq' (by linarith) hε_le]
  have ht_pos : 0 < t := by linarith [sq_pos_of_pos hell]
  have hexp2 : Real.exp (2 * smoothCoreY ell ε x) = s / t := smoothCore_exp2y_eq hell hε x
  have hexpm2 : Real.exp (-2 * smoothCoreY ell ε x) = t / s := by
    rw [show -2 * smoothCoreY ell ε x = -(2 * smoothCoreY ell ε x) by ring,
      Real.exp_neg, hexp2, inv_div]
  have hexpm4 : Real.exp (-4 * smoothCoreY ell ε x) = (t / s) ^ 2 := by
    rw [show -4 * smoothCoreY ell ε x = 2 * (-2 * smoothCoreY ell ε x) by ring,
      show (2 : ℝ) * (-2 * smoothCoreY ell ε x) = ((2 : ℕ) : ℝ) * (-2 * smoothCoreY ell ε x) by norm_num,
      Real.exp_nat_mul, hexpm2]
  constructor
  · rw [hexpm4]
    have hbase : ell ^ 2 / (4 * ε ^ 2) ≤ t / s :=
      div_le_div₀ (by positivity) ht_lo hs_pos hs_hi
    calc ell ^ 4 / (16 * ε ^ 4) = (ell ^ 2 / (4 * ε ^ 2)) ^ 2 := by ring
      _ ≤ (t / s) ^ 2 := pow_le_pow_left₀ (by positivity) hbase 2
  · rw [hexpm2]
    exact div_le_div₀ (by positivity) ht_hi (sq_pos_of_pos hε) hs_lo

private theorem integral_comp_smul_inv_space {f : Space → ℝ} {ε : ℝ} (hε : 0 < ε) :
    ∫ x : Space, f (ε⁻¹ • x) = ε ^ 3 * ∫ x : Space, f x := by
  have h := Measure.integral_comp_smul (volume : Measure Space) f ε⁻¹
  have hdim : Module.finrank ℝ Space = 3 := by simp
  rw [hdim, inv_pow, inv_inv, abs_of_pos (pow_pos hε 3), smul_eq_mul] at h
  exact h

/-- Unbedingte gleichmäßige obere Schranke an das quartische Infimum für **alle** Ladungen `Q > 0`:
    `quarticInfimum p Q ≤ (72 + 2π³) ℓ / (4π G)`. -/
theorem quarticInfimum_uniform_upper (p : Parameters) {Q : ℝ} (hQ : 0 < Q) :
    quarticInfimum p Q ≤ (72 + 2 * Real.pi ^ 3) * p.ell / (4 * Real.pi * p.G) := by
  have hpot_nn : ∀ u, 0 ≤ u → 0 ≤ potential p u := fun u hu =>
    (concrete_potential_lower p u hu).trans' (mul_nonneg (sq_nonneg _) hu)
  have hpot_zero : potential p 0 = 0 := by
    unfold potential SSZPaper.saturatingPotential; simp
  have hpot_cont : Continuous (fun u : ℝ => potential p (max 0 u)) := by
    unfold potential SSZPaper.saturatingPotential
    refine (continuous_const.mul (continuous_const.max continuous_id)).add ?_
    refine continuous_const.mul (Continuous.log ?_ ?_)
    · exact continuous_const.add (continuous_const.mul (continuous_const.max continuous_id))
    · intro u
      have h1 : 0 ≤ max 0 u := le_max_left _ _
      have h2 : 0 ≤ p.b * max 0 u := mul_nonneg p.bPos.le h1
      linarith
  let I0 : ℝ := ∫ x : Space, recoveryPhi x ^ 2
  let G0 : ℝ := ∫ x : Space, ∑ i : Fin 3, partialD recoveryPhi i x ^ 2
  have hI0_pos : 0 < I0 := recoveryPhi_normSq_pos
  have hG0_nn : 0 ≤ G0 := integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  let Cmat : ℝ := 4 * Q ^ 2 / (p.ell ^ 4 * I0) + G0 + 5 * p.ell ^ 2 * p.m ^ 2 * I0
  have hCmat_pos : 0 < Cmat := by
    have := p.ellPos; have := p.mPos; positivity
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let ε : ℝ := min p.ell (δ / Cmat)
  have hε_pos : 0 < ε := lt_min p.ellPos (div_pos hδ hCmat_pos)
  have hε_le_ell : ε ≤ p.ell := min_le_left _ _
  have hε_Cmat : Cmat * ε ≤ δ := by
    calc Cmat * ε ≤ Cmat * (δ / Cmat) := mul_le_mul_of_nonneg_left (min_le_right _ _) hCmat_pos.le
      _ = δ := by field_simp [hCmat_pos.ne']
  -- Glattes reelles Materieprofil `φ_ε(x) = recoveryPhi (ε⁻¹ • x)`
  let φε : Space → ℝ := fun x => recoveryPhi (ε⁻¹ • x)
  have hφε_smooth : ContDiff ℝ ∞ φε :=
    recoveryPhi_contDiff.comp (contDiff_const_smul ε⁻¹)
  have hφε_cs : HasCompactSupport φε :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun _ => isCompact_Icc) (recoveryMatter_support_subset hε_pos)
  let rprof : RealProfile := smoothRealProfile φε hφε_smooth hφε_cs
  let zprof : RealProfile := smoothRealProfile 0 contDiff_const (HasCompactSupport.zero)
  let f : MatterProfile := ⟨rprof, zprof⟩
  let y : SegmentProfile := smoothCoreSeg p hε_pos
  -- Exakte Vereinfachung von `density f` und `matterGradientSq f`
  have hd_eq : ∀ x : Space, density f x = φε x ^ 2 := fun x => by
    simp [f, rprof, zprof, density, smoothRealProfile]
  have hz_grad : ∀ i : Fin 3, ∀ x : Space, partialD (0 : Space → ℝ) i x = 0 := fun i x => by
    unfold partialD; simp
  have hmg_eq : ∀ x : Space, matterGradientSq f x = ∑ i : Fin 3, partialD φε i x ^ 2 := fun x => by
    simp [f, rprof, zprof, matterGradientSq, smoothRealProfile, hz_grad]
  -- Skalierte Integrale `normSq f = ε³ I₀` und `matterT f = ε G₀`
  have hnorm_eq : normSq f = ε ^ 3 * I0 := by
    unfold normSq; simp_rw [hd_eq]
    exact integral_comp_smul_inv_space (f := fun z => recoveryPhi z ^ 2) hε_pos
  have hnorm_pos : 0 < normSq f := by rw [hnorm_eq]; positivity
  have hT_eq : matterT f = ε * G0 := by
    unfold matterT
    have hfun : (fun x : Space => matterGradientSq f x) =
        fun x => ε⁻¹ ^ 2 * ∑ i : Fin 3, partialD recoveryPhi i (ε⁻¹ • x) ^ 2 := by
      ext x
      rw [hmg_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [show φε = fun z => recoveryPhi (ε⁻¹ • z) from rfl,
        recoveryPhi_scaled_partialD hε_pos i x, mul_pow]
    rw [hfun, integral_const_mul,
      integral_comp_smul_inv_space (f := fun z => ∑ i : Fin 3, partialD recoveryPhi i z ^ 2) hε_pos]
    change ε⁻¹ ^ 2 * (ε ^ 3 * G0) = ε * G0
    field_simp [hε_pos.ne']
  -- Zulässigkeit der Daten `(f, y)`
  have hdens_cont : Continuous (density f) := by
    have : density f = fun x => φε x ^ 2 := funext hd_eq
    rw [this]; exact hφε_smooth.continuous.pow 2
  have hpot_d_cont : Continuous (fun x => potential p (density f x)) := by
    have : (fun x => potential p (density f x)) = fun x => potential p (max 0 (density f x)) := by
      ext x; rw [max_eq_right (density_nonnegative f x)]
    rw [this]; exact hpot_cont.comp hdens_cont
  have hdens_int : Integrable (density f) volume := by
    have : density f = fun x => φε x ^ 2 := funext hd_eq
    rw [this]
    exact (hφε_smooth.continuous.pow 2).integrable_of_hasCompactSupport
      (hasCompactSupport_sq hφε_cs)
  have hmg_int : Integrable (matterGradientSq f) volume := by
    have : matterGradientSq f = fun x => ∑ i : Fin 3, partialD φε i x ^ 2 := funext hmg_eq
    rw [this]
    exact integrable_finsetSum _ fun i _ =>
      ((partial_cont hφε_smooth i).pow 2).integrable_of_hasCompactSupport
        (hasCompactSupport_sq (partial_hasCompactSupport hφε_cs i))
  have hV_flat_int : Integrable (fun x => potential p (density f x)) volume := by
    refine (hdens_int.const_mul (p.m ^ 2)).mono' hpot_d_cont.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (hpot_nn _ (density_nonnegative f x))]
    exact concrete_potential_upper p _ (density_nonnegative f x)
  have hJ_int : Integrable (fun x => Real.exp (-4 * y.y x) * density f x) volume := by
    have hcont : Continuous (fun x => Real.exp (-4 * y.y x) * density f x) :=
      (Real.continuous_exp.comp (continuous_const.mul (smoothCoreY_contDiff p.ellPos hε_pos).continuous)).mul
        hdens_cont
    have hcs_d : HasCompactSupport (density f) := by
      have : density f = fun x => φε x ^ 2 := funext hd_eq
      rw [this]; exact hasCompactSupport_sq hφε_cs
    exact hcont.integrable_of_hasCompactSupport hcs_d.mul_left
  have hV_int : Integrable (fun x => Real.exp (-2 * y.y x) * potential p (density f x)) volume := by
    refine ((hdens_int.const_mul (5 * p.ell ^ 2 / ε ^ 2 * p.m ^ 2))).mono' ?_
      (Eventually.of_forall fun x => ?_)
    · exact ((Real.continuous_exp.comp (continuous_const.mul
        (smoothCoreY_contDiff p.ellPos hε_pos).continuous)).mul hpot_d_cont).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _)
        (hpot_nn _ (density_nonnegative f x)))]
      by_cases hx : x ∈ cubeEll ε
      · have hbd := (smoothCore_bounds_on_cubeEll p.ellPos hε_pos hε_le_ell hx).2
        have hpu := concrete_potential_upper p _ (density_nonnegative f x)
        calc Real.exp (-2 * y.y x) * potential p (density f x)
            ≤ (5 * p.ell ^ 2 / ε ^ 2) * (p.m ^ 2 * density f x) :=
              mul_le_mul hbd hpu (hpot_nn _ (density_nonnegative f x)) (by positivity)
          _ = 5 * p.ell ^ 2 / ε ^ 2 * p.m ^ 2 * density f x := by ring
      · have h0 : φε x = 0 := by
          by_contra hne; exact hx (recoveryMatter_support_subset hε_pos hne)
        have hd0 : density f x = 0 := by rw [hd_eq, h0]; norm_num
        rw [hd0, hpot_zero]; simp
  -- Schranken für `J₄` und `V`
  have hJ_lo : p.ell ^ 4 * I0 / (16 * ε) ≤ weightedNorm f y := by
    unfold weightedNorm
    have hle := integral_mono (hdens_int.const_mul (p.ell ^ 4 / (16 * ε ^ 4))) hJ_int fun x => by
      by_cases hx : x ∈ cubeEll ε
      · have hbd := (smoothCore_bounds_on_cubeEll p.ellPos hε_pos hε_le_ell hx).1
        exact mul_le_mul_of_nonneg_right hbd (density_nonnegative f x)
      · have h0 : φε x = 0 := by
          by_contra hne; exact hx (recoveryMatter_support_subset hε_pos hne)
        have hd0 : density f x = 0 := by rw [hd_eq, h0]; norm_num
        simp [hd0]
    rw [integral_const_mul] at hle
    have heq_l : p.ell ^ 4 / (16 * ε ^ 4) * normSq f = p.ell ^ 4 * I0 / (16 * ε) := by
      rw [hnorm_eq]; field_simp [hε_pos.ne']
    change p.ell ^ 4 / (16 * ε ^ 4) * normSq f ≤ _ at hle
    linarith
  have hJ_pos : 0 < weightedNorm f y := lt_of_lt_of_le (by have := p.ellPos; positivity) hJ_lo
  have hV_hi : weightedV p f y ≤ 5 * p.ell ^ 2 * p.m ^ 2 * I0 * ε := by
    unfold weightedV
    have hle := integral_mono hV_int (hdens_int.const_mul (5 * p.ell ^ 2 / ε ^ 2 * p.m ^ 2)) fun x => by
      by_cases hx : x ∈ cubeEll ε
      · have hbd := (smoothCore_bounds_on_cubeEll p.ellPos hε_pos hε_le_ell hx).2
        have hpu := concrete_potential_upper p _ (density_nonnegative f x)
        calc Real.exp (-2 * y.y x) * potential p (density f x)
            ≤ (5 * p.ell ^ 2 / ε ^ 2) * (p.m ^ 2 * density f x) :=
              mul_le_mul hbd hpu (hpot_nn _ (density_nonnegative f x)) (by positivity)
          _ = 5 * p.ell ^ 2 / ε ^ 2 * p.m ^ 2 * density f x := by ring
      · have h0 : φε x = 0 := by
          by_contra hne; exact hx (recoveryMatter_support_subset hε_pos hne)
        have hd0 : density f x = 0 := by rw [hd_eq, h0]; norm_num
        rw [hd0, hpot_zero]; simp
    rw [integral_const_mul] at hle
    have heq_r : 5 * p.ell ^ 2 / ε ^ 2 * p.m ^ 2 * normSq f = 5 * p.ell ^ 2 * p.m ^ 2 * I0 * ε := by
      rw [hnorm_eq]; field_simp [hε_pos.ne']
    change _ ≤ 5 * p.ell ^ 2 / ε ^ 2 * p.m ^ 2 * normSq f at hle
    linarith
  have hQ_term : Q ^ 2 / (4 * weightedNorm f y) ≤ 4 * Q ^ 2 / (p.ell ^ 4 * I0) * ε := by
    have h1 := div_le_div_of_nonneg_left (sq_nonneg Q)
      (by have := p.ellPos; positivity : 0 < 4 * (p.ell ^ 4 * I0 / (16 * ε)))
      (by linarith : 4 * (p.ell ^ 4 * I0 / (16 * ε)) ≤ 4 * weightedNorm f y)
    have hr : Q ^ 2 / (4 * (p.ell ^ 4 * I0 / (16 * ε))) = 4 * Q ^ 2 / (p.ell ^ 4 * I0) * ε := by
      field_simp [p.ellPos.ne', hI0_pos.ne', hε_pos.ne']; ring
    linarith
  -- Zusammenbauen als `u : QuarticDomain p`
  have hadm : QuarticAdmissible p f y :=
    ⟨⟨⟨hnorm_pos, hdens_int, hmg_int, hV_flat_int⟩, hJ_pos, hJ_int, hV_int,
      smoothCore_gradSq_integrable p.ellPos hε_pos⟩,
     smoothCore_quartic_integrable p.ellPos hε_pos⟩
  let u : QuarticDomain p := ⟨⟨f, y⟩, hadm⟩
  have hW := smoothCoreSeg_W2_add_W4_le p hε_pos
  have hu_le : quarticFunctional p Q u ≤
      (72 + 2 * Real.pi ^ 3) * p.ell / (4 * Real.pi * p.G) + δ := by
    change quarticEnergy p Q f y ≤ _
    unfold quarticEnergy gravityEnergy
    have hCmat_eq : Cmat * ε =
        4 * Q ^ 2 / (p.ell ^ 4 * I0) * ε + ε * G0 + 5 * p.ell ^ 2 * p.m ^ 2 * I0 * ε := by
      dsimp only [Cmat]; ring
    linarith
  exact ((quarticInfimum_witness p hQ).1 u).trans hu_le

end

end SSZ.M1

#print axioms SSZ.M1.smoothCoreY_memLp6
#print axioms SSZ.M1.smoothCoreSeg_W2_add_W4_le
#print axioms SSZ.M1.quarticInfimum_uniform_upper
