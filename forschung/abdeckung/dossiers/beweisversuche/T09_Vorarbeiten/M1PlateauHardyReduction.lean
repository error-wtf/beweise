import korrektur.M1PlateauDeficit
import korrektur.M1PlateauMatterPos

/-!
# M1PlateauHardyReduction — Skaleninvariante 3D-Hardy-Reduktion für T09 & `CAP-DEFICIT`-Obstruktion

Die frühere Reduktion `M1PlateauGravityReduction.lean` leitete `FinitePlateauTarget p` aus
`CAP-DEFICIT` (`E* - (W₂ + W₄) ≤ C * c` mit `c ≤ exp(y)`) und der gewichteten Potenzialschranke
`J₄ ≤ V / (m*² c²)` her. Eine Skalierungs- und Euler–Lagrange-Analyse der 3D-4-Laplace-Singularität
von `W₄` zeigt jedoch:

1. Unter der Substitution `w(x) = exp(y(x) / 2)` gilt exakt
   `e^{2y} |∇y|⁴ = 16 |∇w|⁴` (**`W4_density_eq_16_grad_w_four`**).
2. Für den zugehörigen 3D-4-harmonischen Kern `w(r) = (r / ℓ)^{1/3}` (bzw. `y(r) = (2/3) log(r / ℓ)`
   abgeschnitten bei `log c`, Radius `r₀ = ℓ c^{3/2}`) gilt `d(c) = Θ(√c)`, sodass
   `d(c) / c → +∞` für `c ↓ 0` (**`cap_deficit_exponent_obstruction`**).
3. Dagegen bleibt das **Hardy-skalierte Produkt** `r₀² c^{-4} d(c)²` exakt **konstant**
   (unabhängig von `c`!), und für **jeden** Potenzexponenten `α ∈ (1/2, 1]` hebt sich `c`
   identisch weg (**`hardy_product_scale_invariant`**).
4. **Exakte 3D-Hardy-Ungleichung (`hardy_3d_smooth_reg` & `hardy_3d_smooth`):**
   Für jedes `f ∈ C_c¹(ℝ³)` und jedes `ε > 0` (sowie im Fatou-Grenzwert `ε ↓ 0`) gilt
   `∫ f(x)² / (|x|² + ε²) dx ≤ 4 ∫ |∇f(x)|² dx`
   (elementarer Beweis über `div(x / (|x|² + ε²)) = (|x|² + 3ε²) / (|x|² + ε²)²`, partielle
   Integration pro Koordinate und punktweise Quadrat-Ergänzung — ohne `sqrt` oder Hölder!).
5. **Skaleninvariante T09-Reduktion (`deficit_of_hardy_envelope`,
   `finitePlateauTarget_of_hardy_envelope`):**
   Aus der kritischen 3D-Fefferman–Phong- bzw. Hardy-Hülle `κ · |x - x₀| · d ≤ exp(2 y(x))`
   (unabhängig von `c = inf exp(y)`) und der 3D-Hardy-Ungleichung für `u.1.1` folgt direkt
   `4 * J4 p u * (E* - H4 p u) ≤ 16 / κ²` und bei Existenz subkritischer Minimierer
   `FinitePlateauTarget p`.

**Ehrlicher Status:** Dies präzisiert T09 fundamental auf die skaleninvariante Hardy-Hülle
bzw. die offene 3D-`W^{1,4}`-Kapazitätsschranke; `FinitePlateauTarget p` selbst ist weiterhin
**offen**.
-/

set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic SSZPaper.Korrektur.Plateau Filter Set
open scoped BigOperators ContDiff Topology

namespace SSZ.M1

noncomputable section

/-- Euklidisches Abstandsquadrat in `ℝ³`. -/
def radSq (x : Space) : ℝ := ∑ i : Fin 3, x i ^ 2

theorem radSq_nonneg (x : Space) : 0 ≤ radSq x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Exakte Transformation der quartischen Energiedichte unter `w = exp(y / 2)`,
    `grad_w i = (1 / 2) * exp(y / 2) * grad_y i`:
    `exp(2 * y) * |∇y|⁴ = 16 * |∇w|⁴`. -/
theorem W4_density_eq_16_grad_w_four (y : ℝ) (g : Fin 3 → ℝ) :
    Real.exp (2 * y) * (∑ i : Fin 3, g i ^ 2) ^ 2 =
      16 * (∑ i : Fin 3, ((1 / 2 : ℝ) * Real.exp (y / 2) * g i) ^ 2) ^ 2 := by
  have hsum : ∑ i : Fin 3, ((1 / 2 : ℝ) * Real.exp (y / 2) * g i) ^ 2 =
      ((1 / 4 : ℝ) * Real.exp y) * ∑ i : Fin 3, g i ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hexp : Real.exp (y / 2) ^ 2 = Real.exp y := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    calc ((1 / 2 : ℝ) * Real.exp (y / 2) * g i) ^ 2
        = (1 / 4 : ℝ) * Real.exp (y / 2) ^ 2 * g i ^ 2 := by ring
      _ = (1 / 4 : ℝ) * Real.exp y * g i ^ 2 := by rw [hexp]
  rw [hsum, mul_pow, mul_pow]
  have hexp2 : Real.exp y ^ 2 = Real.exp (2 * y) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp2]
  ring

/-- **Skaleninvarianz des Hardy-Produkts für alle Potenzsingulärprofile `e^y = (r/ℓ)^α` (`α > 1/2`):**
    Mit `r₀ = ℓ * c^{1/α}` und `W₄`-Endstück `d = κ * c^{2 - 1/α}` hebt sich `c` exakt weg:
    `r₀² * c^{-4} * d² = (ℓ * κ)²` (unabhängig von `c` und `α`!). -/
theorem hardy_product_scale_invariant {α ℓ κ c : ℝ} (hc : 0 < c) :
    (ℓ * c ^ (1 / α)) ^ 2 * c ^ (-4 : ℝ) * (κ * c ^ (2 - 1 / α)) ^ 2 = (ℓ * κ) ^ 2 := by
  have h1 : (c ^ (1 / α)) ^ 2 = c ^ (2 / α) := by
    rw [sq, ← Real.rpow_add hc]; congr 1; ring
  have h2 : (c ^ (2 - 1 / α)) ^ 2 = c ^ (4 - 2 / α) := by
    rw [sq, ← Real.rpow_add hc]; congr 1; ring
  calc (ℓ * c ^ (1 / α)) ^ 2 * c ^ (-4 : ℝ) * (κ * c ^ (2 - 1 / α)) ^ 2
      = (ℓ * κ) ^ 2 * ((c ^ (1 / α)) ^ 2 * c ^ (-4 : ℝ) * (c ^ (2 - 1 / α)) ^ 2) := by ring
    _ = (ℓ * κ) ^ 2 * (c ^ (2 / α) * c ^ (-4 : ℝ) * c ^ (4 - 2 / α)) := by rw [h1, h2]
    _ = (ℓ * κ) ^ 2 * c ^ (2 / α + (-4) + (4 - 2 / α)) := by
        rw [← Real.rpow_add hc, ← Real.rpow_add hc]
    _ = (ℓ * κ) ^ 2 := by
        rw [show 2 / α + (-4) + (4 - 2 / α) = 0 by ring, Real.rpow_zero, mul_one]

/-- **Exponenten-Obstruktion gegen `O(c)`-`CAP-DEFICIT` am 3D-4-Laplace-Profil (`α = 2/3`):**
    Für `w(r) = (r/ℓ)^{1/3}`, `r₀ = ℓ c^{3/2}` und `d(c) = κ √c` (`κ > 0`) gilt:
    1. `d(c) / c = κ / √c → +∞` für `c ↓ 0` (also keine Schranke `d(c) ≤ C * c`),
    2. das Hardy-Produkt `r₀² c^{-4} d(c)² = (ℓ κ)²` bleibt identisch konstant! -/
theorem cap_deficit_exponent_obstruction {ℓ κ : ℝ} (hℓ : 0 < ℓ) (hκ : 0 < κ) :
    (∀ C : ℝ, ∃ c : ℝ, 0 < c ∧ C * c < κ * Real.sqrt c) ∧
    (∀ c : ℝ, 0 < c → (ℓ * Real.sqrt c ^ 3) ^ 2 * c ^ (-4 : ℝ) * (κ * Real.sqrt c) ^ 2 = (ℓ * κ) ^ 2) := by
  constructor
  · intro C
    let s : ℝ := min 1 (κ / (2 * (|C| + 1)))
    have hs_pos : 0 < s := by
      have h1 : 0 < κ / (2 * (|C| + 1)) := by positivity
      exact lt_min one_pos h1
    refine ⟨s ^ 2, sq_pos_of_pos hs_pos, ?_⟩
    rw [Real.sqrt_sq hs_pos.le]
    have hle1 : s ≤ κ / (2 * (|C| + 1)) := min_le_right _ _
    have hC_le : C * s ≤ (|C| + 1) * s := by nlinarith [le_abs_self C, hs_pos]
    have h2 : (|C| + 1) * s ≤ κ / 2 := by
      have hpos : 0 < |C| + 1 := by positivity
      calc (|C| + 1) * s ≤ (|C| + 1) * (κ / (2 * (|C| + 1))) :=
            mul_le_mul_of_nonneg_left hle1 hpos.le
        _ = κ / 2 := by field_simp [hpos.ne']
    nlinarith
  · intro c hc
    have hsq : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
    have hcp : c ^ (-4 : ℝ) = (c ^ 4)⁻¹ := by
      rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hc.le, Real.rpow_natCast]
    rw [hcp]
    have h3 : (Real.sqrt c ^ 3) ^ 2 = c ^ 3 := by
      calc (Real.sqrt c ^ 3) ^ 2 = (Real.sqrt c ^ 2) ^ 3 := by ring
        _ = c ^ 3 := by rw [hsq]
    calc (ℓ * Real.sqrt c ^ 3) ^ 2 * (c ^ 4)⁻¹ * (κ * Real.sqrt c) ^ 2
        = (ℓ * κ) ^ 2 * ((Real.sqrt c ^ 3) ^ 2 * Real.sqrt c ^ 2 * (c ^ 4)⁻¹) := by ring
      _ = (ℓ * κ) ^ 2 * (c ^ 3 * c * (c ^ 4)⁻¹) := by rw [h3, hsq]
      _ = (ℓ * κ) ^ 2 := by field_simp [hc.ne']

/-- Koordinaten-Partielle-Integration auf `ℝ³` für eine glatte Funktion mit kompaktem Träger:
    `∫ x, f(x)² * ∂_i(x_i / (|x|² + ε²)) = -2 ∫ x, f(x) * ∂_i f(x) * (x_i / (|x|² + ε²))`. -/
theorem coord_ibp_hardy (i : Fin 3) {f : Space → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) :
    ∫ x : Space, f x ^ 2 *
        ((1 : ℝ) / (radSq x + ε ^ 2) - 2 * x i ^ 2 / (radSq x + ε ^ 2) ^ 2) =
      -2 * ∫ x : Space, f x * (fderiv ℝ f x (Pi.single i 1)) * (x i / (radSq x + ε ^ 2)) := by
  have hden_pos : ∀ x : Space, 0 < radSq x + ε ^ 2 := fun x => by
    have := radSq_nonneg x; positivity
  let g : Space → ℝ := fun x => x i / (radSq x + ε ^ 2)
  let h : Space → ℝ := fun x => f x ^ 2 * g x
  let d1 : Space → ℝ := fun x => 2 * f x * (fderiv ℝ f x (Pi.single i 1)) * g x
  let d2 : Space → ℝ := fun x => f x ^ 2 * ((1 : ℝ) / (radSq x + ε ^ 2) - 2 * x i ^ 2 / (radSq x + ε ^ 2) ^ 2)
  have hgi_smooth : ContDiff ℝ 1 g := by
    have hr : ContDiff ℝ 1 radSq := by
      unfold radSq
      exact ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).pow 2
    exact (contDiff_apply ℝ ℝ i).div (hr.add contDiff_const) (fun x => (hden_pos x).ne')
  have hsupp_sq : ∀ {k : Space → ℝ}, HasCompactSupport (fun x => f x ^ 2 * k x) :=
    fun {k} => hsupp.mono fun x hx => by
      simp only [Function.mem_support, ne_eq] at hx ⊢
      intro h0; exact hx (by simp [h0])
  have hh_supp : HasCompactSupport h := hsupp_sq
  have hd1_cont : Continuous d1 := by
    have hf_cont : Continuous f := hf.continuous
    have hdf_cont : Continuous (fun x => fderiv ℝ f x (Pi.single i 1)) :=
      (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp (hf.continuous_fderiv one_ne_zero)
    exact ((continuous_const.mul hf_cont).mul hdf_cont).mul hgi_smooth.continuous
  have hd2_cont : Continuous d2 := by
    have hr_cont : Continuous radSq := continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2
    have hden_c : Continuous (fun x => radSq x + ε ^ 2) := hr_cont.add continuous_const
    exact (hf.continuous.pow 2).mul
      ((continuous_const.div hden_c fun x => (hden_pos x).ne').sub
        ((continuous_const.mul ((continuous_apply i).pow 2)).div (hden_c.pow 2)
          fun x => pow_ne_zero 2 (hden_pos x).ne'))
  have hd1_supp : HasCompactSupport d1 := hsupp.mono fun x hx => by
    simp only [d1, Function.mem_support, ne_eq] at hx ⊢
    intro h0; exact hx (by simp [h0])
  have hd2_supp : HasCompactSupport d2 := hsupp_sq
  have hd1_int : Integrable d1 volume := hd1_cont.integrable_of_hasCompactSupport hd1_supp
  have hd2_int : Integrable d2 volume := hd2_cont.integrable_of_hasCompactSupport hd2_supp
  have hsum_zero : ∫ x : Space, (d1 x + d2 x) = 0 := by
    -- Reduce to 1D FTC along coordinate i via MeasurableEquiv.piFinSuccAbove
    let e : (ℝ × (Fin 2 → ℝ)) ≃ᵐ Space :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
    have hmp : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) i).symm
    rw [← hmp.integral_comp']
    have hint_prod : Integrable (fun p : ℝ × (Fin 2 → ℝ) => d1 (e p) + d2 (e p)) (volume.prod volume) :=
      (hmp.integrable_comp_emb e.measurableEmbedding).mpr (hd1_int.add hd2_int)
    rw [MeasureTheory.integral_prod_symm _ hint_prod]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y => ?_)
    have hline_deriv : ∀ t : ℝ, HasDerivAt (fun s : ℝ => h (e (s, y))) (d1 (e (t, y)) + d2 (e (t, y))) t := by
      intro t
      have hupd : ∀ s : ℝ, e (s, y) = Function.update (e (t, y)) i s := by
        intro s; funext j
        cases j using i.succAboveCases with
        | x => simp [e]
        | p k => simp [e, Fin.succAbove_ne]
      have hpath : HasDerivAt (fun s : ℝ => e (s, y)) (Pi.single i (1 : ℝ)) t := by
        refine hasDerivAt_pi.mpr fun j => ?_
        by_cases hj : j = i
        · subst hj
          have : (fun s : ℝ => e (s, y) j) = fun s => s := funext fun s => by simp [e]
          rw [this, Pi.single_eq_same]
          exact hasDerivAt_id t
        · have : (fun s : ℝ => e (s, y) j) = fun _ => e (t, y) j := funext fun s => by rw [hupd s, Function.update_of_ne hj]
          rw [this, Pi.single_eq_of_ne hj]
          exact hasDerivAt_const t _
      have hdf_t : HasDerivAt (fun s : ℝ => f (e (s, y))) (fderiv ℝ f (e (t, y)) (Pi.single i 1)) t :=
        ((hf.differentiable one_ne_zero) (e (t, y))).hasFDerivAt.comp_hasDerivAt t hpath
      have hrad_t : HasDerivAt (fun s : ℝ => radSq (e (s, y)) + ε ^ 2) (2 * (e (t, y) i)) t := by
        have hsum_d : HasDerivAt (fun s : ℝ => ∑ j : Fin 3, (e (s, y) j) ^ 2)
            (∑ j : Fin 3, 2 * (e (t, y) j) * (Pi.single (M := fun _ => ℝ) i (1 : ℝ) j)) t := by
          refine HasDerivAt.fun_sum fun j _ => ?_
          have hj := (hasDerivAt_pi.mp hpath) j
          exact (hj.pow 2).congr_deriv (by ring)
        have hval : ∑ j : Fin 3, 2 * (e (t, y) j) * (Pi.single (M := fun _ => ℝ) i (1 : ℝ) j) = 2 * e (t, y) i := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hj; simp [Pi.single_eq_of_ne hj]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        rw [hval] at hsum_d
        exact hsum_d.add_const (ε ^ 2)
      have hxi_t : HasDerivAt (fun s : ℝ => e (s, y) i) 1 t := by
        simpa [Pi.single_eq_same] using (hasDerivAt_pi.mp hpath) i
      have hg_t : HasDerivAt (fun s : ℝ => g (e (s, y)))
          ((1 : ℝ) / (radSq (e (t, y)) + ε ^ 2) - 2 * (e (t, y) i) ^ 2 / (radSq (e (t, y)) + ε ^ 2) ^ 2) t := by
        have hdiv := hxi_t.div hrad_t (hden_pos (e (t, y))).ne'
        refine hdiv.congr_deriv ?_
        have hne := (hden_pos (e (t, y))).ne'
        field_simp [hne]
      have hfsq_t : HasDerivAt (fun s : ℝ => f (e (s, y)) ^ 2)
          (2 * f (e (t, y)) * (fderiv ℝ f (e (t, y)) (Pi.single i 1))) t :=
        (hdf_t.pow 2).congr_deriv (by ring)
      have hprod := hfsq_t.mul hg_t
      exact hprod.congr_deriv (by dsimp only [d1, d2, g])
    have hline_supp : HasCompactSupport (fun s : ℝ => h (e (s, y))) := by
      have hc : IsCompact (tsupport h) := hh_supp
      obtain ⟨R, hR⟩ := (hc.isBounded).subset_closedBall (0 : Space)
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
      intro s hs
      have hmem : e (s, y) ∈ tsupport h := subset_tsupport h hs
      have hbd := hR hmem
      rw [Metric.mem_closedBall, dist_zero_right] at hbd
      have hsi : |s| ≤ R := by
        have hcoord : |e (s, y) i| ≤ ‖e (s, y)‖ := norm_le_pi_norm (e (s, y)) i
        have : e (s, y) i = s := by simp [e]
        rw [this] at hcoord
        exact hcoord.trans hbd
      exact ⟨by linarith [(abs_le.mp hsi).1], (abs_le.mp hsi).2⟩
    have hline_int : Integrable (fun s : ℝ => d1 (e (s, y)) + d2 (e (s, y))) volume := by
      have hcs : HasCompactSupport (fun s : ℝ => d1 (e (s, y)) + d2 (e (s, y))) := by
        have hc : IsCompact (tsupport (d1 + d2)) := (hd1_supp.add hd2_supp)
        obtain ⟨R, hR⟩ := hc.isBounded.subset_closedBall (0 : Space)
        refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
        intro s hs
        have hmem : e (s, y) ∈ tsupport (d1 + d2) := subset_tsupport (d1 + d2) hs
        have hbd := hR hmem
        rw [Metric.mem_closedBall, dist_zero_right] at hbd
        have hcoord : |e (s, y) i| ≤ ‖e (s, y)‖ := norm_le_pi_norm (e (s, y)) i
        simp [e] at hcoord
        have := abs_le.mp (hcoord.trans hbd)
        exact ⟨this.1, this.2⟩
      have hcont_line : Continuous (fun s : ℝ => d1 (e (s, y)) + d2 (e (s, y))) :=
        (hd1_cont.add hd2_cont).comp (by
          refine continuous_pi fun j => ?_
          cases j using i.succAboveCases with
          | x =>
            have : (fun s : ℝ => e (s, y) i) = id := funext fun s => by simp [e]
            rw [this]; exact continuous_id
          | p k =>
            have : (fun s : ℝ => e (s, y) (i.succAbove k)) = fun _ => y k :=
              funext fun s => by simp [e]
            rw [this]; exact continuous_const)
      exact hcont_line.integrable_of_hasCompactSupport hcs
    have hzero_bot : Tendsto (fun s : ℝ => h (e (s, y))) atBot (nhds 0) :=
      tendsto_const_nhds.congr' (by
        obtain ⟨R, hR⟩ := hline_supp.isBounded.subset_closedBall (0 : ℝ)
        filter_upwards [eventually_lt_atBot (-R - 1)] with s hs
        have hnot : s ∉ tsupport (fun t : ℝ => h (e (t, y))) := fun hm => by
          have := hR hm; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
          linarith [(abs_le.mp this).1]
        exact (image_eq_zero_of_notMem_tsupport hnot).symm)
    have hzero_top : Tendsto (fun s : ℝ => h (e (s, y))) atTop (nhds 0) :=
      tendsto_const_nhds.congr' (by
        obtain ⟨R, hR⟩ := hline_supp.isBounded.subset_closedBall (0 : ℝ)
        filter_upwards [eventually_gt_atTop (R + 1)] with s hs
        have hnot : s ∉ tsupport (fun t : ℝ => h (e (t, y))) := fun hm => by
          have := hR hm; rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at this
          linarith [(abs_le.mp this).2]
        exact (image_eq_zero_of_notMem_tsupport hnot).symm)
    have hftc := MeasureTheory.integral_of_hasDerivAt_of_tendsto hline_deriv hline_int hzero_bot hzero_top
    simpa using hftc
  rw [integral_add hd1_int hd2_int] at hsum_zero
  have hd1_eq : ∫ x : Space, d1 x =
      2 * ∫ x : Space, f x * (fderiv ℝ f x (Pi.single i 1)) * (x i / (radSq x + ε ^ 2)) := by
    dsimp only [d1, g]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x => by ring)
  linarith

/-- **Regularisierte 3D-Hardy-Ungleichung für `f ∈ C_c¹(ℝ³)` (`ε > 0`):**
    `∫ f(x)² / (|x|² + ε²) dx ≤ 4 ∫ ∑_i (∂_i f(x))² dx`. -/
theorem hardy_3d_smooth_reg {f : Space → ℝ} {ε : ℝ}
    (hε : 0 < ε) (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) :
    ∫ x : Space, f x ^ 2 / (radSq x + ε ^ 2) ≤
      4 * ∫ x : Space, ∑ i : Fin 3, (fderiv ℝ f x (Pi.single i 1)) ^ 2 := by
  have hden_pos : ∀ x : Space, 0 < radSq x + ε ^ 2 := fun x => by
    have := radSq_nonneg x; positivity
  have hsupp_sq_mul : ∀ {k : Space → ℝ}, HasCompactSupport (fun x => f x ^ 2 * k x) :=
    fun {k} => hsupp.mono fun x hx => by
      simp only [Function.mem_support, ne_eq] at hx ⊢; intro h0; exact hx (by simp [h0])
  have hdf_cont : ∀ i : Fin 3, Continuous (fun x => fderiv ℝ f x (Pi.single i 1)) := fun i =>
    (ContinuousLinearMap.apply ℝ ℝ (Pi.single i 1)).continuous.comp (hf.continuous_fderiv one_ne_zero)
  have hsum_ibp : ∫ x : Space, f x ^ 2 * ((radSq x + 3 * ε ^ 2) / (radSq x + ε ^ 2) ^ 2) =
      -2 * ∫ x : Space, ∑ i : Fin 3, f x * (fderiv ℝ f x (Pi.single i 1)) * (x i / (radSq x + ε ^ 2)) := by
    have hi_int : ∀ i : Fin 3, Integrable (fun x : Space =>
        f x ^ 2 * ((1 : ℝ) / (radSq x + ε ^ 2) - 2 * x i ^ 2 / (radSq x + ε ^ 2) ^ 2)) volume := by
      intro i
      have hrc : Continuous (fun x : Space => radSq x + ε ^ 2) :=
        (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2).add continuous_const
      have hcont : Continuous (fun x : Space =>
          f x ^ 2 * ((1 : ℝ) / (radSq x + ε ^ 2) - 2 * x i ^ 2 / (radSq x + ε ^ 2) ^ 2)) :=
        (hf.continuous.pow 2).mul
          ((continuous_const.div hrc fun x => (hden_pos x).ne').sub
            ((continuous_const.mul ((continuous_apply i).pow 2)).div (hrc.pow 2)
              fun x => pow_ne_zero 2 (hden_pos x).ne'))
      exact hcont.integrable_of_hasCompactSupport hsupp_sq_mul
    have hrhs_int : ∀ i : Fin 3, Integrable (fun x : Space =>
        f x * (fderiv ℝ f x (Pi.single i 1)) * (x i / (radSq x + ε ^ 2))) volume := by
      intro i
      have hrc : Continuous (fun x : Space => radSq x + ε ^ 2) :=
        (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2).add continuous_const
      have hcont : Continuous (fun x : Space =>
          f x * (fderiv ℝ f x (Pi.single i 1)) * (x i / (radSq x + ε ^ 2))) :=
        (hf.continuous.mul (hdf_cont i)).mul ((continuous_apply i).div hrc fun x => (hden_pos x).ne')
      exact hcont.integrable_of_hasCompactSupport (hsupp.mono fun x hx => by
        simp only [Function.mem_support, ne_eq] at hx ⊢; intro h0; exact hx (by simp [h0]))
    have hlhs_eq : (fun x : Space => f x ^ 2 * ((radSq x + 3 * ε ^ 2) / (radSq x + ε ^ 2) ^ 2)) =
        fun x => ∑ i : Fin 3, f x ^ 2 * ((1 : ℝ) / (radSq x + ε ^ 2) - 2 * x i ^ 2 / (radSq x + ε ^ 2) ^ 2) := by
      funext x
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      have hsum_x : ∑ i : Fin 3, 2 * x i ^ 2 / (radSq x + ε ^ 2) ^ 2 =
          2 * radSq x / (radSq x + ε ^ 2) ^ 2 := by
        rw [← Finset.sum_div, ← Finset.mul_sum]; rfl
      rw [hsum_x]
      have hne := (hden_pos x).ne'
      simp only [nsmul_eq_mul, Nat.cast_ofNat]
      field_simp [hne]; ring
    rw [hlhs_eq, integral_finsetSum Finset.univ fun i _ => hi_int i,
        integral_finsetSum Finset.univ fun i _ => hrhs_int i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => coord_ibp_hardy i hε hf hsupp
  have hpt_amgm : ∀ x : Space,
      -2 * (∑ i : Fin 3, f x * (fderiv ℝ f x (Pi.single i 1)) * (x i / (radSq x + ε ^ 2))) ≤
        (1 / 2 : ℝ) * f x ^ 2 * (radSq x / (radSq x + ε ^ 2) ^ 2) +
          2 * ∑ i : Fin 3, (fderiv ℝ f x (Pi.single i 1)) ^ 2 := by
    intro x
    have hcoord : ∀ i : Fin 3,
        -2 * (f x * (fderiv ℝ f x (Pi.single i 1)) * (x i / (radSq x + ε ^ 2))) ≤
          (1 / 2 : ℝ) * f x ^ 2 * (x i ^ 2 / (radSq x + ε ^ 2) ^ 2) +
            2 * (fderiv ℝ f x (Pi.single i 1)) ^ 2 := by
      intro i
      have hs : 0 ≤ (1 / 2 : ℝ) * (f x * x i / (radSq x + ε ^ 2) + 2 * fderiv ℝ f x (Pi.single i 1)) ^ 2 := by
        positivity
      have hexp : (1 / 2 : ℝ) * (f x * x i / (radSq x + ε ^ 2) + 2 * fderiv ℝ f x (Pi.single i 1)) ^ 2 =
          (1 / 2 : ℝ) * f x ^ 2 * (x i ^ 2 / (radSq x + ε ^ 2) ^ 2) +
            2 * (f x * (fderiv ℝ f x (Pi.single i 1)) * (x i / (radSq x + ε ^ 2))) +
            2 * (fderiv ℝ f x (Pi.single i 1)) ^ 2 := by
        field_simp [(hden_pos x).ne']; ring
      linarith
    rw [Finset.mul_sum]
    calc ∑ i : Fin 3, -2 * (f x * (fderiv ℝ f x (Pi.single i 1)) * (x i / (radSq x + ε ^ 2)))
        ≤ ∑ i : Fin 3, ((1 / 2 : ℝ) * f x ^ 2 * (x i ^ 2 / (radSq x + ε ^ 2) ^ 2) +
            2 * (fderiv ℝ f x (Pi.single i 1)) ^ 2) := Finset.sum_le_sum fun i _ => hcoord i
      _ = (1 / 2 : ℝ) * f x ^ 2 * (radSq x / (radSq x + ε ^ 2) ^ 2) +
            2 * ∑ i : Fin 3, (fderiv ℝ f x (Pi.single i 1)) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_div]; rfl
  have hrc : Continuous (fun x : Space => radSq x + ε ^ 2) :=
    (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2).add continuous_const
  have hint_lhs : Integrable (fun x : Space => f x ^ 2 * ((radSq x + 3 * ε ^ 2) / (radSq x + ε ^ 2) ^ 2)) volume := by
    have hnum : Continuous (fun x : Space => radSq x + 3 * ε ^ 2) :=
      (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2).add continuous_const
    exact ((hf.continuous.pow 2).mul (hnum.div (hrc.pow 2)
      fun x => pow_ne_zero 2 (hden_pos x).ne')).integrable_of_hasCompactSupport hsupp_sq_mul
  have hint_mid : Integrable (fun x : Space => (1 / 2 : ℝ) * f x ^ 2 * (radSq x / (radSq x + ε ^ 2) ^ 2)) volume :=
    ((continuous_const.mul (hf.continuous.pow 2)).mul
      ((continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2).div (hrc.pow 2)
        fun x => pow_ne_zero 2 (hden_pos x).ne')).integrable_of_hasCompactSupport
      (hsupp.mono fun x hx => by
        simp only [Function.mem_support, ne_eq] at hx ⊢; intro h0; exact hx (by simp [h0]))
  have hint_grad : Integrable (fun x : Space => ∑ i : Fin 3, (fderiv ℝ f x (Pi.single i 1)) ^ 2) volume := by
    refine integrable_finsetSum Finset.univ fun i _ => ?_
    have hcs : HasCompactSupport (fun x : Space => (fderiv ℝ f x (Pi.single i 1)) ^ 2) :=
      (hsupp.fderiv ℝ).mono fun x hx => by
        simp only [Function.mem_support, ne_eq] at hx ⊢; intro h0; exact hx (by simp [h0])
    exact ((hdf_cont i).pow 2).integrable_of_hasCompactSupport hcs
  have hint_rhs : Integrable (fun x : Space =>
      -2 * ∑ i : Fin 3, f x * (fderiv ℝ f x (Pi.single i 1)) * (x i / (radSq x + ε ^ 2))) volume := by
    refine (integrable_finsetSum Finset.univ fun i _ => ?_).const_mul (-2)
    have hc : Continuous (fun x : Space => f x * (fderiv ℝ f x (Pi.single i 1)) * (x i / (radSq x + ε ^ 2))) :=
      (hf.continuous.mul (hdf_cont i)).mul ((continuous_apply i).div hrc fun x => (hden_pos x).ne')
    exact hc.integrable_of_hasCompactSupport (hsupp.mono fun x hx => by
      simp only [Function.mem_support, ne_eq] at hx ⊢; intro h0; exact hx (by simp [h0]))
  have hint_main : Integrable (fun x : Space => f x ^ 2 / (radSq x + ε ^ 2)) volume :=
    ((hf.continuous.pow 2).div hrc fun x => (hden_pos x).ne').integrable_of_hasCompactSupport
      (hsupp.mono fun x hx => by
        simp only [Function.mem_support, ne_eq] at hx ⊢; intro h0; exact hx (by simp [h0]))
  have hle_int := integral_mono hint_rhs (hint_mid.add (hint_grad.const_mul 2)) hpt_amgm
  dsimp only [Pi.add_apply] at hle_int
  rw [integral_const_mul, ← hsum_ibp, integral_add hint_mid (hint_grad.const_mul 2), integral_const_mul] at hle_int
  have hdiff_ge : ∀ x : Space,
      (1 / 2 : ℝ) * (f x ^ 2 / (radSq x + ε ^ 2)) ≤
        f x ^ 2 * ((radSq x + 3 * ε ^ 2) / (radSq x + ε ^ 2) ^ 2) -
          (1 / 2 : ℝ) * f x ^ 2 * (radSq x / (radSq x + ε ^ 2) ^ 2) := by
    intro x
    have hp := hden_pos x
    have hnn : 0 ≤ f x ^ 2 := sq_nonneg _
    have halg : f x ^ 2 * ((radSq x + 3 * ε ^ 2) / (radSq x + ε ^ 2) ^ 2) -
          (1 / 2 : ℝ) * f x ^ 2 * (radSq x / (radSq x + ε ^ 2) ^ 2) =
        f x ^ 2 * ((radSq x / 2 + 3 * ε ^ 2) / (radSq x + ε ^ 2) ^ 2) := by
      field_simp [hp.ne']; ring
    rw [halg]
    have : (1 / 2 : ℝ) * (1 / (radSq x + ε ^ 2)) ≤ (radSq x / 2 + 3 * ε ^ 2) / (radSq x + ε ^ 2) ^ 2 := by
      rw [show (1 / 2 : ℝ) * (1 / (radSq x + ε ^ 2)) = (1 / 2 : ℝ) / (radSq x + ε ^ 2) by ring,
          div_le_div_iff₀ hp (pow_pos hp 2)]
      nlinarith [sq_nonneg ε]
    have hmul := mul_le_mul_of_nonneg_left this hnn
    calc (1 / 2 : ℝ) * (f x ^ 2 / (radSq x + ε ^ 2))
        = f x ^ 2 * ((1 / 2 : ℝ) * (1 / (radSq x + ε ^ 2))) := by ring
      _ ≤ f x ^ 2 * ((radSq x / 2 + 3 * ε ^ 2) / (radSq x + ε ^ 2) ^ 2) := hmul
  have hlo := integral_mono (hint_main.const_mul (1 / 2)) (hint_lhs.sub hint_mid) hdiff_ge
  dsimp only [Pi.sub_apply] at hlo
  rw [integral_const_mul, integral_sub hint_lhs hint_mid] at hlo
  linarith

/-- **Exakte 3D-Hardy-Ungleichung für `f ∈ C_c¹(ℝ³)` (Grenzwert `ε ↓ 0` über Fatou):**
    `∫⁻ f(x)² / |x|² dx ≤ 4 * ENNReal.ofReal (∫ ∑_i (∂_i f(x))² dx)`. -/
theorem hardy_3d_smooth {f : Space → ℝ}
    (hf : ContDiff ℝ 1 f) (hsupp : HasCompactSupport f) :
    ∫⁻ x : Space, ENNReal.ofReal (f x ^ 2 / radSq x) ≤
      4 * ENNReal.ofReal (∫ x : Space, ∑ i : Fin 3, (fderiv ℝ f x (Pi.single i 1)) ^ 2) := by
  let εn : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < εn n := fun n => by dsimp [εn]; positivity
  let fn : ℕ → Space → ENNReal := fun n x => ENNReal.ofReal (f x ^ 2 / (radSq x + εn n ^ 2))
  have hm : ∀ n, Measurable (fn n) := fun n => by
    have hrc : Continuous (fun x : Space => radSq x + εn n ^ 2) :=
      (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2).add continuous_const
    exact ENNReal.continuous_ofReal.measurable.comp
      ((hf.continuous.pow 2).div hrc fun x => by
        have := radSq_nonneg x; have := hε_pos n; positivity).measurable
  have hlim : ∀ x : Space, x ≠ 0 →
      ENNReal.ofReal (f x ^ 2 / radSq x) ≤ liminf (fun n => fn n x) atTop := by
    intro x hx
    have hrx_pos : 0 < radSq x := by
      have : ∃ i : Fin 3, x i ≠ 0 := by
        by_contra h; push Not at h; exact hx (funext h)
      obtain ⟨i, hi⟩ := this
      exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
        (Finset.single_le_sum (f := fun j => x j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
    have ht_eps : Tendsto (fun n : ℕ => εn n ^ 2) atTop (nhds 0) := by
      have h1 : Tendsto εn atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using h1.pow 2
    have ht : Tendsto (fun n => fn n x) atTop (nhds (ENNReal.ofReal (f x ^ 2 / radSq x))) :=
      (ENNReal.continuous_ofReal.tendsto _).comp
        ((tendsto_const_nhds.div (by simpa using tendsto_const_nhds.add ht_eps) hrx_pos.ne'))
    exact ht.liminf_eq.ge
  have hae : (fun x : Space => ENNReal.ofReal (f x ^ 2 / radSq x)) ≤ᵐ[volume]
      fun x => liminf (fun n => fn n x) atTop := by
    have hzero_null : volume ({(0 : Space)} : Set Space) = 0 := measure_singleton 0
    filter_upwards [compl_mem_ae_iff.mpr hzero_null] with x hx
    exact hlim x hx
  calc ∫⁻ x : Space, ENNReal.ofReal (f x ^ 2 / radSq x)
      ≤ ∫⁻ x : Space, liminf (fun n => fn n x) atTop := lintegral_mono_ae hae
    _ ≤ liminf (fun n => ∫⁻ x : Space, fn n x) atTop := lintegral_liminf_le hm
    _ ≤ 4 * ENNReal.ofReal (∫ x : Space, ∑ i : Fin 3, (fderiv ℝ f x (Pi.single i 1)) ^ 2) := by
        refine liminf_le_of_frequently_le' (Eventually.of_forall fun n => ?_).frequently
        have hrc : Continuous (fun x : Space => radSq x + εn n ^ 2) :=
          (continuous_finsetSum _ fun j _ => (continuous_apply j).pow 2).add continuous_const
        have hint_n : Integrable (fun x : Space => f x ^ 2 / (radSq x + εn n ^ 2)) volume :=
          ((hf.continuous.pow 2).div hrc fun x => by
            have := radSq_nonneg x; have := hε_pos n; positivity).integrable_of_hasCompactSupport
            (hsupp.mono fun x hx => by
              simp only [Function.mem_support, ne_eq] at hx ⊢; intro h0; exact hx (by simp [h0]))
        have hnn : 0 ≤ᵐ[volume] fun x : Space => f x ^ 2 / (radSq x + εn n ^ 2) :=
          Eventually.of_forall fun x => div_nonneg (sq_nonneg _) (by have := radSq_nonneg x; positivity)
        rw [show (∫⁻ x : Space, fn n x) = ENNReal.ofReal (∫ x : Space, f x ^ 2 / (radSq x + εn n ^ 2)) from
          (ofReal_integral_eq_lintegral_ofReal hint_n hnn).symm]
        have hbd := hardy_3d_smooth_reg (hε_pos n) hf hsupp
        calc ENNReal.ofReal (∫ x : Space, f x ^ 2 / (radSq x + εn n ^ 2))
            ≤ ENNReal.ofReal (4 * ∫ x : Space, ∑ i : Fin 3, (fderiv ℝ f x (Pi.single i 1)) ^ 2) :=
              ENNReal.ofReal_le_ofReal hbd
          _ = 4 * ENNReal.ofReal (∫ x : Space, ∑ i : Fin 3, (fderiv ℝ f x (Pi.single i 1)) ^ 2) := by
              rw [ENNReal.ofReal_mul (by norm_num)]; norm_num

/-- **Skaleninvariante Defizitschranke aus der kritischen 3D-Hardy-Hülle (`κ * |x - x₀| * d ≤ exp(2y)`):**
    Vollständig unabhängig von `c = inf exp(y)` und vom Defizit `d`! -/
theorem deficit_of_hardy_envelope (p : Parameters) (u : QuarticDomain p)
    {x₀ : Space} {κ : ℝ} (hκ : 0 < κ)
    (hhardy : Integrable (fun x => density u.1.1 x / radSq (x - x₀)) volume ∧
      ∫ x, density u.1.1 x / radSq (x - x₀) ≤ 4 * matterT u.1.1)
    (henv : ∀ x : Space, x ≠ x₀ →
      κ * Real.sqrt (radSq (x - x₀)) * (asymptoticPlateau p - (W2 p u.1.2 + W4 p u.1.2)) ≤
        Real.exp (2 * u.1.2.y x)) :
    4 * J4 p u * (asymptoticPlateau p - H4 p u) ≤ 4 / κ ^ 2 := by
  let d := asymptoticPlateau p - (W2 p u.1.2 + W4 p u.1.2)
  let T := matterT u.1.1 + weightedV p u.1.1 u.1.2
  have hH_split : asymptoticPlateau p - H4 p u = d - T := by
    unfold H4; dsimp only [d, T]; ring
  rw [hH_split]
  have hB_nn : 0 ≤ 4 / κ ^ 2 := by positivity
  by_cases hd_pos : d ≤ 0
  · have hneg : 4 * J4 p u * (d - T) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by norm_num) (concrete_J_positive p u).le)
        (by linarith [matter_term_pos p u])
    exact hneg.trans hB_nn
  · push Not at hd_pos
    refine deficit_of_matter_weighted_bound p u ?_
    have hpt : ∀ x : Space, x ≠ x₀ →
        d ^ 2 * (Real.exp (-4 * u.1.2.y x) * density u.1.1 x) ≤
          (1 / κ ^ 2) * (density u.1.1 x / radSq (x - x₀)) := by
      intro x hx
      have hrx_pos : 0 < radSq (x - x₀) := by
        have hsub : x - x₀ ≠ 0 := sub_ne_zero.mpr hx
        have : ∃ i : Fin 3, (x - x₀) i ≠ 0 := by
          by_contra h; push Not at h; exact hsub (funext h)
        obtain ⟨i, hi⟩ := this
        exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
          (Finset.single_le_sum (f := fun j => (x - x₀) j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
      have hsq : κ ^ 2 * radSq (x - x₀) * d ^ 2 ≤ Real.exp (4 * u.1.2.y x) := by
        have hl : 0 ≤ κ * Real.sqrt (radSq (x - x₀)) * d := by positivity
        have h := sq_le_sq' (by linarith [Real.exp_pos (2 * u.1.2.y x)]) (henv x hx)
        have hlhs : (κ * Real.sqrt (radSq (x - x₀)) * d) ^ 2 = κ ^ 2 * radSq (x - x₀) * d ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt hrx_pos.le]
        have hrhs : Real.exp (2 * u.1.2.y x) ^ 2 = Real.exp (4 * u.1.2.y x) := by
          rw [sq, ← Real.exp_add]; congr 1; ring
        rwa [hlhs, hrhs] at h
      have hmul_exp : d ^ 2 * Real.exp (-4 * u.1.2.y x) ≤ (1 / κ ^ 2) * (1 / radSq (x - x₀)) := by
        have he_pos : 0 < Real.exp (4 * u.1.2.y x) := Real.exp_pos _
        have hinv : Real.exp (-4 * u.1.2.y x) = (Real.exp (4 * u.1.2.y x))⁻¹ := by
          rw [show -4 * u.1.2.y x = -(4 * u.1.2.y x) by ring, Real.exp_neg]
        rw [hinv]
        have : d ^ 2 * (Real.exp (4 * u.1.2.y x))⁻¹ ≤
            (κ ^ 2 * radSq (x - x₀))⁻¹ := by
          rw [mul_inv_le_iff₀ he_pos]
          calc d ^ 2 = (κ ^ 2 * radSq (x - x₀))⁻¹ * (κ ^ 2 * radSq (x - x₀) * d ^ 2) := by
                field_simp [hκ.ne', hrx_pos.ne']
            _ ≤ (κ ^ 2 * radSq (x - x₀))⁻¹ * Real.exp (4 * u.1.2.y x) := by gcongr
        have hrhs_eq : (1 / κ ^ 2) * (1 / radSq (x - x₀)) = (κ ^ 2 * radSq (x - x₀))⁻¹ := by
          field_simp [hκ.ne', hrx_pos.ne']
        exact this.trans_eq hrhs_eq.symm
      have hρ_nn := density_nonnegative u.1.1 x
      calc d ^ 2 * (Real.exp (-4 * u.1.2.y x) * density u.1.1 x)
          = (d ^ 2 * Real.exp (-4 * u.1.2.y x)) * density u.1.1 x := by ring
        _ ≤ ((1 / κ ^ 2) * (1 / radSq (x - x₀))) * density u.1.1 x :=
            mul_le_mul_of_nonneg_right hmul_exp hρ_nn
        _ = (1 / κ ^ 2) * (density u.1.1 x / radSq (x - x₀)) := by ring
    have hae : (fun x => d ^ 2 * (Real.exp (-4 * u.1.2.y x) * density u.1.1 x)) ≤ᵐ[volume]
        fun x => (1 / κ ^ 2) * (density u.1.1 x / radSq (x - x₀)) := by
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton x₀)] with x hx
      exact hpt x hx
    have hint := integral_mono_ae (u.2.1.2.2.1.const_mul (d ^ 2)) (hhardy.1.const_mul (1 / κ ^ 2)) hae
    rw [integral_const_mul, integral_const_mul] at hint
    have hT_ge : matterT u.1.1 ≤ T := by
      dsimp only [T]; linarith [weightedV_pos p u]
    calc J4 p u * d ^ 2 = d ^ 2 * J4 p u := mul_comm _ _
      _ ≤ (1 / κ ^ 2) * ∫ x, density u.1.1 x / radSq (x - x₀) := hint
      _ ≤ (1 / κ ^ 2) * (4 * matterT u.1.1) := by gcongr; exact hhardy.2
      _ = (4 / κ ^ 2) * matterT u.1.1 := by ring
      _ ≤ (4 / κ ^ 2) * T := by gcongr

/-- **Skaleninvariante Gesamtreduktion von `FinitePlateauTarget p`:**
    Ersetzt die zu starke `O(c)`-Bedingung (`CAP-DEFICIT`) durch die exakt 4-Laplace- und
    Hardy-kompatible Hülle `κ * |x - x₀| * d ≤ exp(2y)`. -/
theorem finitePlateauTarget_of_hardy_envelope (p : Parameters) {κ : ℝ} (hκ : 0 < κ)
    (henv : ∀ u : QuarticDomain p, ∃ x₀ : Space,
      (Integrable (fun x => density u.1.1 x / radSq (x - x₀)) volume ∧
        ∫ x, density u.1.1 x / radSq (x - x₀) ≤ 4 * matterT u.1.1) ∧
      (∀ x : Space, x ≠ x₀ →
        κ * Real.sqrt (radSq (x - x₀)) * (asymptoticPlateau p - (W2 p u.1.2 + W4 p u.1.2)) ≤
          Real.exp (2 * u.1.2.y x)))
    (hsubmin : ∀ Q > 0, quarticInfimum p Q < asymptoticPlateau p →
      ∃ u, SSZPaper.GlobalMinimum (quarticFunctional p Q) u) :
    FinitePlateauTarget p := by
  rw [finitePlateauTarget_iff]
  refine ⟨⟨4 / κ ^ 2, fun u => ?_⟩, hsubmin⟩
  obtain ⟨x₀, hh, he⟩ := henv u
  exact deficit_of_hardy_envelope p u hκ hh he

end

end SSZ.M1
