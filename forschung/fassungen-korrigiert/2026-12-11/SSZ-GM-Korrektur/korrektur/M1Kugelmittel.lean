import korrektur.M1Fensterabschaetzung

/-!
# Mittelung über alle Kugelzentren

Die verschobenen Kugelintegrale werden durch eine Faltung mit dem
Indikator der Ursprungskugel dargestellt. Ihre Integration in der
Zentrumsvariablen liefert exakt das Kugelvolumen als Faktor. Beim
Wechsel vom Radius 1 zum Radius 2 beträgt der Verlust daher genau 8.
-/
set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic Filter Set
open scoped ContDiff ENNReal Convolution Topology
noncomputable section
namespace SSZ.M1

theorem moving_ball_integrals {f : Space → ℝ} (hf : Integrable f) {R : ℝ} (hR : 0 < R) :
    Integrable (fun a => ∫ x in EuBall a R, f x) ∧
    (∫ a : Space, ∫ x in EuBall a R, f x) = (∫ x, f x) * (4*Real.pi*R^3/3) := by
  let L : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.lsmul ℝ ℝ
  let g : Space → ℝ := (EuBall 0 R).indicator fun _ => 1
  have hg : Integrable g := (integrableOn_const (C := (1 : ℝ))
    (volume_EuBall_lt_top 0 hR).ne).integrable_indicator (measurableSet_EuBall 0 R)
  have heq : (fun a => ∫ x in EuBall a R, f x) = (f ⋆[L, volume] g) := by
    funext a
    rw [convolution_def, ← integral_indicator (measurableSet_EuBall a R)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hx : a - x ∈ EuBall 0 R ↔ x ∈ EuBall a R := by
      simp only [EuBall, mem_ofPred_eq, sub_zero, Esq_sub_comm a x]
    change (EuBall a R).indicator f x = f x * (EuBall 0 R).indicator (fun _ => 1) (a-x)
    by_cases h : x ∈ EuBall a R
    · rw [indicator_of_mem h, indicator_of_mem (hx.mpr h), mul_one]
    · rw [indicator_of_notMem h, indicator_of_notMem (mt hx.mp h), mul_zero]
  rw [heq]
  refine ⟨hf.integrable_convolution L hg, ?_⟩
  rw [integral_convolution L hf hg]
  change (∫ x, f x) * (∫ x, (EuBall 0 R).indicator (fun _ => (1 : ℝ)) x) = _
  rw [integral_indicator (measurableSet_EuBall 0 R), integral_one_EuBall 0 hR]

theorem integrate_double_ball_estimate {f g : Space → ℝ} (hf : Integrable f)
    (hg : Integrable g) {A : ℝ}
    (hl : ∀ a, (∫ x in EuBall a 1, f x) ≤ A * ∫ x in EuBall a 2, g x) :
    (∫ x, f x) ≤ 8*A * ∫ x, g x := by
  obtain ⟨i1,h1⟩ := moving_ball_integrals hf zero_lt_one
  obtain ⟨i2,h2⟩ := moving_ball_integrals hg (show (0 : ℝ) < 2 by norm_num)
  have h := integral_mono i1 (i2.const_mul A) hl
  rw [h1, integral_const_mul, h2] at h
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 4*Real.pi*1^3/3 by positivity)
  linarith only [h]

/-- Unabhängigkeit von der Folge und vom Zentrum durch ein gemeinsames Gesamtbudget K. -/
theorem density_small_of_local_mass {p : Parameters} (s : QuarticDomain p)
    (hi : Integrable (shellData s)) (hr : Integrable (rho2 s))
    {K : ℝ} (hk : (∫ x, shellData s x) ≤ K) {ε : ℝ} (he : 0 < ε)
    (hm : ∀ a : Space, (∫ x in EuBall a 2, density s.1.1 x) ≤ ε^2)
    {C : ℝ} (hC : ∀ i x, |partialD radialWindow i x| ≤ C) :
    (∫ x, rho2 s x) ≤
      ε * (32*(1+unitSobolev*(maskBudgetFactor C*K))*maskBudgetFactor C*K) := by
  have hK : 0 ≤ K := (integral_nonneg (fun x => (shell_positive s x).1)).trans hk
  have hc : 0 ≤ maskBudgetFactor C := zero_le_one.trans (maskBudgetFactor_ge_one C)
  have hs := unitSobolev_nonneg
  have h := integrate_double_ball_estimate hr hi
    (fun a => local_density_fourth s hi hr hk he a (hm a) hC)
  refine h.trans ((mul_le_mul_of_nonneg_left hk (by positivity)).trans_eq ?_)
  ring

theorem local_mass_of_density_gap (p : Parameters) (K : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : QuarticDomain p,
      Integrable (shellData s) → (∫ x, shellData s x) ≤ K →
      Integrable (rho2 s) → δ ≤ (∫ x, rho2 s x) →
      ∃ a : Space, c ≤ ∫ x in EuBall a 2, density s.1.1 x := by
  obtain ⟨C,_,hC⟩ := radialWindow_bound
  let D := 32*(1+unitSobolev*(maskBudgetFactor C*K))*maskBudgetFactor C*K
  let ε := δ / (|D| + 1)
  have he : 0 < ε := by unfold ε; positivity
  have hlt : ε * D < δ := by
    calc
      _ < ε * (|D| + 1) := mul_lt_mul_of_pos_left
        (lt_of_le_of_lt (le_abs_self D) (lt_add_one _)) he
      _ = δ := div_mul_cancel₀ _ (by positivity)
  refine ⟨ε^2, sq_pos_of_pos he, ?_⟩
  intro s hi hk hr hd
  by_contra! h
  exact hlt.not_ge (hd.trans (density_small_of_local_mass s hi hr hk he
    (fun a => (h a).le) hC))

end SSZ.M1
#print axioms SSZ.M1.moving_ball_integrals
#print axioms SSZ.M1.integrate_double_ball_estimate
#print axioms SSZ.M1.density_small_of_local_mass
#print axioms SSZ.M1.local_mass_of_density_gap
