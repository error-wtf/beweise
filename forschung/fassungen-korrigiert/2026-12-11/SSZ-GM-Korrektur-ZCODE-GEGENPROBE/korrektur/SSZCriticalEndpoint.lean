import korrektur.SSZQuarticPlateau

set_option autoImplicit false
noncomputable section

namespace SSZPaper.Korrektur.Critical

open SSZPaper.Korrektur.Plateau

/-- Charge-squared threshold of an individual admissible configuration. -/
def score {X : Type*} (J H : X → ℝ) (C : ℝ) (x : X) : ℝ :=
  4 * J x * max (C-H x) 0

theorem energy_ge_iff_score_le {X : Type*} (J H : X → ℝ)
    (C s : ℝ) (x : X) (hJ : 0 < J x) (hs : 0 ≤ s) :
    C ≤ energy J H s x ↔ score J H C x ≤ s := by
  have hd : 0 < 4*J x := by positivity
  unfold energy score
  constructor
  · intro h
    have hh : C-H x ≤ s/(4*J x) := by linarith
    have hb := (le_div_iff₀ hd).mp hh
    by_cases hch : 0 ≤ C-H x
    · rw [max_eq_left hch]
      nlinarith
    · rw [max_eq_right (le_of_not_ge hch)]
      simp [hs]
  · intro h
    have hh := mul_le_mul_of_nonneg_left (le_max_left (C-H x) 0) hd.le
    have hb : (C-H x)*(4*J x) ≤ s := by nlinarith
    have hc := (le_div_iff₀ hd).mpr hb
    linarith

theorem all_energy_ge_iff_upper_bound {X : Type*} (J H : X → ℝ)
    (C s : ℝ) (hJ : ∀ x, 0 < J x) (hs : 0 ≤ s) :
    (∀ x, C ≤ energy J H s x) ↔ ∀ x, score J H C x ≤ s := by
  constructor
  · intro h x
    exact (energy_ge_iff_score_le J H C s x (hJ x) hs).mp (h x)
  · intro h x
    exact (energy_ge_iff_score_le J H C s x (hJ x) hs).mpr (h x)

/-- Supremum characterised by upper bounds and approximability, avoiding
    any implicit completeness or nonemptiness assumptions. -/
def SupWitness {X : Type*} (g : X → ℝ) (s : ℝ) : Prop :=
  (∀ x, g x ≤ s) ∧ (∀ eps > 0, ∃ x, s-eps < g x)

theorem exact_threshold_supremum {X : Type*} (J H : X → ℝ)
    (C sStar : ℝ) (hJ : ∀ x, 0 < J x) (hs : 0 < sStar)
    (hplateau : ∀ x, C ≤ energy J H sStar x)
    (hbelow : ∀ t, 0 ≤ t → t < sStar → ∃ x, energy J H t x < C) :
    SupWitness (score J H C) sStar := by
  refine ⟨(all_energy_ge_iff_upper_bound J H C sStar hJ hs.le).mp hplateau, ?_⟩
  intro eps heps
  let t := max 0 (sStar-eps/2)
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : t < sStar := max_lt_iff.mpr ⟨hs, by linarith⟩
  obtain ⟨x,hx⟩ := hbelow t ht0 ht1
  have hsc : t < score J H C x := by
    by_contra hn
    exact (not_le_of_gt hx)
      ((energy_ge_iff_score_le J H C t x (hJ x) ht0).mpr (le_of_not_gt hn))
  have ht2 : sStar-eps/2 ≤ t := le_max_right _ _
  have h3 : sStar-eps ≤ t := by linarith
  exact ⟨x, h3.trans_lt hsc⟩

theorem endpoint_attainment_iff_score {X : Type*} (J H : X → ℝ)
    (C sStar : ℝ) (x : X) (hJ : 0 < J x) (hs : 0 < sStar) :
    energy J H sStar x = C ↔ score J H C x = sStar := by
  have hd : 0 < 4*J x := by positivity
  unfold energy score
  constructor
  · intro h
    have hp : 0 < sStar/(4*J x) := div_pos hs hd
    have hh : 0 ≤ C-H x := by linarith
    rw [max_eq_left hh]
    have he : C-H x = sStar/(4*J x) := by linarith
    rw [he]
    field_simp [hd.ne']
  · intro h
    have hh : 0 ≤ C-H x := by
      by_contra hn
      rw [max_eq_right (le_of_not_ge hn), mul_zero] at h
      linarith
    rw [max_eq_left hh] at h
    have he : C-H x = sStar/(4*J x) := by
      apply (eq_div_iff hd.ne').mpr
      nlinarith
    linarith

theorem endpoint_minimum_iff_supremum {X : Type*} (J H : X → ℝ)
    (C sStar : ℝ) (hJ : ∀ x, 0 < J x) (hs : 0 < sStar)
    (hi : InfimumWitness (energy J H sStar) C) :
    (∃ x, GlobalMinimum (energy J H sStar) x) ↔
      ∃ x, score J H C x = sStar := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨x,(endpoint_attainment_iff_score J H C sStar x (hJ x) hs).mp
      (minimizer_attains_infimum _ C x hi hx)⟩
  · rintro ⟨x,hx⟩
    have he := (endpoint_attainment_iff_score J H C sStar x (hJ x) hs).mpr hx
    refine ⟨x,?_⟩
    intro z
    rw [he]
    exact hi.1 z

/-- Finite secant version of the necessary left-derivative criterion. -/
theorem endpoint_secant_lower {X : Type*} (J H : X → ℝ)
    (C s t e : ℝ) (x : X) (hJ : 0 < J x) (ht : t < s)
    (hx : energy J H s x=C) (hi : InfimumWitness (energy J H t) e) :
    1/(4*J x) ≤ (C-e)/(s-t) := by
  have _hJ := hJ
  have hh := secant_controls_charge_term J H s t e x hi
  rw [hx] at hh
  apply (le_div_iff₀ (sub_pos.mpr ht)).mpr
  calc
    _ = (s-t)/(4*J x) := by ring
    _ ≤ _ := hh

theorem positive_slope_bounds_norm (J L : ℝ)
    (hJ : 0 < J) (hL : 0 < L) (hp : L ≤ 1/(4*J)) :
    J ≤ 1/(4*L) := by
  have h := (le_div_iff₀ (show 0 < 4*J by positivity)).mp hp
  apply (le_div_iff₀ (show 0 < 4*L by positivity)).mpr
  nlinarith

theorem slope_implies_capacity_gap (s L J K H W E : ℝ)
    (hs : 0 ≤ s) (h : L ≤ 1/(4*J))
    (hK : K=s/(4*J)) (hH : W ≤ H) (hE : E=K+H) :
    W ≤ E-s*L := by
  have hh := mul_le_mul_of_nonneg_left h hs
  have he : s*(1/(4*J))=s/(4*J) := by ring
  rw [he] at hh
  linarith

/-- Capacity lower bound from the two complementary radial estimates. -/
theorem capacity_product_bound (a b W : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hW : a+b ≤ W) :
    4*a*b ≤ W^2 := by
  have hh : 0 ≤ W := by linarith
  have hp := mul_nonneg (sub_nonneg.mpr hW) (show 0 ≤ W+(a+b) by linarith)
  nlinarith [sq_nonneg (a-b)]

theorem capacity_virial (W2 W4 : ℝ) (h : W2-W4=0) :
    W2=W4 ∧ W2=(W2+W4)/2 := by
  constructor <;> linarith

/-- A purely algebraic alternative to differentiating the scale energy:
    the scale a minimises a W2 + W4/a only at balance. -/
theorem capacity_scale_minimum (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a) :
    2*W ≤ a*W+W/a := by
  apply le_of_mul_le_mul_right _ ha
  have h : (W/a)*a=W := by field_simp [ha.ne']
  rw [add_mul,h]
  nlinarith [mul_nonneg hW (sq_nonneg (a-1))]


open SSZPaper.Korrektur.Analytic

/-- The optimisation score on the unchanged quartic domain. -/
def quarticScore (p : Parameters) (C : ℝ) (u : QuarticDomain p) : ℝ :=
  score (J4 p) (H4 p) C u

theorem concrete_threshold_iff (p : Parameters) (C Q : ℝ) (u : QuarticDomain p) :
    C ≤ quarticFunctional p Q u ↔ quarticScore p C u ≤ Q^2 := by
  rw [concrete_energy_identity]
  exact energy_ge_iff_score_le (J4 p) (H4 p) C (Q^2) u
    (concrete_J_positive p u) (sq_nonneg Q)

theorem concrete_endpoint_attainment (p : Parameters) (C Q : ℝ)
    (u : QuarticDomain p) (hQ : 0 < Q) :
    quarticFunctional p Q u = C ↔ quarticScore p C u = Q^2 := by
  rw [concrete_energy_identity]
  exact endpoint_attainment_iff_score (J4 p) (H4 p) C (Q^2) u
    (concrete_J_positive p u) (by positivity)

end SSZPaper.Korrektur.Critical

#print axioms SSZPaper.Korrektur.Critical.energy_ge_iff_score_le
#print axioms SSZPaper.Korrektur.Critical.all_energy_ge_iff_upper_bound
#print axioms SSZPaper.Korrektur.Critical.exact_threshold_supremum
#print axioms SSZPaper.Korrektur.Critical.endpoint_attainment_iff_score
#print axioms SSZPaper.Korrektur.Critical.endpoint_minimum_iff_supremum
#print axioms SSZPaper.Korrektur.Critical.endpoint_secant_lower
#print axioms SSZPaper.Korrektur.Critical.positive_slope_bounds_norm
#print axioms SSZPaper.Korrektur.Critical.slope_implies_capacity_gap
#print axioms SSZPaper.Korrektur.Critical.capacity_product_bound
#print axioms SSZPaper.Korrektur.Critical.capacity_virial
#print axioms SSZPaper.Korrektur.Critical.capacity_scale_minimum
#print axioms SSZPaper.Korrektur.Critical.concrete_threshold_iff
#print axioms SSZPaper.Korrektur.Critical.concrete_endpoint_attainment
