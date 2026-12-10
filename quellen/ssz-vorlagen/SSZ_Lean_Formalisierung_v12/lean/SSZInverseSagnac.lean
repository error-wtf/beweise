import Mathlib

set_option autoImplicit false

noncomputable section

namespace SSZPaper

/-! Conditional metric inversion and rank-one separability. -/
def observedBeta (p m : ℝ) : ℝ := (p-m)/(p+m)
def clockSquare (A B c shift omega : ℝ) : ℝ :=
  A - B/c^2 * (omega-shift)^2

theorem observed_beta_sq (p m : ℝ) (hp : 0 < p) (hm : 0 < m) :
    1 - observedBeta p m ^ 2 = 4*p*m/(p+m)^2 := by
  have h : p+m ≠ 0 := by positivity
  unfold observedBeta
  field_simp [h]
  ring

theorem observed_beta_subunit (p m : ℝ) (hp : 0 < p) (hm : 0 < m) :
    |observedBeta p m| < 1 := by
  have h : 0 < p+m := by positivity
  rw [abs_lt]
  unfold observedBeta
  constructor
  · apply (lt_div_iff₀ h).2
    linarith
  · apply (div_lt_iff₀ h).2
    linarith

theorem direct_segment_factor_square (p m : ℝ) (hp : 0 < p) (hm : 0 < m) :
    ((p+m)/(2*Real.sqrt (p*m)))^2 *
       (1-observedBeta p m ^ 2) = 1 := by
  have hpm : 0 < p*m := mul_pos hp hm
  have hr : 0 < Real.sqrt (p*m) := Real.sqrt_pos.2 hpm
  have hsum : p+m ≠ 0 := by positivity
  rw [observed_beta_sq p m hp hm]
  calc
    ((p+m)/(2*Real.sqrt (p*m)))^2 * (4*p*m/(p+m)^2) =
        (p*m)/(Real.sqrt (p*m))^2 := by
      field_simp [ne_of_gt hr, hsum] <;> ring
    _ = 1 := by rw [Real.sq_sqrt hpm.le]; exact div_self (ne_of_gt hpm)

theorem three_clock_B (A B c shift w : ℝ) (hc : c ≠ 0) (hw : w ≠ 0) :
    c^2*(2*clockSquare A B c shift 0 -
      clockSquare A B c shift w - clockSquare A B c shift (-w))/(2*w^2) = B := by
  unfold clockSquare
  field_simp [hc,hw]
  ring

theorem three_clock_shift (A B c shift w : ℝ)
    (hc : c ≠ 0) (hw : w ≠ 0) (hB : B ≠ 0) :
    c^2*(clockSquare A B c shift w -
       clockSquare A B c shift (-w))/(4*B*w) = shift := by
  unfold clockSquare
  field_simp [hc,hw,hB]
  ring

theorem three_clock_A (A B c shift : ℝ) :
    clockSquare A B c shift 0 + B/c^2 * shift^2 = A := by
  unfold clockSquare
  ring

theorem metric_sagnac_product (D B c b w : ℝ)
    (hc : c ≠ 0) (h₁ : b-w ≠ 0) (h₂ : b+w ≠ 0)
    (h : c^2*D^2 = B*(b^2-w^2)) :
    (D/(b-w))*(D/(b+w)) = B/c^2 := by
  field_simp [hc,h₁,h₂]
  linear_combination h

theorem metric_sagnac_asymmetry (D b w : ℝ)
    (hD : D ≠ 0) (hb : b ≠ 0) (h₁ : b-w ≠ 0) (h₂ : b+w ≠ 0) :
    (D/(b-w)-D/(b+w))/(D/(b-w)+D/(b+w)) = w/b := by
  have hs : D/(b-w)+D/(b+w) ≠ 0 := by
    intro hz
    field_simp [h₁,h₂] at hz
    have hh : D*b=0 := by nlinarith
    exact (mul_ne_zero hD hb) hh
  field_simp [h₁,h₂,hb,hs]
  <;> ring

theorem inverse_lapse (A D b : ℝ) (hb : 1-b^2 ≠ 0)
    (h : D^2 = A*(1-b^2)) :
    D^2/(1-b^2)=A := by
  exact (div_eq_iff hb).2 h

theorem separable_cross_product {X Y : Type*} (a : X → ℝ) (b : Y → ℝ)
    (x₁ x₂ : X) (y₁ y₂ : Y) :
    (a x₁*b y₁)*(a x₂*b y₂) = (a x₁*b y₂)*(a x₂*b y₁) := by
  ring

theorem rank_one_iff {X Y : Type*} (D : X → Y → ℝ) (x₀ : X) (y₀ : Y)
    (h₀ : D x₀ y₀ ≠ 0) :
    (∀ x x' y y', D x y * D x' y' = D x y' * D x' y) ↔
      ∃ a : X → ℝ, ∃ b : Y → ℝ, ∀ x y, D x y = a x * b y := by
  constructor
  · intro h
    refine ⟨fun x => D x y₀, fun y => D x₀ y / D x₀ y₀, ?_⟩
    intro x y
    have hh := h x x₀ y y₀
    field_simp [h₀]
    nlinarith
  · rintro ⟨a,b,h⟩ x x' y y'
    rw [h x y,h x' y',h x y',h x' y]
    ring

theorem positive_rank_one {X Y : Type*} (D : X → Y → ℝ)
    (x₀ : X) (y₀ : Y) (hp : ∀ x y, 0 < D x y)
    (h : ∀ x x' y y', D x y * D x' y' = D x y' * D x' y) :
    ∃ a : X → ℝ, ∃ b : Y → ℝ,
      (∀ x, 0 < a x) ∧ (∀ y, 0 < b y) ∧
        ∀ x y, D x y = a x * b y := by
  refine ⟨fun x => D x y₀, fun y => D x₀ y / D x₀ y₀, ?_, ?_, ?_⟩
  · exact fun x => hp x y₀
  · intro y
    exact div_pos (hp x₀ y) (hp x₀ y₀)
  · intro x y
    have hh := h x x₀ y y₀
    field_simp [ne_of_gt (hp x₀ y₀)]
    nlinarith

end SSZPaper

#print axioms SSZPaper.observed_beta_sq
#print axioms SSZPaper.observed_beta_subunit
#print axioms SSZPaper.direct_segment_factor_square
#print axioms SSZPaper.three_clock_B
#print axioms SSZPaper.three_clock_shift
#print axioms SSZPaper.three_clock_A
#print axioms SSZPaper.metric_sagnac_product
#print axioms SSZPaper.metric_sagnac_asymmetry
#print axioms SSZPaper.inverse_lapse
#print axioms SSZPaper.separable_cross_product
#print axioms SSZPaper.rank_one_iff
#print axioms SSZPaper.positive_rank_one
