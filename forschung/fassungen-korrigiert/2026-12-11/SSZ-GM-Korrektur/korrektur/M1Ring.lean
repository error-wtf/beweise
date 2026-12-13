import korrektur.M1Trennung
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology ENNReal
noncomputable section
namespace SSZ.M1

def shellData {p : Parameters} (u : QuarticDomain p) (x : Space) :=
  matterGradientSq u.1.1 x + density u.1.1 x + fieldGradientSq u.1.2 x +
    (fieldGradientSq u.1.2 x)^2 + (u.1.2.y x)^6

theorem shell_positive {p : Parameters} (s : QuarticDomain p) (x : Space) :
    0 ≤ shellData s x ∧ (s.1.2.y x)^6 ≤ shellData s x := by
  have ht : 0 ≤ matterGradientSq s.1.1 x := by unfold matterGradientSq; positivity
  have hd := density_nonnegative s.1.1 x
  have hf := fieldGradient_nonnegative s.1.2 x
  unfold shellData
  exact ⟨by positivity,le_add_of_nonneg_left (by positivity)⟩

theorem shell_young {r t : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (ht : 0 < t) (y : ℝ) :
    (r*y)^2 + (r*y)^4 ≤ 2*t*r^3 + (1+2/t^2)*y^6 := by
  have h : (r*y)^2 ≤ t*r^3 + y^6/t^2 := by
    rcases le_total (y^2) (t*r) with hh|hh
    · exact le_add_of_le_of_nonneg (by nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg r)])
        (by positivity)
    · refine le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ (by positivity)).mpr ?_)
      nlinarith only [mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) hh 2) (sq_nonneg y)]
  have k : (r*y)^4 ≤ (r*y)^2 + y^6 := by
    rcases le_total (y^2) 1 with hh|hh
    · have h1 : (r*y)^2 ≤ 1 := by
        rw [mul_pow]; exact (mul_le_mul (pow_le_pow_left₀ hr hr1 2) hh
          (sq_nonneg _) (by positivity)).trans (by norm_num)
      nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg (r*y)),
        Even.pow_nonneg (by decide : Even 6) y]
    · have h1 : (r*y)^4 ≤ y^4 := by
        rw [mul_pow]; exact mul_le_of_le_one_left (by positivity) ((pow_le_pow_left₀ hr hr1 4).trans (by norm_num))
      nlinarith only [h1,mul_le_mul_of_nonneg_left hh (show 0 ≤ y^4 by positivity),sq_nonneg (r*y)]
  rw [add_mul (1:ℝ),one_mul,div_mul_eq_mul_div, mul_div_assoc]
  linarith

def shellError {p : Parameters} (u : QuarticDomain p) (S : Set Space) (r : ℝ) :=
  S.indicator (fun x => shellData u x + ((r*u.1.2.y x)^2 + (r*u.1.2.y x)^4))

theorem shell_control {p : Parameters} (u : QuarticDomain p) {S : Set Space}
    (hS : MeasurableSet S) (hf : volume S ≠ ⊤) (hi : IntegrableOn (shellData u) S)
    {r t : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) (ht : 0 < t) :
    Integrable (shellError u S r) ∧ (∫ x, shellError u S r x) ≤
      (2+2/t^2)*(∫ x in S, shellData u x) + 2*t*(volume.real S*r^3) := by
  let c := 2+2/t^2
  let f := fun x => shellData u x + ((r*u.1.2.y x)^2 + (r*u.1.2.y x)^4)
  have a := hi.const_mul c
  have b : IntegrableOn (fun _ => 2*t*r^3) S := integrableOn_const hf
  have h (x : Space) : f x ≤ c*shellData u x + 2*t*r^3 := by
    unfold f c
    linarith only [shell_young hr hr1 ht (u.1.2.y x),
      mul_le_mul_of_nonneg_left (shell_positive u x).2 (show 0 ≤ 1+2/t^2 by positivity)]
  have hn : IntegrableOn f S := by
    have hm := (u.1.2.yL6.aestronglyMeasurable.restrict (s := S)).const_mul r
    exact (a.add b).mono_nonneg (hi.aestronglyMeasurable.add ((hm.pow 2).add (hm.pow 4)))
      (Eventually.of_forall fun x => add_nonneg (shell_positive u x).1 (by positivity))
      (Eventually.of_forall h)
  refine ⟨(integrable_indicator_iff hS).mpr hn,?_⟩
  rw [shellError, integral_indicator hS]
  refine (integral_mono hn (a.add b) h).trans ?_
  change (∫ x in S, c*shellData u x+2*t*r^3) ≤ _
  rw [integral_add a b,integral_const_mul,setIntegral_const,smul_eq_mul]
  unfold c
  exact le_of_eq (by ring)

theorem shell_vanishes {p : Parameters} (u : ℕ → QuarticDomain p) (S : ℕ → Set Space)
    (r : ℕ → ℝ) {B : ℝ} (hb : 0 < B)
    (hd : Tendsto (fun n => ∫ x in S n, shellData (u n) x) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, MeasurableSet (S n) ∧ volume (S n) ≠ ⊤ ∧
      IntegrableOn (shellData (u n)) (S n) ∧ 0 ≤ r n ∧ r n ≤ 1 ∧ volume.real (S n)*(r n)^3 ≤ B) :
    Tendsto (fun n => ∫ x, shellError (u n) (S n) (r n) x) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro a ha
    refine Eventually.of_forall fun n => ha.trans_le (integral_nonneg ?_)
    exact indicator_nonneg fun x _ => add_nonneg (shell_positive _ x).1 (by positivity)
  · intro a ha
    let t := a/(4*B)
    have ht : 0 < t := by unfold t; positivity
    have k : 2*t*B < a := by unfold t; field_simp; linarith
    have lim := (hd.const_mul (2+2/t^2)).add_const (2*t*B)
    rw [mul_zero,zero_add] at lim
    filter_upwards [h,lim.eventually (gt_mem_nhds k)] with n hn hlt
    obtain ⟨hs,hf,hi,hr,hr1,hb1⟩ := hn
    exact (shell_control _ hs hf hi hr hr1 ht).2.trans_lt
      ((add_le_add le_rfl (mul_le_mul_of_nonneg_left hb1 (by positivity))).trans_lt hlt)

end SSZ.M1
#print axioms SSZ.M1.shell_positive
#print axioms SSZ.M1.shell_young
#print axioms SSZ.M1.shell_control
#print axioms SSZ.M1.shell_vanishes
