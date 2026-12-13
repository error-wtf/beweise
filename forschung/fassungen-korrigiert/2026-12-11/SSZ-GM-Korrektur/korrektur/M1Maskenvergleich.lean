import korrektur.M1Nichtverschwinden
import korrektur.M1Restschluss

/-!
# Gewichtete Massen der geschnittenen Profile

Ein Übergangsring erlaubt keinen punktweisen Austausch des maskierten
und des ursprünglichen Feldgewichts. Die Differenz beider J-Massen
wird explizit durch die Schalenmasse kontrolliert. Der Beweis setzt
keine Positivität der maskierten J-Masse voraus.
-/
set_option autoImplicit false
open MeasureTheory SSZPaper.Korrektur.Analytic Filter Set
open scoped ContDiff ENNReal Convolution Topology
noncomputable section
namespace SSZ.M1

/-- Die Ladungsdichte des maskierten Profils, auch bei J=0 definiert. -/
def maskedJSite {p : Parameters} (s : QuarticDomain p) (m : Mask) (x : Space) :=
  Real.exp (-4*(maskedField m s.1.2).y x)*density (maskedMatter m s.1.1) x

theorem fourth_weight_interval {y : ℝ} (h : 1/4 ≤ Real.exp y ∧ Real.exp y ≤ 4) :
    1/256 ≤ Real.exp (-4*y) ∧ Real.exp (-4*y) ≤ 256 := by
  rw [neg_mul, Real.exp_neg, show (4:ℝ) = ↑(4:ℕ) by norm_num,
    Real.exp_nat_mul, inv_eq_one_div]
  constructor
  · exact one_div_le_one_div_of_le (by positivity)
      ((pow_le_pow_left₀ (Real.exp_pos _).le h.2 4).trans (by norm_num))
  · rw [div_le_iff₀ (by positivity : 0 < (Real.exp y)^4)]
    linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/4) h.1 4]

theorem maskedJSite_integrable {p : Parameters} (s : QuarticDomain p) (m : Mask)
    (hy : SafeField s.1.2) : Integrable (maskedJSite s m) := by
  let f := maskedMatter m s.1.1
  have b : Integrable (density f) := f.re.fL2.integrable_sq.add f.im.fL2.integrable_sq
  exact (safe_weight (mask_safe m _ hy) b (density_nonnegative f)
    (a := -4) le_rfl (by norm_num)).1

theorem maskedJSite_nonneg {p : Parameters} (s : QuarticDomain p) (m : Mask) (x : Space) :
    0 ≤ maskedJSite s m x := mul_nonneg (Real.exp_pos _).le (density_nonnegative _ _)

theorem maskedJSite_upper {p : Parameters} (s : QuarticDomain p) (m : Mask) (x : Space)
    (hy : 1/4 ≤ Real.exp ((maskedField m s.1.2).y x) ∧ Real.exp ((maskedField m s.1.2).y x) ≤ 4) :
    maskedJSite s m x ≤ 256 * shellData s x := by
  apply mul_le_mul (fourth_weight_interval hy).2 _ (density_nonnegative _ _) (by norm_num)
  rw [mask_density]
  exact (mul_le_of_le_one_left (density_nonnegative _ _)
    (pow_le_one₀ (m.bounds x).1 (m.bounds x).2)).trans (matter_le_shell s x).1

theorem maskJ_range {p : Parameters} (s : QuarticDomain p) (m : Mask) (hy : SafeField s.1.2)
    (hi : Integrable (shellData s)) {K : ℝ} (hk : (∫ x, shellData s x) ≤ K) :
    maskJ m s ∈ Icc 0 (256*K) := by
  refine ⟨integral_nonneg (maskedJSite_nonneg s m), ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left hk (by norm_num : (0 : ℝ) ≤ 256))
  rw [← integral_const_mul]
  exact integral_mono_ae (maskedJSite_integrable s m hy) (hi.const_mul 256)
    ((mask_safe m _ hy).mono fun x hx => maskedJSite_upper s m x hx)

theorem maskJ_floor {p : Parameters} (s : QuarticDomain p) (m : Mask) (hy : SafeField s.1.2)
    {A : Set Space} (ha : MeasurableSet A) (hf : ∀ x ∈ A, m.a x = 1) :
    (1/256) * (∫ x in A, density s.1.1 x) ≤ maskJ m s := by
  have hi := maskedJSite_integrable s m hy
  refine le_trans ?_ (setIntegral_le_integral (s := A) hi
    (Eventually.of_forall (maskedJSite_nonneg s m)))
  rw [← integral_const_mul]
  refine integral_mono_ae (s.2.1.1.2.1.integrableOn.const_mul _) hi.integrableOn ?_
  filter_upwards [ae_restrict_mem ha, ae_restrict_of_ae (mask_safe m _ hy)] with x hx hw
  rw [mask_density, hf x hx, one_pow, one_mul]
  exact mul_le_mul_of_nonneg_right (fourth_weight_interval hw).1 (density_nonnegative _ _)

/-- Massenvergleich für beide Seiten des Rings. Der Betrag der
Differenz ist durch das 256-fache der gesamten Ringmasse beschränkt. -/
theorem maskJ_compare {p : Parameters} (s : QuarticDomain p) (m : Mask) (hy : SafeField s.1.2)
    (hi : Integrable (shellData s)) {A S : Set Space} (ha : MeasurableSet A)
    (hs : MeasurableSet S)
    (hm : ∀ x ∉ S, (x ∈ A → m.a x = 1) ∧ (x ∉ A → m.a x = 0)) :
    |maskJ m s - (∫ x in A, jSite s x)| ≤ 256 * ∫ x in S, shellData s x := by
  have hj : Integrable (jSite s) := s.2.1.2.2.1
  have ik := maskedJSite_integrable s m hy
  change |(∫ x, maskedJSite s m x) - _| ≤ _
  rw [← integral_indicator ha, ← integral_sub ik (hj.indicator ha),
    ← integral_indicator hs, ← integral_const_mul]
  refine abs_integral_le_integral_abs.trans
    (integral_mono_ae (ik.sub (hj.indicator ha)).abs ((hi.indicator hs).const_mul _) ?_)
  filter_upwards [hy, mask_safe m _ hy] with x hx hw
  change |maskedJSite s m x - A.indicator (jSite s) x| ≤ 256*S.indicator (shellData s) x
  by_cases h : x ∈ S
  · rw [indicator_of_mem h, abs_sub_le_iff]
    have hn : 0 ≤ jSite s x := mul_nonneg (Real.exp_pos _).le (density_nonnegative _ _)
    have hu : jSite s x ≤ 256*shellData s x := mul_le_mul (fourth_weight_interval hx).2
      (matter_le_shell s x).1 (density_nonnegative _ _) (by norm_num)
    have hc := maskedJSite_upper s m x hw
    have hl := maskedJSite_nonneg s m x
    by_cases hA : x ∈ A
    · rw [indicator_of_mem hA]
      exact ⟨(sub_le_self _ hn).trans hc, (sub_le_self _ hl).trans hu⟩
    · rw [indicator_of_notMem hA, sub_zero]
      exact ⟨hc, (sub_le_self _ hl).trans (hn.trans hu)⟩
  · rw [indicator_of_notMem h]
    by_cases hA : x ∈ A
    · simp [indicator_of_mem hA, maskedJSite, jSite, maskedField, mask_density, (hm x h).1 hA]
    · simp [indicator_of_notMem hA, maskedJSite, mask_density, (hm x h).2 hA]

end SSZ.M1
#print axioms SSZ.M1.fourth_weight_interval
#print axioms SSZ.M1.maskedJSite_integrable
#print axioms SSZ.M1.maskedJSite_nonneg
#print axioms SSZ.M1.maskedJSite_upper
#print axioms SSZ.M1.maskJ_range
#print axioms SSZ.M1.maskJ_floor
#print axioms SSZ.M1.maskJ_compare
