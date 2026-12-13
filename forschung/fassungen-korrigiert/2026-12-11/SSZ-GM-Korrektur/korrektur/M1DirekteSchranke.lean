import korrektur.SSZClosureLogic
import korrektur.M1LapseClip
import korrektur.M1MorreyMixed
noncomputable section
open MeasureTheory Set Filter SSZPaper.Korrektur.Analytic
open scoped Topology NNReal
namespace SSZ.M1

def directC (p : Parameters) : ℝ := 81*Real.sqrt 3*p.G/(32*p.ell)

theorem directC_pos (p : Parameters) : 0 < directC p := by
  have := p.GPos
  have := p.ellPos
  unfold directC
  positivity

theorem cappedSlope_abs (b t : ℝ) : |cappedSlope b t| ≤ Real.exp (b/2)/2 := by
  unfold cappedSlope
  split_ifs with h
  · rw [abs_of_pos (by positivity)]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by norm_num)
  · rw [abs_zero]; positivity

theorem cappedSlope_fourth (b t : ℝ) : (cappedSlope b t)^4 ≤ (1/16)*Real.exp (2*t) := by
  unfold cappedSlope
  split_ifs
  · rw [exp_quarter]; ring_nf; exact le_rfl
  · simp; positivity

theorem cappedHalfExp_cube (p : Parameters) (u : QuarticDomain p) (b : ℝ) (hb : 0 ≤ b) :
    ∀ᵐ x ∂volume, |cappedHalfExp b (u.1.2.y x)|^3 ≤
      Real.exp (b/2) * directC p * (W2 p u.1.2 + W4 p u.1.2) := by
  let y := u.1.2
  let a := Real.exp (b/2)/2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  let g := fun i x => cappedSlope b (y.y x) * y.grad i x
  have hgrad := cappedHalfExp_weakGradient y b hb
  have hBm : Measurable (cappedSlope b) := Measurable.ite measurableSet_Iio (by fun_prop) measurable_const
  have hd := hBm.comp_aemeasurable y.yL6.aestronglyMeasurable.aemeasurable |>.aestronglyMeasurable
  have hg (i) : AEStronglyMeasurable (g i) volume := hd.mul (y.gradL2 i).aestronglyMeasurable
  have hc := cappedHalfExp_lipschitz b
  have hv : MemLp (fun x => cappedHalfExp b (y.y x)) 6 volume := by
    have H := y.yL6.const_mul a
    apply H.mono (hc.continuous.comp_aestronglyMeasurable y.yL6.aestronglyMeasurable)
    filter_upwards with x
    have h := hc.dist_le_mul (y.y x) 0
    change |cappedHalfExp b (y.y x) - cappedHalfExp b 0| ≤ a * |y.y x - 0| at h
    simpa [Real.norm_eq_abs, Real.dist_eq, cappedHalfExp, min_eq_left hb, abs_mul, abs_of_nonneg ha,a] using h
  have h6 := integrable_pow_six_of_memLp_six hv
  have hG x : gnormSq g x = (cappedSlope b (y.y x))^2 * fieldGradientSq y x :=
    gnormSq_scale (fun z => cappedSlope b (y.y z)) y.grad x
  have hfield := integrable_fieldGradientSq y
  have hW : Integrable (fun x => Real.exp (2*y.y x)*(fieldGradientSq y x)^2) := u.2.2
  have hmeas := gnormSq_aestronglyMeasurable hg
  have I := integral_le_const_mul_of_ae_le (gnormSq g) _ (a^2) hmeas hfield
    (Eventually.of_forall (gnormSq_nonneg g)) (Eventually.of_forall fun x => by
      rw [hG]; apply mul_le_mul_of_nonneg_right _ (gnormSq_nonneg y.grad x)
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) ha).2 (cappedSlope_abs b (y.y x)))
  have J := integral_le_const_mul_of_ae_le (fun x => (gnormSq g x)^2) _ (1/16) (hmeas.pow 2) hW
    (Eventually.of_forall fun x => sq_nonneg _) (Eventually.of_forall fun x => by
      rw [hG, mul_pow, ← pow_mul, show 2*2=4 by decide, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (cappedSlope_fourth _ _) (sq_nonneg _))
  have hm := morreyMixed _ _ hv.aestronglyMeasurable hg (by simpa only [abs_pow_six] using h6) I.1 J.1 hgrad
  have hGp := p.GPos
  have hlp := p.ellPos
  have hF : ∫ x, fieldGradientSq y x = 8*Real.pi*p.G * W2 p y := by unfold W2; field_simp
  have hE : ∫ x, Real.exp (2*y.y x)*(fieldGradientSq y x)^2 = (8*Real.pi*p.G/p.ell^2)*W4 p y := by
    unfold W4; field_simp
  have hI := Real.sqrt_le_sqrt I.2
  rw [sqrt_sq_mul _ _ ha] at hI
  have hJ := Real.sqrt_le_sqrt J.2
  rw [show (1/16:ℝ) = (1/4:ℝ)^2 by norm_num, sqrt_sq_mul _ _ (by norm_num)] at hJ
  have hnn : 0 ≤ ∫ x, fieldGradientSq y x := integral_nonneg fun x => gnormSq_nonneg y.grad x
  have hK : 0 ≤ morreyK := by unfold morreyK; positivity
  filter_upwards [hm] with x hx
  apply hx.trans
  calc _ ≤ morreyK * (a*Real.sqrt (∫ x, fieldGradientSq y x)) *
            ((1/4)*Real.sqrt (∫ x, Real.exp (2*y.y x)*(fieldGradientSq y x)^2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hI hK) hJ (Real.sqrt_nonneg _) (by positivity)
       _ = (morreyK*a/4)*(8*Real.pi*p.G/p.ell)*Real.sqrt (W2 p y*W4 p y) := by
          rw [show ∀ z w : ℝ, morreyK*(a*z)*(1/4*w)=(morreyK*a/4)*(z*w) by intros; ring,
              ← Real.sqrt_mul hnn, hF, hE, show (8*Real.pi*p.G*W2 p y)*((8*Real.pi*p.G/p.ell^2)*W4 p y) =
                (8*Real.pi*p.G/p.ell)^2*(W2 p y*W4 p y) by field_simp,
              sqrt_sq_mul _ _ (by positivity)]; ring
       _ ≤ (morreyK*a/4)*(8*Real.pi*p.G/p.ell)*((W2 p y + W4 p y)/2) :=
          mul_le_mul_of_nonneg_left (sqrt_mul_le_add _ _ (W2_nonnegative p y) (W4_nonnegative p y)) (by positivity)
       _ = _ := by change _ = Real.exp (b/2) * directC p * (W2 p y + W4 p y); unfold morreyK directC a; field_simp; ring

theorem direct_lapse_cube (p : Parameters) : LapseCubeEstimate p (directC p) := by
  intro u
  filter_upwards [cappedHalfExp_cube p u 0 le_rfl] with x hx
  have he (t : ℝ) : max 0 (1-Real.exp (t/2)) = |cappedHalfExp 0 t| := by
    by_cases h : t ≤ 0
    · have h' : Real.exp (t/2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      simp [cappedHalfExp, min_eq_left h, max_eq_right (sub_nonneg.mpr h'), abs_of_nonpos (sub_nonpos.mpr h')]
    · have h' : 1 ≤ Real.exp (t/2) := Real.one_le_exp_iff.mpr (by linarith)
      simp [cappedHalfExp, min_eq_right (le_of_not_ge h), max_eq_left (sub_nonpos.mpr h')]
  simpa only [he, zero_div, Real.exp_zero, one_mul] using hx

theorem direct_two_sided (p : Parameters) (Q : ℝ) : TwoSidedMorreyCubeBound p Q (2 * directC p) := by
  intro u
  let b := 2*Real.log 2
  have h0 : 0 ≤ b := by dsimp [b]; positivity
  have he : Real.exp (b/2) = 2 := by simp [b, Real.exp_log (by norm_num : (0:ℝ)<2)]
  have hid t : cappedHalfExp b t = min 1 (Real.exp (t/2)-1) := by
    by_cases ht : t ≤ b
    · have h := Real.exp_le_exp.mpr (show t/2 ≤ b/2 by linarith)
      rw [he] at h
      simp [cappedHalfExp, min_eq_left ht, min_eq_right (show Real.exp (t/2)-1 ≤ 1 by linarith)]
    · have h := Real.exp_le_exp.mpr (show b/2 ≤ t/2 by linarith)
      rw [he] at h
      simp [cappedHalfExp, min_eq_right (le_of_not_ge ht), he, min_eq_left (show 1 ≤ Real.exp (t/2)-1 by linarith)]
      norm_num
  filter_upwards [cappedHalfExp_cube p u b h0] with x hx
  rw [hid, he] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left (quartic_energy_ge p Q u) (mul_nonneg (by norm_num) (directC_pos p).le))

theorem direct_low_energy_two_sided (p : Parameters) (Q : ℝ) (u : QuarticDomain p)
    (hE : quarticFunctional p Q u ≤ 1/(8*(2*directC p))) :
    ∀ᵐ x ∂volume, 1/4 ≤ Real.exp (u.1.2.y x) ∧ Real.exp (u.1.2.y x) ≤ 9/4 :=
  two_sided_lapse_from_morrey p Q _ (mul_pos (by norm_num) (directC_pos p))
    (direct_two_sided p Q) u hE

theorem direct_energy_gap (p : Parameters) {Q : ℝ} (hQ : 0 < Q) (u : QuarticDomain p) :
    min (4*p.ell/(81*Real.sqrt 3*p.G)) (mstar p*Q/4) ≤ quarticFunctional p Q u := by
  have h := quartic_functional_gap p Q _ (morrey_cube_yields_lapse p Q _ (directC_pos p)
    (morreyCubeBound_of_lapse_cube p (directC_pos p).le (direct_lapse_cube p) Q hQ)) u
  convert h using 2
  unfold directC
  field_simp [p.ellPos.ne', p.GPos.ne', (Real.sqrt_pos.2 (by norm_num : (0:ℝ)<3)).ne']
  ring

def positiveLapse (t : ℝ) : ℝ := max 0 (Real.exp (t/2)-1)

/-- Countably many caps give one common set of full measure before the cap is chosen pointwise. -/
theorem global_positive_lapse (p : Parameters) (u : QuarticDomain p) :
    ∀ᵐ x ∂volume, (positiveLapse (u.1.2.y x))^3 / (1 + positiveLapse (u.1.2.y x)) ≤
      directC p * (W2 p u.1.2 + W4 p u.1.2) := by
  let E := directC p * (W2 p u.1.2 + W4 p u.1.2)
  have hE : 0 ≤ E := mul_nonneg (directC_pos p).le (add_nonneg (W2_nonnegative ..) (W4_nonnegative ..))
  have hall := ae_all_iff.mpr (fun q : ℚ => cappedHalfExp_cube p u (max 0 (q:ℝ)) (le_max_left ..))
  filter_upwards [hall] with x hx
  let t := u.1.2.y x
  change positiveLapse t ^ 3 / (1 + positiveLapse t) ≤ E
  by_cases ht : 0 ≤ t
  · have hh (r : ℝ) : |cappedHalfExp (max 0 r) t|^3 ≤ Real.exp (max 0 r/2)*directC p*(W2 p u.1.2 + W4 p u.1.2) := by
      apply Rat.denseRange_cast.induction_on (p := fun r : ℝ => |cappedHalfExp (max 0 r) t|^3 ≤
        Real.exp (max 0 r/2)*directC p*(W2 p u.1.2 + W4 p u.1.2)) r
      · apply isClosed_le
        · unfold cappedHalfExp; fun_prop
        · fun_prop
      · exact hx
    have H := hh t
    have hp : 0 ≤ Real.exp (t/2)-1 := sub_nonneg.mpr (Real.one_le_exp_iff.mpr (by linarith))
    simp only [cappedHalfExp, max_eq_right ht, min_self, abs_of_nonneg hp] at H
    rw [positiveLapse, max_eq_right hp, div_le_iff₀ (by linarith)]
    dsimp [E]
    linarith only [H]
  · have h := Real.exp_le_one_iff.mpr (show t/2 ≤ 0 by linarith)
    simpa [positiveLapse, max_eq_left (sub_nonpos.mpr h)] using hE

theorem global_field_upper (p : Parameters) (Q E : ℝ) (u : QuarticDomain p)
    (hu : quarticFunctional p Q u ≤ E) :
    ∀ᵐ x ∂volume, u.1.2.y x ≤ 2*Real.log (2+Real.sqrt (2*directC p*E)) := by
  have h0 := directC_pos p
  have he := (quartic_energy_ge p Q u).trans hu
  have he0 : 0 ≤ E := (add_nonneg (W2_nonnegative ..) (W4_nonnegative ..)).trans he
  filter_upwards [global_positive_lapse p u] with x hx
  let t := u.1.2.y x
  let s := positiveLapse t
  have hs : 0 ≤ s := le_max_left .. 
  have H : s^3 ≤ (directC p*E)*(1+s) :=
    (div_le_iff₀ (by linarith : 0 < 1+s)).mp (hx.trans (mul_le_mul_of_nonneg_left he h0.le))
  have hs' : s ≤ 1 + Real.sqrt (2*directC p*E) := by
    by_cases h : s ≤ 1
    · linarith [Real.sqrt_nonneg (2*directC p*E)]
    · have hpos : 0 < s := by linarith
      have h2 : s^2 ≤ 2*directC p*E := by
        apply le_of_mul_le_mul_right _ hpos
        nlinarith [mul_nonneg (mul_nonneg h0.le he0) (show 0 ≤ s-1 by linarith)]
      have h3 := (Real.le_sqrt hs (by positivity : 0 ≤ 2*directC p*E)).2 h2
      linarith
  have h1 : Real.exp (t/2) - 1 ≤ s := le_max_right .. 
  have hh : Real.exp (t/2) ≤ 2+Real.sqrt (2*directC p*E) := by linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hh
  rw [Real.log_exp] at hlog
  change t ≤ _
  linarith

end SSZ.M1

#print axioms SSZ.M1.directC_pos
#print axioms SSZ.M1.cappedSlope_abs
#print axioms SSZ.M1.cappedSlope_fourth
#print axioms SSZ.M1.cappedHalfExp_cube
#print axioms SSZ.M1.direct_lapse_cube
#print axioms SSZ.M1.direct_two_sided
#print axioms SSZ.M1.direct_low_energy_two_sided
#print axioms SSZ.M1.direct_energy_gap
#print axioms SSZ.M1.global_positive_lapse
#print axioms SSZ.M1.global_field_upper
