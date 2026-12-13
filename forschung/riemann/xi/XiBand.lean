import XiCosh

/-!
A strict explicit band via two exact real moments of the same theta kernel.
The cosine loss and the horizontal change share one hyperbolic difference.
-/
noncomputable section
namespace RHPhaseParity
open Complex Set Filter MeasureTheory ThetaXiContinuation
open scoped ComplexConjugate Topology

/-- Real half-line integrand for X(x+it). -/
def realTerm (x t v : ℝ) : ℝ := thetaWeight v * (Real.cosh (x*v)*Real.cos (t*v))

theorem cosh_re (x t v : ℝ) :
    (cosh ((x+t*I)*v)).re = Real.cosh (x*v)*Real.cos (t*v) := by
  let z := ((x:ℂ)+t*I)*v
  have hr : z.re = x*v := by simp [z, mul_re]
  have hi : z.im = t*v := by simp [z, mul_im]
  change (cosh z).re = _
  rw [Complex.cosh, div_ofNat_re, add_re, exp_re, exp_re, neg_re, neg_im, hr, hi, Real.cos_neg,
    Real.cosh_eq]
  ring

theorem real_rep (x t : ℝ) :
    IntegrableOn (realTerm x t) (Ioi 0) ∧
    (X (x+t*I)).re = ∫ v in Ioi (0 : ℝ), realTerm x t v := by
  have h := X_cosh (x+t*I)
  have he : realTerm x t = fun v : ℝ => ((thetaWeight v:ℂ)*cosh ((x+t*I)*v)).re := by
    funext v
    unfold realTerm
    rw [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, cosh_re]
  rw [h.2, he]
  exact ⟨Integrable.re h.1, (integral_re h.1).symm⟩

theorem cosh_gap (u : ℝ) :
    Real.cosh (3*u)-Real.cosh u = 4*Real.cosh u * Real.sinh u^2 := by
  rw [Real.cosh_three_mul, Real.sinh_sq]
  ring

theorem cosh_gap_horizontal (u : ℝ) :
    Real.cosh u-1 ≤ (Real.cosh (3*u)-Real.cosh u)/8 := by
  have hc := Real.one_le_cosh u
  rw [cosh_gap, Real.sinh_sq]
  nlinarith [mul_nonneg (sub_nonneg.mpr hc)
    (show 0 ≤ (Real.cosh u-1)*(Real.cosh u+2) from
      mul_nonneg (sub_nonneg.mpr hc) (by linarith))]

theorem cosh_gap_vertical (v : ℝ) :
    Real.cosh (v/2) * v^2 ≤ Real.cosh (3*(v/2))-Real.cosh (v/2) := by
  have hs : |v/2| ≤ |Real.sinh (v/2)| := by
    rw [Real.abs_sinh]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg _)
  rw [cosh_gap]
  have hv : v^2 ≤ 4 * Real.sinh (v/2)^2 := by
    nlinarith [sq_le_sq.mpr hs]
  nlinarith only [mul_le_mul_of_nonneg_left hv (Real.cosh_pos (v/2)).le]

theorem cosh_cos_lower {x : ℝ} (hx : |x| ≤ 1/2) (t v : ℝ) :
    Real.cosh ((1/2)*v) -
      (1/8+t^2/2)*(Real.cosh ((3/2)*v)-Real.cosh ((1/2)*v)) ≤
    Real.cosh (x*v)*Real.cos (t*v) := by
  have hxv : Real.cosh (x*v) ≤ Real.cosh (v/2) := by
    rw [Real.cosh_le_cosh, abs_mul, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith [mul_le_mul_of_nonneg_right hx (abs_nonneg v)]
  have hh := cosh_gap_horizontal (v/2)
  have hv : Real.cosh (x*v) * v^2 ≤ Real.cosh (3*(v/2))-Real.cosh (v/2) :=
    (mul_le_mul_of_nonneg_right hxv (sq_nonneg v)).trans (cosh_gap_vertical v)
  have hc := mul_le_mul_of_nonneg_left (Real.one_sub_sq_div_two_le_cos (x := t*v))
    (Real.cosh_pos (x*v)).le
  rw [show (1/2:ℝ)*v = v/2 by ring, show (3/2:ℝ)*v = 3*(v/2) by ring]
  nlinarith only [hc, Real.one_le_cosh (x*v), hh, mul_le_mul_of_nonneg_left hv (sq_nonneg t)]

theorem X_real_moments :
    (X ((1/2:ℝ)+((0:ℝ):ℂ)*I)).re = 1/2 ∧
    (X ((3/2:ℝ)+((0:ℝ):ℂ)*I)).re = Real.pi/6 := by
  simp only [ofReal_zero, zero_mul, add_zero, ofReal_div, ofReal_one, ofReal_ofNat, X,
    show (1:ℂ)/2 + 1/2 = 1 by norm_num, show (1:ℂ)/2 + 3/2 = 2 by norm_num]
  rw [xi_at_poles.2, xi, mellinExtension_two, div_ofNat_re, one_re, mul_re, re_ofNat, im_ofNat,
    zero_mul, sub_zero, div_ofNat_re, ofReal_re]
  constructor <;> ring

/-- Uniform in the closed critical strip and valid for arbitrary height.
A negative lower bound at large t does not establish a sign there. -/
theorem X_real_lower {x : ℝ} (hx : |x| ≤ 1/2) (t : ℝ) :
    1/2 - (1/8+t^2/2)*(Real.pi/6-1/2) ≤ (X (x+t*I)).re := by
  let c := 1/8 + t^2/2
  have ha := (real_rep (1/2) 0).1
  have hb := (real_rep (3/2) 0).1
  have hs : IntegrableOn (fun v => realTerm (3/2) 0 v - realTerm (1/2) 0 v) (Ioi 0) :=
    Integrable.sub hb ha
  have h : (∫ v in Ioi (0:ℝ), realTerm (1/2) 0 v -
      c*(realTerm (3/2) 0 v - realTerm (1/2) 0 v)) ≤
      ∫ v in Ioi (0:ℝ), realTerm x t v := by
    refine integral_mono (Integrable.sub ha (Integrable.const_mul hs c)) (real_rep x t).1 ?_
    intro v
    change realTerm (1/2) 0 v - c*(realTerm (3/2) 0 v - realTerm (1/2) 0 v) ≤ realTerm x t v
    simp only [realTerm, zero_mul, Real.cos_zero, mul_one, c]
    convert mul_le_mul_of_nonneg_left (cosh_cos_lower hx t v) (thetaWeight_pos v).le using 1
    ring
  rw [integral_sub ha (Integrable.const_mul hs c), integral_const_mul, integral_sub hb ha,
    ← (real_rep _ _).2, ← (real_rep _ _).2, ← (real_rep _ _).2, X_real_moments.1,
    X_real_moments.2] at h
  exact h

theorem X_band {x t : ℝ} (hx : |x| ≤ 1/2) (ht : |t| ≤ 649/100) :
    1/40000 < (X (x+t*I)).re := by
  have ht2 : t^2 ≤ (649/100:ℝ)^2 := sq_le_sq.mpr (ht.trans (le_abs_self _))
  have hp := mul_lt_mul_of_pos_left Real.pi_lt_d4 (show 0 < 1/8+t^2/2 by positivity)
  apply lt_of_lt_of_le _ (X_real_lower hx t)
  linarith only [ht2, hp]

theorem xi_band {s : ℂ} (hl : 0 ≤ s.re) (hr : s.re ≤ 1) (ht : |s.im| ≤ 649/100) :
    1/40000 < (xi s).re := by
  have h := X_band (x := s.re - 1/2) (abs_le.mpr ⟨by linarith, by linarith⟩) ht
  rw [X, show (1:ℂ)/2 + (↑(s.re-1/2) + s.im*I) = s by
    rw [ofReal_sub, ofReal_div, ofReal_one, ofReal_ofNat]
    linear_combination re_add_im s] at h
  exact h

theorem zeta_zero_height {s : ℂ} (hz : riemannZeta s = 0)
    (htr : ¬ ∃ n : ℕ, s = -2 * (n + 1)) (h1 : s ≠ 1) : 649/100 < |s.im| := by
  have h := (xi_zero_iff_nontrivial s).mpr ⟨hz,htr,h1⟩
  obtain ⟨hl,hr⟩ := xi_zero_strip h
  by_contra! hsmall
  have he := xi_band hl.le hr.le hsmall
  rw [h, zero_re] at he
  norm_num at he

theorem rh_iff_high :
    RiemannHypothesis ↔ ∀ s : ℂ, 1/2 < s.re → s.re < 1 → 649/100 < s.im → xi s ≠ 0 := by
  constructor
  · intro rh s hl _ _ hz
    obtain ⟨ha,hb,hc⟩ := (xi_zero_iff_nontrivial _).mp hz
    exact hl.ne' (rh s ha hb hc)
  · intro h
    apply RiemannChallengeAdapter.rh_iff_halfXi_above_one_fifth.mpr
    intro s hl hr ht hz
    have he : xi s = 0 := mul_eq_zero_of_right _ hz
    obtain ⟨ha,hb,hc⟩ := (xi_zero_iff_nontrivial _).mp he
    have hi := zeta_zero_height ha hb hc
    rw [abs_of_pos (by linarith : 0 < s.im)] at hi
    exact h s hl hr hi he

theorem rh_of_P_high
    (h : ∀ x t : ℝ, 0 < x → x < 1/2 → 649/100 < t → 0 ≤ P x t) : RiemannHypothesis := by
  apply rh_iff_high.mpr
  intro s hl hr ht hz
  apply X_nonzero_of_P (t := s.im) (R := 1/2) (a := s.re-1/2)
    (by linarith) (by linarith) (fun x hx hr => h x s.im hx hr ht)
  rw [X, show (1:ℂ)/2 + (↑(s.re-1/2) + s.im*I) = s by
    rw [ofReal_sub, ofReal_div, ofReal_one, ofReal_ofNat]
    linear_combination re_add_im s]
  exact hz

end RHPhaseParity
#print axioms RHPhaseParity.cosh_re
#print axioms RHPhaseParity.real_rep
#print axioms RHPhaseParity.cosh_gap
#print axioms RHPhaseParity.cosh_gap_horizontal
#print axioms RHPhaseParity.cosh_gap_vertical
#print axioms RHPhaseParity.cosh_cos_lower
#print axioms RHPhaseParity.X_real_moments
#print axioms RHPhaseParity.X_real_lower
#print axioms RHPhaseParity.X_band
#print axioms RHPhaseParity.xi_band
#print axioms RHPhaseParity.zeta_zero_height
#print axioms RHPhaseParity.rh_iff_high
#print axioms RHPhaseParity.rh_of_P_high
