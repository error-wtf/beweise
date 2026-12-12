import korrektur.M1Homogen
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology
noncomputable section
namespace SSZ.M1

def multiplyField (a : ℝ) (f : SegmentProfile) : SegmentProfile where
  y := fun x => a * f.y x
  grad := fun i x => a * f.grad i x
  yL6 := f.yL6.const_mul a
  gradL2 i := (f.gradL2 i).const_mul a
  weak := by
    intro i φ hφ hc
    simp only [mul_assoc, integral_const_mul, f.weak i φ hφ hc, mul_neg]

def fieldK : ℝ := (sobBound 132 ^ 6).toReal

theorem homogeneous_field_aux (f : SegmentProfile) {B : ℝ} (hb : 0 < B)
    (hi : (∫ x, fieldGradientSq f x) ≤ B) :
    (∫ x, f.y x^6) ≤ fieldK * B^3 := by
  let a := (Real.sqrt B)⁻¹
  have ha : a^2 = B⁻¹ := by unfold a; rw [inv_pow, Real.sq_sqrt hb.le]
  have h (i : Fin 3) : (∫ x, (multiplyField a f).grad i x ^ 2) ≤ 132 := by
    have hh : (∫ x, (f.grad i x)^2) ≤ B :=
      (integral_mono (f.gradL2 i).integrable_sq (integrable_fieldGradientSq f)
        (fun x => Finset.single_le_sum (f := fun j => (f.grad j x)^2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ i))).trans hi
    simp only [multiplyField,mul_pow,integral_const_mul,ha]
    rw [inv_mul_eq_div,div_le_iff₀ hb]
    linarith
  have hh := field_six_bound (multiplyField a f) (le_refl 132) h
  have h6 : a^6 = (B^3)⁻¹ := by rw [show (6:ℕ) = 2*3 by decide,pow_mul,ha,inv_pow]
  simp only [multiplyField,mul_pow,integral_const_mul,h6] at hh
  rw [inv_mul_eq_div,div_le_iff₀ (by positivity)] at hh
  exact hh

theorem homogeneous_field (f : SegmentProfile) :
    (∫ x, f.y x^6) ≤ fieldK * (∫ x, fieldGradientSq f x)^3 := by
  let T := ∫ x, fieldGradientSq f x
  have ht : 0 ≤ T := integral_nonneg (fieldGradient_nonnegative f)
  have lim : Tendsto (fun b : ℝ => fieldK*b^3) (𝓝[>] T) (𝓝 (fieldK*T^3)) :=
    (show Continuous (fun b : ℝ => fieldK*b^3) by fun_prop).continuousWithinAt.tendsto
  apply ge_of_tendsto lim
  filter_upwards [self_mem_nhdsWithin] with b hb
  exact homogeneous_field_aux f (ht.trans_lt hb) (le_of_lt hb)

theorem low_shell_mass (p : Parameters) {E : ℝ} (Q : ℝ) (s : QuarticDomain p)
    (he : quarticFunctional p Q s ≤ E) (hy : SafeField s.1.2)
    (h4 : Integrable (fun x => (fieldGradientSq s.1.2 x)^2)) :
    Integrable (shellData s) ∧ (∫ x, shellData s x) ≤
      E + E/((mstar p)^2/16) + E/cTwo p + 16*E/cFour p + fieldK*(E/cTwo p)^3 := by
  let y := s.1.2
  let f := s.1.1
  have a : Integrable (matterGradientSq f) := s.2.1.1.2.2.1
  have b : Integrable (density f) := s.2.1.1.2.1
  have c := integrable_fieldGradientSq y
  have d := integrable_pow_six_of_memLp_six y.yL6
  have G := p.GPos
  have ell := p.ellPos
  have hh : 0 < cTwo p := by unfold cTwo; positivity
  have hq : 0 < cFour p := by unfold cFour; positivity
  have hm := mstar_positive p
  have hj : 0 < weightedNorm f y := s.2.1.2.1
  have hq0 : 0 ≤ Q^2/(4*weightedNorm f y) := by positivity
  have hT := matterT_nonnegative f
  have hV := weightedV_nonnegative p f y
  have h2 := W2_nonnegative p y
  have h4n := W4_nonnegative p y
  change Q^2/(4*weightedNorm f y)+matterT f+weightedV p f y+W2 p y+W4 p y ≤ E at he
  have hb : (∫ x, density f x) ≤ E/((mstar p)^2/16) := by
    rw [le_div_iff₀ (by positivity),mul_comm,← integral_const_mul]
    refine le_trans (b := weightedV p f y) ?_ (by linarith)
    refine integral_mono_ae (b.const_mul _) s.2.1.2.2.2.1 ?_
    filter_upwards [hy] with x hx
    have hw : 1/16 ≤ Real.exp (-2*y.y x) := by
      rw [weight_two]
      exact one_div_le_one_div_of_le (by positivity)
        ((pow_le_pow_left₀ (Real.exp_pos _).le hx.2 2).trans (by norm_num))
    change (mstar p)^2/16*density f x ≤ _
    rw [show (mstar p)^2/16*density f x = 1/16*((mstar p)^2*density f x) by ring]
    exact mul_le_mul hw (concrete_potential_lower p _ (density_nonnegative f x))
      (mul_nonneg (sq_nonneg _) (density_nonnegative _ _)) (Real.exp_pos _).le
  have hc : (∫ x, fieldGradientSq y x) ≤ E/cTwo p := by
    rw [le_div_iff₀ hh,cTwo,← div_eq_mul_one_div]
    exact (show W2 p y ≤ E by linarith)
  have hd : (∫ x, (fieldGradientSq y x)^2) ≤ 16*E/cFour p := by
    have hw : (∫ x, (fieldGradientSq y x)^2) ≤
        16*(∫ x, Real.exp (2*y.y x)*(fieldGradientSq y x)^2) := by
      rw [← integral_const_mul]
      refine integral_mono_ae h4 (s.2.2.const_mul _) ?_
      filter_upwards [hy] with x hx
      have hk : 1 ≤ 16*Real.exp (2*y.y x) := by
        rw [two_mul,Real.exp_add]
        nlinarith [hx.1]
      exact (le_mul_of_one_le_left (sq_nonneg _) hk).trans_eq (mul_assoc ..)
    rw [le_div_iff₀ hq]
    apply (mul_le_mul_of_nonneg_right hw hq.le).trans
    have hW : W4 p y ≤ E := by linarith
    unfold W4 at hW
    unfold cFour
    linarith
  have h6 := (homogeneous_field y).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (integral_nonneg (fieldGradient_nonnegative y)) hc 3)
    (show 0 ≤ fieldK by unfold fieldK; positivity))
  refine ⟨((((a.add b).add c).add h4).add d),?_⟩
  unfold shellData
  rw [integral_add (by exact ((a.add b).add c).add h4) d,
    integral_add (by exact (a.add b).add c) h4,integral_add (by exact a.add b) c,integral_add a b]
  exact add_le_add (add_le_add (add_le_add (add_le_add (show matterT f ≤ E by linarith) hb) hc) hd) h6

end SSZ.M1
#print axioms SSZ.M1.homogeneous_field_aux
#print axioms SSZ.M1.homogeneous_field
#print axioms SSZ.M1.low_shell_mass
