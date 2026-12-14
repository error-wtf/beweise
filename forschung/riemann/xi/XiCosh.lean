import XiKernel

/-!
Half-line normalization and unconditional strict sign on the real axis.
-/
noncomputable section
namespace RHPhaseParity
open Complex Set Filter MeasureTheory RiemannXiKernel
open scoped ComplexConjugate Topology

/-- The factor 4 consists of 2 for the half-ξ Mellin convention and 2 for
pairing positive and negative integration variables. -/
def thetaWeight (v : ℝ) : ℝ := 4 * k v

theorem thetaWeight_pos (v : ℝ) : 0 < thetaWeight v :=
  mul_pos (by norm_num) (k_pos v)

theorem half_line (n : ℕ) (z : ℂ) :
    IntegrableOn (fun v => 2 * (moment n z v + moment n z (-v))) (Ioi 0) ∧
    iteratedDeriv n X z = ∫ v in Ioi (0 : ℝ), 2 * (moment n z v + moment n z (-v)) := by
  have hp := moment_int n z
  have hm := hp.comp_neg
  refine ⟨((hp.add hm).const_mul 2).integrableOn, ?_⟩
  have he := integral_add_compl (measurableSet_Ioi (a := (0:ℝ))) hp
  rw [compl_Ioi] at he
  rw [moment_rep, integral_const_mul, integral_add hp.integrableOn hm.integrableOn,
    integral_comp_neg_Ioi 0 (moment n z), neg_zero, he]

theorem X_cosh (z : ℂ) :
    IntegrableOn (fun v : ℝ => (thetaWeight v : ℂ)*cosh (z*v)) (Ioi 0) ∧
    X z = ∫ v in Ioi (0 : ℝ), (thetaWeight v : ℂ)*cosh (z*v) := by
  have he : (fun v : ℝ => (thetaWeight v : ℂ)*cosh (z*v)) =
      (fun v => 2 * (moment 0 z v + moment 0 z (-v))) := by
    funext v
    unfold thetaWeight moment Complex.cosh
    rw [k_even, ofReal_neg, mul_neg]
    push_cast
    ring
  simpa only [he, iteratedDeriv_zero] using half_line 0 z

theorem X_sinh (z : ℂ) :
    IntegrableOn (fun v : ℝ => (thetaWeight v : ℂ)*v*sinh (z*v)) (Ioi 0) ∧
    deriv X z = ∫ v in Ioi (0 : ℝ), (thetaWeight v : ℂ)*v*sinh (z*v) := by
  have he : (fun v : ℝ => (thetaWeight v : ℂ)*v*sinh (z*v)) =
      (fun v => 2 * (moment 1 z v + moment 1 z (-v))) := by
    funext v
    unfold thetaWeight moment Complex.sinh
    rw [k_even, ofReal_neg, mul_neg]
    push_cast
    ring
  simpa only [he, iteratedDeriv_one] using half_line 1 z

theorem X_deriv_real_pos {x : ℝ} (hx : 0 < x) : 0 < (deriv X x).re := by
  let f (v : ℝ) := thetaWeight v * v * Real.sinh (x*v)
  have he : (fun v : ℝ => (thetaWeight v:ℂ)*v*sinh (x*v)) =
      (fun v => (f v:ℂ)) := by funext v; simp [f]
  have hi := X_sinh x
  rw [he, integral_complex_ofReal] at hi
  rw [hi.2, ofReal_re]
  have hp (v : ℝ) (hv : v ∈ Ioi (0:ℝ)) : 0 < f v :=
    mul_pos (mul_pos (thetaWeight_pos _) hv) (Real.sinh_pos_iff.mpr (mul_pos hx hv))
  apply (setIntegral_pos_iff_support_of_nonneg_ae _ _).mpr
  · have hs : Ioi (0:ℝ) ⊆ Function.support f ∩ Ioi 0 :=
      fun v hv => ⟨(hp v hv).ne', hv⟩
    exact lt_of_lt_of_le (by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top) (measure_mono hs)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv using (hp v hv).le
  · exact (Integrable.re hi.1)

theorem P_real_pos {x : ℝ} (hx : 0 < x) : 0 < P x 0 := by
  have him := conj_eq_iff_im.mp (show conj (X x) = X x by rw [← X_conj, conj_ofReal])
  rw [P, ofReal_zero, zero_mul, add_zero, mul_re, conj_re, conj_im, him, neg_zero, mul_zero,
    sub_zero]
  exact mul_pos (X_deriv_real_pos hx) (X_real_pos x)

theorem P_continuous : Continuous (fun p : ℝ × ℝ => P p.1 p.2) := by
  unfold P
  have h := X_entire.continuous
  have h' := X_entire.deriv.continuous
  have hp : Continuous (fun p : ℝ × ℝ => (p.1:ℂ)+p.2*I) := by fun_prop
  exact continuous_re.comp ((h'.comp hp).mul (continuous_star.comp (h.comp hp)))

theorem P_near_real {x : ℝ} (hx : 0 < x) :
    ∀ᶠ p in 𝓝 (x,(0:ℝ)), 0 < P p.1 p.2 :=
  P_continuous.continuousAt.eventually (lt_mem_nhds (P_real_pos hx))

end RHPhaseParity
#print axioms RHPhaseParity.thetaWeight_pos
#print axioms RHPhaseParity.half_line
#print axioms RHPhaseParity.X_cosh
#print axioms RHPhaseParity.X_sinh
#print axioms RHPhaseParity.X_deriv_real_pos
#print axioms RHPhaseParity.P_real_pos
#print axioms RHPhaseParity.P_continuous
#print axioms RHPhaseParity.P_near_real
