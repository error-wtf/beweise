import CarmenCore.RapidityChart
import CarmenCore.Sagnac
import RelativePhaseMetric
import DualEulerReconstruction
import SSZMetricReconstruction
noncomputable section
namespace SSZ.V27
open CarmenCore CarmenCore.V25 SSZ.V26.Dual
open scoped MatrixOrder Matrix
def tetra (L : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 4) (j : Fin 3) : ℝ :=
  ![L 0 j + L 1 j + L 2 j, L 0 j - L 1 j - L 2 j,
    -L 0 j + L 1 j - L 2 j, -L 0 j - L 1 j + L 2 j] i

theorem tetra_pullback (L : Matrix (Fin 3) (Fin 3) ℝ) :
    phaseMetricTensor (tetra L) = Lᵀ * L := by
  rw [phaseMetricTensor_projector]
  ext i j
  simp [Matrix.mul_apply, projP, Fin.sum_univ_succ, tetra]
  ring

theorem realize {G : Matrix (Fin 3) (Fin 3) ℝ} (h : G.PosDef) :
    ∃ L, phaseMetricTensor (tetra L) = G := by
  obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp h.posSemidef.nonneg
  exact ⟨L, by rw [tetra_pullback]; simpa [Matrix.star_eq_conjTranspose] using hL.symm⟩

theorem segment_log {a b : ℝ} (ha : 0 < 1+a) (hb : 0 < 1+b) :
    Real.log (1+(a+b+a*b)) = Real.log (1+a) + Real.log (1+b) := by
  rw [← Real.log_mul ha.ne' hb.ne']
  congr 1
  ring

theorem directed {a b T : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < T) :
    chartInverse (a/b) = (a-b)/(a+b) ∧ (dRel a b = dSum a b T ↔ tHarm a b = T) := by
  refine ⟨?_, dRel_eq_dSum_iff_tHarm_eq ha hb ht⟩
  unfold chartInverse
  field_simp

theorem rapidity {b T : ℝ} (hb : |b| < 1) (ht : 0 < T) :
    chartInverse (plusTime T b / minusTime T b) = b := by
  have hm : 0 < 1-b := by linarith [(abs_lt.mp hb).2]
  have hp : 0 < 1+b := by linarith [(abs_lt.mp hb).1]
  rw [(directed (show 0 < plusTime T b by unfold plusTime; positivity)
    (show 0 < minusTime T b by unfold minusTime; positivity) ht).1]
  exact sagnac_normalized T b ht.ne' hm.ne' hp.ne'

theorem binding_square (m Q C t : ℝ) (hc : 0 < C) :
    C*t^2-m*Q*t = C*(t-m*Q/(2*C))^2 - m^2*Q^2/(4*C) := by
  field_simp
  ring

theorem binding_optimal (m Q C t : ℝ) (hc : 0 < C) :
    C*(m*Q/(2*C))^2-m*Q*(m*Q/(2*C)) ≤ C*t^2-m*Q*t := by
  rw [binding_square m Q C _ hc, binding_square m Q C t hc, sub_self]
  nlinarith [mul_nonneg hc.le (sq_nonneg (t-m*Q/(2*C)))]

theorem quartic_chain (y g : ℝ) :
    Real.exp (2*y)*g^4 = 16*(Real.exp (y/2)*g/2)^4 := by
  rw [show 2*y = (4:ℕ)*(y/2) by push_cast; ring, Real.exp_nat_mul]
  ring
end SSZ.V27
