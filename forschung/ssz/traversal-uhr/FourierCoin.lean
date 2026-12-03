import ReferenceQuantumWalk
import TraversalClock
open Matrix Filter Topology
namespace FourierCoin
/-- Counterpropagating Fourier shifts, in cosine/sine coordinates. -/
noncomputable def U (t q : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.diagonal ![(Real.cos q : ℂ)+Complex.I*Real.sin q,
    (Real.cos q : ℂ)-Complex.I*Real.sin q] * ReferenceQuantumWalk.coin t

theorem traceU (t q : ℝ) : (U t q).trace = 2*(Real.cos t : ℂ)*Real.cos q := by
  simp [U,Matrix.trace,ReferenceQuantumWalk.coin,Fin.sum_univ_two,Matrix.diag]; ring

theorem detU (t q : ℝ) : (U t q).det=1 := by
  have trig (v:ℝ) : (Real.cos v:ℂ)^2+(Real.sin v:ℂ)^2=1 := by exact_mod_cast Real.cos_sq_add_sin_sq v
  have hI := Complex.I_sq
  rw [U,Matrix.det_mul,Matrix.det_fin_two,Matrix.det_fin_two]
  simp [ReferenceQuantumWalk.coin]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have i2 := Complex.I_mul_I
  calc _ = (((Real.cos q:ℂ)^2+(Real.sin q:ℂ)^2)*((Real.cos t:ℂ)^2+(Real.sin t:ℂ)^2)) := by linear_combination (norm := ring_nf) -(Real.sin q:ℂ)^2*((Real.cos t:ℂ)^2-Complex.I^2*(Real.sin t:ℂ)^2)*hI - ((Real.cos q:ℂ)^2+(Real.sin q:ℂ)^2)*(Real.sin t:ℂ)^2*hI
       _ = 1 := by rw [trig,trig]; norm_num

theorem responseLimit (κ : ℝ) : Tendsto
    (fun x : ℝ => (1+κ)*(x*Real.cos x/Real.sin x)) (𝓝[≠] 0) (𝓝 (1+κ)) := by
  simpa using (TraversalClock.continuumRatio.const_mul (1+κ))
end FourierCoin
#print axioms FourierCoin.traceU
#print axioms FourierCoin.detU
#print axioms FourierCoin.responseLimit
