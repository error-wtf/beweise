import RHXiSeam

open Complex RiemannXiKernel ThetaXiContinuation
namespace JumpTransfer
noncomputable def D (z : ℂ) := volterraUminus kernel z 0 - volterraUplus kernel z 0
noncomputable def J (s : ℂ) := D ((s-1/2)/I)

theorem J_eq (s : ℂ) : J s = mellinExtension s := by
  rw [J, D, RHXiSeam.origin_jump, (xi_fourier_kernel _).2]
  congr 1
  unfold param
  field_simp
  ring

theorem J_entire : Differentiable ℂ J := by
  simpa only [funext J_eq] using mellinExtension_entire

theorem D_reflect (z : ℂ) : D (-z) = D z := by
  unfold D
  rw [RHXiSeam.origin_jump, RHXiSeam.origin_jump, (xi_fourier_kernel _).2, (xi_fourier_kernel _).2]
  rw [show param (-z) = 1 - param z by unfold param; ring, mellinExtension_one_sub]

-- Obstruction transports, but no exclusion follows without a second input.
theorem from_one_side (h : ∀ z : ℂ, 0 < z.im → z.im < 1/2 → D z ≠ 0)
    {z : ℂ} (lo : -(1/2 : ℝ) < z.im) (hi : z.im < 1/2) (hz : D z = 0) : z.im = 0 := by
  have hn : ¬ 0 < z.im := fun hp => h z hp hi hz
  have hm : ¬ 0 < (-z).im := by
    intro hp
    exact h (-z) hp (by rw [neg_im]; linarith) ((D_reflect z).trans hz)
  rw [neg_im] at hm
  linarith
#print axioms J_eq
#print axioms J_entire
#print axioms D_reflect
#print axioms from_one_side
end JumpTransfer
