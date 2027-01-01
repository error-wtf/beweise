import Mathlib

/-! Algebraic comparison certificates for the SSZ vacuum ODE.
The global existence and comparison argument is given separately in prose.
Research: Carmen Casu and Lino Casu. AI-assisted formalization. ACSL v1.4. -/
namespace SSZ.Tail

def den (z q : ℝ) := (2-q)*z + 4-3*q
def num (z q : ℝ) := q*(z+3*q-2)
noncomputable def curve (k z : ℝ) := 2/3-z/9+k*z^2
noncomputable def speed (k z : ℝ) := 2*z/9-4*k*z^2

theorem derivative {z : ℝ → ℝ} {t : ℝ} (k : ℝ) (hz : HasDerivAt z (-2*z t) t) :
    HasDerivAt (fun s => curve k (z s)) (speed k (z t)) t := by
  unfold curve speed
  convert ((hz.div_const 9).const_sub (2/3)).add ((hz.pow 2).const_mul k) using 1
  ring

theorem den_pos {q z : ℝ} (hz : 0 ≤ z) (hq : q ≤ 2/3) : 0 < den z q := by
  unfold den
  nlinarith [mul_nonneg (show 0 ≤ 2-q by linarith) hz]

theorem lower {z : ℝ} (hz : 0 < z) :
    num z (curve 0 z) < speed 0 z * den z (curve 0 z) := by
  have e : speed 0 z * den z (curve 0 z) - num z (curve 0 z) =
      z^2*(36+2*z)/81 := by unfold curve speed den num; ring
  exact sub_pos.mp (e.symm ▸ (by positivity : 0 < z^2*(36+2*z)/81))

theorem upper {z : ℝ} (hz : 0 < z) (h1 : z ≤ 1) :
    speed (1/18) z * den z (curve (1/18) z) < num z (curve (1/18) z) := by
  have e : num z (curve (1/18) z) - speed (1/18) z * den z (curve (1/18) z) =
      z^2*(9+65*z/2+3*z^2/4-z^3)/81 := by unfold curve speed den num; ring
  apply sub_pos.mp
  rw [e]
  have h3 : z^3 ≤ 1 := pow_le_one₀ hz.le h1
  have : 0 < 9+65*z/2+3*z^2/4-z^3 := by nlinarith
  positivity

end SSZ.Tail
