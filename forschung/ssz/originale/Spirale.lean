import Mathlib

noncomputable section
namespace SSZ.D048
open Real

def phi : ℝ := (1 + √5) / 2
def a : ℝ := phi / (2 * π)
def b : ℝ := 2 * log phi / π
def r (k o t : ℝ) := exp (k * (t - o))

theorem phi_bounds : 16129 / 10000 < phi ∧ phi < 162 / 100 := by
  unfold phi
  constructor <;> nlinarith [sq_sqrt (by norm_num : (0 : ℝ) ≤ 5), sqrt_nonneg 5]

theorem slopes : 0 < a ∧ a < b := by
  have hp : 0 < phi := by linarith [phi_bounds.1]
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (127 / 100)⁻¹)
  rw [log_inv] at h
  have hs := log_lt_log (by norm_num : (0:ℝ) < (127 / 100) * (127 / 100))
    (show (127:ℝ) / 100 * (127 / 100) < phi by linarith [phi_bounds.1])
  rw [log_mul (by norm_num) (by norm_num)] at hs
  unfold a b
  constructor
  · positivity
  · rw [div_lt_div_iff₀ (by positivity) pi_pos]
    have hl : phi < 4 * log phi := by linarith [phi_bounds.2]
    convert mul_lt_mul_of_pos_right hl pi_pos using 1; ring

variable (k o t d : ℝ)

theorem positive : 0 < r k o t := exp_pos _
theorem normalized : r k o o = 1 := by simp [r]
theorem growth : r k o (t + d) = exp (k*d) * r k o t := by
  unfold r
  rw [← exp_add]
  congr 1
  ring

theorem origin : r k (o+d) t = exp (-k*d) * r k o t := by
  unfold r
  rw [← exp_add]
  congr 1
  ring

theorem increasing (hk : 0 < k) : StrictMono (r k o) :=
  fun _ _ h => exp_lt_exp.mpr (mul_lt_mul_of_pos_left (sub_lt_sub_right h _) hk)

theorem printed : r a 0 0 = 1 ∧ r a 0 π = exp (phi/2) ∧ r a 0 (2*π) = exp phi ∧
    1 < r a 0 π ∧ r a 0 π < r a 0 (2*π) := by
  refine ⟨normalized _ _, ?_, ?_, ?_, increasing a 0 slopes.1 (by linarith [pi_pos])⟩
  · unfold r a
    congr 1
    field_simp
    ring
  · unfold r a
    congr 1
    field_simp
    ring
  · simpa only [normalized] using increasing a 0 slopes.1 pi_pos

theorem modelB : r b π t = phi ^ (2*(t-π)/π) := by
  rw [r, rpow_def_of_pos (by linarith [phi_bounds.1] : 0 < phi)]
  unfold b
  congr 1
  ring

theorem quarters : r a π (t+π/2) = exp (phi/4) * r a π t ∧
    r b π (t+π/2) = phi * r b π t ∧ exp (phi/4) < phi := by
  have ha : a * (π/2) = phi/4 := by unfold a; field_simp ; ring
  have hb : b * (π/2) = log phi := by unfold b; field_simp
  have hp := exp_log (by linarith [phi_bounds.1] : 0 < phi)
  rw [growth, growth b, ha, hb, hp]
  have h := exp_lt_exp.mpr (mul_lt_mul_of_pos_right slopes.2 (half_pos pi_pos))
  rw [ha, hb, hp] at h
  exact ⟨rfl, rfl, h⟩

theorem radial : HasDerivAt (r k o) (k * r k o t) t := by
  unfold r
  simpa [r, mul_comm] using (((hasDerivAt_id' t).sub_const o).const_mul k).exp

def X := fun k o t => r k o t * cos t
def Y := fun k o t => r k o t * sin t
def vx := fun k o t => k * X k o t - Y k o t
def vy := fun k o t => k * Y k o t + X k o t
def ax := fun k o t => k * vx k o t - vy k o t
def ay := fun k o t => k * vy k o t + vx k o t

theorem x_deriv : HasDerivAt (X k o) (vx k o t) t := by
  convert (radial k o t).mul (hasDerivAt_cos t) using 1
  · rfl
  unfold vx X Y
  ring

theorem y_deriv : HasDerivAt (Y k o) (vy k o t) t := by
  convert (radial k o t).mul (hasDerivAt_sin t) using 1
  · rfl
  unfold vy X Y
  ring

theorem vx_deriv : HasDerivAt (vx k o) (ax k o t) t :=
  ((x_deriv k o t).const_mul k).sub (y_deriv k o t)

theorem vy_deriv : HasDerivAt (vy k o) (ay k o t) t :=
  ((y_deriv k o t).const_mul k).add (x_deriv k o t)

def speed := fun k o t => √(vx k o t ^ 2 + vy k o t ^ 2)
def curvature := fun k o t =>
  |vx k o t * ay k o t - vy k o t * ax k o t| / speed k o t ^ 3

theorem speed_sq : vx k o t ^ 2 + vy k o t ^ 2 = r k o t ^ 2 * (1+k^2) := by
  unfold vx vy X Y
  linear_combination (r k o t ^ 2 * (1+k^2)) * (sin_sq_add_cos_sq t)

theorem speed_eq : speed k o t = r k o t * √(1+k^2) := by
  rw [speed, speed_sq, sqrt_mul (sq_nonneg _), sqrt_sq (positive k o t).le]

theorem curvature_eq : curvature k o t = (r k o t * √(1+k^2))⁻¹ := by
  have h : vx k o t * ay k o t - vy k o t * ax k o t = speed k o t ^ 2 := by
    rw [speed, sq_sqrt (by positivity)]
    unfold ax ay
    ring
  rw [curvature, h, abs_of_nonneg (sq_nonneg _), speed_eq]
  have hr := positive k o t
  have hs : 0 < √(1+k^2) := by positivity
  field_simp

theorem arc (u : ℝ) (hk : k ≠ 0) :
    (∫ x in t..u, speed k o x) = √(1+k^2) / k * (r k o u - r k o t) := by
  rw [mul_sub]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => √(1+k^2) / k * r k o x)
  · intro x _
    rw [speed_eq]
    convert (radial k o x).const_mul (√(1+k^2) / k) using 1
    field_simp
  · apply Continuous.intervalIntegrable
    unfold speed vx vy X Y
    unfold r
    fun_prop

theorem scaling (u : ℝ) (hk : k ≠ 0) :
    (∫ x in (t+d)..(u+d), speed k o x) = exp (k*d) * (∫ x in t..u, speed k o x) ∧
    curvature k o (t+d) = curvature k o t / exp (k*d) := by
  rw [arc k o _ _ hk, arc k o _ _ hk, curvature_eq, curvature_eq, growth, growth]
  constructor
  · ring
  · simp only [mul_inv_rev, div_eq_mul_inv]
    ring

theorem potential (m : ℝ) (hm : 0 < m) (hk : 0 < k) :
    StrictAnti (fun x => m / r k o x) :=
  fun x _ h => div_lt_div_of_pos_left hm (positive k o x) (increasing k o hk h)

theorem minimum_domain (hk : 0 < k) :
    (1 ≤ r k o t ↔ o ≤ t) ∧ r k o (t-1) < r k o t := by
  have h := increasing k o hk
  exact ⟨by simpa only [normalized] using h.le_iff_le (a := o) (b := t),
    h (by linarith)⟩

theorem step (n : ℕ) :
    r k π (π + n * (π/2)) = (exp (k * (π/2))) ^ n := by
  rw [growth, normalized, mul_one, ← exp_nat_mul]
  congr 1
  ring

theorem models : ∀ k ∈ ({a,b} : Set ℝ), 0 < k ∧ StrictMono (r k π) ∧
    r k π π = 1 ∧ ∀ t : ℝ, 0 < r k π t ∧ HasDerivAt (r k π) (k * r k π t) t := by
  intro k hk
  have h : 0 < k := by
    rcases hk with h|h
    · exact h.symm ▸ slopes.1
    · have he : k = b := h
      rw [he]
      exact slopes.1.trans slopes.2
  exact ⟨h, increasing k π h, normalized k π, fun x => ⟨positive k π x, radial k π x⟩⟩

end SSZ.D048
#print axioms SSZ.D048.phi_bounds
#print axioms SSZ.D048.slopes
#print axioms SSZ.D048.positive
#print axioms SSZ.D048.normalized
#print axioms SSZ.D048.growth
#print axioms SSZ.D048.origin
#print axioms SSZ.D048.increasing
#print axioms SSZ.D048.printed
#print axioms SSZ.D048.modelB
#print axioms SSZ.D048.quarters
#print axioms SSZ.D048.radial
#print axioms SSZ.D048.x_deriv
#print axioms SSZ.D048.y_deriv
#print axioms SSZ.D048.vx_deriv
#print axioms SSZ.D048.vy_deriv
#print axioms SSZ.D048.speed_sq
#print axioms SSZ.D048.speed_eq
#print axioms SSZ.D048.curvature_eq
#print axioms SSZ.D048.arc
#print axioms SSZ.D048.scaling
#print axioms SSZ.D048.potential
#print axioms SSZ.D048.minimum_domain
#print axioms SSZ.D048.step
#print axioms SSZ.D048.models
