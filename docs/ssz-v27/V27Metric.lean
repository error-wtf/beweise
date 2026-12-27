import V27Geometry
namespace SSZ.V27
open CarmenCore SSZPaper.MetricV9

theorem log_ratio {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Real.exp (2 * (Real.log (a/b)/2)) = chartRatio (chartInverse (a/b)) := by
  rw [chart_ratio_inverse _ (div_pos ha hb), mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    Real.exp_log (div_pos ha hb)]

theorem three_routes {A B s I h : ℝ} (ha : 0 < A) (hs : s = A)
    (hc : B*s^2 = (Real.sqrt A)^2) (hi : I = B / Real.sqrt A)
    (hp : h = B) : h = 1/A ∧ I * Real.sqrt A = h := by
  have hb := isotropic_B_reconstruction _ _ _ (hs.symm ▸ ha.ne' : s ≠ 0) hc
  rw [Real.sq_sqrt ha.le, hs] at hb
  rw [hp, hi, div_mul_cancel₀ _ (Real.sqrt_pos.mpr ha).ne']
  exact ⟨hb.trans (by field_simp), rfl⟩

theorem clock_parts (A b H v : ℝ) :
    let q := fun u : ℝ => A - 2*b*u - H*u^2
    (q v + q (-v))/2 = A-H*v^2 ∧ (q v - q (-v))/2 = -2*b*v := by
  dsimp
  constructor <;> ring

theorem stationary_split {A b l : ℝ} (ha : 0 < A) :
    let t := fun z : ℝ => (z + Real.sqrt (z^2+A*l^2))/A
    t b - t (-b) = 2*b/A ∧ t b + t (-b) = 2*Real.sqrt (b^2+A*l^2)/A ∧
    A*(t b)^2-2*b*t b=l^2 := by
  dsimp
  rw [neg_sq]
  refine ⟨by ring, by ring, ?_⟩
  have h := Real.sq_sqrt (show 0 ≤ b^2 + A*l^2 by positivity)
  field_simp
  nlinarith

theorem ppn_match (k : ℝ) : (3-2*k+2 = 2) ↔ k = 3/2 := by
  constructor <;> intro h <;> linarith

theorem strong_no_light_ring (z : ℝ) (hz : 0 < z) : z < 2*Real.exp z - 1 := by
  linarith [Real.add_one_le_exp z]

theorem curvature_floor (x y A r : ℝ) :
    4*(1-A)^2/r^4 ≤ x^2 + 4*y^2 + 4*(1-A)^2/r^4 := by
  nlinarith [sq_nonneg x, sq_nonneg y]

theorem conservation (A d dd r : ℝ) (hr : 0 < r) :
    let rho := (1-A-r*d)/r^2
    let pt := dd/2+d/r
    (2*d+r*dd)/r^2+2*(1-A-r*d)/r^3 = 2*(pt+rho)/r := by
  dsimp
  field_simp
  ring
end SSZ.V27
