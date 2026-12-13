import Mathlib
noncomputable section
namespace SSZ.D042

/-- Dimensionless collinear velocities in units of c. -/
def boost (x y : ℝ) := (x + y) / (1 + x*y)

theorem denom {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) : 0 < 1 + x*y := by
  have h : |x*y| < 1 := by
    rw [abs_mul]
    nlinarith [abs_nonneg x]
  linarith [(abs_lt.mp h).1]

theorem slope {x y t s g T X : ℝ} (hx : |x| < 1) (hy : |y| < 1)
    (ht : 0 < t) (hg : 0 < g) (hs : s = y*t)
    (hT : T = g*(t+x*s)) (hX : X = g*(s+x*t)) :
    0 < T ∧ X/T = boost x y := by
  have e : T = g*t*(1+x*y) := by rw [hT,hs]; ring
  have hp := mul_pos (mul_pos hg ht) (denom hx hy)
  rw [e]
  refine ⟨hp, (div_eq_div_iff hp.ne' (denom hx hy).ne').mpr ?_⟩
  rw [hX,hs]
  ring

theorem causal {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) : |boost x y| < 1 := by
  have hd := denom hx hy
  obtain ⟨a,b⟩ := abs_lt.mp hx
  obtain ⟨d,e⟩ := abs_lt.mp hy
  unfold boost
  rw [abs_lt,lt_div_iff₀ hd,div_lt_iff₀ hd]
  constructor
  · nlinarith [mul_pos (show 0 < 1+x by linarith) (show 0 < 1+y by linarith)]
  · nlinarith [mul_pos (sub_pos.mpr b) (sub_pos.mpr e)]

theorem agrees_iff {x y : ℝ} (hx : |x| < 1) (hy : |y| < 1) :
    boost x y = x+y ↔ x+y = 0 ∨ x*y = 0 := by
  rw [boost,div_eq_iff (denom hx hy).ne',← mul_eq_zero]
  constructor <;> intro h <;> linarith

theorem cubic_error {x y d : ℝ} (hx : |x| ≤ d) (hy : |y| ≤ d) (hd : d < 1) :
    |x+y-boost x y| ≤ 2*d^3/(1-d^2) := by
  have hp := denom (hx.trans_lt hd) (hy.trans_lt hd)
  have dn := (abs_nonneg x).trans hx
  have hxy : |x*y| ≤ d^2 := by rw [abs_mul,sq]; exact mul_le_mul hx hy (abs_nonneg _) dn
  have h : x+y-boost x y = (x+y)*(x*y)/(1+x*y) := by
    rw [boost]; field_simp; ring
  rw [h,abs_div,abs_of_pos hp,abs_mul]
  have hs : |x+y| ≤ 2*d := by linarith [abs_add_le x y]
  refine div_le_div₀ (by positivity) ?_ (by nlinarith) (by linarith [neg_le_abs (x*y)])
  convert mul_le_mul hs hxy (abs_nonneg _) (by positivity) using 1
  ring

theorem counterexample : |(3/4:ℝ)| < 1 ∧ (3/4:ℝ)+3/4 > 1 ∧ boost (3/4) (3/4) = 24/25 := by
  norm_num [boost]

end SSZ.D042
#print axioms SSZ.D042.denom
#print axioms SSZ.D042.slope
#print axioms SSZ.D042.causal
#print axioms SSZ.D042.agrees_iff
#print axioms SSZ.D042.cubic_error
#print axioms SSZ.D042.counterexample
