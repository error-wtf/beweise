import Mathlib

set_option autoImplicit false

noncomputable section

namespace SSZPaper

/-! Algebraic no-go results for finite scalar convolution and wave recurrence. -/
open scoped BigOperators

theorem extremal_autocorrelation (a : ℤ → ℂ) (l r : ℤ)
    (hlr : l ≤ r) (ha : ∀ i, i < l ∨ r < i → a i = 0) :
    (∑ i ∈ Finset.Icc l r, a (i+(r-l))*star (a i)) =
      a r*star (a l) := by
  calc
    (∑ i ∈ Finset.Icc l r, a (i+(r-l))*star (a i)) =
        a (l+(r-l))*star (a l) := by
      apply Finset.sum_eq_single l
      · intro i hi hin
        have hli : l ≤ i := (Finset.mem_Icc.mp hi).1
        have hlt : l < i := lt_of_le_of_ne hli (Ne.symm hin)
        rw [ha (i+(r-l)) (Or.inr (by omega)),zero_mul]
      · intro hn
        exact False.elim (hn (Finset.mem_Icc.mpr ⟨le_rfl,hlr⟩))
    _ = a r*star (a l) := by
      have hh : l+(r-l)=r := by omega
      rw [hh]

theorem scalar_finite_support_no_go (a : ℤ → ℂ) (l r : ℤ)
    (hlr : l ≤ r) (hl : a l ≠ 0) (hr : a r ≠ 0)
    (ha : ∀ i, i < l ∨ r < i → a i = 0)
    (hc : ∀ d : ℤ, d ≠ 0 →
      (∑ i ∈ Finset.Icc l r, a (i+d)*star (a i))=0) :
    l=r := by
  by_contra hne
  have hd : r-l ≠ 0 := by omega
  have hz := hc (r-l) hd
  rw [extremal_autocorrelation a l r hlr ha] at hz
  have hs : star (a l) ≠ 0 := by
    intro h
    have hh := congrArg star h
    exact hl (by simpa using hh)
  exact (mul_ne_zero hr hs) hz

def waveEnergy (a u v : ℝ) : ℝ := u^2+v^2-2*a*u*v

theorem second_order_energy_conserved (a u v : ℝ) :
    waveEnergy a (2*a*u-v) u = waveEnergy a u v := by
  unfold waveEnergy
  ring

theorem second_order_energy_decomposition (a u v : ℝ) :
    waveEnergy a u v=(u-a*v)^2+(1-a^2)*v^2 := by
  unfold waveEnergy
  ring

theorem second_order_energy_nonnegative (a u v : ℝ)
    (ha : a^2 ≤ 1) :
    0 ≤ waveEnergy a u v := by
  rw [second_order_energy_decomposition]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg _))

theorem second_order_endpoint_degenerate (v : ℝ) :
    waveEnergy 1 v v=0 ∧ waveEnergy (-1) (-v) v=0 := by
  unfold waveEnergy
  constructor <;> ring

theorem second_order_double_root_plus (A B : ℝ) (n : ℕ) :
    A+B*(n+2:ℕ) = 2*(A+B*(n+1:ℕ))-(A+B*n) := by
  push_cast
  ring

theorem second_order_double_root_minus (A B : ℝ) (n : ℕ) :
    (-1:ℝ)^(n+2)*(A+B*(n+2:ℕ)) =
      -2*((-1:ℝ)^(n+1)*(A+B*(n+1:ℕ)))-(-1:ℝ)^n*(A+B*n) := by
  simp only [pow_succ]
  push_cast
  ring

end SSZPaper

#print axioms SSZPaper.extremal_autocorrelation
#print axioms SSZPaper.scalar_finite_support_no_go
#print axioms SSZPaper.second_order_energy_conserved
#print axioms SSZPaper.second_order_energy_decomposition
#print axioms SSZPaper.second_order_energy_nonnegative
#print axioms SSZPaper.second_order_endpoint_degenerate
#print axioms SSZPaper.second_order_double_root_plus
#print axioms SSZPaper.second_order_double_root_minus
