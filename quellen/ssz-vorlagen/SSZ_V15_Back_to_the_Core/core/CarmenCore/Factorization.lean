import CarmenCore.Frequency

set_option autoImplicit false

open scoped BigOperators

namespace CarmenCore

noncomputable section

/- Factorization is testable, not an axiom following from S=N/4. -/
def totalRate (i o : ℝ) : ℝ := 1/(i*o)

theorem total_rate_factor (i o : ℝ) (hi : i≠0) (ho : o≠0) :
    totalRate i o = (1/i)*(1/o) := by
  unfold totalRate
  field_simp [hi,ho] <;> ring

theorem total_rate_degeneracy (i o k : ℝ) (hi : i≠0) (ho : o≠0) (hk : k≠0) :
    totalRate (k*i) (o/k) = totalRate i o := by
  unfold totalRate
  field_simp [hi,ho,hk] <;> ring

theorem factors_not_identified : totalRate 1 2 = totalRate 2 1 ∧ (1:ℝ) ≠ 2 := by
  norm_num [totalRate]

theorem rank_one_rectangle (a b c d : ℝ) : (a*c)*(b*d)=(a*d)*(b*c) := by ring

theorem rectangle_factorization {ι κ : Type} (i0 : ι) (j0 : κ)
    (D : ι → κ → ℝ) (h0 : D i0 j0≠0)
    (h : ∀ i j, D i j*D i0 j0 = D i j0*D i0 j) :
    ∃ a : ι → ℝ, ∃ b : κ → ℝ, ∀ i j, D i j=a i*b j := by
  refine ⟨fun i => D i j0, fun j => D i0 j / D i0 j0, ?_⟩
  intro i j
  field_simp [h0] <;> nlinarith [h i j] <;> ring

theorem factorization_rectangle {ι κ : Type} (D : ι → κ → ℝ)
    (h : ∃ a : ι → ℝ, ∃ b : κ → ℝ, ∀ i j, D i j=a i*b j) :
    ∀ i k j l, D i j*D k l = D i l*D k j := by
  rcases h with ⟨a,b,h⟩
  intro i k j l
  rw [h i j,h k l,h i l,h k j]
  ring

theorem factorization_unique_normalized {ι κ : Type} (i0 : ι)
    (a a' : ι → ℝ) (b b' : κ → ℝ) (j0 : κ)
    (ha : a i0=1) (ha' : a' i0=1) (hb : b j0≠0)
    (h : ∀ i j, a i*b j=a' i*b' j) : a=a' ∧ b=b' := by
  have hbb : b=b' := by
    funext j
    simpa [ha,ha'] using h i0 j
  refine ⟨?_,hbb⟩
  funext i
  have he := h i j0
  rw [← hbb] at he
  have hz : (a i-a' i)*b j0=0 := by linarith [he]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hb)

end

end CarmenCore
