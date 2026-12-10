import CarmenCore.Sagnac

set_option autoImplicit false

open scoped BigOperators

namespace CarmenCore

noncomputable section

/-
CC-B04: an optional state-space bridge, not a physical-space postulate.
Use integer labels, rational Gram normalization, no spatial coordinates.
-/
def labelVector (i k : Fin 4) : ℝ := if i=k then 3 else -1
def gram (i j : Fin 4) : ℝ :=
  (∑ k : Fin 4, labelVector i k * labelVector j k)/12

theorem label_centered (i : Fin 4) : ∑ k : Fin 4, labelVector i k=0 := by
  fin_cases i <;> norm_num [labelVector, Fin.sum_univ_four]

theorem label_gram (i j : Fin 4) :
    gram i j = if i=j then 1 else -(1:ℝ)/3 := by
  fin_cases i <;> fin_cases j <;> norm_num [gram,labelVector,Fin.sum_univ_four]

theorem label_unit (i : Fin 4) : gram i i=1 := by rw [label_gram]; simp

theorem label_offdiag (i j : Fin 4) (h : i≠j) : gram i j=-(1:ℝ)/3 := by
  simp [label_gram,h]

theorem label_sum_zero (k : Fin 4) : ∑ i : Fin 4, labelVector i k=0 := by
  fin_cases k <;> norm_num [labelVector,Fin.sum_univ_four]

/- Explicit chart and inverse of the centered state space. -/
def centeredChart (a b c : ℝ) : Fin 4 → ℝ := ![a,b,c,-a-b-c]

theorem centered_chart (a b c : ℝ) :
    ∑ i : Fin 4, centeredChart a b c i=0 := by
  simp [centeredChart,Fin.sum_univ_four]
  <;> ring

theorem centered_chart_surjective (x : Fin 4 → ℝ) (h : ∑ i : Fin 4,x i=0) :
    centeredChart (x 0) (x 1) (x 2)=x := by
  simp only [Fin.sum_univ_four] at h
  funext i
  fin_cases i <;> simp [centeredChart] <;> linarith

theorem centered_chart_injective (a b c A B C : ℝ)
    (h : centeredChart a b c=centeredChart A B C) : a=A ∧ b=B ∧ c=C := by
  have h0 := congrFun h (0 : Fin 4)
  have h1 := congrFun h (1 : Fin 4)
  have h2 := congrFun h (2 : Fin 4)
  exact ⟨by simpa [centeredChart] using h0,
    by simpa [centeredChart] using h1,by simpa [centeredChart] using h2⟩

/- All cyclic-symmetric Gram forms do NOT force the regular tetrahedron. -/
def cyclicQ (p q a b c d : ℝ) : ℝ :=
  a^2+b^2+c^2+d^2+2*p*(a*b+b*c+c*d+d*a)+2*q*(a*c+b*d)

theorem cyclic_invariance (p q a b c d : ℝ) :
    cyclicQ p q a b c d=cyclicQ p q b c d a := by
  unfold cyclicQ
  ring

theorem cyclic_decomposition (p q a b c d : ℝ) :
    cyclicQ p q a b c d =
      (1+2*p+q)/4*(a+b+c+d)^2+
      (1-q)/2*((a-c)^2+(b-d)^2)+
      (1-2*p+q)/4*(a-b+c-d)^2 := by
  unfold cyclicQ
  ring

theorem cyclic_family_nonnegative (p a b c d : ℝ) (hl : -1≤p) (hu : p≤0) :
    0≤cyclicQ p (-1-2*p) a b c d := by
  rw [cyclic_decomposition]
  have h0 : (1+2*p+(-1-2*p))/4=0 := by ring
  rw [h0,zero_mul,zero_add]
  apply add_nonneg
  · exact mul_nonneg (by linarith) (add_nonneg (sq_nonneg _) (sq_nonneg _))
  · exact mul_nonneg (by linarith) (sq_nonneg _)

theorem cyclic_centered (p a : ℝ) : cyclicQ p (-1-2*p) a a a a=0 := by
  unfold cyclicQ
  ring

theorem cyclic_nonregular_example :
    (∀ a b c d : ℝ, 0≤cyclicQ (-1/4) (-1/2) a b c d) ∧
    (-(1:ℝ)/4 ≠ -1/2) := by
  refine ⟨?_,by norm_num⟩
  intro a b c d
  convert cyclic_family_nonnegative (-1/4) a b c d (by norm_num) (by norm_num) using 1 <;> norm_num

theorem equal_pairs_select_tetrahedron (p q : ℝ) (h : 1+2*p+q=0) (he : p=q) :
    p=-(1:ℝ)/3 ∧ q=-(1:ℝ)/3 := by
  constructor <;> linarith

/- The signed volume of the 4-cycle on the centered chart reverses sign.
   In chart coordinates the cycle is (a,b,c) ↦ (-a-b-c,a,b).
   det3 is the explicit signed volume polynomial, not a physical volume law. -/
def det3 (a b c d e f g h i : ℝ) : ℝ :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

theorem cycle_chart_det : det3 (-1) (-1) (-1) 1 0 0 0 1 0 = -1 := by
  norm_num [det3]

theorem cycle_reverses_volume (a b c d e f g h i : ℝ) :
    det3 (-a-d-g) (-b-e-h) (-c-f-i) a b c d e f =
      -det3 a b c d e f g h i := by
  unfold det3
  ring


theorem cyclic_planar_countermodel (a b c d : ℝ) :
    cyclicQ 0 (-1) a b c d=(a-c)^2+(b-d)^2 := by
  unfold cyclicQ
  ring

theorem cyclic_strict_centered (p a b c d : ℝ) (hl : -1<p) (hu : p<0)
    (hc : a+b+c+d=0) (hn : a≠0 ∨ b≠0 ∨ c≠0 ∨ d≠0) :
    0<cyclicQ p (-1-2*p) a b c d := by
  rw [cyclic_decomposition]
  have h0 : (1+2*p+(-1-2*p))/4=0 := by ring
  rw [h0,zero_mul,zero_add]
  have h1 : 0<(1-(-1-2*p))/2 := by linarith
  have h2 : 0<(1-2*p+(-1-2*p))/4 := by linarith
  by_cases hac : a=c
  · by_cases hbd : b=d
    · have hdiff : a-b+c-d≠0 := by
        intro he
        have ha : a=0 := by linarith
        have hb : b=0 := by linarith
        have hcc : c=0 := by linarith
        have hd : d=0 := by linarith
        rcases hn with h | h | h | h
        · exact h ha
        · exact h hb
        · exact h hcc
        · exact h hd
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (le_of_lt h1) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
        (mul_pos h2 (sq_pos_of_ne_zero hdiff))
    · have hh : 0<(a-c)^2+(b-d)^2 :=
        add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero (sub_ne_zero.mpr hbd))
      exact add_pos_of_pos_of_nonneg (mul_pos h1 hh) (mul_nonneg (le_of_lt h2) (sq_nonneg _))
  · have hh : 0<(a-c)^2+(b-d)^2 :=
      add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hac)) (sq_nonneg _)
    exact add_pos_of_pos_of_nonneg (mul_pos h1 hh) (mul_nonneg (le_of_lt h2) (sq_nonneg _))

end

end CarmenCore
