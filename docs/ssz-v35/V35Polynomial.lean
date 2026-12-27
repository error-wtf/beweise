import Mathlib
namespace SSZ.V35

def iscoP (q : ℝ) : ℝ :=
  192*q^5 - 732*q^4 + 1008*q^3 - 640*q^2 + 190*q - 21

theorem isco_boundary_rational {q t : ℝ} (hq : q < 1/2) (ht : 0 ≤ t) :
    2*(1-q)*(1-2*q) = (1+t*(3*q-2))/(1+6*t) ↔
      t = (-1+6*q-4*q^2)/(14-39*q+24*q^2) := by
  have hd : 0 < 14-39*q+24*q^2 := by nlinarith [sq_nonneg (q-1/2)]
  rw [eq_div_iff (by positivity : 1+6*t ≠ 0), eq_div_iff hd.ne']
  constructor <;> intro h <;> linarith

theorem isco_crossing_polynomial {q t F : ℝ} (hq : q < 1/2) (ht : 0 ≤ t)
    (hF : F = (1+t*(3*q-2))/(1+6*t)) (hs : 2*(1-q)*(1-2*q) = F) :
    ((8*q-6)-3*t/(1+6*t))*q*F + 2*t*(8-3*q)*(1-q+F)/(1+6*t)^2 =
      4*(q-1)/(3*q-8)*iscoP q := by
  have he : 3*q-8 ≠ 0 := by linarith
  have hd : 1+6*t ≠ 0 := by positivity
  have hh := (eq_div_iff hd).mp (hs.trans hF)
  rw [← hs]
  rw [div_mul_eq_mul_div, eq_div_iff he]
  apply mul_right_cancel₀ (pow_ne_zero 2 hd)
  unfold iscoP
  field_simp [hd]
  linear_combination (-4*(q-1)*(288*q^3*t+48*q^3-666*q^2*t-117*q^2+405*q*t+88*q-54*t-21))*hh

private noncomputable def auxP (x : ℝ) := x^4+5*x^3+24*x^2+40*x-40-84/x

private theorem auxMono : StrictMonoOn auxP (Set.Ioi 0) := by
  intro x hx y hy h
  change 0 < x at hx
  change 0 < y at hy
  unfold auxP
  gcongr

private theorem transfer {q : ℝ} (hp : 0 < q) (hq : q < 1/2) :
    auxP (2*q/(1-2*q)) = 4*iscoP q/((1-2*q)^4*(2*q)) := by
  have hd : 0 < 1-2*q := by linarith
  unfold auxP iscoP
  field_simp
  ring

theorem isco_polynomial_unique_root :
    ∃! q : ℝ, 0 < q ∧ q < 1/2 ∧ iscoP q = 0 := by
  have hc : Continuous iscoP := by unfold iscoP; fun_prop
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc (f := iscoP) (show (1:ℝ)/4 ≤ 1/3 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (iscoP (1/4)) (iscoP (1/3)) by
      norm_num [iscoP, Set.mem_Icc])
  have hp : 0 < q := by linarith [hq.1]
  have hl : q < 1/2 := by linarith [hq.2]
  refine ⟨q, ⟨hp,hl,he⟩, ?_⟩
  rintro r ⟨hr,hu,hz⟩
  have hd : 0 < 1-2*q := by linarith
  have hf : 0 < 1-2*r := by linarith
  have hk : 2*r/(1-2*r) = 2*q/(1-2*q) := by
    apply auxMono.injOn
    · exact Set.mem_Ioi.mpr (by positivity)
    · exact Set.mem_Ioi.mpr (by positivity)
    · rw [transfer hr hu, transfer hp hl, hz, he]
      simp
  field_simp at hk
  linarith

end SSZ.V35
