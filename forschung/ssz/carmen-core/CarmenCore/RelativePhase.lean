import CarmenCore.SpiralRelativity

set_option autoImplicit false

namespace CarmenCore
noncomputable section

/- Abstract quadratures, not spatial coordinates or a physical clock. -/
def quarter (x : ℝ × ℝ) : ℝ × ℝ := (-x.2, x.1)
def goldQuarter (x : ℝ × ℝ) : ℝ × ℝ := (-golden*x.2, golden*x.1)
def relativeTransfer (β D : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  ((x.1+β*x.2)/D, (β*x.1+x.2)/D)
def qform (a b d : ℝ) (x : ℝ × ℝ) : ℝ := a*x.1^2+2*b*x.1*x.2+d*x.2^2
def phaseMetric (x : ℝ × ℝ) : ℝ := x.1^2-x.2^2

theorem quarter_squared (x : ℝ × ℝ) : quarter (quarter x)=(-x.1,-x.2) := by
  apply Prod.ext <;> simp [quarter]

theorem quarter_fourth (x : ℝ × ℝ) : quarter (quarter (quarter (quarter x)))=x := by
  apply Prod.ext <;> simp [quarter]

theorem gold_quarter_squared (x : ℝ × ℝ) :
    goldQuarter (goldQuarter x)=(-golden^2*x.1,-golden^2*x.2) := by
  apply Prod.ext <;> simp [goldQuarter] <;> ring

theorem gold_quarter_fourth (x : ℝ × ℝ) :
    goldQuarter (goldQuarter (goldQuarter (goldQuarter x)))=(golden^4*x.1,golden^4*x.2) := by
  apply Prod.ext <;> simp [goldQuarter] <;> ring

theorem gold_quarter_det : golden*golden=golden^2 := by ring

theorem phase_quarter_norm (x : ℝ × ℝ) :
    (quarter x).1^2+(quarter x).2^2=x.1^2+x.2^2 := by
  simp [quarter]
  ring

theorem gold_quarter_norm (x : ℝ × ℝ) :
    (goldQuarter x).1^2+(goldQuarter x).2^2=golden^2*(x.1^2+x.2^2) := by
  simp [goldQuarter]
  ring

theorem quarter_reverses_transfer (β D : ℝ) (x : ℝ × ℝ) :
    quarter (relativeTransfer β D x)=relativeTransfer (-β) D (quarter x) := by
  apply Prod.ext <;> simp [quarter,relativeTransfer] <;> ring

theorem transfer_reverse_product (β D : ℝ) (hD : D≠0) (x : ℝ × ℝ) :
    relativeTransfer β D (relativeTransfer (-β) D x)=
      ((1-β^2)/D^2*x.1,(1-β^2)/D^2*x.2) := by
  apply Prod.ext <;> simp [relativeTransfer] <;> field_simp [hD] <;> ring

theorem transfer_reversibility_iff (β D : ℝ) (hD : D≠0) :
    (∀ x : ℝ × ℝ, relativeTransfer β D (relativeTransfer (-β) D x)=x) ↔
    D^2=1-β^2 := by
  constructor
  · intro h
    have he := congrArg Prod.fst (h (1,0))
    rw [transfer_reverse_product β D hD] at he
    change (1-β^2)/D^2*1=1 at he
    rw [mul_one] at he
    have he' := (div_eq_iff (pow_ne_zero _ hD)).mp he
    linarith
  · intro h x
    rw [transfer_reverse_product β D hD, ← h]
    simp [hD]

theorem positive_reversible_rate (β D : ℝ) (hD : 0<D)
    (h : ∀ x : ℝ × ℝ, relativeTransfer β D (relativeTransfer (-β) D x)=x) :
    D=Real.sqrt (1-β^2) := by
  have he := (transfer_reversibility_iff β D (ne_of_gt hD)).mp h
  have hn : 0≤1-β^2 := by nlinarith [sq_nonneg D]
  have hs := Real.sq_sqrt hn
  have hp := Real.sqrt_nonneg (1-β^2)
  have hz : (D-Real.sqrt (1-β^2))*(D+Real.sqrt (1-β^2))=0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (ne_of_gt (by linarith)))

theorem reversible_segment_invariant (β D : ℝ) (hD : D≠0)
    (h : D^2=1-β^2) : (4/D)^2*(1-β^2)=16 := by
  rw [← h]
  field_simp [hD]
  ring

theorem directed_reciprocity_iff (β D : ℝ) (hD : D≠0) :
    ((1-β)/D)*((1+β)/D)=1 ↔ D^2=1-β^2 := by
  rw [show ((1-β)/D)*((1+β)/D)=(1-β^2)/D^2 by
    field_simp [hD]
    ring]
  constructor
  · intro h
    have he := (div_eq_iff (pow_ne_zero _ hD)).mp h
    linarith
  · intro h
    rw [← h]
    exact div_self (pow_ne_zero _ hD)

theorem directed_product_identity (β D : ℝ) (hD : D≠0) :
    ((1-β)/D)*((1+β)/D)=(1-β^2)/D^2 := by
  field_simp [hD]
  ring

theorem transfer_null_coordinates (β D : ℝ) (x : ℝ × ℝ) :
    (relativeTransfer β D x).1+(relativeTransfer β D x).2=(1+β)/D*(x.1+x.2) ∧
    (relativeTransfer β D x).1-(relativeTransfer β D x).2=(1-β)/D*(x.1-x.2) := by
  constructor <;> simp only [relativeTransfer] <;> ring

theorem transfer_composition_polynomial (a b x y : ℝ) :
    (x+b*y)+a*(b*x+y)=(1+a*b)*x+(a+b)*y ∧
    a*(x+b*y)+(b*x+y)=(a+b)*x+(1+a*b)*y := by
  constructor <;> ring

theorem relative_composition (a b D E : ℝ) (hD : D≠0) (hE : E≠0)
    (h : 1+a*b≠0) (x : ℝ × ℝ) :
    relativeTransfer a D (relativeTransfer b E x)=
      relativeTransfer ((a+b)/(1+a*b)) (D*E/(1+a*b)) x := by
  have h' : 1+b*a≠0 := by rw [mul_comm b a]; exact h
  apply Prod.ext <;> simp [relativeTransfer] <;> field_simp [hD,hE,h,h'] <;> ring

theorem composition_radicand (a b : ℝ) (h : 1+a*b≠0) :
    1-((a+b)/(1+a*b))^2=(1-a^2)*(1-b^2)/(1+a*b)^2 := by
  field_simp [h]
  ring

theorem transfer_preserves_difference (β D : ℝ) (hD : D≠0) (h : D^2=1-β^2)
    (x : ℝ × ℝ) : phaseMetric (relativeTransfer β D x)=phaseMetric x := by
  change ((x.1+β*x.2)/D)^2-((β*x.1+x.2)/D)^2=x.1^2-x.2^2
  rw [div_pow,div_pow,← sub_div]
  apply (div_eq_iff (pow_ne_zero _ hD)).mpr
  rw [h]
  ring

theorem quarter_flips_difference (x : ℝ × ℝ) : phaseMetric (quarter x) = -phaseMetric x := by
  simp [phaseMetric,quarter]

/- A common invariant symmetric bilinear form cannot be inferred. -/
theorem quarter_invariant_form (a b d : ℝ)
    (h : ∀ x : ℝ × ℝ, qform a b d (quarter x)=qform a b d x) : a=d ∧ b=0 := by
  have h1 := h (1,0)
  have h2 := h (1,1)
  norm_num [qform,quarter] at h1 h2
  constructor <;> linarith

theorem no_common_nonzero_form (a b d β D : ℝ) (hD : D≠0) (hβ : β≠0)
    (hq : ∀ x : ℝ × ℝ, qform a b d (quarter x)=qform a b d x)
    (ht : ∀ x : ℝ × ℝ, qform a b d (relativeTransfer β D x)=qform a b d x) :
    a=0 ∧ b=0 ∧ d=0 := by
  obtain ⟨had,hb⟩ := quarter_invariant_form a b d hq
  subst b
  subst d
  have hp := ht (1,1)
  have hm := ht (1,-1)
  have ep : 2*a*((1+β)/D)^2 = 2*a := by
    calc
      _ = qform a 0 a (relativeTransfer β D (1,1)) := by
        simp [qform,relativeTransfer]
        ring
      _ = qform a 0 a (1,1) := hp
      _ = _ := by
        norm_num [qform]
        ring
  have em : 2*a*((1-β)/D)^2 = 2*a := by
    calc
      _ = qform a 0 a (relativeTransfer β D (1,-1)) := by
        simp [qform,relativeTransfer]
        ring
      _ = qform a 0 a (1,-1) := hm
      _ = _ := by
        norm_num [qform]
        ring
  have ep' : 2*a*(1+β)^2=2*a*D^2 := by
    rw [div_pow] at ep
    have hh : 2*a*(1+β)^2/D^2=2*a := by
      calc
        _ = 2*a*((1+β)^2/D^2) := by ring
        _ = _ := ep
    exact (div_eq_iff (pow_ne_zero _ hD)).mp hh
  have em' : 2*a*(1-β)^2=2*a*D^2 := by
    rw [div_pow] at em
    have hh : 2*a*(1-β)^2/D^2=2*a := by
      calc
        _ = 2*a*((1-β)^2/D^2) := by ring
        _ = _ := em
    exact (div_eq_iff (pow_ne_zero _ hD)).mp hh
  have hz : a*β=0 := by
    linear_combination (ep'-em')/8
  have ha := (mul_eq_zero.mp hz).resolve_right hβ
  exact ⟨ha,rfl,ha⟩

/- Second independent ordering of the same four labels. -/
theorem second_cycle_selects_equal_pairs (p q : ℝ)
    (h : ∀ a b c d : ℝ, cyclicQ p q a b c d=cyclicQ p q c a d b) : p=q := by
  have he := h 1 1 0 0
  norm_num [cyclicQ] at he
  linarith

theorem two_cycles_select_tetrahedron (p q : ℝ) (hc : 1+2*p+q=0)
    (h : ∀ a b c d : ℝ, cyclicQ p q a b c d=cyclicQ p q c a d b) :
    p=-(1:ℝ)/3 ∧ q=-(1:ℝ)/3 := by
  exact equal_pairs_select_tetrahedron p q hc (second_cycle_selects_equal_pairs p q h)

theorem two_cycle_equal_modes (p q : ℝ) (hc : 1+2*p+q=0)
    (h : ∀ a b c d : ℝ, cyclicQ p q a b c d=cyclicQ p q c a d b) :
    1-q=4/3 ∧ 1-2*p+q=4/3 := by
  obtain ⟨hp,hq⟩ := two_cycles_select_tetrahedron p q hc h
  constructor <;> linarith

theorem cyclic_relative_mode_action (a b c d : ℝ) :
    (b-d,c-a,b-c+d-a)= (b-d,-(a-c),-(a-b+c-d)) := by
  apply Prod.ext
  · rfl
  · apply Prod.ext <;> ring

/- Inverse Sagnac test with an unknown positive detector rate. -/
def clockPlus (T β D : ℝ) : ℝ := D*plusTime T β
def clockMinus (T β D : ℝ) : ℝ := D*minusTime T β

theorem clock_pair_product (T β D : ℝ) (hm : 1-β≠0) (hp : 1+β≠0) :
    clockPlus T β D*clockMinus T β D=D^2*T^2/(1-β^2) := by
  have h : 1-β^2≠0 := by
    rw [show 1-β^2=(1-β)*(1+β) by ring]
    exact mul_ne_zero hm hp
  unfold clockPlus clockMinus plusTime minusTime
  field_simp [hm,hp,h]
  ring

theorem clock_pair_nulltest_iff (T β D : ℝ) (hT : T≠0) (hβ : |β|<1) :
    clockPlus T β D*clockMinus T β D=T^2 ↔ D^2=1-β^2 := by
  have hm : 1-β≠0 := ne_of_gt (by linarith [(abs_lt.mp hβ).2])
  have hp : 1+β≠0 := ne_of_gt (by linarith [(abs_lt.mp hβ).1])
  have h : 1-β^2≠0 := ne_of_gt (sublight_radicand β hβ)
  rw [clock_pair_product T β D hm hp]
  constructor
  · intro he
    have he' := (div_eq_iff h).mp he
    have hz : T^2*(D^2-(1-β^2))=0 := by linear_combination he'
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ hT))
  · intro he
    rw [he]
    field_simp [h]

theorem clock_pair_inverse (T β D : ℝ) (hT : T≠0) (hD : D≠0)
    (hm : 1-β≠0) (hp : 1+β≠0) :
    2*clockPlus T β D*clockMinus T β D /
      (T*(clockPlus T β D+clockMinus T β D))=D := by
  have h : 1-β^2≠0 := by
    rw [show 1-β^2=(1-β)*(1+β) by ring]
    exact mul_ne_zero hm hp
  have hs : clockPlus T β D+clockMinus T β D=D*(2*T/(1-β^2)) := by
    unfold clockPlus clockMinus
    rw [← mul_add,sagnac_sum T β hm hp]
  rw [show 2*clockPlus T β D*clockMinus T β D =
    2*(clockPlus T β D*clockMinus T β D) by ring,clock_pair_product T β D hm hp,hs]
  field_simp [h,hT,hD]

theorem nonrelativistic_clock_counterexample :
    clockPlus 1 (3/5) 1*clockMinus 1 (3/5) 1 ≠ 1 := by
  norm_num [clockPlus,clockMinus,plusTime,minusTime]

end
end CarmenCore
