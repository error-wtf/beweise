import Mathverify.SszItem9Unterbestimmung

/-! Classical SSZ gradient initial value problem, including the case M = 0.
The derivative is the ordinary derivative at each point of the given set.
This includes restrictions of a solution to a closed subinterval. -/
noncomputable section
namespace SszItem9
open Set Real Filter Topology
variable {M C r r₀ x p : ℝ} {I : Set ℝ} {f g : ℝ → ℝ}

def ClassicalOn (p M : ℝ) (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ r ∈ I, 0 < r ∧ 0 < 1 + f r ∧
    HasDerivAt f (-(M / r ^ 2) * (1 + f r) ^ p) r

theorem classical_of_raw (hM : M ≠ 0) (h : ∀ s ∈ I, 0 < s ∧ 0 < 1 + f s ∧ sszt_eq p M f s) :
    ClassicalOn p M f I := by
  intro s hs
  obtain ⟨hr, hf, he⟩ := h s hs
  unfold sszt_eq at he
  have hn : deriv f s ≠ 0 := by
    rw [he]
    exact mul_ne_zero (neg_ne_zero.mpr (div_ne_zero hM (pow_ne_zero _ hr.ne')))
      (Real.rpow_pos_of_pos hf p).ne'
  exact ⟨hr, hf, he ▸ (differentiableAt_of_deriv_ne_zero hn).hasDerivAt⟩

theorem ClassicalOn.raw (h : ClassicalOn p M f I) (hr : r ∈ I) :
    sszt_eq p M f r := (h r hr).2.2.deriv

theorem constant_on_interval (hc : IsPreconnected I)
    (hd : ∀ s ∈ I, HasDerivAt f 0 s) (h₀ : r₀ ∈ I) (hr : r ∈ I) : f r = f r₀ := by
  have h := (convex_iff_ordConnected.mpr hc.ordConnected).norm_image_sub_le_of_norm_deriv_le
    (C := 0) (fun s hs => (hd s hs).differentiableAt) (fun s hs => by
      rw [(hd s hs).deriv, norm_zero]) h₀ hr
  simpa only [zero_mul, norm_le_zero_iff, sub_eq_zero] using h

theorem mass_zero_constant (hc : IsPreconnected I) (h : ClassicalOn p 0 f I)
    (h₀ : r₀ ∈ I) (hr : r ∈ I) : f r = f r₀ := by
  refine constant_on_interval hc (fun s hs => ?_) h₀ hr
  simpa using (h s hs).2.2

def domain (M C : ℝ) := {s : ℝ | 0 < s ∧ 0 < C - 2*M/s}
def value (M C s : ℝ) := (√(C - 2*M/s))⁻¹ - 1
def initialC (M s x : ℝ) := (1+x)⁻¹ ^ 2 + 2*M/s

theorem domain_iff : r ∈ domain M C ↔ 0 < r ∧ 2*M < C*r := by
  show 0 < r ∧ 0 < C - 2*M/r ↔ _
  exact and_congr_right (fun hr => sub_pos.trans (div_lt_iff₀ hr))

theorem domain_open : IsOpen (domain M C) := by
  rw [show domain M C = Ioi 0 ∩ {s : ℝ | 2*M < C*s} by ext; exact domain_iff]
  exact isOpen_Ioi.inter (isOpen_lt continuous_const (continuous_const.mul continuous_id))

theorem domain_connected : IsPreconnected (domain M C) := by
  apply isPreconnected_iff_ordConnected.mpr
  constructor
  intro a ha b hb s hs
  rw [domain_iff] at ha hb ⊢
  refine ⟨ha.1.trans_le hs.1, ?_⟩
  rcases le_total 0 C with h|h
  · exact ha.2.trans_le (mul_le_mul_of_nonneg_left hs.1 h)
  · exact hb.2.trans_le (mul_le_mul_of_nonpos_left hs.2 h)

theorem initial_mem (h₀ : 0 < r₀) (hx : 0 < 1+x) :
    r₀ ∈ domain M (initialC M r₀ x) := by
  refine ⟨h₀, ?_⟩
  rw [initialC, add_sub_cancel_right]
  exact sq_pos_of_pos (inv_pos.mpr hx)

theorem initial_value (M r₀ : ℝ) (hx : 0 < 1+x) :
    value M (initialC M r₀ x) r₀ = x := by
  rw [value, initialC, add_sub_cancel_right, Real.sqrt_sq (inv_pos.mpr hx).le, inv_inv]
  ring

theorem derivative_over_radius (c : ℝ) (hr : 0 < r) :
    HasDerivAt (fun s => c/s) (-c/r^2) r := by
  exact ((hasDerivAt_const r c).div (hasDerivAt_id' r) hr.ne').congr_deriv (by ring)

theorem integral_constant (hc : IsPreconnected I) (h : ClassicalOn 3 M f I)
    (h₀ : r₀ ∈ I) (hr : r ∈ I) : initialC M r (f r) = initialC M r₀ (f r₀) := by
  refine constant_on_interval (f := fun s => initialC M s (f s)) hc ?_ h₀ hr
  intro s hs
  obtain ⟨hs', hy, hd⟩ := h s hs
  have he : HasDerivAt (fun t => (1 + f t)⁻¹ ^ 2) (2*M/s^2) s := by
    by_cases hM : M = 0
    · subst M
      exact (((hd.const_add 1).inv hy.ne').pow 2).congr_deriv (by simp)
    · exact deriv_inv_sq_of_solution M hM hs'.ne' hy (h.raw hs)
  exact (he.add (derivative_over_radius (2*M) hs')).congr_deriv (by ring)

theorem solution (M C : ℝ) : ClassicalOn 3 M (value M C) (domain M C) := by
  intro s hs
  have hd := (hasDerivAt_const s C).sub (derivative_over_radius (2*M) hs.1)
  have he : 0 < √(C - 2*M/s) := Real.sqrt_pos.mpr hs.2
  have heq : 1 + value M C s = (√(C - 2*M/s))⁻¹ := by unfold value; ring
  refine ⟨hs.1, heq.symm ▸ (inv_pos.mpr he), ?_⟩
  rw [heq, show ((√(C-2*M/s))⁻¹) ^ (3:ℝ) = ((√(C-2*M/s))⁻¹)^3 from Real.rpow_natCast _ 3]
  refine (((hd.sqrt hs.2.ne').inv he.ne').sub_const 1).congr_deriv ?_
  simp only [Pi.sub_apply]
  field_simp [he.ne', hs.1.ne']
  ring

theorem classification (hc : IsPreconnected I) (h : ClassicalOn 3 M f I)
    (h₀ : r₀ ∈ I) (hx : f r₀ = x) :
    I ⊆ domain M (initialC M r₀ x) ∧ EqOn f (value M (initialC M r₀ x)) I := by
  subst x
  constructor
  · intro s hs
    rw [← integral_constant hc h h₀ hs]
    exact initial_mem (h s hs).1 (h s hs).2.1
  · intro s hs
    rw [← integral_constant hc h h₀ hs]
    exact (initial_value M s (h s hs).2.1).symm

theorem uniqueness (hc : IsPreconnected I) (hf : ClassicalOn 3 M f I)
    (hg : ClassicalOn 3 M g I) (h₀ : r₀ ∈ I) (hx : f r₀ = g r₀) : EqOn f g I :=
  (classification hc hf h₀ hx).2.trans (classification hc hg h₀ rfl).2.symm

/-- An open connected domain containing the datum, a classical solution on it
and a proof that every competing interval and solution restrict from this one. -/
theorem maximal_ivp (M : ℝ) (h₀ : 0 < r₀) (hx : 0 < 1+x) :
    ∃ (J : Set ℝ) (F : ℝ → ℝ), IsOpen J ∧ IsPreconnected J ∧ r₀ ∈ J ∧
      F r₀ = x ∧ ClassicalOn 3 M F J ∧
      ∀ (I : Set ℝ) (g : ℝ → ℝ), IsPreconnected I → r₀ ∈ I →
        g r₀ = x → ClassicalOn 3 M g I → I ⊆ J ∧ EqOn g F I :=
  ⟨domain M (initialC M r₀ x), value M (initialC M r₀ x), domain_open, domain_connected,
   initial_mem h₀ hx, initial_value M r₀ hx, solution _ _,
   fun _ _ hc hi he h => classification hc h hi he⟩

end SszItem9

#print axioms SszItem9.classical_of_raw
#print axioms SszItem9.ClassicalOn.raw
#print axioms SszItem9.constant_on_interval
#print axioms SszItem9.mass_zero_constant
#print axioms SszItem9.domain_iff
#print axioms SszItem9.domain_open
#print axioms SszItem9.domain_connected
#print axioms SszItem9.initial_mem
#print axioms SszItem9.initial_value
#print axioms SszItem9.derivative_over_radius
#print axioms SszItem9.integral_constant
#print axioms SszItem9.solution
#print axioms SszItem9.classification
#print axioms SszItem9.uniqueness
#print axioms SszItem9.maximal_ivp
