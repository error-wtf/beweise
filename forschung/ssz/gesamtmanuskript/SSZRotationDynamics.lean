import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

open MeasureTheory

namespace SSZPaper.RotationDynamics

/-- Lazy symmetric walk: identity weight 1/2, eight moves weight 1/16. -/
theorem transition_normalization : (1/2 : ℝ) + 8*(1/16)=1 := by norm_num

theorem tetra_second_symbol (x y z : ℝ) :
    (x+y+z)^2+(x-y-z)^2+(-x+y-z)^2+(-x-y+z)^2 =
      4*(x^2+y^2+z^2) := by ring

/-- The factor 1/12 combines the symmetric Taylor coefficient and
    the normalized tetrahedral second moment. -/
theorem diffusion_coefficient (a : ℝ) :
    (1/16)*a^2*(4/3)=a^2/12 := by ring

def u (c : ℝ) : ℝ := (1+8*c)/9
def v (c : ℝ) : ℝ := (1-4*c)/9
def rotatedThird (c d : ℝ) : ℝ :=
  (u c ^ 3 + (-1/3 : ℝ)^3 + (v c+d)^3 + (v c-d)^3)/4
def rotatedFourth (c d : ℝ) : ℝ :=
  (u c ^ 4 + (-1/3 : ℝ)^4 + (v c+d)^4 + (v c-d)^4)/4

theorem rotated_third_formula (c d : ℝ) (hd : d^2=16*(1-c^2)/27) :
    rotatedThird c d=(128*c^3-96*c+22)/243 := by
  calc
    rotatedThird c d=(u c ^ 3+(-1/3 : ℝ)^3+2*v c ^ 3+6*v c*d^2)/4 := by
      unfold rotatedThird
      ring
    _ = _ := by rw [hd]; unfold u v; ring

theorem rotated_fourth_formula (c d : ℝ) (hd : d^2=16*(1-c^2)/27) :
    rotatedFourth c d=(512*c^3-384*c+439)/2187 := by
  calc
    rotatedFourth c d=(u c ^ 4+(-1/3 : ℝ)^4+2*v c ^ 4+
        12*v c ^ 2*d^2+2*(d^2)^2)/4 := by
      unfold rotatedFourth
      ring
    _ = _ := by rw [hd]; unfold u v; ring

def lambda3 (c : ℝ) : ℝ := (8*c^3-6*c+7)/9
def lambda4 (c : ℝ) : ℝ := (40*c^3-30*c+17)/27

theorem third_step_eigenvalue (c d : ℝ) (hd : d^2=16*(1-c^2)/27) :
    (5/8 : ℝ)*(2/9)+(3/8)*rotatedThird c d=lambda3 c*(2/9) := by
  rw [rotated_third_formula c d hd]
  unfold lambda3
  ring

theorem fourth_step_eigenvalue (c d : ℝ) (hd : d^2=16*(1-c^2)/27) :
    (5/8 : ℝ)*(7/27)+(3/8)*rotatedFourth c d-1/5 =
      lambda4 c*(7/27-1/5) := by
  rw [rotated_fourth_formula c d hd]
  unfold lambda4
  ring

theorem third_gap_factorization (c : ℝ) :
    1-lambda3 c=2*(1-c)*(2*c+1)^2/9 := by
  unfold lambda3
  ring

theorem fourth_gap_factorization (c : ℝ) :
    1-lambda4 c=10*(1-c)*(2*c+1)^2/27 := by
  unfold lambda4
  ring

theorem third_gap_positive (c : ℝ) (hc : c<1) (hne : 2*c+1 ≠ 0) :
    lambda3 c<1 := by
  have h1 : 0 < 1-c := sub_pos.mpr hc
  have h2 : 0 < (2*c+1)^2 := sq_pos_of_ne_zero hne
  have hp : 0 < 2*(1-c)*(2*c+1)^2/9 := by positivity
  rw [← third_gap_factorization] at hp
  linarith

theorem fourth_gap_positive (c : ℝ) (hc : c<1) (hne : 2*c+1 ≠ 0) :
    lambda4 c<1 := by
  have h1 : 0 < 1-c := sub_pos.mpr hc
  have h2 : 0 < (2*c+1)^2 := sq_pos_of_ne_zero hne
  have hp : 0 < 10*(1-c)*(2*c+1)^2/27 := by positivity
  rw [← fourth_gap_factorization] at hp
  linarith

theorem canonical_third : lambda3 (1/3)=143/243 := by norm_num [lambda3]
theorem canonical_fourth : lambda4 (1/3)=229/729 := by norm_num [lambda4]

theorem tetra_symmetry_no_mixing :
    lambda3 (-1/2)=1 ∧ lambda4 (-1/2)=1 := by
  norm_num [lambda3,lambda4]

theorem iterate_scalar (a q : ℝ) (m : ℕ → ℝ)
    (h0 : m 0=a) (hs : ∀ n, m (n+1)=q*m n) :
    ∀ n, m n=q^n*a := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    rw [hs, ih, pow_succ]
    ring

theorem pair_second (d : ℝ) (h : d= -1/3) : d/3= -1/9 := by
  rw [h]; norm_num

theorem pair_fourth (d : ℝ) (h : d= -1/3) : (1+2*d^2)/15=11/135 := by
  rw [h]; norm_num

theorem pair_fourth_not_independent : (11/135 : ℝ) ≠ 1/9 := by norm_num

theorem sphere_even_moment_recurrence (k : ℕ) :
    (1 : ℝ)/(2*(k:ℝ)+1) * (2*(k:ℝ)+1)=1 := by
  field_simp

theorem average_equal (a b c d t : ℝ) (ha : a=t) (hb : b=t)
    (hc : c=t) (hd : d=t) : (a+b+c+d)/4=t := by
  rw [ha,hb,hc,hd]
  ring

/-- Integral bridge: the Haar pushforward identities for each direction
    are hypotheses here, NOT proved by this theorem. -/
theorem integral_average_of_equal_integrals
    {G : Type*} [MeasurableSpace G] (mu : MeasureTheory.Measure G)
    (f g h k : G → ℝ) (t : ℝ)
    (hf : MeasureTheory.Integrable f mu)
    (hg : MeasureTheory.Integrable g mu)
    (hh : MeasureTheory.Integrable h mu)
    (hk : MeasureTheory.Integrable k mu)
    (ef : (∫ x, f x ∂mu) = t)
    (eg : (∫ x, g x ∂mu) = t)
    (eh : (∫ x, h x ∂mu) = t)
    (ek : (∫ x, k x ∂mu) = t) :
    (∫ x, (f x + g x + h x + k x) ∂mu)/4=t := by
    have h1 := MeasureTheory.integral_add ((hf.add hg).add hh) hk
    have h2 := MeasureTheory.integral_add (hf.add hg) hh
    have h3 := MeasureTheory.integral_add hf hg
    rw [show (∫ x, f x + g x + h x + k x ∂mu) = (∫ x, (f + g + h) x ∂mu) + (∫ x, k x ∂mu) from h1,
        show (∫ x, (f + g + h) x ∂mu) = (∫ x, (f + g) x ∂mu) + (∫ x, h x ∂mu) from h2,
        show (∫ x, (f + g) x ∂mu) = (∫ x, f x ∂mu) + (∫ x, g x ∂mu) from h3,
        ef, eg, eh, ek]
    ring

end SSZPaper.RotationDynamics

#print axioms SSZPaper.RotationDynamics.transition_normalization
#print axioms SSZPaper.RotationDynamics.tetra_second_symbol
#print axioms SSZPaper.RotationDynamics.diffusion_coefficient
#print axioms SSZPaper.RotationDynamics.rotated_third_formula
#print axioms SSZPaper.RotationDynamics.rotated_fourth_formula
#print axioms SSZPaper.RotationDynamics.third_step_eigenvalue
#print axioms SSZPaper.RotationDynamics.fourth_step_eigenvalue
#print axioms SSZPaper.RotationDynamics.third_gap_factorization
#print axioms SSZPaper.RotationDynamics.fourth_gap_factorization
#print axioms SSZPaper.RotationDynamics.third_gap_positive
#print axioms SSZPaper.RotationDynamics.fourth_gap_positive
#print axioms SSZPaper.RotationDynamics.canonical_third
#print axioms SSZPaper.RotationDynamics.canonical_fourth
#print axioms SSZPaper.RotationDynamics.tetra_symmetry_no_mixing
#print axioms SSZPaper.RotationDynamics.iterate_scalar
#print axioms SSZPaper.RotationDynamics.pair_second
#print axioms SSZPaper.RotationDynamics.pair_fourth
#print axioms SSZPaper.RotationDynamics.pair_fourth_not_independent
#print axioms SSZPaper.RotationDynamics.sphere_even_moment_recurrence
#print axioms SSZPaper.RotationDynamics.average_equal
#print axioms SSZPaper.RotationDynamics.integral_average_of_equal_integrals
