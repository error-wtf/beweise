import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section

namespace SSZPaper.Orientation

/-- Raw directions have length sqrt 3. Their ten antipodal pairs
    are the four cube pairs and six golden-ratio pairs. -/
def pairPower (k : ℕ) (u : ℝ) : ℝ := u^k + (-u)^k

def rawMoment (k : ℕ) (a b x y z : ℝ) : ℝ :=
  (pairPower k (x+y+z) + pairPower k (x+y-z) +
   pairPower k (x-y+z) + pairPower k (x-y-z) +
   pairPower k (a*y+b*z) + pairPower k (a*y-b*z) +
   pairPower k (b*x+a*z) + pairPower k (b*x-a*z) +
   pairPower k (a*x+b*y) + pairPower k (a*x-b*y))/20

theorem golden_fourth (a b : ℝ) (h2 : a^2+b^2=3) (hab : a*b=1) :
    a^4+b^4=7 := by
  calc
    a^4+b^4 = (a^2+b^2)^2-2*(a*b)^2 := by ring
    _ = 7 := by rw [h2, hab]; norm_num

theorem golden_sixth (a b : ℝ) (h2 : a^2+b^2=3) (hab : a*b=1) :
    a^6+b^6=18 := by
  calc
    a^6+b^6 = (a^2+b^2)^3-3*(a*b)^2*(a^2+b^2) := by ring
    _ = 18 := by rw [h2, hab]; norm_num

theorem raw_zero (a b x y z : ℝ) : rawMoment 0 a b x y z=1 := by
  norm_num [rawMoment, pairPower]

theorem raw_one (a b x y z : ℝ) : rawMoment 1 a b x y z=0 := by
  unfold rawMoment pairPower
  ring

theorem raw_three (a b x y z : ℝ) : rawMoment 3 a b x y z=0 := by
  unfold rawMoment pairPower
  ring

theorem raw_five (a b x y z : ℝ) : rawMoment 5 a b x y z=0 := by
  unfold rawMoment pairPower
  ring

theorem raw_two (a b x y z : ℝ) (h2 : a^2+b^2=3) :
    rawMoment 2 a b x y z=x^2+y^2+z^2 := by
  calc
    rawMoment 2 a b x y z =
        (2+a^2+b^2)*(x^2+y^2+z^2)/5 := by
          unfold rawMoment pairPower
          ring
    _ = _ := by
      have h : 2+a^2+b^2=5 := by linarith
      rw [h]
      ring

theorem raw_four (a b x y z : ℝ) (h2 : a^2+b^2=3) (hab : a*b=1) :
    rawMoment 4 a b x y z=9*(x^2+y^2+z^2)^2/5 := by
  calc
    rawMoment 4 a b x y z =
        ((2+(a^4+b^4))*(x^4+y^4+z^4)
          +(12+6*(a*b)^2)*(x^2*y^2+y^2*z^2+z^2*x^2))/5 := by
            unfold rawMoment pairPower
            ring
    _ = _ := by rw [golden_fourth a b h2 hab, hab]; ring

/-- Sixth moment in raw coordinates, including its orientation dependence.
    The normalized spherical moment is this divided by 27. -/
theorem raw_six (a b x y z : ℝ) (h2 : a^2+b^2=3) (hab : a*b=1) :
    rawMoment 6 a b x y z =
      4*(x^6+y^6+z^6)
      +(6+3*a^2)*(x^4*y^2+y^4*z^2+z^4*x^2)
      +(6+3*b^2)*(x^2*y^4+y^2*z^4+z^2*x^4)
      +36*x^2*y^2*z^2 := by
  calc
    rawMoment 6 a b x y z =
      (2+(a^6+b^6))*(x^6+y^6+z^6)/5
      +(6+3*a^2*(a*b)^2)*(x^4*y^2+y^4*z^2+z^4*x^2)
      +(6+3*b^2*(a*b)^2)*(x^2*y^4+y^2*z^4+z^2*x^4)
      +36*x^2*y^2*z^2 := by
        unfold rawMoment pairPower
        ring
    _ = _ := by rw [golden_sixth a b h2 hab, hab]; ring

theorem normalized_second (a b x y z : ℝ) (h2 : a^2+b^2=3) :
    rawMoment 2 a b x y z/3=(x^2+y^2+z^2)/3 := by
  rw [raw_two a b x y z h2]

theorem normalized_fourth (a b x y z : ℝ) (h2 : a^2+b^2=3) (hab : a*b=1) :
    rawMoment 4 a b x y z/9=(x^2+y^2+z^2)^2/5 := by
  rw [raw_four a b x y z h2 hab]
  ring

theorem sixth_axis (a b : ℝ) (h2 : a^2+b^2=3) (hab : a*b=1) :
    rawMoment 6 a b 1 0 0/27=4/27 := by
  rw [raw_six a b 1 0 0 h2 hab]
  ring

theorem sixth_axis_difference : (4/27:ℝ)-1/7=1/189 := by norm_num

theorem golden_conditions (b : ℝ) (h : b^2=b+1) :
    (b-1)^2+b^2=3 ∧ (b-1)*b=1 := by
  constructor <;> nlinarith

abbrev Vec := ℝ × ℝ × ℝ

def dot (u v : Vec) : ℝ :=
  u.1*v.1+u.2.1*v.2.1+u.2.2*v.2.2

/-- Four raw unit-length-sqrt(3) vectors with mutual dot product -1. -/
def tetraOK (u v w q : Vec) : Prop :=
  dot u u=3 ∧ dot v v=3 ∧ dot w w=3 ∧ dot q q=3 ∧
  dot u v= -1 ∧ dot u w= -1 ∧ dot u q= -1 ∧
  dot v w= -1 ∧ dot v q= -1 ∧ dot w q= -1

theorem tetra_config_1 (a b : ℝ) (h2 : a^2+b^2=3)
    (hab : a*b=1) (hd : b-a=1) :
    tetraOK (-1, -1, -1) (-1, 1, 1) (1, -1, 1) (1, 1, -1) := by
  have _h2 := h2
  have _hab := hab
  have _hd := hd
  unfold tetraOK dot
  repeat' constructor
  all_goals (dsimp; nlinarith)

theorem tetra_config_2 (a b : ℝ) (h2 : a^2+b^2=3)
    (hab : a*b=1) (hd : b-a=1) :
    tetraOK (-1, -1, 1) (0, -a, -b) (-a, b, 0) (b, 0, a) := by
  have _h2 := h2
  have _hab := hab
  have _hd := hd
  unfold tetraOK dot
  repeat' constructor
  all_goals (dsimp; nlinarith)

theorem tetra_config_3 (a b : ℝ) (h2 : a^2+b^2=3)
    (hab : a*b=1) (hd : b-a=1) :
    tetraOK (-1, 1, -1) (-a, -b, 0) (b, 0, -a) (0, a, b) := by
  have _h2 := h2
  have _hab := hab
  have _hd := hd
  unfold tetraOK dot
  repeat' constructor
  all_goals (dsimp; nlinarith)

theorem tetra_config_4 (a b : ℝ) (h2 : a^2+b^2=3)
    (hab : a*b=1) (hd : b-a=1) :
    tetraOK (1, -1, -1) (-b, 0, -a) (0, -a, b) (a, b, 0) := by
  have _h2 := h2
  have _hab := hab
  have _hd := hd
  unfold tetraOK dot
  repeat' constructor
  all_goals (dsimp; nlinarith)

theorem tetra_config_5 (a b : ℝ) (h2 : a^2+b^2=3)
    (hab : a*b=1) (hd : b-a=1) :
    tetraOK (1, 1, 1) (0, a, -b) (-b, 0, a) (a, -b, 0) := by
  have _h2 := h2
  have _hab := hab
  have _hd := hd
  unfold tetraOK dot
  repeat' constructor
  all_goals (dsimp; nlinarith)

/-- Equal weight over five configurations, each with four equally
    weighted directions, gives the twenty-direction arithmetic mean. -/
theorem equal_configuration_weight (s1 s2 s3 s4 s5 : ℝ) :
    (s1/4+s2/4+s3/4+s4/4+s5/4)/5=(s1+s2+s3+s4+s5)/20 := by
  ring

/-- A finite time remainder bound, given an exact full-cycle mean. -/
theorem cycle_remainder_bound (n r err : ℝ) (hn : 0<n)
    (hr : 0≤r) (hr5 : r≤4) (he : |err|≤2*r) :
    |err/n|≤8/n := by
  have _hr := hr
  rw [abs_div, abs_of_pos hn]
  exact (div_le_div_iff_of_pos_right hn).2 (by linarith)

end SSZPaper.Orientation

#print axioms SSZPaper.Orientation.golden_fourth
#print axioms SSZPaper.Orientation.golden_sixth
#print axioms SSZPaper.Orientation.raw_zero
#print axioms SSZPaper.Orientation.raw_one
#print axioms SSZPaper.Orientation.raw_three
#print axioms SSZPaper.Orientation.raw_five
#print axioms SSZPaper.Orientation.raw_two
#print axioms SSZPaper.Orientation.raw_four
#print axioms SSZPaper.Orientation.raw_six
#print axioms SSZPaper.Orientation.normalized_second
#print axioms SSZPaper.Orientation.normalized_fourth
#print axioms SSZPaper.Orientation.sixth_axis
#print axioms SSZPaper.Orientation.sixth_axis_difference
#print axioms SSZPaper.Orientation.golden_conditions
#print axioms SSZPaper.Orientation.tetra_config_1
#print axioms SSZPaper.Orientation.tetra_config_2
#print axioms SSZPaper.Orientation.tetra_config_3
#print axioms SSZPaper.Orientation.tetra_config_4
#print axioms SSZPaper.Orientation.tetra_config_5
#print axioms SSZPaper.Orientation.equal_configuration_weight
#print axioms SSZPaper.Orientation.cycle_remainder_bound
