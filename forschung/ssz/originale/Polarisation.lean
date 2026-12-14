import Kreiswelle

noncomputable section
namespace SSZ.D064
open Real Original MeasureTheory intervalIntegral

abbrev Vec := Fin 3 → ℝ
def localVec (F : Field) (x : Point) : Vec := fun i => F i x
def axis (a : ℝ) : Vec := ![cos a, sin a, 0]

theorem cross_add (W E F : Field) : cross W (E + F) = cross W E + cross W F := by
  funext j
  fin_cases j <;> simp [cross] <;> ring

theorem divergence_add {F G : Field} (hf : C1 F) (hg : C1 G) :
    divergence (F + G) = divergence F + divergence G := by
  simp [divergence]
  rw [P_add 1 (hf _) (hg _),P_add 2 (hf _) (hg _),P_add 3 (hf _) (hg _)]
  ring

theorem superposition {c : ℝ} {W E B F G : Field}
    (h : RotSystem c W E B) (g : RotSystem c W F G) :
    RotSystem c W (E+F) (B+G) := by
  have he := h.elec.toC1
  have hb := h.magn.toC1
  have hf := g.elec.toC1
  have hg := g.magn.toC1
  refine ⟨h.rot,fun i => (h.elec i).add (g.elec i),
    fun i => (h.magn i).add (g.magn i),?_,?_,?_,?_⟩
  · rw [pd_add _ hb hg,h.faraday,g.faraday,curl_add he hf,cross_add,smul_add]
    abel
  · rw [pd_add _ he hf,h.ampere,g.ampere,curl_add hb hg,cross_add,smul_add]
    abel
  · rw [divergence_add he hf,h.divE,g.divE,zero_add]
  · rw [divergence_add hb hg,h.divB,g.divB,zero_add]

theorem reduced_add {c : ℝ} {W E F : Field} (he : C2 E) (hf : C2 F)
    (h : reduced c W E) (g : reduced c W F) : reduced c W (E+F) := by
  have d2 (i) : pd i (pd i (E+F)) = pd i (pd i E) + pd i (pd i F) := by
    rw [pd_add i he.toC1 hf.toC1]
    exact pd_add i (fun j => P_diff i (he j)) (fun j => P_diff i (hf j))
  have hl : lap (E+F) = lap E + lap F := by
    unfold lap
    rw [d2,d2,d2]
    abel
  unfold reduced at *
  rw [hl,d2,pd_add 0 he.toC1 hf.toC1,cross_add,smul_add,← h,← g]
  abel

theorem axis_norm (a : ℝ) : (axis a 0)^2 + (axis a 1)^2 = 1 ∧ axis a 2 = 0 := by
  simp [axis,cos_sq_add_sin_sq]

theorem linear_polarisation (a b : ℝ) :
    (![cos a, sin a, 0] : Vec) + ![cos b, -sin b, 0] =
      (2 * cos ((a+b)/2)) • axis ((a-b)/2) := by
  funext j
  fin_cases j <;> simp [axis]
  · exact cos_add_cos a b
  · rw [← sub_eq_add_neg, sin_sub_sin]
    ring

theorem electric_sum (k l Ω ν : ℝ) (x : Point) :
    localVec (electric 1 k Ω + electric (-1) l ν) x =
      (2 * cos ((angle k Ω x + angle l ν x)/2)) •
        axis ((angle k Ω x - angle l ν x)/2) := by
  rw [← linear_polarisation]
  funext j
  fin_cases j <;> simp [localVec, electric, co, si]

theorem first_order_polarisation (k c w : ℝ) :
    RotSystem c (axial w)
      (electric 1 k (c*k-w) + electric (-1) k (c*k+w))
      (magnetic 1 k (c*k-w) + magnetic (-1) k (c*k+w)) ∧
    ∀ x, localVec (electric 1 k (c*k-w) + electric (-1) k (c*k+w)) x =
      (2 * cos (angle k (c*k) x)) • axis (w*x 0) := by
  constructor
  · apply superposition
    · exact (first_order_iff (by norm_num) _ _ _ _).2 (by ring)
    · exact (first_order_iff (by norm_num) _ _ _ _).2 (by ring)
  · intro x
    rw [electric_sum]
    congr 3 <;> unfold angle <;> ring

theorem first_order_speed (k c w h : ℝ) :
    HasDerivAt (fun z => c*z - h*w) c k ∧
    HasDerivAt (deriv (fun z => c*z - h*w)) 0 k ∧ (c*k+w) - (c*k-w) = 2*w := by
  have hd (x : ℝ) : HasDerivAt (fun z => c*z - h*w) c x := by
    simpa using ((hasDerivAt_id' x).const_mul c).sub_const (h*w)
  have he : deriv (fun z => c*z - h*w) = fun _ => c := funext fun x => (hd x).deriv
  rw [he]
  exact ⟨hd k, hasDerivAt_const _ _, by ring⟩

theorem branch_electric {k c : ℝ} (hc : 0<c) (hk : 0<k) (w : ℝ)
    {h : ℝ} (hh : h^2=1) :
    reduced c (axial w) (electric h k (branch c (-h*w) k)) :=
  (positive_reduced_iff hh hc hk (freq_solution _ (mul_pos hc hk)).1 w).2 rfl

theorem reduced_polarisation {k c : ℝ} (hc : 0<c) (hk : 0<k) (w : ℝ) :
    reduced c (axial w)
      (electric 1 k (branch c (-w) k) + electric (-1) k (branch c w k)) ∧
    ∀ x, localVec
      (electric 1 k (branch c (-w) k) + electric (-1) k (branch c w k)) x =
      (2 * cos (angle k (rad c w k/2) x)) • axis (w*x 0/2) := by
  constructor
  · apply reduced_add (regular_wave _ _ _ w).1 (regular_wave _ _ _ w).1
    · simpa using branch_electric hc hk w (h:=1) (by norm_num)
    · simpa using branch_electric hc hk w (h:= -1) (by norm_num)
  · intro x
    rw [electric_sum]
    have ha : (angle k (branch c (-w) k) x + angle k (branch c w k) x)/2 =
        angle k (rad c w k/2) x := by
      unfold angle branch freq rad
      rw [neg_sq]
      ring
    have hd : (angle k (branch c (-w) k) x - angle k (branch c w k) x)/2 =
        w*x 0/2 := by
      unfold angle branch freq
      rw [neg_sq]
      ring
    rw [ha,hd]

/-- Adiabatic phase ansatz. Each accumulated phase is an actual interval
    integral. A field satisfying these phases is not presumed to solve a
    variable-coefficient Maxwell system. -/
def accumulated (c k : ℝ) (w : ℝ → ℝ) (a b : ℝ) :=
  ∫ t in a..b, branch c (w t) k

theorem continuous_branch (c k : ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    Continuous (fun t => branch c (w t) k) := by
  unfold branch freq
  fun_prop

theorem accumulated_gap (c k a b : ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    accumulated c k w a b - accumulated c k (fun t => -w t) a b =
    ∫ t in a..b, w t := by
  unfold accumulated
  rw [← intervalIntegral.integral_sub ((continuous_branch c k hw).intervalIntegrable a b)
      ((continuous_branch c k (w:=fun t => -w t) hw.neg).intervalIntegrable a b)]
  simp [branch,helicity_gap]

theorem rotation_integral (c k z a b : ℝ) {w : ℝ → ℝ} (hw : Continuous w) :
    let A := k*z - accumulated c k (fun t => -w t) a b
    let B := k*z - accumulated c k w a b
    (![cos A,sin A,0] : Vec) + ![cos B,-sin B,0] =
      (2*cos ((A+B)/2)) • axis ((∫ t in a..b, w t)/2) := by
  dsimp only
  rw [linear_polarisation]
  have hg := accumulated_gap c k a b hw
  congr 2
  linarith

theorem path_conversion {v : ℝ} (hv : 0<v) (w : ℝ → ℝ) (a b : ℝ) :
    (∫ t in a..b, w (v*t))/2 = (∫ s in v*a..v*b, w s)/(2*v) := by
  rw [integral_comp_mul_left w hv.ne',smul_eq_mul]
  field_simp

theorem radial_rotation (c k a b w₀ : ℝ) {r₀ p : ℝ} (hp : 0<p)
    {r : ℝ → ℝ} (hr : Continuous r) (hrp : ∀ t, 0<r t) :
    accumulated c k (fun t => omega w₀ r₀ p (r t)) a b -
    accumulated c k (fun t => -omega w₀ r₀ p (r t)) a b =
    w₀ * ∫ t in a..b, (r₀ / r t)^p := by
  have hw : Continuous (fun t => omega w₀ r₀ p (r t)) :=
    continuous_const.mul ((continuous_const.div hr (fun t => (hrp t).ne')).rpow
      continuous_const (fun _ => Or.inr hp))
  rw [accumulated_gap c k a b hw]
  unfold omega
  rw [intervalIntegral.integral_const_mul]

end SSZ.D064
#print axioms SSZ.D064.cross_add
#print axioms SSZ.D064.divergence_add
#print axioms SSZ.D064.superposition
#print axioms SSZ.D064.reduced_add
#print axioms SSZ.D064.axis_norm
#print axioms SSZ.D064.linear_polarisation
#print axioms SSZ.D064.electric_sum
#print axioms SSZ.D064.first_order_polarisation
#print axioms SSZ.D064.first_order_speed
#print axioms SSZ.D064.branch_electric
#print axioms SSZ.D064.reduced_polarisation
#print axioms SSZ.D064.continuous_branch
#print axioms SSZ.D064.accumulated_gap
#print axioms SSZ.D064.rotation_integral
#print axioms SSZ.D064.path_conversion
#print axioms SSZ.D064.radial_rotation
