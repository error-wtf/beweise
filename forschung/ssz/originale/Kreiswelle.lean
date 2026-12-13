import VektorMaxwell
import Dispersion

noncomputable section
namespace SSZ.D064
open Real

/- D064, §§1–3. Real-valued plane wave along z with h = ±1.
    Frequencies Ω and wave numbers k are angular ones. -/

def angle (k Ω : ℝ) (x : Point) := k*x 3 - Ω*x 0
def co (k Ω : ℝ) : Scalar := fun x => cos (angle k Ω x)
def si (k Ω : ℝ) : Scalar := fun x => sin (angle k Ω x)
def coef (k Ω : ℝ) (i : Fin 4) := angle k Ω (Pi.single i 1)
def electric (h k Ω : ℝ) : Field := ![co k Ω, h • si k Ω, 0]
def magnetic (h k Ω : ℝ) : Field := ![-(h • si k Ω), co k Ω, 0]
def axial (w : ℝ) : Field := uniform ![0,0,w]

theorem co_smooth (k Ω : ℝ) : ContDiff ℝ 2 (co k Ω) := by
  unfold co angle
  fun_prop

theorem si_smooth (k Ω : ℝ) : ContDiff ℝ 2 (si k Ω) := by
  unfold si angle
  fun_prop

theorem regular_wave (h k Ω w : ℝ) :
    C2 (electric h k Ω) ∧ C2 (magnetic h k Ω) ∧ C1 (axial w) := by
  refine ⟨?_,?_,?_⟩
  · intro j
    fin_cases j <;> simp [electric] <;> first
      | exact co_smooth k Ω
      | exact (si_smooth k Ω).const_smul h
      | exact contDiff_const
  · intro j
    fin_cases j <;> simp [magnetic] <;> first
      | exact co_smooth k Ω
      | exact ((si_smooth k Ω).const_smul h).neg
      | exact contDiff_const
  · exact fun _ => differentiable_const _

theorem angular_derivatives (k Ω : ℝ) (i : Fin 4) :
    P i (co k Ω) = -(coef k Ω i) • si k Ω ∧
    P i (si k Ω) = coef k Ω i • co k Ω := by
  have hh (x : Point) : HasFDerivAt (angle k Ω)
      (k • ContinuousLinearMap.proj (3 : Fin 4) - Ω • ContinuousLinearMap.proj (0 : Fin 4)) x :=  ((hasFDerivAt_apply (𝕜 := ℝ) 3 x).const_mul k).sub
    ((hasFDerivAt_apply (𝕜 := ℝ) 0 x).const_mul Ω)
  constructor
  · funext x
    unfold co P
    rw [(hh x).cos.fderiv]
    simp [si,coef,angle]
    ring
  · funext x
    unfold si P
    rw [(hh x).sin.fderiv]
    simp [co,coef,angle,mul_comm]

theorem field_derivatives {h : ℝ} (hh : h^2 = 1) (k Ω : ℝ) (i : Fin 4) :
    pd i (electric h k Ω) = (h * coef k Ω i) • magnetic h k Ω ∧
    pd i (magnetic h k Ω) = -(h * coef k Ω i) • electric h k Ω := by
  obtain ⟨dco,dsi⟩ := angular_derivatives k Ω i
  rcases sq_eq_one_iff.mp hh with rfl | rfl <;>
    constructor <;> funext j <;> fin_cases j <;>
    simp [pd,electric,magnetic,P_zero,P_neg,dco,dsi]

theorem wave_curls {h : ℝ} (hh : h^2 = 1) (k Ω : ℝ) :
    curl (electric h k Ω) = -(h*k) • electric h k Ω ∧
    curl (magnetic h k Ω) = -(h*k) • magnetic h k Ω := by
  have he (i) := (angular_derivatives k Ω i).1
  have hf (i) := (angular_derivatives k Ω i).2
  rcases sq_eq_one_iff.mp hh with rfl | rfl <;>
    constructor <;> funext j <;> fin_cases j <;>
    simp [curl,electric,magnetic,P_zero,P_neg,he,hf,coef,angle]

theorem wave_divergences (h k Ω : ℝ) :
    divergence (electric h k Ω) = 0 ∧ divergence (magnetic h k Ω) = 0 := by
  have ds := (si_smooth k Ω).differentiable (by norm_num)
  have he (i) := (angular_derivatives k Ω i).1
  have hf (i) := (angular_derivatives k Ω i).2
  simp [divergence,electric,magnetic,P_zero,P_neg,P_smul _ h ds,he,hf,coef,angle]

theorem axial_action (h k Ω w : ℝ) :
    cross (axial w) (electric h k Ω) = w • magnetic h k Ω ∧
    cross (axial w) (magnetic h k Ω) = -w • electric h k Ω := by
  constructor <;> funext j x <;> fin_cases j <;>
    simp [cross,axial,uniform,electric,magnetic] <;> ring


theorem electric_smul_eq (h k Ω a b : ℝ) :
    a • electric h k Ω = b • electric h k Ω ↔ a=b := by
  constructor
  · intro hd
    simpa [electric,co,angle] using congrFun (congrFun hd 0) 0
  · exact fun he => he ▸ rfl

theorem magnetic_smul_eq (h k Ω a b : ℝ) :
    a • magnetic h k Ω = b • magnetic h k Ω ↔ a=b := by
  constructor
  · intro hd
    simpa [magnetic,co,angle] using congrFun (congrFun hd 1) 0
  · exact fun he => he ▸ rfl

/-- Exact frequency of the displayed first-order Cartesian system on this family. -/
theorem first_order_iff {h : ℝ} (hh : h^2 = 1) (k Ω c w : ℝ) :
    RotSystem c (axial w) (electric h k Ω) (magnetic h k Ω) ↔
    Ω = c*k - h*w := by
  obtain ⟨de,db⟩ := field_derivatives hh k Ω 0
  obtain ⟨ce,cb⟩ := wave_curls hh k Ω
  obtain ⟨xe,xb⟩ := axial_action h k Ω w
  have ct : coef k Ω 0 = -Ω := by simp [coef,angle]
  constructor
  · intro hs
    have H := hs.ampere
    rw [de,ct,cb,xe,smul_smul,← add_smul,magnetic_smul_eq] at H
    linear_combination -h * H - (Ω-c*k)*hh
  · intro ho
    obtain ⟨re,rb,rw'⟩ := regular_wave h k Ω w
    obtain ⟨ge,gb⟩ := wave_divergences h k Ω
    refine ⟨rw',re,rb,?_,?_,ge,gb⟩
    · rw [db,ct,ce,xb,smul_smul,← add_smul,electric_smul_eq]
      linear_combination h * ho - w * hh
    · rw [de,ct,cb,xe,smul_smul,← add_smul,magnetic_smul_eq]
      linear_combination -h * ho + w * hh

theorem second_derivative {h : ℝ} (hh : h^2 = 1) (k Ω : ℝ) (i : Fin 4) :
    pd i (pd i (electric h k Ω)) = -(coef k Ω i)^2 • electric h k Ω ∧
    pd i (pd i (magnetic h k Ω)) = -(coef k Ω i)^2 • magnetic h k Ω := by
  obtain ⟨de,db⟩ := field_derivatives hh k Ω i
  obtain ⟨re,rb,_⟩ := regular_wave h k Ω 0
  constructor
  · rw [de, pd_smul i _ rb.toC1, db, smul_smul, electric_smul_eq]
    linear_combination -(coef k Ω i)^2 * hh
  · rw [db, pd_smul i _ re.toC1, de, smul_smul, magnetic_smul_eq]
    linear_combination -(coef k Ω i)^2 * hh

theorem second_time_and_lap {h : ℝ} (hh : h^2 = 1) (k Ω : ℝ) :
    pd 0 (pd 0 (electric h k Ω)) = -Ω^2 • electric h k Ω ∧
    lap (electric h k Ω) = -k^2 • electric h k Ω ∧
    pd 0 (pd 0 (magnetic h k Ω)) = -Ω^2 • magnetic h k Ω ∧
    lap (magnetic h k Ω) = -k^2 • magnetic h k Ω := by
  have de (i) := (second_derivative hh k Ω i).1
  have db (i) := (second_derivative hh k Ω i).2
  simp [lap,de,db,coef,angle]

theorem cross_scaled (F G : Field) (a : ℝ) :
    cross F (a • G) = a • cross F G := by
  funext j x
  fin_cases j <;> simp [cross] <;> ring

def reduced (c : ℝ) (W E : Field) : Prop :=
  pd 0 (pd 0 E) - (c^2) • lap E = cross W (pd 0 E)

def printed (c : ℝ) (W E : Field) : Prop :=
  pd 0 E - (c^2) • lap E = cross W (pd 0 (pd 0 E))

/-- The quadratic law follows exactly for a separately postulated,
    dimensionally corrected second-order equation. -/
theorem reduced_iff {h : ℝ} (hh : h^2 = 1) (k Ω c w : ℝ) :
    reduced c (axial w) (electric h k Ω) ↔ Ω^2+h*w*Ω-(c*k)^2=0 := by
  obtain ⟨dt,dl,_⟩ := second_time_and_lap hh k Ω
  have de := (field_derivatives hh k Ω 0).1
  have xb := (axial_action h k Ω w).2
  have ct : coef k Ω 0 = -Ω := by simp [coef,angle]
  unfold reduced
  rw [dt,dl,de,ct,cross_scaled,xb,smul_smul,smul_smul,← sub_smul,electric_smul_eq]
  constructor <;> intro H <;> linarith

theorem magnetic_reduced_iff {h : ℝ} (hh : h^2 = 1) (k Ω c w : ℝ) :
    reduced c (axial w) (magnetic h k Ω) ↔ Ω^2+h*w*Ω-(c*k)^2=0 := by
  obtain ⟨_,_,dt,dl⟩ := second_time_and_lap hh k Ω
  have db := (field_derivatives hh k Ω 0).2
  have xe := (axial_action h k Ω w).1
  have ct : coef k Ω 0 = -Ω := by simp [coef,angle]
  unfold reduced
  rw [dt,dl,db,ct,cross_scaled,xe,smul_smul,smul_smul,← sub_smul,magnetic_smul_eq]
  constructor <;> intro H <;> linarith

theorem positive_reduced_iff {h c k Ω : ℝ} (hh : h^2 = 1)
    (hc : 0 < c) (hk : 0 < k) (hΩ : 0 < Ω) (w : ℝ) :
    reduced c (axial w) (electric h k Ω) ↔ Ω = branch c (-h*w) k := by
  rw [reduced_iff hh]
  constructor
  · intro hs
    apply Original.freq_unique _ (mul_pos hc hk) hΩ
    linarith
  · intro hs
    rw [hs,branch]
    linarith [(Original.freq_solution (-h*w) (mul_pos hc hk)).2]

theorem printed_impossible {h c k : ℝ} (hh : h^2 = 1)
    (hc : 0 < c) (hk : 0 < k) (Ω w : ℝ) :
    ¬ printed c (axial w) (electric h k Ω) ∧
    ¬ printed c (axial w) (magnetic h k Ω) := by
  obtain ⟨dte,dle,dtb,dlb⟩ := second_time_and_lap hh k Ω
  obtain ⟨de,db⟩ := field_derivatives hh k Ω 0
  obtain ⟨xe,xb⟩ := axial_action h k Ω w
  have hn : c^2 * k^2 ≠ 0 := by positivity
  constructor <;> intro hp <;> unfold printed at hp
  · rw [dte,de,dle,cross_scaled,xe] at hp
    apply hn
    simpa [electric,magnetic,co,si,angle] using congrFun (congrFun hp 0) 0
  · rw [dtb,db,dlb,cross_scaled,xb] at hp
    apply hn
    simpa [electric,magnetic,co,si,angle] using congrFun (congrFun hp 1) 0


/-- The dropped term is first order, not an error of order w². -/
theorem curl_rotation {h : ℝ} (hh : h^2 = 1) (k Ω w : ℝ) :
    curl (cross (axial w) (magnetic h k Ω)) = (h*w*k) • electric h k Ω ∧
    curl (cross (axial w) (electric h k Ω)) = -(h*w*k) • magnetic h k Ω := by
  obtain ⟨re,rb,_⟩ := regular_wave h k Ω w
  obtain ⟨ce,cb⟩ := wave_curls hh k Ω
  obtain ⟨xe,xb⟩ := axial_action h k Ω w
  rw [xb,xe,curl_smul _ re.toC1,curl_smul _ rb.toC1,ce,cb]
  constructor <;> module

theorem residual (h k c w : ℝ) :
    (c*k-h*w)^2 + h*w*(c*k-h*w) - (c*k)^2 = -h*w*c*k := by ring

/-- Smooth, positive-frequency counterexample for each nonzero rotation
    smaller in magnitude than ck, and either helicity. -/
theorem rotating_counterexample {h c k w : ℝ} (hh : h^2=1)
    (hc : 0<c) (hk : 0<k) (hw : w≠0) (hs : |w|<c*k) :
    ∃ Ω, 0<Ω ∧ RotSystem c (axial w) (electric h k Ω) (magnetic h k Ω) ∧
      curl (cross (axial w) (magnetic h k Ω)) ≠ 0 ∧
      ¬reduced c (axial w) (electric h k Ω) ∧
      ¬reduced c (axial w) (magnetic h k Ω) ∧
      ¬printed c (axial w) (electric h k Ω) ∧
      Ω ≠ branch c (-h*w) k := by
  have hn : h ≠ 0 := by intro hf; simp [hf] at hh
  have hp : 0 < c*k-h*w := by
    rcases sq_eq_one_iff.mp hh with rfl | rfl <;>
      linarith [(abs_lt.mp hs).1,(abs_lt.mp hs).2]
  have hm : -h*w*c*k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hn) hw) hc.ne') hk.ne'
  have hf : ¬reduced c (axial w) (electric h k (c*k-h*w)) := by
    rwa [reduced_iff hh,residual]
  refine ⟨_, hp, (first_order_iff hh _ _ _ _).2 rfl, ?_, hf, ?_,
    (printed_impossible hh hc hk _ w).1, mt (positive_reduced_iff hh hc hk hp w).2 hf⟩
  · rw [(curl_rotation hh k _ w).1]
    intro he
    have hg : h*w*k = 0 := (electric_smul_eq _ _ _ _ 0).1 (by simpa using he)
    exact mul_ne_zero (mul_ne_zero hn hw) hk.ne' hg
  · rwa [magnetic_reduced_iff hh,residual]

theorem wave_geometry {h : ℝ} (hh : h^2 = 1) (k Ω : ℝ) :
    dot (electric h k Ω) (electric h k Ω) = 1 ∧
    dot (magnetic h k Ω) (magnetic h k Ω) = 1 ∧
    dot (electric h k Ω) (magnetic h k Ω) = 0 ∧
    cross (electric h k Ω) (magnetic h k Ω) = axial 1 := by
  have hnorm (x : Point) :
      co k Ω x * co k Ω x + h * si k Ω x * (h * si k Ω x) = 1 := by
    unfold co si
    linear_combination sin_sq_add_cos_sq (angle k Ω x) + (sin (angle k Ω x))^2 * hh
  refine ⟨?_,?_,?_,?_⟩
  · funext x
    simp [dot,electric]
    linarith [hnorm x]
  · funext x
    simp [dot,magnetic]
    linarith [hnorm x]
  · funext x
    simp [dot,electric,magnetic]
    ring
  · funext j x
    fin_cases j <;> simp [cross,electric,magnetic,axial,uniform]
    linarith [hnorm x]

theorem unrotated_wave {h : ℝ} (hh : h^2=1) (k c : ℝ) :
    RotSystem c 0 (electric h k (c*k)) (magnetic h k (c*k)) ∧
    reduced c 0 (electric h k (c*k)) := by
  have hz : axial 0 = 0 := by funext j x; fin_cases j <;> rfl
  rw [← hz,first_order_iff hh,reduced_iff hh]
  simp

end SSZ.D064
#print axioms SSZ.D064.co_smooth
#print axioms SSZ.D064.si_smooth
#print axioms SSZ.D064.regular_wave
#print axioms SSZ.D064.angular_derivatives
#print axioms SSZ.D064.field_derivatives
#print axioms SSZ.D064.wave_curls
#print axioms SSZ.D064.wave_divergences
#print axioms SSZ.D064.axial_action
#print axioms SSZ.D064.electric_smul_eq
#print axioms SSZ.D064.magnetic_smul_eq
#print axioms SSZ.D064.first_order_iff
#print axioms SSZ.D064.second_derivative
#print axioms SSZ.D064.second_time_and_lap
#print axioms SSZ.D064.cross_scaled
#print axioms SSZ.D064.reduced_iff
#print axioms SSZ.D064.magnetic_reduced_iff
#print axioms SSZ.D064.positive_reduced_iff
#print axioms SSZ.D064.printed_impossible
#print axioms SSZ.D064.curl_rotation
#print axioms SSZ.D064.residual
#print axioms SSZ.D064.rotating_counterexample
#print axioms SSZ.D064.wave_geometry
#print axioms SSZ.D064.unrotated_wave
