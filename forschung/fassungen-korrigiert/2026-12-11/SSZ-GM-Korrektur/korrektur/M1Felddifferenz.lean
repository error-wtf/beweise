import korrektur.M1SchwachVerschiebung
import korrektur.M1MorreyMixed
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology
noncomputable section
namespace SSZ.M1

def shiftSegment (y : SegmentProfile) (a : Space) : SegmentProfile where
  y x := y.y (x+a)
  grad i x := y.grad i (x+a)
  yL6 := memLp_comp_add_right a y.yL6
  gradL2 i := memLp_comp_add_right a (y.gradL2 i)
  weak := weakGradient_comp_add_right a y.weak

theorem weak_field_sub (y z : SegmentProfile) :
    WeakGradient (fun x => y.y x - z.y x) (fun i x => y.grad i x - z.grad i x) := by
  intro i t ht hc
  obtain ⟨a,b⟩ := integrable_profile_weak_products y i ht hc
  obtain ⟨c,d⟩ := integrable_profile_weak_products z i ht hc
  simp only [sub_mul]
  rw [integral_sub a c,integral_sub b d,y.weak i t ht hc,z.weak i t ht hc]
  ring

def diffSegment (y z : SegmentProfile) : SegmentProfile where
  y x := y.y x - z.y x
  grad i x := y.grad i x - z.grad i x
  yL6 := y.yL6.sub z.yL6
  gradL2 i := (y.gradL2 i).sub (z.gradL2 i)
  weak := weak_field_sub y z

theorem diff_gradient_four (y z : SegmentProfile) (x : Space) :
    (fieldGradientSq (diffSegment y z) x)^2 ≤
      8*((fieldGradientSq y x)^2 + (fieldGradientSq z x)^2) := by
  have h : fieldGradientSq (diffSegment y z) x ≤
      2*(fieldGradientSq y x + fieldGradientSq z x) := by
    unfold fieldGradientSq
    rw [← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    change (y.grad i x - z.grad i x)^2 ≤ _
    nlinarith [sq_nonneg (y.grad i x + z.grad i x)]
  have k := pow_le_pow_left₀ (fieldGradient_nonnegative (diffSegment y z) x) h 2
  nlinarith [sq_nonneg (fieldGradientSq y x - fieldGradientSq z x)]

theorem diff_four_integrable (y z : SegmentProfile)
    (hy : Integrable (fun x => (fieldGradientSq y x)^2))
    (hz : Integrable (fun x => (fieldGradientSq z x)^2)) :
    Integrable (fun x => (fieldGradientSq (diffSegment y z) x)^2) := by
  refine ((hy.add hz).const_mul 8).mono_nonneg
    ((integrable_fieldGradientSq _).aestronglyMeasurable.pow 2)
    (Eventually.of_forall fun x => sq_nonneg _) (Eventually.of_forall (diff_gradient_four y z))

set_option maxHeartbeats 1200000 in
theorem distance_four_bound (y z : SegmentProfile) (a : Space)
    (hy : Integrable (fun x => (fieldGradientSq y x)^2))
    (hz : Integrable (fun x => (fieldGradientSq z x)^2)) :
    fieldDistanceFourth y z a ≤
      8*((∫ x, (fieldGradientSq y x)^2) + ∫ x, (fieldGradientSq z x)^2) := by
  have ht : Integrable (fun x => (fieldGradientSq (shiftSegment y a) x)^2) :=
    integrable_comp_add_right (F := fun x => (fieldGradientSq y x)^2) a hy
  have he : (∫ x, (fieldGradientSq (shiftSegment y a) x)^2) =
      ∫ x, (fieldGradientSq y x)^2 := integral_comp_add_right (F := fun x => (fieldGradientSq y x)^2) a hy
  rw [← he,← integral_add ht hz,← integral_const_mul]
  exact integral_mono (diff_four_integrable (shiftSegment y a) z ht hz)
    ((ht.add hz).const_mul 8) (diff_gradient_four (shiftSegment y a) z)
end SSZ.M1
#print axioms SSZ.M1.weak_field_sub
#print axioms SSZ.M1.diff_gradient_four
#print axioms SSZ.M1.diff_four_integrable
#print axioms SSZ.M1.distance_four_bound
