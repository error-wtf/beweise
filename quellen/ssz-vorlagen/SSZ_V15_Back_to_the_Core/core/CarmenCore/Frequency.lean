import CarmenCore.Clock

set_option autoImplicit false

open scoped BigOperators

namespace CarmenCore

noncomputable section

/- CC-06: two different operational comparisons. -/
theorem clock_frequency_ratio (f N M : ℝ) (hf : f≠0) (hN : N≠0) (hM : M≠0) :
    coordinateClockFrequency f M / coordinateClockFrequency f N = N/M := by
  unfold coordinateClockFrequency clockRate
  field_simp [hf,hN,hM] <;> ring

theorem stationary_signal_ratio (f N M : ℝ) (hf : f≠0) (hN : N≠0) (hM : M≠0) :
    localSignalFrequency f M / localSignalFrequency f N = M/N := by
  unfold localSignalFrequency clockRate
  field_simp [hf,hN,hM] <;> ring

theorem inverse_ratios_conflict (N M : ℝ) (hN : 0<N) (hM : 0<M)
    (h : N/M=M/N) : N=M := by
  have he := h
  field_simp [ne_of_gt hN,ne_of_gt hM] at he
  have hz : (N-M)*(N+M)=0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (by positivity))

theorem locked_signal_no_shift (f D1 D2 : ℝ) (h1 : D1≠0) (h2 : D2≠0) :
    (f*D1)/D1 = (f*D2)/D2 := by field_simp [h1,h2]

theorem stationary_redshift (N : ℝ) (hN : N≠0) :
    1/clockRate N - 1 = xi N := by
  unfold clockRate xi segmentFactor
  field_simp [hN] <;> ring

/- Static endpoint data: a triangle of ratios is necessarily exact. -/
theorem endpoint_triangle (a b c : ℝ) (ha : a≠0) (hb : b≠0) (hc : c≠0) :
    (a/b)*(b/c)*(c/a)=1 := by field_simp [ha,hb,hc]

theorem endpoint_log_triangle (a b c : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) :
    Real.log (a/b) + Real.log (b/c) + Real.log (c/a) = 0 := by
  rw [Real.log_div (ne_of_gt ha) (ne_of_gt hb),
      Real.log_div (ne_of_gt hb) (ne_of_gt hc),
      Real.log_div (ne_of_gt hc) (ne_of_gt ha)]
  ring

theorem endpoint_triangle_not_curvature_detector :
    ∀ a b c : ℝ, 0<a → 0<b → 0<c →
      Real.log (a/b)+Real.log (b/c)+Real.log (c/a)=0 := by
  intro a b c ha hb hc
  exact endpoint_log_triangle a b c ha hb hc

/- General abstract directed transport edges, distinct from endpoint frequencies. -/
def exactEdges {ι : Type} (d : ι → ι → ℝ) : Prop :=
  ∃ p : ι → ℝ, ∀ i j, d i j = p i - p j

def triangleClosed {ι : Type} (d : ι → ι → ℝ) : Prop :=
  ∀ i j k, d i j + d j k + d k i = 0

theorem exact_edges_closed {ι : Type} (d : ι → ι → ℝ) (h : exactEdges d) :
    triangleClosed d := by
  rcases h with ⟨p,hp⟩
  intro i j k
  rw [hp i j,hp j k,hp k i]
  ring

theorem closed_edges_exact {ι : Type} (o : ι) (d : ι → ι → ℝ)
    (h : triangleClosed d) : exactEdges d := by
  have hdiag (i : ι) : d i i = 0 := by linarith [h i i i]
  have hanti (i j : ι) : d j i = -d i j := by linarith [h i j i, hdiag i]
  refine ⟨fun i => d i o, ?_⟩
  intro i j
  linarith [h i j o,hanti i o]

theorem triangle_gauge_invariant (ab bc ca pa pb pc : ℝ) :
    (ab+pa-pb)+(bc+pb-pc)+(ca+pc-pa)=ab+bc+ca := by ring

theorem edge_residual_obstruction {ι : Type} (d : ι → ι → ℝ) (i j k : ι)
    (h : d i j+d j k+d k i ≠ 0) : ¬ exactEdges d := by
  intro he
  exact h (exact_edges_closed d he i j k)

/- A common redshift cannot select spectral modes (TestingCurvature pp. 2–4). -/
theorem common_redshift_ratio (D a b : ℝ) (hD : D≠0) (hb : b≠0) :
    (D*a)/(D*b)=a/b := by field_simp [hD,hb]

theorem common_redshift_preserves_order (D a b : ℝ) (hD : 0<D) :
    D*a < D*b ↔ a<b := by
  exact mul_lt_mul_left hD

end

end CarmenCore
