import CarmenCore.Phase

set_option autoImplicit false

open scoped BigOperators

namespace CarmenCore

noncomputable section

/- CC-04: operational normalization candidate, not an emergence theorem. -/
def segmentFactor (N : ℝ) : ℝ := N/4
def clockRate (N : ℝ) : ℝ := 4/N
def xi (N : ℝ) : ℝ := segmentFactor N - 1
def latency (a b c d : ℝ) : ℝ := a+b+c+d

theorem reference_factor : segmentFactor 4 = 1 := by norm_num [segmentFactor]
theorem reference_rate : clockRate 4 = 1 := by norm_num [clockRate]
theorem reference_xi : xi 4 = 0 := by norm_num [xi, segmentFactor]

theorem factor_rate_inverse (N : ℝ) (hN : N≠0) :
    segmentFactor N * clockRate N = 1 := by
  unfold segmentFactor clockRate
  field_simp [hN] <;> ring

theorem rate_positive (N : ℝ) (hN : 0<N) : 0<clockRate N :=
  div_pos (by norm_num) hN

theorem clock_rate_decreases (N M : ℝ) (hN : 0<N) (hNM : N<M) :
    clockRate M < clockRate N := by
  have hM : 0<M := lt_trans hN hNM
  unfold clockRate
  apply (div_lt_div_iff₀ hM hN).2
  linarith

theorem xi_nonneg_iff (N : ℝ) : 0 ≤ xi N ↔ 4 ≤ N := by
  unfold xi segmentFactor
  constructor <;> intro h <;> linarith

theorem positive_latency (a b c d : ℝ) (ha : 0<a) (hb : 0<b) (hc : 0<c) (hd : 0<d) :
    0 < latency a b c d := by unfold latency; linarith

theorem operational_rate (t0 N : ℝ) (ht : t0≠0) (hN : N≠0) :
    (4*t0)/(N*t0)=clockRate N := by
  unfold clockRate
  field_simp [ht,hN] <;> ring

theorem duration_scale_invariant (T U k : ℝ) (hU : U≠0) (hk : k≠0) :
    (k*T)/(k*U)=T/U := by field_simp [hU,hk]

theorem same_latency_different_phases :
    latency 1 1 1 1 = latency (1/2) (3/2) 1 1 ∧ (1:ℝ) ≠ 1/2 := by
  norm_num [latency]

theorem noninteger_effective_count : latency 1 1 1 (1/2) = (7:ℝ)/2 := by
  norm_num [latency]

/- Structural tick rate and clock rate are not interchangeable. -/
def structuralFrequency (f0 N : ℝ) : ℝ := f0*N/4
def coordinateClockFrequency (f0 N : ℝ) : ℝ := f0*clockRate N
def localSignalFrequency (f N : ℝ) : ℝ := f/clockRate N

theorem structural_frequency_increases (f0 N M : ℝ) (hf : 0<f0) (h : N<M) :
    structuralFrequency f0 N < structuralFrequency f0 M := by
  unfold structuralFrequency
  have hh := mul_pos hf (sub_pos.mpr h)
  nlinarith

theorem structural_clock_product (f0 N : ℝ) (hN : N≠0) :
    structuralFrequency f0 N * coordinateClockFrequency f0 N = f0^2 := by
  unfold structuralFrequency coordinateClockFrequency clockRate
  field_simp [hN] <;> ring

theorem same_frequency_forces_reference (f0 N : ℝ) (hf : 0<f0) (hN : 0<N)
    (h : structuralFrequency f0 N = coordinateClockFrequency f0 N) : N=4 := by
  have hp := structural_clock_product f0 N (ne_of_gt hN)
  rw [← h] at hp
  unfold structuralFrequency at hp
  have hs : (f0*N/4-f0)*(f0*N/4+f0)=0 := by nlinarith
  have hpos : 0 < f0*N/4+f0 := by positivity
  have he := (mul_eq_zero.mp hs).resolve_right (ne_of_gt hpos)
  have hz : f0*(N-4)=0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (ne_of_gt hf))

theorem energy_convention_conflict (h f N : ℝ) (hh : h≠0) (hf : f≠0)
    (he : h*f*(N/4)=h*f) : N=4 := by
  have hz : (h*f)*(N-4)=0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero hh hf))

end

end CarmenCore
