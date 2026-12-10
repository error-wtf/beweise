import CarmenCore.Factorization

set_option autoImplicit false

open scoped BigOperators

namespace CarmenCore

noncomputable section

/- Frequency-based traversal definitions; no invented lattice. -/
def traversal (L f N : ℝ) : ℝ := L*f/N
def period (f : ℝ) : ℝ := 1/f

theorem period_product (f : ℝ) (hf : f≠0) : f*period f=1 := by
  unfold period
  field_simp [hf] <;> ring

theorem traversal_per_cycle (L f N : ℝ) (hf : f≠0) (hN : N≠0) :
    traversal L f N * period f = L/N := by
  unfold traversal period
  field_simp [hf,hN] <;> ring

theorem traversal_energy (L f N h : ℝ) (hL : L≠0) (hN : N≠0) :
    h*traversal L f N*N/L=h*f := by
  unfold traversal
  field_simp [hL,hN] <;> ring

theorem frequency_not_traversal_alone :
    traversal 1 1 4 ≠ traversal 2 1 4 := by norm_num [traversal]

/- Atomic line substitution: no independent prediction when λ_new is an input. -/
def countFromWavelength (N0 old new : ℝ) : ℝ := N0*new/old
theorem wavelength_substitution (N0 old new f : ℝ)
    (h0 : N0≠0) (ho : old≠0) (hn : new≠0) :
    f*N0/countFromWavelength N0 old new = f*old/new := by
  unfold countFromWavelength
  field_simp [h0,ho,hn] <;> ring

theorem wavelength_input_reproduces_c_over_lambda (N0 old new c : ℝ)
    (h0 : N0≠0) (ho : old≠0) (hn : new≠0) :
    (c/old)*N0/countFromWavelength N0 old new=c/new := by
  rw [wavelength_substitution N0 old new (c/old) h0 ho hn]
  field_simp [ho,hn] <;> ring

/- RSG: optical scaling and physical ruler scaling are distinct. -/
def opticalFactor (Lr D : ℝ) : ℝ := Lr/D
def radialTimePerLength (Lr D c : ℝ) : ℝ := Lr/(D*c)

theorem radial_time_factor (Lr D c : ℝ) (hD : D≠0) (hc : c≠0) :
    radialTimePerLength Lr D c = opticalFactor Lr D/c := by
  unfold radialTimePerLength opticalFactor
  field_simp [hD,hc] <;> ring

theorem optical_to_ruler (s Lr D : ℝ) (hD : D≠0)
    (h : s=opticalFactor Lr D) : Lr=s*D := by
  unfold opticalFactor at h
  have he := (eq_div_iff hD).mp h
  linarith

theorem optical_and_ruler_not_both_same (s D : ℝ) (hs : s≠0) (hD : D≠0)
    (h : opticalFactor s D=s) : D=1 := by
  unfold opticalFactor at h
  have he := (div_eq_iff hD).mp h
  have hz : s*(D-1)=0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hs)

theorem rsg_inverse_rate_flat_radial_ruler (S D Lr : ℝ) (hS : S≠0) (hD : D≠0)
    (hd : D=1/S) (h : S=opticalFactor Lr D) : Lr=1 := by
  rw [optical_to_ruler S Lr D hD h, hd]
  field_simp [hS] <;> ring

theorem same_clock_different_optical :
    opticalFactor 1 1 ≠ opticalFactor 2 1 := by norm_num [opticalFactor]

theorem phase_increment_additive (k a b : ℝ) : k*(a+b)=k*a+k*b := by ring

/-
Finite path additivity. Uses provided path lengths, not a derived physical space.
-/
theorem finite_path_time (n : ℕ) (s : ℕ → ℝ) (c : ℝ) :
    (∑ j ∈ Finset.range n, s j / c) = (∑ j ∈ Finset.range n, s j)/c := by
  simp only [div_eq_mul_inv, Finset.sum_mul]

end

end CarmenCore
