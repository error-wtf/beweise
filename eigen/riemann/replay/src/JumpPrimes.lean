import JumpTransport
import Mathlib.NumberTheory.LSeries.Dirichlet

open Complex JumpTransfer ThetaXiContinuation Filter
open scoped Topology
namespace JumpPrimes
noncomputable def arch (s : ℂ) := s*(s-1)/4 * Gammaℝ s
noncomputable def uncomplete (s : ℂ) := J s / arch s

theorem normalization {s : ℂ} (hs : 1 < s.re) : uncomplete s = riemannZeta s := by
  have hp : 0 < s.re := zero_lt_one.trans hs
  have hn : s ≠ 0 := by intro e; simp [e] at hp
  have ho : s ≠ 1 := by intro e; simp [e] at hs
  have harch : arch s ≠ 0 := mul_ne_zero (div_ne_zero (mul_ne_zero hn (sub_ne_zero.mpr ho)) (by norm_num)) (Gammaℝ_ne_zero_of_re_pos hp)
  apply (div_eq_iff harch).mpr
  rw [J_eq, mellinExtension_eq_zeta s hp ho, arch]
  ring

theorem prime_identity {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) s = -deriv uncomplete s / uncomplete s := by
  have h : uncomplete =ᶠ[𝓝 s] riemannZeta := by
    apply Filter.eventuallyEq_iff_exists_mem.mpr
    exact ⟨{z : ℂ | 1 < z.re}, (isOpen_lt continuous_const continuous_re).mem_nhds hs,
      fun _ hw => normalization hw⟩
  rw [h.deriv_eq, normalization hs]
  exact ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs
#print axioms normalization
#print axioms prime_identity
end JumpPrimes
