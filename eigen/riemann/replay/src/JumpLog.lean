import JumpTransport
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.NumberTheory.LSeries.Dirichlet
open Complex Filter JumpTransfer ThetaXiContinuation
open scoped Topology
namespace JumpLog
noncomputable abbrev Λc (n : ℕ) : ℂ := (ArithmeticFunction.vonMangoldt n : ℂ)

theorem expanded {s : ℂ} (hs : 1 < s.re) : J s ≠ 0 ∧ LSeriesSummable Λc s ∧
    deriv J s / J s = 1/s + 1/(s-1) - (Real.log Real.pi : ℂ)/2 + digamma (s/2)/2 - LSeries Λc s := by
  let p : ℂ := (Real.pi : ℂ)
  have hp : p ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have h0 : s ≠ 0 := by intro e; rw [e, zero_re] at hs; linarith
  have h1 : s ≠ 1 := by intro e; simp [e] at hs
  have hsub := sub_ne_zero.mpr h1
  have hhalf : 0 < (s/2).re := by rw [div_ofNat_re]; linarith
  have hgp : ∀ n : ℕ, s/2 ≠ -(n : ℂ) := by
    intro n e; rw [e, neg_re, natCast_re] at hhalf; have := Nat.cast_nonneg (α := ℝ) n; linarith
  have hg := Gamma_ne_zero_of_re_pos hhalf
  have hz := riemannZeta_ne_zero_of_one_lt_re hs
  have hpow : p ^ (-s/2) ≠ 0 := cpow_ne_zero_iff.mpr (Or.inl hp)
  let f (z : ℂ) := z*(z-1)/4 * p^(-z/2) * Gamma (z/2) * riemannZeta z
  have he : J =ᶠ[𝓝 s] f := by
    apply eventuallyEq_iff_exists_mem.mpr
    refine ⟨{z : ℂ | 1 < z.re}, (isOpen_lt continuous_const continuous_re).mem_nhds hs, ?_⟩
    intro z (hz' : 1 < z.re)
    have hz1 : z ≠ 1 := by intro e; simp [e] at hz'
    rw [J_eq, mellinExtension_eq_zeta z (zero_lt_one.trans hz') hz1, Gammaℝ_def]
    dsimp [f,p]; ring
  have hpoly := ((hasDerivAt_id' s).mul ((hasDerivAt_id' s).sub_const 1)).div_const 4
  have hπ := ((hasDerivAt_id' s).neg.div_const 2).const_cpow (.inl hp)
  have hΓ := (differentiableAt_Gamma (s/2) hgp).hasDerivAt.comp s ((hasDerivAt_id' s).div_const 2)
  have hd := (((hpoly.mul hπ).mul hΓ).mul (differentiableAt_riemannZeta h1).hasDerivAt)
  have hj : J s ≠ 0 := by rw [he.eq_of_nhds]; dsimp only [f]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (div_ne_zero (mul_ne_zero h0 hsub) (by norm_num)) hpow) hg) hz
  refine ⟨hj, ArithmeticFunction.LSeriesSummable_vonMangoldt hs, ?_⟩
  rw [he.deriv_eq, he.eq_of_nhds, show deriv f s = _ from hd.deriv,
    ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hs, digamma_def, logDeriv_apply]
  simp only [f, Pi.mul_apply, Pi.neg_apply, Function.comp_apply]
  rw [show log p = (Real.log Real.pi : ℂ) from (ofReal_log Real.pi_pos.le).symm]
  generalize p ^ (-s / 2) = a at hpow ⊢
  generalize Gamma (s / 2) = g at hg ⊢
  generalize riemannZeta s = z at hz ⊢
  field_simp [h0,hsub,hpow,hg,hz]
  ring
#print axioms expanded
end JumpLog
