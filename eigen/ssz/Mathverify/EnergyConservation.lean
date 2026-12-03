import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
open Real
/- ============================================================
   A0-S1 FORMALISIERUNG (Session 6): Energie-Erhaltungssatz
   ============================================================
   Physik (SSZ-A0, S1-Ebene): Fuer zeitunabhaengige Koeffizienten
   (m konstant, V ohne explizite Zeitabhaengigkeit) erhaelt die
   Punktmechanik entlang jeder Bewegungsgleichung m·q̈ = -V'(q)
   die Energie E = (1/2)·m·q̇² + V(q).

   Beweis (Mathlib, kernel-geprüft):
     dE/dt = m·q̇·q̈ + V'(q)·q̇   [Potenzregel + Kettenregel]
           = q̇·(m·q̈ + V'(q))    [Faktorisierung]
           = 0                   [Bewegungsgleichung]

   Rolle im SSZ-Audit: formale Ebene der Evidenzkette fuer die
   Erhaltungsaussage der Segmentwirkung (A0-S1). Die numerischen
   Erhaltungstests (ψ-Erhaltung 7.2e-05, A2.4 E_kink) sind die
   numerische Ebene; dieser Satz die formale.

   API-Fehlstarts (dokumentiert): Differentiable.comp braucht die
   Punkte-Form (hV (q t0)).comp t0 (hq t0); DifferentiableAt.const_mul
   ergibt fun y => b * f y (Klammerung via funext/ring); deriv_comp
   Ziel braucht V∘q-Notation per rfl-Konversion.
   ============================================================ -/
/-- energy_conservation_1d: A0-S1-Referenzsatz. -/
theorem energy_conservation_1d
    (m : ℝ) (hm : 0 < m) (V q : ℝ → ℝ)
    (hq : Differentiable ℝ q) (hdq : Differentiable ℝ (deriv q))
    (hV : Differentiable ℝ V)
    (hEOM : ∀ t, m * deriv (deriv q) t + deriv V (q t) = 0)
    (t0 : ℝ) :
    deriv (fun t => (1/2) * m * (deriv q t)^2 + V (q t)) t0 = 0 := by
  have hpot : deriv (fun t => V (q t)) t0 = deriv V (q t0) * deriv q t0 := by
    have hconv : (fun t => V (q t)) = V ∘ q := rfl
    rw [hconv, deriv_comp t0 (hV (q t0)) (hq t0)]
  have hkin : deriv (fun t => (1/2) * m * (deriv q t)^2) t0
      = m * deriv q t0 * deriv (deriv q) t0 := by
    have hsq : HasDerivAt (fun t => (deriv q t)^2) (2 * deriv q t0 * deriv (deriv q) t0) t0 := by
      have h2 := HasDerivAt.fun_pow' ((hdq t0).hasDerivAt) 2
      have hsum : ∑ i ∈ Finset.range 2,
          deriv q t0 ^ (Nat.pred 2 - i) * deriv (deriv q) t0 * deriv q t0 ^ i
          = deriv q t0^1 * deriv (deriv q) t0 * deriv q t0^0
            + deriv q t0^0 * deriv (deriv q) t0 * deriv q t0^1 := by
        simp [Finset.sum_range_succ]
      rw [hsum] at h2
      norm_num at h2
      rwa [show deriv q t0 * deriv (deriv q) t0 + deriv (deriv q) t0 * deriv q t0
          = 2 * deriv q t0 * deriv (deriv q) t0 from by ring] at h2
    rw [HasDerivAt.deriv (HasDerivAt.const_mul ((1/2:ℝ)*m) hsq)]
    field_simp
  have hdkin : DifferentiableAt ℝ (fun t => (1/2) * m * (deriv q t)^2) t0 := by
    have h1 : DifferentiableAt ℝ (fun t => (deriv q t)^2) t0 :=
      HasDerivAt.differentiableAt (HasDerivAt.fun_pow' ((hdq t0).hasDerivAt) 2)
    have h4 : (fun t => (1/2) * m * (deriv q t)^2) = fun t => (1/2:ℝ) * (m * (deriv q t)^2) := by
      funext t; ring
    rw [h4]
    exact (h1.const_mul m).const_mul (1/2:ℝ)
  have hdpot : DifferentiableAt ℝ (fun t => V (q t)) t0 := by
    exact (hV (q t0)).comp t0 (hq t0)
  have hsumf : (fun t => (1/2) * m * (deriv q t)^2 + V (q t))
      = (fun t => (1/2) * m * (deriv q t)^2) + (fun t => V (q t)) := rfl
  rw [hsumf, deriv_add hdkin hdpot]
  rw [hkin, hpot]
  have heom := hEOM t0
  have hfac : m * deriv q t0 * deriv (deriv q) t0 + deriv V (q t0) * deriv q t0
      = deriv q t0 * (m * deriv (deriv q) t0 + deriv V (q t0)) := by ring
  rw [hfac, heom]
  ring
