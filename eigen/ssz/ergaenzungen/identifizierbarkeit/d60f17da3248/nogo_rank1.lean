import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# SSZ No-Go-Satz Rang 1 — erste eigene Lean-Formalisierung

Kernform (Carmen, 12.10.2026):

    F(r_s, φ) = F̃(φ · r_s)  ⟹  rang DF ≤ 1

Formalisiert als: hängt eine Familie von Observablen nur über das Produkt
u = r · φ von den Parametern ab, dann ist das Differential JEDER Observable
im Punkt (r, φ) ein Vielfaches EINES festen Kovectors (φ • fst + r • snd).
Das über beliebig viele Messungen gestapelte Jacobian hat damit Rang ≤ 1 —
mehr Messpunkte helfen nie, solange alle nur von derselben Metrik abhängen.

Beweis: Kettenregel. Das feste Kovector-Bild IST der Degenerationsgrund.

Lean 4.34.1, Mathlib d13f23b723 (MAIN-Oleans, nur lesend, LEAN_PATH-Kernel-
Elaboration — keine lake-Symlinks, vgl. Incident 12.10.).
-/

open ContinuousLinearMap

namespace SSZ

variable {ι : Type*}

/-- Das feste Produkt-Kovector: `p = (r, φ) ↦ φ·p.1 + r·p.2` (= du = φ dr + r dφ). -/
noncomputable def prodCovector (r φ : ℝ) : ℝ × ℝ →L[ℝ] ℝ :=
  φ • ContinuousLinearMap.fst ℝ ℝ ℝ + r • ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Produktabbildung `p ↦ p.1 * p.2` hat im Punkt `(r, φ)` genau den
Kovector `φ • fst + r • snd` als Differential. -/
lemma hasFDerivAt_prod (r φ : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => p.1 * p.2) (prodCovector r φ) (r, φ) := by
  have hf : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (r, φ) :=
    hasFDerivAt_fst
  have hs : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (r, φ) :=
    hasFDerivAt_snd
  exact (hf.mul hs).congr_fderiv (add_comm _ _)

/-- **No-Go-Satz (Rang ≤ 1).** Ist `g i` differenzierbar im Punkt `r * φ`, so
besitzt `p ↦ g i (p.1 * p.2)` im Punkt `(r, φ)` das Differential
`deriv (g i) (r * φ) • prodCovector r φ`. Alle Differentiale der Familie
sind damit Vielfache desselben Kovectors. -/
theorem nogo_rank1 {r φ : ℝ} (g : ι → ℝ → ℝ)
    (hg : ∀ i, DifferentiableAt ℝ (g i) (r * φ)) (i : ι) :
    HasFDerivAt (fun p : ℝ × ℝ => g i (p.1 * p.2))
      (deriv (g i) (r * φ) • prodCovector r φ) (r, φ) := by
  have hgi : HasFDerivAt (g i) (toSpanSingleton ℝ (deriv (g i) (r * φ))) (r * φ) :=
    (hg i).hasDerivAt.hasFDerivAt
  have hf : HasFDerivAt (Prod.fst : ℝ × ℝ → ℝ) (ContinuousLinearMap.fst ℝ ℝ ℝ) (r, φ) :=
    hasFDerivAt_fst
  have hs : HasFDerivAt (Prod.snd : ℝ × ℝ → ℝ) (ContinuousLinearMap.snd ℝ ℝ ℝ) (r, φ) :=
    hasFDerivAt_snd
  have h2 := hgi.comp (r, φ) (hf.mul hs)
  refine h2.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun v => ?_
  simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    prodCovector]
  ring

/-- **Korollar (Spaltenproportionalität).** Die beiden "Spalten" des Jacobians
sind proportional: `r · ∂_r F = φ · ∂_φ F`. Genau die behauptete Degeneration
`rang(J) ≤ 1`. -/
theorem column_proportional {r φ : ℝ} (g : ℝ → ℝ)
    (hg : DifferentiableAt ℝ g (r * φ)) :
    r * deriv (fun r' => g (r' * φ)) r
      = φ * deriv (fun φ' => g (r * φ')) φ := by
  have h₁ : HasDerivAt (fun r' => r' * φ) φ r := by
    simpa using (hasDerivAt_id r).mul_const φ
  have h₂ : HasDerivAt (fun φ' => r * φ') r φ := by
    simpa using HasDerivAt.const_mul r (hasDerivAt_id φ)
  have c₁ : HasDerivAt (g ∘ fun r' => r' * φ) (deriv g (r * φ) * φ) r :=
    hg.hasDerivAt.comp r h₁
  have c₂ : HasDerivAt (g ∘ fun φ' => r * φ') (deriv g (r * φ) * r) φ :=
    hg.hasDerivAt.comp φ h₂
  have e₁ : deriv (fun r' => g (r' * φ)) r = deriv g (r * φ) * φ := c₁.deriv
  have e₂ : deriv (fun φ' => g (r * φ')) φ = deriv g (r * φ) * r := c₂.deriv
  rw [e₁, e₂]
  ring

/-- Konkretbeispiel (Nichtleerheit der Hypothesen): D(r) = 1/(2 − e^(−u))
hängt nur von u = φ·r_s ab — der D-only-Fall aus Identifiability V2.
Das Differential ist Vielfaches des festen Kovectors. -/
theorem d_only_degenerate (r φ : ℝ) (hne : 2 - Real.exp (-(r * φ)) ≠ 0) :
    HasFDerivAt
      (fun p : ℝ × ℝ => 1 / (2 - Real.exp (-(p.1 * p.2))))
      ((deriv (fun u => 1 / (2 - Real.exp (-u))) (r * φ)) • prodCovector r φ)
      (r, φ) := by
  have h1 : DifferentiableAt ℝ (fun u : ℝ => -Real.exp (-u)) (r * φ) := by
    apply DifferentiableAt.neg
    exact Differentiable.differentiableAt
      (f := Real.exp ∘ (fun u : ℝ => -u))
      ((Real.differentiable_exp.comp differentiable_id.neg))
  have h2 : DifferentiableAt ℝ (fun u : ℝ => (-Real.exp (-u)) + 2) (r * φ) :=
    h1.add_const 2
  have hne' : (-Real.exp (-(r * φ))) + 2 ≠ 0 := by
    intro h
    apply hne
    linarith
  have h3 : DifferentiableAt ℝ (fun u : ℝ => ((-Real.exp (-u)) + 2)⁻¹) (r * φ) :=
    h2.inv hne'
  have hgD : DifferentiableAt ℝ (fun u => 1 / (2 - Real.exp (-u))) (r * φ) := by
    have heq : (fun u : ℝ => 1 / (2 - Real.exp (-u)))
        = (fun u : ℝ => ((-Real.exp (-u)) + 2)⁻¹) := by
      funext u
      have hrw : 2 - Real.exp (-u) = (-Real.exp (-u)) + 2 := by ring
      rw [hrw]
      exact (inv_eq_one_div ((-Real.exp (-u)) + 2)).symm
    rw [heq]
    exact h3
  exact nogo_rank1 (fun _ : ℕ => fun u => 1 / (2 - Real.exp (-u))) (fun _ => hgD) 0

end SSZ
