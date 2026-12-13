import korrektur.M1Ringlokal
open Filter Set MeasureTheory SSZPaper.Korrektur.Analytic
open scoped Topology
noncomputable section
namespace SSZ.M1


def annulus (a : Space) (R : ℝ) := EuBall a (2*R) \ EuBall a R

theorem cheap_annulus (a : Space) {g : Space → ℝ} (hi : Integrable g)
    (hg : ∀ x, 0 ≤ g x) {B ε : ℝ} (R : ℝ) (hb : (∫ x, g x) ≤ B)
    (N : ℕ) (hn : B < N*ε) :
    ∃ i : ℕ, i < N ∧ (∫ x in annulus a (2^i*R), g x) ≤ ε := by
  by_contra! h
  have step (i : ℕ) (hl : i ≤ N) : (i : ℝ)*ε ≤ ∫ x in EuBall a (2^i*R), g x := by
    induction i with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      exact setIntegral_nonneg (measurableSet_EuBall _ _) fun x _ => hg x
    | succ i ih =>
      have u := h i hl
      have sub : EuBall a (2^i*R) ⊆ EuBall a (2*(2^i*R)) := by
        intro x hx
        change Esq (x-a) < (2^i*R)^2 at hx
        change Esq (x-a) < (2*(2^i*R))^2
        nlinarith [sq_nonneg ((2:ℝ)^i*R)]
      unfold annulus at u
      rw [setIntegral_sdiff (measurableSet_EuBall _ _) hi.integrableOn sub] at u
      rw [Nat.cast_succ,pow_succ',mul_assoc]
      linarith only [u,ih (by omega)]
  exact hn.not_ge ((step N le_rfl).trans
    ((setIntegral_le_integral hi (Eventually.of_forall hg)).trans hb))
end SSZ.M1
#print axioms SSZ.M1.cheap_annulus
