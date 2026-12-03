import Mathlib

namespace ResearchClaimRegistry
inductive Lock where
  | canonicalP0 | rationalGlobal | weightedSmoothstep | grPPN
  | reciprocalAreal | hermiteJets
  deriving DecidableEq, Repr

/-- Claims index the mathematical statement and the domain; an evidence label alone
    cannot construct a proof for this type. -/
structure Claim where
  lock : Lock
  domain : Set ℝ
  holds : ℝ → Prop

def Verified (c : Claim) : Prop := ∀ x ∈ c.domain, c.holds x

/-- A transport must establish the domain inclusion and pointwise implication. -/
structure ScopeTransport (source target : Claim) : Prop where
  subset : target.domain ⊆ source.domain
  convert : ∀ x ∈ target.domain, source.holds x → target.holds x

theorem transport_verified {s t : Claim} (h : ScopeTransport s t) (hs : Verified s) : Verified t :=
  fun x hx => h.convert x hx (hs x (h.subset hx))

/-- Local edges without a transport certificate use the same versioned model. -/
structure Registry (ι : Type) where
  claim : ι → Claim
  rank : ι → ℕ
  direct : ι → ι → Prop
  rank_decreases : ∀ a b, direct a b → rank b < rank a
  lock_preserved : ∀ a b, direct a b → (claim a).lock = (claim b).lock

theorem dependency_graph_acyclic {ι : Type} (r : Registry ι) (a : ι) :
    ¬ Relation.TransGen r.direct a a := by
  have h : ∀ {x y}, Relation.TransGen r.direct x y → r.rank y < r.rank x := by
    intro x y hxy
    induction hxy with
    | single h => exact r.rank_decreases _ _ h
    | tail _ h ih => exact (r.rank_decreases _ _ h).trans ih
  exact fun ha => (Nat.lt_irrefl (r.rank a)) (h ha)

theorem no_implicit_model_transfer {ι : Type} (r : Registry ι) {a b : ι}
    (hne : (r.claim a).lock ≠ (r.claim b).lock) : ¬ Relation.TransGen r.direct a b := by
  intro hab
  have hpath : ∀ {x y}, Relation.TransGen r.direct x y → (r.claim x).lock = (r.claim y).lock := by
    intro x y hxy
    induction hxy with
    | single h => exact r.lock_preserved _ _ h
    | tail _ h ih => exact ih.trans (r.lock_preserved _ _ h)
  exact hne (hpath hab)

end ResearchClaimRegistry
#print axioms ResearchClaimRegistry.transport_verified
#print axioms ResearchClaimRegistry.dependency_graph_acyclic
#print axioms ResearchClaimRegistry.no_implicit_model_transfer
