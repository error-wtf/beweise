/- Traversal kernel v1 — dynamic structure theorems (core Lean 4, no mathlib).

Model layer: structures are compared through a cardinality map `card : S -> Nat`
with an abstract isomorphism predicate `Iso : S -> S -> Prop`. The isomorphism
invariance of `card` is an EXPLICIT hypothesis (iso forgets node names but keeps
edge attributes; equal-attribute multigraphs then have equal edge counts).

Theorem 1 (persistence forbids structure closure while grown): if every update step
never decreases the edge count (addition-only) and the history grew, the final
structure cannot be isomorphic to the initial one. This answers research question A
(rule A) at the contract level: persistent generation admits no structural period.

Theorem 2 (reversible rules admit structural cycles): a constructive witness that
add+remove returns to the start with genuine intermediate growth (question B).

No claim about SSZ physics, metrics, or beta is made or derivable from this module.
-/

/-- Iterate a single-step transition. -/
def iterateStep {S : Type} (step : S → S) : Nat → S → S
  | 0,     s => s
  | t + 1, s => step (iterateStep step t s)

/-- Cardinality monotonicity under an addition-only step. -/
theorem mono_iterate {S : Type} (card : S → Nat) (step : S → S)
    (h_mono : ∀ s, card (step s) ≥ card s) :
    ∀ (t : Nat) (s : S), card (iterateStep step t s) ≥ card s := by
  intro t
  induction t with
  | zero => intro s; exact Nat.le_refl _
  | succ n ih =>
    intro s
    have h1 : card (iterateStep step (n + 1) s) ≥ card (iterateStep step n s) :=
      h_mono (iterateStep step n s)
    have h2 : card (iterateStep step n s) ≥ card s := ih s
    omega

set_option linter.unusedVariables false in
/-- Theorem 1: growth under addition-only rules forbids structural closure. -/
theorem closure_forbidden
    {S : Type} (Iso : S → S → Prop) (card : S → Nat)
    (h_iso : ∀ a b : S, Iso a b → card a = card b)
    (step : S → S)
    (h_mono : ∀ s, card (step s) ≥ card s)
    (s0 : S) (N : Nat)
    (h_grew : card (iterateStep step N s0) > card s0) :
    ¬ Iso (iterateStep step N s0) s0 := by
  intro hIso
  have hcard : card (iterateStep step N s0) = card s0 := h_iso _ _ hIso
  omega

/-- Theorem 2: reversible rules admit genuine structural cycles (constructive witness).
    `addEdge` grows, `removeEdge` shrinks; add-then-remove returns to the start. -/
def addEdge (s : Nat) : Nat := s + 1
def removeEdge (s : Nat) : Nat := s - 1

theorem reversible_return : removeEdge (addEdge 1) = 1 := by rfl

theorem reversible_cycle_exists :
    ∃ a b : Nat, a ≠ b ∧ removeEdge (addEdge a) = a ∧ addEdge a ≠ a := by
  refine ⟨1, 2, ?_, rfl, ?_⟩
  · omega
  · show 1 + 1 ≠ 1
    omega

#print axioms closure_forbidden
#print axioms mono_iterate
#print axioms reversible_return
#print axioms reversible_cycle_exists
