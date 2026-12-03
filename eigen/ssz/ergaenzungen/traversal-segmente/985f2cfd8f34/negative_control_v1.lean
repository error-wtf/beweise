/- NEGATIVE CONTROL v1 — this file is EXPECTED to fail (exit 1).

It asserts the false claim that a grown structure could still be isomorphic to the
start under an addition-only rule WITH a cardinality-preserving isomorphism. Lean
must reject it; a green run of this file is itself a failure of the audit harness.
-/

def iterateStep {S : Type} (step : S → S) : Nat → S → S
  | 0,     s => s
  | t + 1, s => step (iterateStep step t s)

theorem false_growth_closure
    {S : Type} (card : S → Nat)
    (step : S → S)
    (s0 : S)
    (h_grew : card (iterateStep step 2 s0) > card s0) :
    card (iterateStep step 2 s0) = card s0 := by
  omega
