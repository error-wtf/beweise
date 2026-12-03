import Std

/-!
Finite branching transition systems, counted with multiplicity.
The transition list and acceptance predicate are explicit inputs. These
statements neither generate SSZ rules nor assert a physical phase lattice.
-/
namespace TraversalKernel

-- Endpoint enumeration retains duplicate endpoints: each history counts.
def endpoints {State : Type} (next : State → List State) : Nat → State → List State
  | 0, state => [state]
  | n + 1, state => (next state).flatMap (endpoints next n)

-- Exact finite-horizon recurrence, for arbitrary Boolean acceptance rules.
def countDP {State : Type} (next : State → List State) (accept : State → Bool) :
    Nat → State → Nat
  | 0, state => if accept state then 1 else 0
  | n + 1, state => ((next state).map (countDP next accept n)).sum

theorem enumeration_eq_recurrence {State : Type} (next : State → List State)
    (accept : State → Bool) (n : Nat) (state : State) :
    ((endpoints next n state).filter accept).length = countDP next accept n state := by
  induction n generalizing state with
  | zero =>
      cases h : accept state <;> simp [endpoints, countDP, h]
  | succ n ih =>
      simp [endpoints, countDP, List.filter_flatMap, List.length_flatMap, ih]

-- Signed, unwrapped phase accounting is additive under concatenation.
theorem phase_concatenation (xs ys : List Int) :
    (xs ++ ys).sum = xs.sum + ys.sum := by
  exact List.sum_append

def phaseClosed (ticks period : Int) : Prop := ticks % period = 0

-- Returning to the same vertex does not impose phase closure.
theorem vertex_closure_not_phase_closure :
    (0 : Nat) = 0 ∧ ¬ phaseClosed 1 2 := by
  unfold phaseClosed
  decide

-- One integer cycle is not zero signed/unwrapped phase.
theorem integer_cycle_not_zero : phaseClosed 2 2 ∧ (2 : Int) ≠ 0 := by
  unfold phaseClosed
  decide

end TraversalKernel

#print axioms TraversalKernel.enumeration_eq_recurrence
#print axioms TraversalKernel.phase_concatenation
#print axioms TraversalKernel.vertex_closure_not_phase_closure
#print axioms TraversalKernel.integer_cycle_not_zero
