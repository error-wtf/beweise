import Std

namespace DynamicTraversal

structure State (Graph : Type) where
  graph : Graph
  vertex : Nat
  phase : Int
  sigma : Int

/-- Every enabled step creates one vertex. No rule is asserted to follow from SSZ. -/
theorem cardinality_along_valid_history {Graph : Type}
    (size : Graph → Nat) (step : State Graph → State Graph → Prop)
    (growth : ∀ s t, step s t → size t.graph = size s.graph + 1)
    (history : Nat → State Graph) (n : Nat)
    (valid : ∀ i, i < n → step (history i) (history (i + 1))) :
    size (history n).graph = size (history 0).graph + n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have validPrefix : ∀ i, i < n → step (history i) (history (i + 1)) := by
        intro i hi
        exact valid i (by omega)
      have last := growth (history n) (history (n + 1)) (valid n (by omega))
      have counted := ih validPrefix
      omega

/-- Any vertex-cardinality-preserving structure equivalence excludes a nonempty return. -/
theorem persistent_no_structure_cycle {Graph : Type}
    (size : Graph → Nat) (step : State Graph → State Graph → Prop)
    (growth : ∀ s t, step s t → size t.graph = size s.graph + 1)
    (Equivalent : Graph → Graph → Prop)
    (preserves : ∀ g h, Equivalent g h → size g = size h)
    (history : Nat → State Graph) (n : Nat) (positive : 0 < n)
    (valid : ∀ i, i < n → step (history i) (history (i + 1))) :
    ¬ Equivalent (history n).graph (history 0).graph := by
  intro returned
  have counted := cardinality_along_valid_history size step growth history n valid
  have same := preserves _ _ returned
  omega

/-- Exactly the two-site B candidate, including structure, position, phase and orientation. -/
structure TwoSite where
  edge : Bool
  vertex : Bool
  phase : Int
  sigma : Int
  deriving DecidableEq

def reversibleUpdate (s : TwoSite) : TwoSite :=
  { edge := !s.edge, vertex := !s.vertex, phase := s.phase + s.sigma, sigma := -s.sigma }

theorem reversible_full_state_involution (s : TwoSite) :
    reversibleUpdate (reversibleUpdate s) = s := by
  cases s
  simp [reversibleUpdate, Int.add_assoc]
  omega

theorem reversible_has_no_fixed_state (s : TwoSite) : reversibleUpdate s ≠ s := by
  intro equal
  have bits := congrArg TwoSite.edge equal
  cases h : s.edge <;> simp [reversibleUpdate, h] at bits

/-- Folding only phase by four preserves the subsequent integer phase update. -/
theorem phase_residue_future_congruence (p q sigma : Int) (same : p % 4 = q % 4) :
    (p + sigma) % 4 = (q + sigma) % 4 := by
  omega

end DynamicTraversal

#print axioms DynamicTraversal.cardinality_along_valid_history
#print axioms DynamicTraversal.persistent_no_structure_cycle
#print axioms DynamicTraversal.reversible_full_state_involution
#print axioms DynamicTraversal.reversible_has_no_fixed_state
#print axioms DynamicTraversal.phase_residue_future_congruence
