example (n m : Nat) : n + m = m + n := by
  exact Nat.add_comm n m

theorem huir_add_comm_test (n m : Nat) : n + m = m + n := Nat.add_comm n m

theorem huir_sorry_test : 1 = 2 := by
  sorry
