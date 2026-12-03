namespace KernelIndependenceFixture

theorem publicIdentity (n : Nat) : n + 0 = n := Nat.add_zero n

axiom contamination : False

theorem tainted (n : Nat) : n + 0 = n := contamination.elim

#print axioms publicIdentity
#print axioms tainted
end KernelIndependenceFixture
