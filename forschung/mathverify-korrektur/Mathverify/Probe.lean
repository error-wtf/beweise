import Mathlib
open scoped ComplexConjugate
#check @conj
#check (star)
example : (0:ℂ) = conj (0:ℂ) := by simp
