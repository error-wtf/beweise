import Mathlib
open Complex
#check @conj
#check (Complex.conj)
example : (0:ℂ) = conj (0:ℂ) := by simp
