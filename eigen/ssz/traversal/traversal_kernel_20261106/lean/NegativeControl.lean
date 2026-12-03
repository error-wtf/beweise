import Std

-- Expected rejection: an arithmetic falsehood must not type-check.
example : (1 : Int) % 2 = 0 := by
  decide
