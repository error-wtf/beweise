import Lean
namespace Audit
structure Lock where
  commit : String
  model : String
  operator : String
  artifact : String
  deriving DecidableEq, BEq, Repr
def bound (ref actual : Lock) := ref.commit != "" && ref.model != "" && ref.operator != "" && ref.artifact != "" && decide (ref = actual)
theorem bound_same {r a : Lock} (h : bound r a = true) : r = a := of_decide_eq_true (Bool.and_eq_true_iff.mp h).2
end Audit
