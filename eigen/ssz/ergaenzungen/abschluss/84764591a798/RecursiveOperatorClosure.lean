import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.Real

/-!
# Recursive Operator Closure — general contraction solver (Banach API reuse)

This module formalizes, on a general complete metric space, the recursive
operator closure used in the SSZ recursive-closure supplement
(`/home/error/physics/clones/ssz-recursive-closure-pc`):

* **Solver** — a contracting operator `f` (Lipschitz constant `K < 1`) on a
  nonempty complete metric space has a unique fixed point, and the fixed-point
  iteration `x_{n+1} = f x_n` converges to it from every starting point.
* **Truncation** — a priori error bound for the truncated iteration and the
  per-step error contraction; exact residual bound of the fixed-point equation
  at the `n`-th iterate (exact in `n`, no numerical step anywhere).
* **Counterexample** — independent proof that omitting the strictness
  hypothesis breaks the solver: `x ↦ x + 1` on `ℝ` is `1`-Lipschitz but has
  no fixed point.
* **Affine adapter** — the closure operator of the repository's normalized
  recurrence is the affine map `x ↦ a·x + b` with `|a| < 1`; its unique fixed
  point is `b / (1 - a)`, and the iteration from `x₀ = 0` with `b = 1`,
  `a = σ·β` converges to `1 / (1 - σ·β)`.

## Integrity boundary (RESEARCH_INTEGRITY_NO_FITTING_NO_CIRCULARITY.md)

Everything here is pure operator theory on metric spaces. The last two
theorems mirror the *normalized* recurrence of the repository README as a
statement about an affine operator on `ℝ`. They do **NOT** identify any
physical operator `K`, do **NOT** claim symplectic invariance, and do **NOT**
generalize to spectral radii of matrices; each such claim would need its own
separately proved hypothesis (e.g. `|a| < 1` is assumed here, never derived
from a spectral radius). No fitting, no `sorry`, no `native_decide`.

## Sources

* Banach API reused: `Mathlib.Topology.MetricSpace.Contracting`
  (`ContractingWith`, `fixedPoint`, `apriori_dist_iterate_fixedPoint_le`,
  `tendsto_iterate_fixedPoint`, `LipschitzWith.dist_iterate_succ_le_geometric`).
* Pre-control: `precheck_closure.py` (SymPy, exact identities + negative
  controls), sha256 9cc9821aa0b1b394b5a94151dc71b0d10459e8a041023ba0a5ea8882ec0347d8.
-/

namespace RecursiveOperatorClosure

open Function Filter Metric Topology
open scoped NNReal

variable {α : Type*} [MetricSpace α] {K : ℝ≥0} {f : α → α}

/-! ## Solver on a general contraction operator -/

/-- **Solver, existence and uniqueness.** A contracting operator `f` on a
nonempty complete metric space has exactly one fixed point. (Banach API:
`ContractingWith.fixedPoint` / `.fixedPoint_unique`.) -/
theorem solver_existence_unique [Nonempty α] [CompleteSpace α]
    (hf : ContractingWith K f) : ∃! x : α, IsFixedPt f x :=
  ⟨ContractingWith.fixedPoint f hf, hf.fixedPoint_isFixedPt, fun _y hy =>
    hf.fixedPoint_unique hy⟩

/-- **Solver, convergence.** The fixed-point iteration `f^[n] x` converges to
the unique fixed point from every starting point `x`. -/
theorem solver_tendsto [Nonempty α] [CompleteSpace α]
    (hf : ContractingWith K f) (x : α) :
    Tendsto (fun n : ℕ => f^[n] x) atTop (nhds (ContractingWith.fixedPoint f hf)) := by
  exact hf.tendsto_iterate_fixedPoint x

/-! ## Truncation bounds -/

/-- **Truncation, a priori bound.** After `n` steps the truncated iterate is
within `dist x (f x) · K^n / (1 - K)` of the closed fixed point (geometric
tail bound; Banach API: `ContractingWith.apriori_dist_iterate_fixedPoint_le`). -/
theorem truncation_bound [Nonempty α] [CompleteSpace α]
    (hf : ContractingWith K f) (x : α) (n : ℕ) :
    dist (f^[n] x) (ContractingWith.fixedPoint f hf) ≤
      (dist x (f x) : ℝ) * (K : ℝ) ^ n / (1 - K) := by
  exact hf.apriori_dist_iterate_fixedPoint_le x n

/-- **Truncation, per-step error contraction.** The error of the `n`-th
truncated iterate contracts by the factor `K` in each iteration — the
mechanism behind the geometric tail bound. -/
theorem truncation_step_contracts [Nonempty α] [CompleteSpace α]
    (hf : ContractingWith K f) (x : α) (n : ℕ) :
    dist (f^[n + 1] x) (ContractingWith.fixedPoint f hf) ≤
      K * dist (f^[n] x) (ContractingWith.fixedPoint f hf) := by
  have hfix : f (ContractingWith.fixedPoint f hf) = ContractingWith.fixedPoint f hf :=
    hf.fixedPoint_isFixedPt
  have h := hf.dist_le_mul (f^[n] x) (ContractingWith.fixedPoint f hf)
  rw [hfix] at h
  have hsucc : f^[n + 1] x = f (f^[n] x) := iterate_succ_apply' f n x
  rw [hsucc]
  exact h

/-- **Exact residual.** The residual of the fixed-point equation at the
`n`-th truncated iterate satisfies the exact bound
`dist (f^[n] x) (f^[n + 1] x) ≤ dist x (f x) · K^n`, exact in `n`
(Banach API: `LipschitzWith.dist_iterate_succ_le_geometric`). -/
theorem residual_bound (hf : ContractingWith K f) (x : α) (n : ℕ) :
    dist (f^[n] x) (f^[n + 1] x) ≤ (dist x (f x) : ℝ) * (K : ℝ) ^ n := by
  exact hf.toLipschitzWith.dist_iterate_succ_le_geometric x n

/-! ## Independent counterexample: omitted strictness condition -/

/-- **Counterexample to the omitted condition.** If the strictness hypothesis
`K < 1` is dropped (merely `K = 1` Lipschitz is allowed), the solver fails:
the translation `x ↦ x + 1` on `ℝ` is `1`-Lipschitz but has **no** fixed
point. Derived independently of the solver theorems above (no use of
`fixedPoint`, `solver_*`, or `truncation_*`). -/
theorem counterexample_without_strictness :
    LipschitzWith (1 : ℝ≥0) (fun x : ℝ => x + 1) ∧
      ¬ ∃ x : ℝ, IsFixedPt (fun x : ℝ => x + 1) x := by
  refine ⟨LipschitzWith.of_dist_le_mul fun x y => ?_, ?_⟩
  · rw [Real.dist_eq, Real.dist_eq]
    simp only [NNReal.coe_one, one_mul]
    have hxy : x + 1 - (y + 1) = x - y := by ring
    rw [hxy]
  · rintro ⟨x, hx⟩
    simp only [IsFixedPt] at hx
    linarith

/-! ## Affine adapter: the closure operator of the normalized recurrence -/

/-- The affine closure operator `x ↦ a·x + b` is contracting with constant
`|a|` whenever `|a| < 1`. -/
theorem contractingWith_affine (a b : ℝ) (h : |a| < 1) :
    ContractingWith ⟨|a|, abs_nonneg a⟩ (fun x : ℝ => a * x + b) := by
  refine ⟨h, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  have hxy : a * x + b - (a * y + b) = a * (x - y) := by ring
  rw [hxy, abs_mul]
  have hcoe : ((⟨|a|, abs_nonneg a⟩ : ℝ≥0) : ℝ) = |a| := rfl
  have heq : |a| * |x - y| = ((⟨|a|, abs_nonneg a⟩ : ℝ≥0) : ℝ) * |x - y| := by rw [hcoe]
  exact heq.le

/-- `b / (1 - a)` is a fixed point of the affine closure operator. -/
theorem affine_isFixedPt (a b : ℝ) (h : |a| < 1) :
    IsFixedPt (fun x : ℝ => a * x + b) (b / (1 - a)) := by
  have ha1 : (1 : ℝ) - a ≠ 0 := ne_of_gt (sub_pos.2 (abs_lt.1 h).2)
  simp only [IsFixedPt]
  field_simp
  ring

/-- The unique fixed point of the affine closure operator is `b / (1 - a)`. -/
theorem affine_fixedPoint_eq (a b : ℝ) (h : |a| < 1) :
    ContractingWith.fixedPoint (fun x : ℝ => a * x + b) (contractingWith_affine a b h)
      = b / (1 - a) := by
  exact ((contractingWith_affine a b h).fixedPoint_unique (affine_isFixedPt a b h)).symm

/-- **Affine closure limit.** The fixed-point iteration of the affine closure
operator converges to `b / (1 - a)`, from every starting point. -/
theorem affine_closure_tendsto (a b x₀ : ℝ) (h : |a| < 1) :
    Tendsto (fun n : ℕ => (fun x : ℝ => a * x + b)^[n] x₀) atTop (nhds (b / (1 - a))) := by
  have hconv := solver_tendsto (contractingWith_affine a b h) x₀
  rwa [affine_fixedPoint_eq a b h] at hconv

/-- **Normalized closure of the recursive-closure repository, math-only
mirror.** For `|σ| = 1` and `0 ≤ β < 1` the iteration
`x_{n+1} = σβ·x_n + 1` from `x₀ = 0` converges to `1 / (1 - σ·β)`.
This certifies the README normalization `t_inf(σ)/T0 = 1/(1 - σβ)` as a
statement about the affine operator on `ℝ` — **not** a physical
identification of any operator `K`, and no symplectic-invariance or
spectral-radius generalization is claimed or used. -/
theorem normalized_closure_tendsto (sigma beta : ℝ) (habs : |sigma| = 1)
    (hbeta : 0 ≤ beta) (hlt : beta < 1) :
    Tendsto (fun n : ℕ => (fun x : ℝ => sigma * beta * x + 1)^[n] 0)
      atTop (nhds (1 / (1 - sigma * beta))) := by
  have hab : |sigma * beta| < 1 := by
    rw [abs_mul, habs, abs_of_nonneg hbeta]
    linarith
  exact affine_closure_tendsto (sigma * beta) 1 0 hab

/-- The fixed point of the normalized closure operator is `1 / (1 - σ·β)`. -/
theorem normalized_closure_fixedPoint (sigma beta : ℝ) (habs : |sigma| = 1)
    (hbeta : 0 ≤ beta) (hlt : beta < 1) :
    ContractingWith.fixedPoint (fun x : ℝ => sigma * beta * x + 1)
      (contractingWith_affine (sigma * beta) 1 (by
        rw [abs_mul, habs, abs_of_nonneg hbeta]
        linarith)) = 1 / (1 - sigma * beta) := by
  have hab : |sigma * beta| < 1 := by
    rw [abs_mul, habs, abs_of_nonneg hbeta]
    linarith
  exact affine_fixedPoint_eq (sigma * beta) 1 hab

end RecursiveOperatorClosure
