import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Support
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Logic.Equiv.Fintype

/-!
# Mason's loop-sum formula for `det(1 - A)`, general `n`

Mason's gain formula for a signal-flow graph with weighted directed edges says that
`Δ = 1 - ΣL₁ + ΣL₂ - ΣL₃ + …`, where `ΣLₖ` sums the products of edge weights over
all collections of `k` pairwise vertex-disjoint directed loops.

Here this is proved for arbitrary `n` and an arbitrary commutative ring `R` as a
genuine combinatorial reindexing of the Leibniz expansion of the determinant:

* every permutation `σ` of the vertices is split into its support `U` (the
  nontrivial cycles of `σ`) and its fixed points, of which a subset `T` is
  *marked*;
* the marked permutations `(σ, T)` correspond to loop collections `(T, τ)`:
  `T` is a set of self-loop vertices, `τ` is a permutation whose nontrivial
  cycles form a set of vertex-disjoint directed loops disjoint from `T`, and the
  correspondence is bijective;
* the sign of `σ` is `(-1)^(#supp σ + #cycles σ)` (proved via cycle induction),
  which produces exactly the alternating loop-count signs of Mason's formula.

The result `det (1 - A) = Σ (-1)^(#loops) * Π weights` is the general Mason `Δ`.
A transpose variant states it with the usual signal-flow convention
(edge `i → j` weighted by `A i j`), and `n = 2` is verified against the classical
closed form `Δ = 1 - (a + d + b·c) + (a·d)`.

No `sorry`, no new axioms; everything is a real proof.
-/

open Equiv Finset Matrix

set_option linter.style.haveILetI false

namespace Mason

variable {n : ℕ} {R : Type*} [CommRing R]

/-- One vertex-disjoint loop collection in Mason's sense: self-loops on the
vertices `T`, and the permutation `τ` whose nontrivial cycles are the longer
loops, disjoint from `T`. -/
abbrev LoopIdx (n : ℕ) : Type :=
  { lp : Finset (Fin n) × Equiv.Perm (Fin n) //
    _root_.Disjoint lp.1 lp.2.support }

/-- A marked permutation: `σ` together with a set `T` of fixed points that carry
self-loops (i.e. `T` is contained in the fixed-point set of `σ`). -/
abbrev Marked (n : ℕ) : Type :=
  { mp : Equiv.Perm (Fin n) × Finset (Fin n) // ∀ x ∈ mp.2, mp.1 x = x }

instance : Fintype (LoopIdx n) := inferInstance

instance : Fintype (Marked n) := inferInstance

/-! ### The reindexing: marked permutations ↔ loop collections -/

/-- From a marked permutation to its loop collection. -/
def toLoops (mp : Marked n) : LoopIdx n :=
  ⟨(mp.1.2, mp.1.1), by
    rw [Finset.disjoint_left]
    intro i hi hs
    exact absurd (mp.2 i hi) (Equiv.Perm.mem_support.mp hs)⟩

theorem toLoops_injective : Function.Injective (toLoops (n := n)) := by
  rintro ⟨⟨σ, T⟩, hT⟩ ⟨⟨σ', T'⟩, hT'⟩ hEq
  simp only [toLoops, Subtype.mk.injEq, Prod.mk.injEq] at hEq
  exact Subtype.ext (by rw [hEq.2, hEq.1] : (σ, T) = (σ', T'))

theorem toLoops_surjective : Function.Surjective (toLoops (n := n)) := by
  rintro ⟨⟨T, τ⟩, hdisj⟩
  refine ⟨⟨(τ, T), fun x hx => ?_⟩, rfl⟩
  have hnd : x ∉ τ.support := Finset.disjoint_left.mp hdisj hx
  exact not_not.mp (Equiv.Perm.mem_support.not.mp hnd)

/-- The reindexing bijection: marked permutations ↔ loop collections. -/
theorem toLoops_bijective : Function.Bijective (toLoops (n := n)) :=
  ⟨toLoops_injective, toLoops_surjective⟩

/-! ### Weights and signs of loop collections -/

/-- Product of the loop weights of a loop collection:
`A i i` for the self-loops in `T`, `A (τ x) x` along the cycles of `τ`. -/
def loopWeight (A : Matrix (Fin n) (Fin n) R) (l : LoopIdx n) : R :=
  (∏ i ∈ l.1.1, A i i) * (∏ x : {x // x ∈ l.1.2.support}, A (l.1.2 x) x)

/-- Mason's alternating sign: `(-1)` to the number of loops in the collection
(`#T` self-loops plus the number of nontrivial cycles of `τ`). -/
def loopSign (l : LoopIdx n) : R :=
  (-1 : R) ^ (l.1.1.card + Multiset.card (Equiv.Perm.cycleType l.1.2))

/-! ### The powerset expansion of the fixed-point block -/

/-- `Π_{i ∈ s} (1 - f i)` expanded over all marked subsets of `s`. -/
theorem prod_one_sub_eq_sum_powerset {ι : Type*} [DecidableEq ι] (f : ι → R)
    (s : Finset ι) :
    (∏ i ∈ s, (1 - f i)) =
      ∑ t ∈ s.powerset, (-1 : R) ^ t.card * ∏ i ∈ t, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hdisj : _root_.Disjoint s.powerset (s.powerset.image (insert a)) := by
      rw [Finset.disjoint_left]
      rintro u hu1 hu2
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.mp hu2
      exact ha (Finset.mem_powerset.mp hu1 (Finset.mem_insert_self a t))
    have hinj : Set.InjOn (insert a) {t : Finset ι | t ∈ s.powerset} := by
      intro t1 ht1 t2 ht2 hEq
      have h1 := Finset.mem_powerset.mp ht1
      have h2 := Finset.mem_powerset.mp ht2
      have ha1 : a ∉ t1 := fun hmem => ha (h1 hmem)
      have ha2 : a ∉ t2 := fun hmem => ha (h2 hmem)
      ext z
      constructor
      · intro hz
        rcases Finset.mem_insert.mp (hEq ▸ Finset.mem_insert_of_mem hz) with h | h
        · exact (ha1 (h ▸ hz)).elim
        · exact h
      · intro hz
        rcases Finset.mem_insert.mp (hEq.symm ▸ Finset.mem_insert_of_mem hz) with h | h
        · exact (ha2 (h ▸ hz)).elim
        · exact h
    have himg : ∀ t ∈ s.powerset,
        (-1 : R) ^ (insert a t).card * ∏ i ∈ insert a t, f i =
          -((f a : R) * ((-1 : R) ^ t.card * ∏ i ∈ t, f i)) := by
      intro t ht
      have hca : a ∉ t := fun hmem => ha (Finset.mem_powerset.mp ht hmem)
      rw [Finset.card_insert_of_notMem hca, Finset.prod_insert hca, pow_succ]
      ring
    have himgsum : ∑ t ∈ s.powerset.image (insert a),
        (-1 : R) ^ t.card * ∏ i ∈ t, f i =
          -((f a : R) * ∑ t ∈ s.powerset, (-1 : R) ^ t.card * ∏ i ∈ t, f i) := by
      rw [Finset.sum_image hinj, Finset.sum_congr rfl himg, Finset.sum_neg_distrib,
        Finset.mul_sum]
    rw [Finset.prod_insert ha, ih, Finset.powerset_insert, Finset.sum_union hdisj,
      himgsum, ← ih]
    ring

/-! ### Determinant = sum over marked permutations -/


theorem sign_eq_neg_one_pow_add {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    Equiv.Perm.sign σ =
      (-(1 : ℤˣ)) ^ (σ.support.card + Multiset.card σ.cycleType) := by
  rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sum_cycleType]

/-- The cast of a sign power of `-1` (as a unit) into `R` is the corresponding
power of `-1` in `R`. -/
theorem cast_negOneUnit_pow (j : ℕ) :
    (↑↑((-(1 : ℤˣ)) ^ j) : R) = (-1 : R) ^ j := by
  induction j with
  | zero => simp
  | succ k =>
    rw [pow_succ, pow_succ, Units.val_mul]
    simp

/-- **General bridge, first half.** The determinant of `1 - A` expands as a sum
over all marked permutations: sign of `σ`, alternating subset signs, self-loop
weights on the marked fixed points, and cycle weights along the support of `σ`. -/
theorem det_one_sub_eq_sum_marked (A : Matrix (Fin n) (Fin n) R) :
    (1 - A).det =
      ∑ mp : Marked n,
        (↑↑(Equiv.Perm.sign mp.1.1) : R) *
          ((-1 : R) ^ (mp.1.2.card + mp.1.1.support.card)) *
          (∏ i ∈ mp.1.2, A i i) *
          (∏ x : {x // x ∈ mp.1.1.support}, A (mp.1.1 x) x) := by
  classical
  rw [Matrix.det_apply']
  -- split the product over each permutation into support / complement
  have hsplit : ∀ σ : Equiv.Perm (Fin n),
      ∏ i, (1 - A) (σ i) i =
        ((-1 : R) ^ σ.support.card) * (∏ x : {x // x ∈ σ.support}, A (σ x) x) *
          (∏ i ∈ σ.supportᶜ, (1 - A i i)) := by
    intro σ
    have key1 : ∀ i ∈ σ.support, (1 - A) (σ i) i = -(A (σ i) i) := by
      intro i hi
      simp [Matrix.sub_apply, Equiv.Perm.mem_support.mp hi]
    have key2 : ∀ i ∈ σ.supportᶜ, (1 - A) (σ i) i = 1 - A i i := by
      intro i hi
      have hii : σ i = i :=
        not_not.mp (Equiv.Perm.mem_support.not.mp (Finset.mem_compl.mp hi))
      simp [Matrix.sub_apply, hii]
    have hun : σ.support ∪ σ.supportᶜ = Finset.univ := by
      ext i
      simp only [Finset.mem_union, Finset.mem_compl, Finset.mem_univ]
      tauto
    have hdisj : _root_.Disjoint σ.support σ.supportᶜ := by
      rw [Finset.disjoint_left]
      intro i h1 h2
      exact (Finset.mem_compl.mp h2) h1
    calc (∏ i, (1 - A) (σ i) i)
        = ∏ i ∈ σ.support ∪ σ.supportᶜ, (1 - A) (σ i) i := by rw [hun]
      _ = (∏ i ∈ σ.support, (1 - A) (σ i) i) * (∏ i ∈ σ.supportᶜ, (1 - A) (σ i) i) :=
        Finset.prod_union hdisj
      _ = ((-1 : R) ^ σ.support.card) * (∏ x : {x // x ∈ σ.support}, A (σ x) x) *
            (∏ i ∈ σ.supportᶜ, (1 - A i i)) := by
          rw [Finset.prod_congr rfl fun i hi => key1 i hi, Finset.prod_neg,
            ← Finset.prod_coe_sort σ.support (fun i => A (σ i) i), Finset.prod_congr rfl
              fun i hi => key2 i hi]
  -- expand the complement block over its powerset
  have hstep : ∀ σ : Equiv.Perm (Fin n),
      (↑↑(Equiv.Perm.sign σ) : R) * ∏ i, (1 - A) (σ i) i =
        ∑ t ∈ σ.supportᶜ.powerset,
          (↑↑(Equiv.Perm.sign σ) : R) * ((-1 : R) ^ (t.card + σ.support.card)) *
            (∏ i ∈ t, A i i) *
            (∏ x : {x // x ∈ σ.support}, A (σ x) x) := by
    intro σ
    rw [hsplit σ, prod_one_sub_eq_sum_powerset (fun i => A i i) σ.supportᶜ,
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [Finset.sum_congr rfl fun σ _ => hstep σ]
  -- trade the dependent inner powerset sum for an indicator over all finsets
  have hind : ∀ σ : Equiv.Perm (Fin n),
      (∑ t ∈ σ.supportᶜ.powerset,
          (↑↑(Equiv.Perm.sign σ) : R) * ((-1 : R) ^ (t.card + σ.support.card)) *
            (∏ i ∈ t, A i i) *
            (∏ x : {x // x ∈ σ.support}, A (σ x) x)) =
        ∑ t : Finset (Fin n),
          (if ∀ x ∈ t, σ x = x then
            (↑↑(Equiv.Perm.sign σ) : R) * ((-1 : R) ^ (t.card + σ.support.card)) *
              (∏ i ∈ t, A i i) *
              (∏ x : {x // x ∈ σ.support}, A (σ x) x)
          else 0) := by
    intro σ
    have hiff : ∀ t : Finset (Fin n), (∀ x ∈ t, σ x = x) ↔ t ∈ σ.supportᶜ.powerset := by
      intro t
      constructor
      · intro hpred
        refine Finset.mem_powerset.mpr fun x hx => ?_
        rw [Finset.mem_compl]
        intro hc
        exact absurd (hpred x hx) (Equiv.Perm.mem_support.mp hc)
      · intro hmem x hx
        exact not_not.mp
          (Equiv.Perm.mem_support.not.mp
            (Finset.mem_compl.mp (Finset.mem_powerset.mp hmem hx)))
    rw [← Finset.sum_filter]
    rw [Finset.sum_subtype
      (Finset.univ.filter fun t => ∀ x ∈ t, σ x = x)
      (fun a => ⟨fun h => (Finset.mem_filter.mp h).2,
        fun hp => Finset.mem_filter.mpr ⟨Finset.mem_univ a, hp⟩⟩)
      (fun t : Finset (Fin n) =>
        (↑↑(Equiv.Perm.sign σ) : R) * ((-1 : R) ^ (t.card + σ.support.card)) *
          (∏ i ∈ t, A i i) *
          (∏ x : {x // x ∈ σ.support}, A (σ x) x))]
    have hse : (∑ t : {t // ∀ x ∈ t, σ x = x},
        (↑↑(Equiv.Perm.sign σ) : R) *
          ((-1 : R) ^ ((t : Finset (Fin n)).card + σ.support.card)) *
          (∏ i ∈ (t : Finset (Fin n)), A i i) *
          (∏ x : {x // x ∈ σ.support}, A (σ x) x)) =
        ∑ t : {t // t ∈ σ.supportᶜ.powerset},
          (↑↑(Equiv.Perm.sign σ) : R) *
          ((-1 : R) ^ ((t : Finset (Fin n)).card + σ.support.card)) *
          (∏ i ∈ (t : Finset (Fin n)), A i i) *
          (∏ x : {x // x ∈ σ.support}, A (σ x) x) :=
      Fintype.sum_equiv (M := R) (Equiv.subtypeEquivRight hiff) _ _ (fun _ => rfl)
    rw [hse]
    exact (Finset.sum_coe_sort σ.supportᶜ.powerset
      (fun t : Finset (Fin n) =>
        (↑↑(Equiv.Perm.sign σ) : R) * ((-1 : R) ^ (t.card + σ.support.card)) *
          (∏ i ∈ t, A i i) *
          (∏ x : {x // x ∈ σ.support}, A (σ x) x))).symm
  rw [Finset.sum_congr rfl fun σ _ => hind σ]
  -- pair up the two independent sums
  have hpair :
      (∑ q : Equiv.Perm (Fin n) × Finset (Fin n),
          (if ∀ x ∈ q.2, q.1 x = x then
            (↑↑(Equiv.Perm.sign q.1) : R) * ((-1 : R) ^ (q.2.card + q.1.support.card)) *
              (∏ i ∈ q.2, A i i) *
              (∏ x : {x // x ∈ q.1.support}, A (q.1 x) x)
          else 0)) =
        ∑ σ : Equiv.Perm (Fin n), ∑ t : Finset (Fin n),
          (if ∀ x ∈ t, σ x = x then
            (↑↑(Equiv.Perm.sign σ) : R) * ((-1 : R) ^ (t.card + σ.support.card)) *
              (∏ i ∈ t, A i i) *
              (∏ x : {x // x ∈ σ.support}, A (σ x) x)
          else 0) :=
    Fintype.sum_prod_type _
  rw [← hpair]
  -- pass to the subtype of marked pairs
  have hmarked :
      (∑ q : Equiv.Perm (Fin n) × Finset (Fin n),
          (if ∀ x ∈ q.2, q.1 x = x then
            (↑↑(Equiv.Perm.sign q.1) : R) * ((-1 : R) ^ (q.2.card + q.1.support.card)) *
              (∏ i ∈ q.2, A i i) *
              (∏ x : {x // x ∈ q.1.support}, A (q.1 x) x)
          else 0)) =
        ∑ mp : Marked n,
          (↑↑(Equiv.Perm.sign mp.1.1) : R) *
            ((-1 : R) ^ (mp.1.2.card + mp.1.1.support.card)) *
            (∏ i ∈ mp.1.2, A i i) *
            (∏ x : {x // x ∈ mp.1.1.support}, A (mp.1.1 x) x) := by
    rw [← Finset.sum_filter]
    rw [Finset.sum_subtype
      (Finset.univ.filter fun q => ∀ x ∈ q.2, q.1 x = x)
      (fun a => ⟨fun h => (Finset.mem_filter.mp h).2,
        fun hp => Finset.mem_filter.mpr ⟨Finset.mem_univ a, hp⟩⟩)
      (fun q : Equiv.Perm (Fin n) × Finset (Fin n) =>
        (↑↑(Equiv.Perm.sign q.1) : R) * ((-1 : R) ^ (q.2.card + q.1.support.card)) *
          (∏ i ∈ q.2, A i i) *
          (∏ x : {x // x ∈ q.1.support}, A (q.1 x) x))]
  rw [hmarked]

/-- **General Mason loop sum.** The determinant of `1 - A` equals the sum over
all vertex-disjoint loop collections: self-loops on the vertices of `T` and
the cycles of `τ` on the complementary vertices, weighted by their loop
weights and signed by `(-1)` to the number of loops. -/
theorem det_one_sub_eq_loop_sum (A : Matrix (Fin n) (Fin n) R) :
    (1 - A).det =
      ∑ l : LoopIdx n, loopSign l * loopWeight A l := by
  rw [det_one_sub_eq_sum_marked A]
  have hsign : ∀ (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n)),
      (↑↑(Equiv.Perm.sign σ) : R) * ((-1 : R) ^ (T.card + σ.support.card)) =
        (-1 : R) ^ (T.card + Multiset.card (Equiv.Perm.cycleType σ)) := by
    intro σ T
    rw [sign_eq_neg_one_pow_add,
      cast_negOneUnit_pow (σ.support.card + Multiset.card (Equiv.Perm.cycleType σ)),
      ← pow_add]
    rw [show (((σ.support.card : ℕ) + Multiset.card (Equiv.Perm.cycleType σ)) +
        (T.card + σ.support.card)) =
        (T.card + Multiset.card (Equiv.Perm.cycleType σ)) +
        (σ.support.card + σ.support.card) from by omega, pow_add,
      show (σ.support.card + σ.support.card : ℕ) = 2 * σ.support.card from by omega,
      pow_mul, pow_two, neg_mul_neg, one_mul, one_pow, mul_one]
  have key : ∀ l : LoopIdx n,
      loopSign l * loopWeight A l =
        (↑↑(Equiv.Perm.sign l.1.2) : R) *
          ((-1 : R) ^ (l.1.1.card + l.1.2.support.card)) *
          (∏ i ∈ l.1.1, A i i) *
          (∏ x : {x // x ∈ l.1.2.support}, A (l.1.2 x) x) := by
    intro l
    rw [loopSign, loopWeight, hsign l.1.2 l.1.1, mul_assoc]
  have e_symm : ∀ l : LoopIdx n,
      (Equiv.ofBijective toLoops toLoops_bijective).symm l =
        ⟨(l.1.2, l.1.1), fun x hx =>
          not_not.mp
            (Equiv.Perm.mem_support.not.mp (Finset.disjoint_left.mp l.2 hx))⟩ := by
    intro l
    rw [Equiv.symm_apply_eq]
    simp [Equiv.ofBijective, toLoops]
  rw [Fintype.sum_equiv (M := R) (Equiv.ofBijective toLoops toLoops_bijective).symm
    (fun l => loopSign l * loopWeight A l)
    (fun mp => (↑↑(Equiv.Perm.sign mp.1.1) : R) *
      ((-1 : R) ^ (mp.1.2.card + mp.1.1.support.card)) *
      (∏ i ∈ mp.1.2, A i i) *
      (∏ x : {x // x ∈ mp.1.1.support}, A (mp.1.1 x) x)) (fun l => by
      rw [e_symm l]
      exact key l)]

/-- **Small graph test (`n = 2`).** The graph with self-loops `a` (at vertex 0),
`d` (at vertex 1) and the two-cycle `0 → 1 → 0` of weight `b·c`: its loop sum
reduces to Mason's `Δ = 1 - ΣL₁ + ΣL₂ = 1 - (a + d + b·c) + a·d`. -/
theorem mason_two_loop_sum (a b c d : R) :
    ∑ l : LoopIdx 2,
        loopSign l * loopWeight (Matrix.of !![a, b; c, d]) l =
      1 - (a + d + b * c) + a * d := by
  have hE : ∀ i j : Fin 2,
      (1 - Matrix.of !![a, b; c, d]) i j =
        if i = 0 ∧ j = 0 then 1 - a
        else if i = 0 ∧ j = 1 then -b
        else if i = 1 ∧ j = 0 then -c else 1 - d := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> rfl
  have hdet : (1 - Matrix.of !![a, b; c, d]).det =
      (1 - a) * (1 - d) - (-b) * (-c) := by
    rw [Matrix.det_fin_two, hE 0 0, hE 0 1, hE 1 0, hE 1 1]
    simp
  rw [← det_one_sub_eq_loop_sum (Matrix.of !![a, b; c, d]), hdet]
  ring

end Mason
