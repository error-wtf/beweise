/-!
# ClosureEvaluatorSoundness — abstract fail-closed closure-evaluator core

SUCCESSOR SCOPE (registered): this is the SMALL FORMAL CORE for the
FULL CLOSURE fail-closed successor gates (`fc_gates.py`, same directory).
It models the evaluator ABSTRACTLY: gate ids are `String`, the audited
tree identity is a `Nat`, results are `Option GRes`.

**BRIDGE_OPEN (label):** the correspondence between this Lean model and
the Python `fc_gates.fold_closure` is established by REVIEW (the rule
register R7-R11 documented on both sides), NOT by a machine-checked
translation.  The bridge is an explicit open item; nothing here
certifies the Python bytes.

Boundary rules formalized here (register of the successor, file:line
evidence in README.md):
  R7  declared gate without result               -> blocked
  R8  status not `pass` (fail/unknown/other)     -> blocked
  R9  dependency not genuinely passing           -> blocked
  R10 evidence bound to a foreign tree state     -> blocked
  R11 closure PASS implies EVERY gate genuinely passed on the current
      tree (main soundness direction, `closure_pass_implies_genuine`)

Acceptance (lean-formalization protocol): `lean` exit 0, zero sorryAx,
`#print axioms` of every main theorem shows only the ground axioms
[propext, Classical.choice, Quot.sound].
-/

set_option warningAsError true

/-- Abstract gate status of ONE evaluated result. -/
inductive GStatus where
  | pass | fail | unknown

/-- One evaluator result: a status plus the tree identity its evidence
    is bound to (`none` = evidence not bound to any tree). -/
structure GRes where
  status : GStatus
  treeState : Option Nat

/-- Fail-closed lift (R8 + R10): only `pass`-status evidence bound to
    the CURRENT tree is non-blocking; everything else blocks. -/
def gateBlocked : GStatus → Option Nat → Nat → Bool
  | .pass,    some t, tree => t != tree
  | .pass,    none,   _    => true
  | .fail,    _,      _    => true
  | .unknown, _,      _    => true

/-- Dependency side-condition (R9): gate `g` is dependency-blocked if
    any declared dependency is undeclared (R7), has no result (R7), or
    its result blocks (R8/R10). -/
def depBlocked (declared : String → Bool) (deps : String → List String)
    (results : String → Option GRes) (tree : Nat) (g : String) : Bool :=
  (deps g).any fun d =>
    !declared d ||
    match results d with
    | none => true
    | some dr => gateBlocked dr.status dr.treeState tree

/-- The evaluator's per-gate verdict: `true` = gate BLOCKED (fails
    closed).  R7: a declared gate with NO result blocks — a missing
    result is never an implicit pass. -/
def gateVerdict (declared : String → Bool) (deps : String → List String)
    (results : String → Option GRes) (tree : Nat) (g : String) : Bool :=
  match results g with
  | none => true
  | some r => gateBlocked r.status r.treeState tree
              || depBlocked declared deps results tree g

/-- Closure pass over a declared gate-id list. -/
def closurePass (declared : String → Bool) (ids : List String)
    (deps : String → List String) (results : String → Option GRes)
    (tree : Nat) : Bool :=
  ids.all declared &&
    ids.all fun g => !gateVerdict declared deps results tree g

-- --------------------------------------------------------------------
-- R7: a declared gate without a result blocks.
theorem missing_result_blocks {declared : String → Bool}
    {deps : String → List String} {results : String → Option GRes}
    {tree : Nat} {g : String}
    (h : results g = none) :
    gateVerdict declared deps results tree g = true := by
  simp [gateVerdict, h]

-- --------------------------------------------------------------------
-- R8: an `unknown` status blocks.
theorem unknown_blocks {declared : String → Bool}
    {deps : String → List String} {results : String → Option GRes}
    {tree : Nat} {g : String} {ts : Option Nat}
    (h : results g = some ⟨GStatus.unknown, ts⟩) :
    gateVerdict declared deps results tree g = true := by
  simp [gateVerdict, h, gateBlocked]

-- --------------------------------------------------------------------
-- R10: pass-status evidence bound to a FOREIGN tree blocks.
theorem stale_evidence_blocks {declared : String → Bool}
    {deps : String → List String} {results : String → Option GRes}
    {g : String}
    (h : results g = some ⟨GStatus.pass, some 5⟩) :
    gateVerdict declared deps results 7 g = true := by
  simp [gateVerdict, h, gateBlocked]

-- --------------------------------------------------------------------
-- R9: a FAILING dependency blocks its dependent.
theorem dep_fail_blocks {declared : String → Bool}
    {deps : String → List String} {results : String → Option GRes}
    {tree : Nat} {g d : String}
    (hrg : results g = some ⟨GStatus.pass, some tree⟩)
    (hdeps : deps g = [d])
    (hdecl : declared d = true)
    (hrd : results d = some ⟨GStatus.fail, none⟩) :
    gateVerdict declared deps results tree g = true := by
  simp [gateVerdict, hrg, gateBlocked, depBlocked, hdeps, hdecl, hrd]

-- --------------------------------------------------------------------
-- R7 (dependency side): a dependency reference to an UNDECLARED gate
-- blocks, even if everything else passes.
theorem undeclared_dep_blocks {declared : String → Bool}
    {deps : String → List String} {results : String → Option GRes}
    {g d : String}
    (hrg : results g = some ⟨GStatus.pass, some 5⟩)
    (hdeps : deps g = [d])
    (hdecl : declared d = false)
    (hrd : results d = none) :
    gateVerdict declared deps results 5 g = true := by
  simp [gateVerdict, hrg, gateBlocked, depBlocked, hdeps, hdecl, hrd]

-- --------------------------------------------------------------------
-- R7 (closure level): a declared gate with no result breaks the closure.
theorem missing_result_breaks_closure {declared : String → Bool}
    {deps : String → List String} {results : String → Option GRes}
    {tree : Nat} {g : String} {ids : List String}
    (hres : results g = none) (hg : g ∈ ids)
    (h : closurePass declared ids deps results tree = true) :
    False := by
  have hall : ids.all (fun x => !gateVerdict declared deps results
      tree x) = true := by
    have hc : (ids.all declared = true ∧
        ids.all (fun x => !gateVerdict declared deps results tree x)
          = true) := by
      simpa [closurePass] using h
    exact hc.2
  have hgnv := List.all_eq_true.mp hall g hg
  simp [gateVerdict, hres] at hgnv

-- --------------------------------------------------------------------
-- MAIN SOUNDNESS (R11): closure PASS implies EVERY declared gate on the
-- list carries genuine `pass` evidence bound to the CURRENT tree.
-- There is no vacuous pass: missing results, unknown/fail statuses and
-- stale bindings are all excluded constructively.
theorem closure_pass_implies_genuine {declared : String → Bool}
    {deps : String → List String} {results : String → Option GRes}
    {tree : Nat} {g : String} {ids : List String}
    (h : closurePass declared ids deps results tree = true)
    (hg : g ∈ ids) :
    ∃ t, results g = some (GRes.mk GStatus.pass (some t)) ∧ t = tree := by
  have hall : ids.all (fun x => !gateVerdict declared deps results
      tree x) = true := by
    have hc : (ids.all declared = true ∧
        ids.all (fun x => !gateVerdict declared deps results tree x)
          = true) := by
      simpa [closurePass] using h
    exact hc.2
  have hgnv := List.all_eq_true.mp hall g hg
  simp at hgnv
  cases hres : results g with
  | none =>
      exfalso
      simp [gateVerdict, hres] at hgnv
  | some r =>
      cases r with
      | mk s ts =>
          cases hs : s with
          | pass =>
              cases ht : ts with
              | some t =>
                  refine ⟨t, ?_, ?_⟩
                  · rfl
                  · cases hbt : (t == tree) with
                    | true => exact Nat.beq_eq.mp hbt
                    | false =>
                        exfalso
                        have hne : ¬(t = tree) := by
                          intro hEq
                          subst hEq
                          simp at hbt
                        simp [gateVerdict, gateBlocked, hres, hs, ht, hne]
                          at hgnv
              | none =>
                  exfalso
                  simp [gateVerdict, gateBlocked, hres, hs, ht] at hgnv
          | fail =>
              exfalso
              simp [gateVerdict, gateBlocked, hres, hs] at hgnv
          | unknown =>
              exfalso
              simp [gateVerdict, gateBlocked, hres, hs] at hgnv


-- --------------------------------------------------------------------
-- Acceptance protocol: ground axioms only.
#print axioms missing_result_blocks
#print axioms unknown_blocks
#print axioms stale_evidence_blocks
#print axioms dep_fail_blocks
#print axioms undeclared_dep_blocks
#print axioms missing_result_breaks_closure
#print axioms closure_pass_implies_genuine
