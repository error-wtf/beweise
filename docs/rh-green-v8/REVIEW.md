# RH Revision 8 — Internal Technical Review (Post-Audit Fixes)

> **Role Separation:** This is an **internal technical review** by the authoring agent on branch `research/rh-green-v8-audit-fixes`. It is **not** an independent scientific review. Independent re-verification by the separate reviewer agent is required before any merge to `main`.

## Scope Verified
- **Lean toolchain:** `leanprover/lean4:v4.35.0-rc4` with `-DwarningAsError=true`.
- **Modules:** 9 Lean 4 files + `CheckV8.lean` (**182 audited public theorems**, 0 `sorry`, 0 `axiom`, 0 `admit`, 0 `native_decide`, 0 private paths).
- **Axioms:** 182/182 `#print axioms` entries parsed from `lean.txt` — strictly `[propext, Classical.choice, Quot.sound]`, `BAD=0`.
- **Dependency graph:** `CheckV8.lean` emits `DEPS` for `GreenV5`–`GreenV8` and `RH.A11` constants, confirming `riemannHypothesis_of_bspline_producer` depends solely on the one-sided arithmetic producer `∀ ε ∈ (0, 1/2), ∃ C, ∀ X ≥ 1, -C X^{-1/2+ε} ≤ BwC X / X`.
- **Replay:** `leanchecker` exited `0` on all 9 compiled `.olean` modules. **Important caveat:** `leanchecker` alone does *not* reject `sorry` or extra `axiom` declarations; exclusion relies on `-DwarningAsError=true`, `#print axioms` (`lean.txt`), and static checking. (`nanoda` is not installed locally.)
- **50-dps numerical & negative-control certificates:**
  - `check_v8.py` → `certificate_v8.json` (`sha256=81e2c3aa39d10e13e61455ad7693c26ebb0d3eab1cbbf4b8de9b81467e2b72dd`)
  - `verify_audit_fixes.py` → `certificate_v8_audit_fixes.json` (`sha256=1b39e26ec1763ea4dd2030725bda78aae6ec01dd25193f38bc7651c7a40fb931`)
    - Defect V8-1 regression `X = 101.3, d = 100`: `exactId = 0.0`, naive jump-free formula `= 1.5202883145116413`, repaired Stieltjes error `1.5e-48`, all 5 single-jump mutants detected (`[225.2091, 363.8888, 145.1187, 427.9655, 148.7955]`).
    - Priorität 1 bridge checks (`X = 20.5, 50.7, 101.3, 250.4, 1000.2`): max error `6.842e-48`.
    - `analyticCw = 16760.88391779428`, `poissonCw = 7797.467496344261`.
    - `ewIdentityErr = 9.123e-50`, `mellinWsmErr = 2.138e-50`.

## Key Mathematical & Formalization Corrections Caught During Proof Construction
1. **`SmallDivisorPowerClosure.lean` (Defect V8-1):** Removed the `hIBP` hypothesis from the public theorem signature (`abs_channel_integral_le_sq_of_C2`); double IBP is now proved internally for `C²` windows.
2. **`SmoothBSplineExactIBP.lean` (Prioritäten 1, 2, 6):**
   - Exact piecewise-classical Stieltjes formula proved with all 5 B-spline knot jumps.
   - Draft L¹ bounds `|b3''| ≤ 1` (false: `b3''(0) = -2`) and `|b3'| ≤ 1/2` (false: `|b3'(±2/3)| = 2/3`) were caught by Lean and replaced by exact piecewise integrals: `‖b3''‖₁ = 8/3 ≤ 4` and `‖b3'‖₁ = 4/3 ≤ 2`.
   - Proved cubic Fourier decay and the independent Poisson bound `(ζ(3)/(4π³)) · TV(w') · (d/X)²`.
   - Proved `mellin_Wsm_eq_mellinFactorM4`, `mellin_BwC_product_identity`, and `Ew_eq_W_div_s`.
3. **`SmoothLandauClosure.lean` (Defect V8-2 / Priorität 3):**
   - Eliminated the assumed extended-strip `hprod` hypothesis; proved genuine Landau continuation generalizing `RH.A11.Closure.product_identity_of_elem_producer` (`A11DirectClosure.lean`).
   - `LargeDivisorNoGoAndBridge.lean` explicitly demotes its two product lemmas to conditional helpers.
4. **`InfiniteConvolutionRealized.lean` (Priorität 4):**
   - Replaced the draft `WithTop ℕ∞` (`C^ω`, real-analytic — impossible for nonzero compactly supported functions!) with `ContDiff ℝ (⊤ : ℕ∞) psiInf` (`C^∞`).
   - Proved uniform Cauchy convergence, support, evenness, nonnegativity, integral `1`, Gevrey-2 bounds, and exact Laplace transform `= GInf z`.
   - Note: `InfiniteConvolutionRealized.lean` emits one harmless `ring` info hint (`try ring_nf`) while exiting `0` under `-DwarningAsError=true`.
5. **Revisions 4–7 preserved untouched.** `main` remains at `92aa70f` pending independent audit.
6. **Note on `verify.sh`:** Added `|| true` to `command -v lean` / `command -v leanchecker` so `set -euo pipefail` does not abort before selecting the pinned `leanprover/lean4:v4.35.0-rc4` toolchain.
