# RH Revision 9 — Review & Process-Defect Repair Summary

> **Role Separation:** The original commit `e4efeb3` (`research/rh-green-v9-hankel-countermodel`) was independently reproduced and audited (see external audit report + addendum). This branch (`research/rh-green-v9-cert-fix`, branched from `e4efeb3` without rewriting it) applies the **minimal process-defect repair** mandated by the addendum, with **zero changes to the 3 formal Lean proof modules**. Model second opinion remains `NOT_REVIEWED`. Do not merge to `main` (`92aa70f`) prior to independent re-verification of this repair branch.

## Corrected Theorem Inventory
- **Rev 9 public theorems:** **78** (`MultiplicativeCountermodel.lean`: 31 incl. `muSq_apply`; `HankelMoments.lean`: 28; `HankelCountermodel.lean`: 19).
- **Rev 9 `CheckV9.lean` coverage:** **78 / 78** (`AXIOM_ENTRIES=78 BAD=0`, unique axiom set strictly `['Classical.choice', 'Quot.sound', 'propext']`).
- **Fully audited `GreenV9` constants (independent audit of `e4efeb3`):** **271** (`244` theorems incl. private + `27` defs, `BAD=0`).
- **Verified cumulative V6–V9 public theorems:** **489** (`144 + 85 + 182 + 78`). No unverified total including V5 is claimed.

## Repaired Certificate Gates (`verify_v9.py` + `verify.sh`)
1. **`CheckV9.lean` & `verify.sh`:** Added `@[simp] GreenV9.MultCounter.muSq_apply`; updated axiom-entry gate from `77` to `78`.
2. **Pre-declared analytical tolerances (`verify_v9.py`):** All pass/fail tolerances declared as top-level constants before running any check; `CERT_V9_OK` is printed **only** after every gate passes.
3. **Non-tautological Mellin/Hankel check:** `hankel_from_S_hat = log(b_*) * S_hat(1 + 1e-15) - S_hat'(1)` checked against `HANKEL_EXACT` (`err = 5.08082e-16 < 1e-12`).
4. **Direct quadrature including `[0, 0.05]`:** Piecewise `mp.quad` on `[0.05, b_*]` cross-checked against exact finite primitive sum `-∑_k φ(0.05 k)/k` (`err = 0.0 < 1e-30`), combined with direct composite quadrature of `S_B(v)` on `[0.002, 0.05]` (`m0_err = 2.19e-8`, `m1_err = 1.24e-7`, `hankel_err = 1.35e-7`, all `< 1e-4`).
5. **Higher asymptotic `V_P` checks (`X = 1e4 .. 1e7`):** Divisor-grouped `float64` evaluator cross-checked against naive 50-dps double sum at `X = 200` (`maxRelErr = 1.04e-14 < 1e-9`). At `X = 1e7`, ratios `V_P / (c_P² HANKEL_EXACT X)` are: `P = []`: `0.8658`, `P = [2]`: `0.9615`, `P = [2, 3]`: `0.8680` (all within `1 ± 0.35`).
6. **Vaughan & elementary bounds:** Max Vaughan error `6.12384e-47 < 1e-42`; all 5 `elementaryBoundChecks` have `holds: true` and `maxErrOver3BpSqrtX ≤ 0.2264 ≤ 1.0`.
7. **Pre-write hash verification (`verify.sh`):** Default mode generates the certificate into a temp file, asserts `--expected-sha256` against `INPUTS.sha256`, and compares byte-for-byte with committed `certificate_v9.json` **before** validating `sha256sum -c INPUTS.sha256`. Regeneration requires explicit `--update-hashes`.

## Mutant Gate Verification (Isolated Temp Copies, Full `verify.sh` Pipeline)
| Case | Mutation | Exit Code | Result |
|---|---|---:|---|
| C0 (Control) | none | `0` | `VERIFY_V9_OK`, `certificate_v9.json` byte-identical |
| M1 | `"holds": holds` → `"holds": False` | `1` | `GATE_FAIL: elementaryBoundChecks holds=False for P=[]` |
| M2 | `HANKEL_EXACT` shifted by `+1e-6` | `1` | `GATE_FAIL: Mellin Hankel error 1.000000000508e-6 >= 1e-12` |
| M3 | `certificate_v9.json` tampered (`allGatesPassed: false`) | `1` | `ERROR: generated certificate differs from committed certificate_v9.json` |

- **Repaired `certificate_v9.json` SHA-256:** `455a60a28e4c176d2e820ee7c4bbf17f13d8deb8db74d77106ac3380a2aaaf0e`.
- **Verification layer separation:** `leanchecker` (`3/3`, exit `0`) replays `.olean` files and does **not** by itself reject `sorry`/`axiom`; soundness rests jointly on `-DwarningAsError=true`, `#print axioms` (`lean.txt`), and static grep checks (`nanoda` is not installed locally). Numerical gates are regression checks, **not** formal proofs.

## Strictly OPEN Problems
- `V_μ(X) ≤ C_ε X^{1/2+ε}`
- Directed fluctuation correlation cancellation
- `BwC(X) / X ≥ -C_ε X^{-1/2+ε}`
- Uniform Mertens power bounds
- `RiemannHypothesis`
