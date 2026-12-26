# RH Revision 9 — Internal Technical Review

> **Role Separation:** This is an **internal technical review** by the authoring agent on branch `research/rh-green-v9-hankel-countermodel` (branched from Rev 8 `fe6e485`). It is **not** an independent scientific verification. Neither Rev 8 (`fe6e485`) nor Rev 9 has been independently replayed yet. Independent re-verification is required before any merge to `main` (which remains at `92aa70f`).

## Scope Verified
- **Lean toolchain:** `leanprover/lean4:v4.35.0-rc4` with `-DwarningAsError=true`.
- **Modules:** 3 Lean 4 files + `CheckV9.lean` (**77 audited public theorems**: `30 + 28 + 19`, 0 `sorry`, 0 `axiom`, 0 `admit`, 0 `native_decide`, 0 private paths).
- **Axioms:** `AXIOM_ENTRIES=77 BAD=0` parsed from `lean.txt` — unique axiom set across all 77 entries is strictly `['Classical.choice', 'Quot.sound', 'propext']`.
- **Anti-circularity (`DEPS` audit):** `CheckV9.lean` emits `DEPS_BLOCKS=271` for `GreenV9.*` declarations. All external project dependencies are limited to concrete definitions and unconditional lemmas in Rev 7/8 (`GreenV7.A11Seam.eA/eB/eC`, `GreenV7.Curvature.kDeriv`, `GreenV7.SmoothProducer.ell/delta/bspline3` and unconditional properties, `GreenV8.SmoothMellin.phiSmoothC`, `GreenV8.SmallDiv.channel_integral_eq_neg_sum`, `GreenV8.BSplineIBP.aStar/analyticCw/phiD1/phiD2/abs_channel_integral_bspline_le_sq`, and `GreenV8.InfConvReal.psiInf/psiInfDeriv`). Zero dependencies on `RiemannHypothesis`, `SmoothLandau`, `A11DirectClosure`, or any open Mertens/RH producer hypothesis.
- **Replay:** `leanchecker` exited `0` on all 3 compiled `.olean` modules (`MultiplicativeCountermodel`, `HankelMoments`, `HankelCountermodel`). **Important caveat:** `leanchecker` alone does *not* reject `sorry` or extra `axiom` declarations; soundness relies jointly on `-DwarningAsError=true`, `#print axioms` (`lean.txt`), and static checking. (`nanoda` is not installed locally.)
- **50-dps numerical certificate (`verify_v9.py` → `certificate_v9.json`):**
  - `CERT_V9_OK sha256=8ad65ada30d7ca6edf368e5727d7bc3023758d5fe924f7055c07435eb0c0a824`
  - `hankelExact = 0.4656438892444279827233645` (`> 0`), `moment1Target = -0.9826807730096972425845252`, `aStar = 1.341640786499873817845504`, `bStar = 1.67705098312484227230688`.
  - Mellin/Laurent checks: `S1_minus_neg1_at_1e-15 = 9.82681e-16`, `S1_deriv_err = 1.33638e-51`, `hankel_from_moments_err = 6.68191e-52`.
  - Direct quadrature (`vmin = 0.05`): `m0_quad = -1.00174226026` (diff `0.00174226`), `m1_quad = -0.969094354265` (diff `0.0135864`).
  - Prompt example `P = [2, 3, 5, 7, 11, 13, 17, 19]`: `c_P = 0.02894890961`, `leadCoeff = 0.0003902279105`.
  - Vaughan identity checks (`X ∈ {10.5, 50.7, 101.3, 250.4, 600.2}`): max error `6.12384e-47`.
  - Elementary `λ_P` bound checks (`P ∈ {[], [2], [2,3], [2,3,5], [2,3,5,7]}`): all `holds: true`, `maxErrOver3BpSqrtX ≤ 0.22636339328653446`.
  - **Small-`X` oscillation remark (`hankelVPChecks`):** At `X ∈ {200, 1000, 4000}`, the observed ratios `V_P(X) / (c_P² (γ - ell/2) X)` oscillate strongly (`P = []`: `[-17.6931, 3.5932, -2.2032]`; `P = [2]`: `[-130.2119, -28.2361, -5.7927]`; `P = [2, 3]`: `[553.7518, -254.232, -89.1392]`). This is consistent with the proven theorem `hankel_VP_asymptotic`: `max |S_∞|` is large, so the `O_S(X^{3/4})` remainder still dominates the linear main term `c_P² (γ - ell/2) X` at `X ≤ 4000`. These finite-`X` rows are illustrative only, not a numerical verification of the asymptotic regime.
- **Checksums:** `sha256sum -c INPUTS.sha256` passes `8/8 OK` (covering the 3 `.lean` modules, `CheckV9.lean`, `verify_v9.py`, `certificate_v9.json`, `lean.txt`, `verify.sh`). `README.md` and `REVIEW.md` are tracked outside `INPUTS.sha256`, matching Rev 8.

## Engineering & Formalization Notes
1. **`HankelMoments.lean`** emits 3 harmless `Try this: ring_nf` info hints while exiting `0` under `-DwarningAsError=true`.
2. **`HankelCountermodel.lean`** extracts `hankel_main_truncation` as a `private theorem` so `general_hankel_double_summation` elaborates cleanly within Lean's default 200k heartbeat limit (zero `set_option maxHeartbeats`).
3. **`S_B` vs `S_∞` regularity:** The finite cubic B-spline satisfies the exact moments and continuous Hankel limit unconditionally, while `S_B''` has finite knot jumps; therefore the `C²(ℝ)` double-partial-summation theorem is proved for the realized `ψ_∞` window (`SInf_C2_regularity` via Poisson summation on `v^r f_∞^{(r)}(v)` for `r = 0, 1, 2`).
4. **`verify.sh`:** Prepends `$HOME/.elan/bin` to `PATH` when present so non-interactive shells locate `lake`/`elan` before reading `LEAN_PATH`.
5. **Open problems preserved:** `V_μ(X) ≤ C_ε X^{1/2+ε}`, directed fluctuation correlation cancellation, `BwC(X)/X ≥ -C_ε X^{-1/2+ε}`, uniform Mertens power bounds, and `RiemannHypothesis` remain strictly **OPEN**.
6. **Preservation:** Rev 8 (`fe6e485`), Rev 4–7 (`059aa19`), and `main` (`92aa70f`) were not modified.
