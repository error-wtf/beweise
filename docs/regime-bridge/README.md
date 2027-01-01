# B19 budget equivalence and SSZ radial calibration

Research programme of Carmen Casu and Lino Casu · AI-assisted derivation and formalization · 2027-01-01. Base revision of beweise at `ceb45cf4404e2c89d22c3dc9021b20b692928c65`. These are independent mathematical developments. No SSZ assumption enters the RH proof graph.

## B19 — what is now reduced to one estimate?

[The Lean module](B19BudgetBridge.lean) connects [the two-thirds sector](../casu-casu-energy-addendum/B19TwoThirdSectorClosure.lean) to [the conditional Mellin argument](../casu-casu-energy-addendum/B19NegativeElemTClosure.lean). Earlier the final transfer took an abstract family and two hypotheses. Here the family is fixed to the sum of the actual middle and high bands.

Let A be the integral of the negative part of elemT on $[Y,2Y]$, B the integral of the positive part of the **sum** of those bands over the same interval. The dyadic cutoff is $H=\lfloor\sqrt{15Y/4}\rfloor$.

* For $Y\ge4$, $H\ge\sqrt Y$, so the three-quarter split lies within the summation range. B19.19 gives $|A-B|\le K\sqrt Y(1+\log Y)^4$.
* For $1\le Y\le4$, the existing pointwise estimate gives $A\le4(1+\log(25/16))$. No estimate on B is needed here.
* For each positive ε the logarithmic factor costs at most $(1+4/\varepsilon)^4Y^\varepsilon$. Both directions of the budget comparison follow with constants independent of Y.

Thus `budget_iff` proves **MidHighBudget ↔ NegativeElemTBudget**. In particular `rh_of_mid_high` has only the explicit MidHighBudget hypothesis. A proof of either estimate using only the other would be circular. An upper bound for the signed integral alone would miss the positive part. B19.25, the B19.28 estimate, A11-DIRECT and unconditional RH remain open. No equivalence with RH is claimed.

The module additionally defines `MidBandBudget` and `HighBandBudget` and proves the one-way conditional refinement `midHighBudget_of_mid_and_high`: separate positive-part budgets for the two bands imply `MidHighBudget` with constant $C_1+C_2$. Both sub-budgets remain open, the theorem proves neither of them, and the converse is not claimed. This decomposes the open estimate; it does not prove B19.28 or RH.

### How A11 relates to this result

The [coprime reduction](../casu-casu-energy-addendum/A11CoprimeReduction.lean) still takes an upper estimate on coprimeCoreSum as input. If the pointwise A11 estimate were available, choose $0<\delta<\min(\varepsilon,1/2)$. On $[Y,2Y]$ one would have $(-\mathrm{elemT}(X))_+\le C_\delta Y^{-1/2+\delta}$ for $Y\ge1$. Integrating over length Y gives the negative budget and hence the middle-plus-high budget. This is a one-way comparison on paper. An integral bound by itself provides no uniform pointwise control. For example, a unit-height indicator on the union of intervals $[2^k,2^k+1]$ for integers $k\ge1$ has bounded integral on every dyadic window but fails any pointwise power decay. This example tests the inference only, not elemT.

## SSZ — scope of the calculation

[Read the derivation](SSZ.md) for the endpoint construction, explicit remainder, radial calibration, plateau comparison and compactness argument. [SSZTail](SSZTail.lean) certifies the two barrier signs and derivative algebra. [SSZCalibration](SSZCalibration.lean) certifies the polynomial energy gap and ODE identities. [SSZDeficit](SSZDeficit.lean) proves the optimal quartic coefficient within the power-core family and two scalar bounds **assuming** the comparison. The global analysis remains an unrefereed draft. The formal M1/T09 target is open.

## Replay and review

The run used Lean 4.35.0, prebuilt library caches at [these revisions](pins), [these binaries](binaries) and [47 source digests](sources.sha256). From a checkout run the following with the pinned binaries on PATH, specifying a new directory outside the checkout.

```sh
bash docs/regime-bridge/replay.sh /path/to/.lake/packages /path/to/new-output
```

The recorded local run compiled the same 43 project dependencies in parallel from byte-matched sources and checked four additional modules. The latest fresh serial replay checked 17 public theorems with both Nanoda binaries. The wrapper reproduces the dependency build in serial order. Each public theorem in the four new files is a named export target. Private helpers are exercised transitively. Nanoda checks the selected exports with hard errors on extra axioms. A [second binary](second.sh) rechecks the same exports and compares both exact target lists with the source. Run it from the output directory using bash and the absolute path to the second executable. See the [second log](second.log) and [dependency build](dependencies.log). The latter retains informational ring tactic suggestions, with trailing spaces removed. The local coordinator ran the tools. No external referee or full archive Lean replay is implied.

[RH log](rh.log) · [tail](ssz.log) · [calibration](cal.log) · [deficit](def.log) · [negative controls](control.log) · [review](REVIEW.md)
