# PTATG Unified Bridge, Littlewood–Perron & Perron Rectangle (`docs/ptatg-bridge/`)

**Human Research Authors:** Carmen Casu & Lino Philipp Casu  
**Scope:** Strictly within `B1–B14 × PTATG I–XXXVIII × A11-DIRECT` (no new PTATG version, no new proof obligation, zero `sorry`, zero custom axioms).  
**Toolchain:** Lean `4.35.0-rc4` (`-DwarningAsError=true`), `leanchecker`, `leanexport`, Dual-`nanoda_bin` (identical stdout across both binaries).

## Verified Modules in This Directory (`15` modules / `112` Dual-Nanoda theorems)

| Module / Suite | Theorems | Key Results | Export SHA-256 |
|---|---:|---|---|
| `PTATG` Unified A11 Bridge (`10` modules) | 36 | Arithmetic measures `a*m = δ₀ − δ_{ln 2}`, causal `k*g = h`, Mertens Stieltjes convolution, unconditional `σ=1`, parity gain `+1`, `1−2^{1−ρ} ≠ 0`, A11 Vaughan `Var=3` | `d9a633e5…899f` |
| `PTATGLiouvilleParityTensor.lean` | 19 | Exact `μ(d)μ(e)=μ(d)²μ(e)²λ(de)`, `p=2` triad `(1,−½,¼)`, tensor grouping `⊗_{p∈P}(1,−p⁻¹,p⁻²)`, lattice monotonicity `|S_X|≤L_Q≤L_P≤L₀` | `9da66883…d5c` |
| `PTATGCoupledPairAndPlateaus.lean` | 12 | `D₂(m) ≤ D₁(m)` dominance, exact `K_*` dead zone `[15/16, 6/5)` & plateaus `±1`, Mellin `I_top=L²`, isolated `L_D` LB, `S_X = S_PP + S_rest` | `5c0f5851…4bdb` |
| `PTATGKernelAndHybridBridge.lean` | 18 | Unconditional `|K_*(y)| ≤ (3/2)y`, `45/16 = 2.8125`, `#badSet ≤ H(2D − H_D)`, `3√C` / `6√C` remainders, **finite Abel `10K` (no `∑ μ(n)/n=0`)**, parameterized Class-F Hybrid bridge | `757cadf5…7c27` |
| `PTATGLittlewoodPerron.lean` | 13 | Mathlib `BorelCaratheodory` + `hadamard_three_circles` + `littlewood_inv_zeta_of_log_disk` (`r₀=1/2, r₁=3/2−a, r₂=3/2−a/2, r₃=3/2−a/4`), Perron near/far, `T=x⁴, η=δ/8` vertical/horizontal bounds | `e0382f1d…c68e` |
| `PTATGPerronAndZetaLog.lean` | 14 | Removable `invZetaCont 1 = 0` (`riemannZeta_residue_one`), explicit `log ζ` via `DifferentiableOn.isExactOn_ball`, `‖ζ(s)‖ ≤ 3(|t|+7/2)`, entire `perronRem` via `dslope`, Perron rectangle bounds, `48x²` near sum & `16.198x⁻²` | `8db0fddb…9c32` |

All 42 artifact checksums are pinned in [`PTATG_UNIFIED_SHA256SUMS`](PTATG_UNIFIED_SHA256SUMS). Zero `.pdf`, `.olean`, or `.export` binaries are committed.

## Three Clearly Separated RH Tracks

1. **Formal Hybrid RH Proof (external deps):** `HybridB4.hybrid_riemannHypothesis : RiemannHypothesis` ([`HybridAdapter18480.lean`](../rh-green-v11-b4/hybrid/HybridAdapter18480.lean), `grh-compact@72fead1`, Lean `v4.35.0`, `leanchecker`: `NOT RUN`). Live: [rh-proof-candidate.html](https://error-wtf.github.io/ssz-research-portal/rh-proof-candidate.html).
2. **Consolidated Hybrid → Littlewood–Perron → PTATG → A11-DIRECT Bridge (`Class F`, NOT independent):** transfers `HybridB4.hybrid_riemannZeta_ne_zero_of_half_lt_re` via the verified building blocks above; remaining final step to a zero-parameter `hybrid_ptatg_riemannHypothesis` is assembling the Cauchy rectangle shift + aligning `v4.35.0` with `v4.35.0-rc4`. Live: [rh-casu-casu.html#cc-kernel-hybrid-bridge](https://error-wtf.github.io/ssz-research-portal/rh-casu-casu.html#cc-kernel-hybrid-bridge).
3. **Independent Casu–Casu PTATG Programme (0 Hybrid imports):** **STRICTLY OPEN** — awaits `S_X ≤ C'_ε X^{-1/2+ε}` (`hprod`). Live: [rh-casu-casu.html](https://error-wtf.github.io/ssz-research-portal/rh-casu-casu.html).

## Portal Totals (Synced with `ssz-research-portal`)

`75` Lean `4.35.0-rc4` modules · `325` Dual-Nanoda-verified theorems (`A=122, B=132, C=32, D=8, E=16, F=15`).
