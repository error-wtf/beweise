# RH-Forschungsindex – Belege und offene Schritte

Lesbare Projektion des unveränderten [Forschungsgraphen](../quellen/riemann-forschung/PROOF_GRAPH.json). **Die interne RH-Route ist offen.** Die Statuslabel sind die des eingefrorenen Forschungsstands; diese Darstellung prüft Quellenzuordnung und Verweise, nicht die Vollständigkeit des mathematischen Beweises.

Eine vorhandene Axiomabfrage bestätigt, dass der benannte Satz im gepinnten Replay ausgegeben wurde; sie entlädt keine Voraussetzung aus dem Satztyp. [Historische Kontrollen](RH-KONTROLLEN.md) sind Originalprotokolle, keine neu ausgeführten Prüfungen.

101 Knoten; alle 111 Quell-/Belegangaben sind aufgelöst: 110 Archivverweise und 1 externe Literaturverweise (Mehrfachbezüge mitgezählt).

| Status im Originalgraphen | Zahl |
|---|---:|
| `ANALYTIC_DERIVATION` | 44 |
| `KERNEL_CHECKED` | 29 |
| `LITERATURE_CHECKED` | 1 |
| `OPEN` | 26 |
| `REFUTED_REPLAYED` | 1 |

## Offene Aussagen

| Knoten | Erforderliche Aussage |
|---|---|
| [RH](#rh) | Mathlib RiemannHypothesis without external RH apex |
| [B-TRACE](#b-trace) | D(α) ≠ 0 on the upper α half-strip |
| [RIGHT-NZ](#right-nz) | J(s) ≠ 0 for 1/2 < Re(s) < 1 |
| [H-LOCAL-FLOOR](#h-local-floor) | At each center s in the right critical half-strip, Re(J'/J) has some finite lower bound in a neighborhood, with zeros omitted |
| [LAGARIAS-SIGN](#lagarias-sign) | Re(J'/J) ≥ 0 away from zeros on the right half of the critical strip |
| [FORMAL-INTERVAL-CONSUMER](#formal-interval-consumer) | Formalize the complete-window exclusion with the actual Mellin pole identity (or reconstruct a sufficient consumer independently) |
| [GAMMA-BOUND](#gamma-bound) | For each 1/2<θ<1 establish the weighted positive-part bound for g(u)=P(exp u) along arbitrarily late log windows with the exact gamma weight, σ and constants from GAMMA-WINDOW |
| [C-BOUND](#c-bound) | For every 0<ε<1/2 find C_ε and unbounded Y such that P(x)≤C_ε x^(1/2+ε) for all x in [Y,Y^(3/2)], independently of external RH |
| [ALP-05](#alp-05) | External reconstruction: source nonzero pairings/minors and denominator losses at the needed scales |
| [MOMENT-ALL](#moment-all) | All-order moments and a Xi-specific structural condition capable of excluding zeros |
| [SPECTRAL](#spectral) | Unconditional positive operator structure with exact identification of all ξ zeros |
| [LAGUERRE-ONE-SIDED](#laguerre-one-sided) | Find C,A≥0 such that a_k≥−C(k+1)^A for every k (or the upper analogue), independently of RH |
| [LAGUERRE-SUBEXP](#laguerre-subexp) | Prove one signed part of a_k has limsup kth root at most 1; still no independent producer |
| [LAGUERRE-TOEPLITZ-PSD](#laguerre-toeplitz-psd) | All genuine T_N are PSD from an independent arithmetic construction, not a numerically certified finite prefix or RH-based Herglotz measure |
| [RH-FREQUENCY-SELECTIVE-SPECTRAL-STABILITY](#rh-frequency-selective-spectral-stability) | Extend the genuine Mellin–Laguerre track: exact spectral decomposition, frequency-aligned local pole diagnostics and independent arithmetic bound |
| [LAGUERRE-BOX-BUDGET](#laguerre-box-budget) | Prove a polynomially weighted Laplace L² budget for one fixed causal Laguerre box difference of the genuine von-Mangoldt primitive |
| [FREQ-PRODUCER](#freq-producer) | Independently prove \|d_k(τ)−Q_k(τ)\|≤C log(2+\|τ\|) uniformly over k≥1 and real τ, or prove a sufficient genuine one-sided subexponential bound |
| [RH-FACTORIAL-KERNEL-INVERSE-STABILITY](#rh-factorial-kernel-inverse-stability) | Separate fractional-part and factorial-kernel track for RH; no external Theta-Lift premise |
| [FACTORIAL-PRODUCER](#factorial-producer) | Independently prove limsup \|d_k\|^(1/k)≤1 for the genuine factorial coefficient inverse, or dimension-free weighted inverse norm bounds for every fixed 0<r<1 |
| [DYADIC-ENERGY-BUDGET](#dyadic-energy-budget) | Prove E_j ≤ Cε 2^(εj) at every dyadic scale for each ε>0 without RH assumptions |
| [HANKEL-CHEBYSHEV-HIGH-REMAINDER](#hankel-chebyshev-high-remainder) | Independently bound the signed Chebyshev window after small-denominator excision, including the coupled nonoscillating terms |
| [LOW-FREQUENCY-PRODUCER](#low-frequency-producer) | Prove the genuine combined low-frequency and Möbius-mean dyadic energy budget |
| [MOEBIUS-COARSE-LEVEL-BUDGET](#moebius-coarse-level-budget) | Bound the genuine weighted Möbius block-center squares at every dyadic scale by a subpower of the scale |
| [PRIME-COMPENSATOR-BUDGET](#prime-compensator-budget) | Prove subpower dyadic L² norm for the full signed normalized prime discrepancy R/log in PP-01 without presupposing estimates for S |
| [MOEBIUS-HAAR-COARSE-BUDGET](#moebius-haar-coarse-budget) | Provide a uniform-in-level subpower upper bound on the signed coarse Haar quadratic sums of genuine Möbius tents |
| [MOEBIUS-HAAR-BRIDGE-BUDGET](#moebius-haar-bridge-budget) | Prove a subpower bound for the normalized asymmetric Möbius tent, equivalently the exact signed combination of D(X,X) and D(2X,X); separate subpower bounds for each also suffice |

## Alle Knoten

### RH

Status aus der Quelle: `OPEN`.

Mathlib RiemannHypothesis without external RH apex

- Alternativer Zielpfad: [B-TRACE](#b-trace) + [TRACE-IFF](#trace-iff).
- Alternativer Zielpfad: [RIGHT-NZ](#right-nz) + [RIGHT-TO-RH](#right-to-rh).
- Alternativer Zielpfad: [LAGUERRE-COEFFICIENTS](#laguerre-coefficients) + [LAGUERRE-PRINGSHEIM](#laguerre-pringsheim) + [LAGUERRE-ONE-SIDED](#laguerre-one-sided) + [LAGUERRE-RADIUS-CONSUMER](#laguerre-radius-consumer).
- Alternativer Zielpfad: [LAGUERRE-COEFFICIENTS](#laguerre-coefficients) + [LAGUERRE-PRINGSHEIM](#laguerre-pringsheim) + [LAGUERRE-SUBEXP](#laguerre-subexp) + [LAGUERRE-RADIUS-CONSUMER](#laguerre-radius-consumer).
- Alternativer Zielpfad: [LAGUERRE-COEFFICIENTS](#laguerre-coefficients) + [LAGUERRE-TOEPLITZ-CONSUMER](#laguerre-toeplitz-consumer) + [LAGUERRE-TOEPLITZ-PSD](#laguerre-toeplitz-psd) + [LAGUERRE-RADIUS-CONSUMER](#laguerre-radius-consumer).
- Alternativer Zielpfad: [FREQ-PRIME-COEFFICIENTS](#freq-prime-coefficients) + [FREQ-PRINGSHEIM](#freq-pringsheim) + [FREQ-RADIUS-CONSUMER](#freq-radius-consumer) + [FREQ-PRODUCER](#freq-producer).
- Alternativer Zielpfad: [FACTORIAL-LAPLACE](#factorial-laplace) + [FACTORIAL-LAGUERRE](#factorial-laguerre) + [FACTORIAL-FORMAL-INVERSE](#factorial-formal-inverse) + [FACTORIAL-INVERSE-CONSUMER](#factorial-inverse-consumer) + [FACTORIAL-PRODUCER](#factorial-producer).
- Alternativer Zielpfad: [DYADIC-ENERGY-CONSUMER](#dyadic-energy-consumer) + [DYADIC-ENERGY-BUDGET](#dyadic-energy-budget).

### TRACE-IFF

Status aus der Quelle: `KERNEL_CHECKED`.

RiemannHypothesis iff no D zero in 0 < Im α < 1/2

- Quelltext: [beweise/track_D_work/runs/C/TraceCriterion.lean](../eigen/riemann/replay/src/TraceCriterion.lean).
- Alternativer Zielpfad: [XI-SEAM](#xi-seam).
- Deklaration `VolterraComparison.rh_iff_upper_jump_ne_zero`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/TraceCriterion.log).

### XI-SEAM

Status aus der Quelle: `KERNEL_CHECKED`.

D(α) is xiFourier α and equals ξ(1/2+iα)/2 with the actual kernel normalization

- Quelltext: [beweise/track_D_work/runs/C/RHXiSeam.lean](../eigen/riemann/replay/src/RHXiSeam.lean).
- Deklaration `RHXiSeam.origin_jump`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/RHXiSeam.log).
- Deklaration `RiemannXiKernel.xi_fourier_kernel`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/RiemannXiKernel.log).
- Deklaration `JumpTransfer.J_eq`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/JumpTransport.log).

### B-TRACE

Status aus der Quelle: `OPEN`.

D(α) ≠ 0 on the upper α half-strip

- `equivalent_to`: RH
- `obstruction`: No proved phase or relative bound on the unbounded strip; no absolute floor.

### RIGHT-TO-RH

Status aus der Quelle: `KERNEL_CHECKED`.

Right-half exclusion for the whole critical half-strip implies RH through exact seam and reflection

- Quelltext: [LEAN/ConditionalConsumer.lean](../eigen/riemann/replay/src/ConditionalConsumer.lean).
- Deklaration `RHResearch.rhOfRightLocalFloor`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/ConditionalConsumer.log).
- Deklaration `RHResearch.rightLocalFloorOfRH`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/ConditionalConsumer.log).
- `scope_note`: Right nonvanishing gives the local floor by continuity; the consumer uses reflection. No claim that this is a standalone unconditional RH theorem.

### RIGHT-NZ

Status aus der Quelle: `OPEN`.

J(s) ≠ 0 for 1/2 < Re(s) < 1

- Alternativer Zielpfad: [POLE-EXCLUSION](#pole-exclusion) + [H-LOCAL-FLOOR](#h-local-floor).
- Alternativer Zielpfad: [INTERVAL-CRITERION](#interval-criterion) + [C-BOUND](#c-bound).
- Alternativer Zielpfad: [GAMMA-WINDOW](#gamma-window) + [GAMMA-BOUND](#gamma-bound) + [MELLIN-IDENTITY](#mellin-identity).
- `equivalent_to`: RH

### JUMP-LOG

Status aus der Quelle: `KERNEL_CHECKED`.

J'/J equals the archimedean terms minus the von-Mangoldt Dirichlet series, with J ≠ 0 and summability for Re(s)>1

- Quelltext: [beweise/Master-V1.L18crv8C/JumpLog.lean](../eigen/riemann/replay/src/JumpLog.lean).
- Deklaration `JumpLog.expanded`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/JumpLog.log).

### MELLIN-RAMP

Status aus der Quelle: `KERNEL_CHECKED`.

Single ramp Mellin integral equals n^(-s)/(s(s−1)) for n≥1, Re(s)>1

- Quelltext: [LEAN/MellinRamp.lean](../eigen/riemann/replay/src/MellinRamp.lean).
- Deklaration `RHResearch.mellinRamp`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/MellinRamp.log).

### MELLIN-PRIME

Status aus der Quelle: `KERNEL_CHECKED`.

Mellin transform of smoothed prime sum on Re(s)>1, with absolute sum/integral exchange and explicit nonzero J denominator

- Quelltext: [LEAN/MellinPrime.lean](../eigen/riemann/replay/src/MellinPrime.lean).
- Alternativer Zielpfad: [JUMP-LOG](#jump-log) + [MELLIN-RAMP](#mellin-ramp).
- Deklaration `RHResearch.primeMellin_eq_jumpLog`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/MellinPrime.log).
- Deklaration `RHResearch.weightedRamp_summable`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/MellinPrime.log).

### MELLIN-FULL-EULER

Status aus der Quelle: `KERNEL_CHECKED`.

Absolutely convergent Mellin transform of full corrected P on Re(s)>1, both elementary correction integrals, JumpLog substitution and nonzero J

- Quelltext: [LEAN/MellinFull.lean](../eigen/riemann/replay/src/MellinFull.lean).
- Alternativer Zielpfad: [MELLIN-PRIME](#mellin-prime).
- Deklaration `RHResearch.mellinLinear`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/MellinFull.log).
- Deklaration `RHResearch.mellinLogLinear`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/MellinFull.log).
- Deklaration `RHResearch.correctedMellin`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/MellinFull.log).

### MELLIN-IDENTITY

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Absolutely convergent Mellin transform of full P(x) on Re(s)>1 plus meromorphic pole transfer

- Quelltext: [ARITHMETIC/MELLIN_BRIDGE.md](../quellen/riemann-forschung/ARITHMETIC/MELLIN_BRIDGE.md).
- Quellenknoten: [MELLIN-FULL-EULER](#mellin-full-euler).
- `formal_missing`: meromorphic pole transfer

### POLE-EXCLUSION

Status aus der Quelle: `KERNEL_CHECKED`.

A positive-residue logarithmic pole inside a half-plane is incompatible with a locally bounded-below real part off the zeros

- Quelltext: [LEAN/LogPole.lean](../eigen/riemann/replay/src/LogPole.lean).
- Deklaration `RHResearch.nonzeroOfLocalLogDerivFloor`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/LogPole.log).

### H-LOCAL-FLOOR

Status aus der Quelle: `OPEN`.

At each center s in the right critical half-strip, Re(J'/J) has some finite lower bound in a neighborhood, with zeros omitted

- Deklaration `RHResearch.rightLocalFloor_iff_RH`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/ConditionalConsumer.log).
- `equivalent_to`: RH
- `obstruction`: No independent bound near possible poles. In the zero-free case continuity gives it, so it is not itself a new arithmetical input.

### LAGARIAS-SIGN

Status aus der Quelle: `OPEN`.

Re(J'/J) ≥ 0 away from zeros on the right half of the critical strip

- Quelltext: [Lagarias, Acta Arith. 89 (1999), (1.4)–(1.5)](https://matwbn.icm.edu.pl/ksiazki/aa/aa89/aa8932.pdf) (externe Literatur).
- `equivalent_to`: RH
- `obstruction`: Implies H-LOCAL-FLOOR with bound zero; the reverse direction to the sign uses the classical product, not the local pole lemma.

### INTERVAL-CRITERION

Status aus der Quelle: `LITERATURE_CHECKED`.

Appropriate one-sided P(x) bounds throughout arbitrarily high complete power windows imply right-half exclusion

- Quelltext: [ARITHMETIC/MELLIN_BRIDGE.md](../quellen/riemann-forschung/ARITHMETIC/MELLIN_BRIDGE.md).
- Formale Alternative: [MELLIN-IDENTITY](#mellin-identity) + [FORMAL-INTERVAL-CONSUMER](#formal-interval-consumer).

### FORMAL-INTERVAL-CONSUMER

Status aus der Quelle: `OPEN`.

Formalize the complete-window exclusion with the actual Mellin pole identity (or reconstruct a sufficient consumer independently)


### GAMMA-WINDOW

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Weighted positive-part bound on fixed-ratio log windows excludes meromorphic poles to the right of θ, with hypotheses on real poles and global growth

- Quelltext: [MATHEMATICAL_METHODS/GAMMA_WINDOW.md](../quellen/riemann-forschung/MATHEMATICAL_METHODS/GAMMA_WINDOW.md).

### GAMMA-BOUND

Status aus der Quelle: `OPEN`.

For each 1/2<θ<1 establish the weighted positive-part bound for g(u)=P(exp u) along arbitrarily late log windows with the exact gamma weight, σ and constants from GAMMA-WINDOW

- `equivalent_to`: RH
- `equivalence_note`: Forward by GAMMA-WINDOW and symmetry; reverse since RH gives the stronger pointwise bound, compare C-BOUND.
- `obstruction`: Weighted averaging does not produce arithmetic cancellation. Need direct producer for positive part, rather than signed average.

### C-BOUND

Status aus der Quelle: `OPEN`.

For every 0<ε<1/2 find C_ε and unbounded Y such that P(x)≤C_ε x^(1/2+ε) for all x in [Y,Y^(3/2)], independently of external RH

- `equivalent_to`: RH
- `equivalence_note`: Forward: II.1 and symmetry. Reverse: explicit formula I.4 and absolute convergence of the zero sum on RH.
- `obstruction`: Main arithmetic input; (M) of V2 derived only conditionally in explanatory text. Minimizing x/m+m is not a bound.

### ALP-05

Status aus der Quelle: `OPEN`.

External reconstruction: source nonzero pairings/minors and denominator losses at the needed scales

- Quelltext: [EXTERNAL_RECONSTRUCTIONS/ALP05.md](../quellen/riemann-forschung/EXTERNAL_RECONSTRUCTIONS/ALP05.md).
- `scope_note`: Number-field and local lattice interfaces traced, but no concrete H12-admissible instance with the same basis for rank and local loss; not sufficient for C-BOUND by itself.

### ALP-DETERMINANT-IDEAL

Status aus der Quelle: `ANALYTIC_DERIVATION`.

In fixed number-field lattices the maximal determinantal ideal records local saturation lengths, with fractional scaling d^(−r); no global optimal coordinate minor need exist

- Quelltext: [EXTERNAL_RECONSTRUCTIONS/ALP05.md](../quellen/riemann-forschung/EXTERNAL_RECONSTRUCTIONS/ALP05.md).
- Berichteter Beleg: [CHECKPOINTS/ALP_LAGUERRE/structure-controls-final.log](../evidence/rh-historische-kontrollen/CHECKPOINTS/ALP_LAGUERRE/structure-controls-final.log).
- `scope_note`: Generic algebra; not an identification with the source etaJ or uniform loss over H12.

### ALP-FRAME-RANK

Status aus der Quelle: `ANALYTIC_DERIVATION`.

PSD frame trace and Hilbert-Schmidt defect bound give a conditional rank bound and existence of a nonzero minor independently of valuations

- Quelltext: [EXTERNAL_RECONSTRUCTIONS/ALP05.md](../quellen/riemann-forschung/EXTERNAL_RECONSTRUCTIONS/ALP05.md).
- Berichteter Beleg: [CHECKPOINTS/ALP_LAGUERRE/structure-controls-final.log](../evidence/rh-historische-kontrollen/CHECKPOINTS/ALP_LAGUERRE/structure-controls-final.log).
- `scope_note`: Actual frame estimates and comparison in the chosen lattice are required.

### MOMENT-ALL

Status aus der Quelle: `OPEN`.

All-order moments and a Xi-specific structural condition capable of excluding zeros

- Quelltext: [beweise/track_D_work/runs/C/JumpMoment.lean](../eigen/riemann/replay/src/JumpMoment.lean).
- `counterexamples`: GAUSS; XI-SHIFT

### SPECTRAL

Status aus der Quelle: `OPEN`.

Unconditional positive operator structure with exact identification of all ξ zeros

- `counterexamples`: XI-SHIFT

### NO-FLOOR

Status aus der Quelle: `KERNEL_CHECKED`.

For each fixed b the unnormalized D(u+ib) tends to zero; no positive eventual absolute floor

- Quelltext: [beweise/Master-V1.L18crv8C/JumpDecay.lean](../eigen/riemann/replay/src/JumpDecay.lean).
- Deklaration `JumpDecay.noFloor`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/JumpDecay.log).

### GREEN-SCALAR

Status aus der Quelle: `REFUTED_REPLAYED`.

Historical scalar Green separation on the whole target domain

- Quelltext: [beweise/RH_Green_Routenentscheid_v3.bWQqVRk2/BEFUND.md](../evidence/green-separation-20261125/BEFUND.md).
- Berichteter Beleg: [INDEPENDENT_AUDITS/green-arb-rerun.log](../evidence/green-separation-20261125/green-arb-rerun-20261202.log).

### GAUSS

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Positive even entire rapidly decaying strictly log-concave Gaussian mixture with off-real Fourier–Laplace zero inside the upper half-strip

- Quelltext: [COUNTEREXAMPLE_REGISTRY/SHIFTED_KERNELS.md](../quellen/riemann-forschung/COUNTEREXAMPLE_REGISTRY/SHIFTED_KERNELS.md).
- Berichteter Beleg: [INDEPENDENT_AUDITS/controls.log](../evidence/rh-historische-kontrollen/INDEPENDENT_AUDITS/controls.log).

### XI-SHIFT

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Positive shifts retain symmetry, fast decay, order 1, nonvanishing and positive log derivative in the Euler domain but add zeros in the critical strip

- Quelltext: [COUNTEREXAMPLE_REGISTRY/SHIFTED_KERNELS.md](../quellen/riemann-forschung/COUNTEREXAMPLE_REGISTRY/SHIFTED_KERNELS.md).
- Berichteter Beleg: [INDEPENDENT_AUDITS/controls.log](../evidence/rh-historische-kontrollen/INDEPENDENT_AUDITS/controls.log).

### LAGUERRE-MOBIUS

Status aus der Quelle: `KERNEL_CHECKED`.

Inverse Cayley maps, critical disk and Euler subdisk (center 1/3 and radius 2/3)

- Quelltext: [LEAN/LaguerrePringsheimBridge.lean](../eigen/riemann/replay/src/LaguerrePringsheimBridge.lean).
- Deklaration `RHResearch.LaguerrePringsheim.toS_inRight_iff`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/LaguerrePringsheimBridge.log).
- Deklaration `RHResearch.LaguerrePringsheim.toS_inEuler_iff`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/LaguerrePringsheimBridge.log).
- Deklaration `RHResearch.LaguerrePringsheim.toS_toW`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/LaguerrePringsheimBridge.log).
- Deklaration `RHResearch.LaguerrePringsheim.toW_toS`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/LaguerrePringsheimBridge.log).

### LAGUERRE-COEFFICIENTS

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Exact prime and corrected Mellin Laguerre coefficients on an Euler-domain germ, convolution, removable real pole and M-to-H disk transport

- Quelltext: [ARITHMETIC/LAGUERRE_PRINGSHEIM.md](../quellen/riemann-forschung/ARITHMETIC/LAGUERRE_PRINGSHEIM.md).
- Quellenknoten: [LAGUERRE-MOBIUS](#laguerre-mobius), [JUMP-LOG](#jump-log), [MELLIN-IDENTITY](#mellin-identity).
- `formal_missing`: Cauchy/Fubini coefficient exchange and Mellin-to-H transport

### LAGUERRE-RECENTER

Status aus der Quelle: `KERNEL_CHECKED`.

Uniform nonnegative finite binomial recenter budgets imply summability at the enlarged positive radius; hypotheses are explicit

- Quelltext: [LEAN/LaguerrePringsheimBridge.lean](../eigen/riemann/replay/src/LaguerrePringsheimBridge.lean).
- Deklaration `RHResearch.LaguerrePringsheim.summable_of_recenter_budget`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/LaguerrePringsheimBridge.log).

### LAGUERRE-PRINGSHEIM

Status aus der Quelle: `ANALYTIC_DERIVATION`.

A compatible holomorphic continuation along the positive ray to 1 plus either one-sided subexponential coefficient bound forces Taylor radius at least 1

- Quelltext: [ARITHMETIC/LAGUERRE_PRINGSHEIM.md](../quellen/riemann-forschung/ARITHMETIC/LAGUERRE_PRINGSHEIM.md).
- `formal_missing`: analytic recenter bounds, positive-part compensation and radius contradiction

### LAGUERRE-RADIUS-CONSUMER

Status aus der Quelle: `KERNEL_CHECKED`.

An analytic extension of the genuine H-germ to the disk, or Taylor radius at least 1, implies RH through the Volterra/PoleLog seam

- Quelltext: [LEAN/LaguerrePringsheimBridge.lean](../eigen/riemann/replay/src/LaguerrePringsheimBridge.lean).
- Deklaration `RHResearch.LaguerrePringsheim.rhOfDiskExtension`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/LaguerrePringsheimBridge.log).
- Deklaration `RHResearch.LaguerrePringsheim.rhOfTaylorRadius`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/LaguerrePringsheimBridge.log).
- `scope_note`: No theorem discharging the radius/extension premise.

### LAGUERRE-ONE-SIDED

Status aus der Quelle: `OPEN`.

Find C,A≥0 such that a_k≥−C(k+1)^A for every k (or the upper analogue), independently of RH

- Quelltext: [ARITHMETIC/LAGUERRE_PRINGSHEIM.md](../quellen/riemann-forschung/ARITHMETIC/LAGUERRE_PRINGSHEIM.md).
- `equivalent_to`: RH
- `obstruction`: Fixed-cutoff prime sums retain the fake Euler pole. Need genuine signed cancellation; case-by-case congruence or rank does not bound it.
- `counterexamples`: GAUSS; XI-SHIFT

### LAGUERRE-SUBEXP

Status aus der Quelle: `OPEN`.

Prove one signed part of a_k has limsup kth root at most 1; still no independent producer

- Quelltext: [ARITHMETIC/LAGUERRE_PRINGSHEIM.md](../quellen/riemann-forschung/ARITHMETIC/LAGUERRE_PRINGSHEIM.md).
- Alternativer Zielpfad: [LAGUERRE-BOX-TRANSFER](#laguerre-box-transfer) + [LAGUERRE-BOX-BUDGET](#laguerre-box-budget).
- `equivalent_to`: RH

### LAGUERRE-TOEPLITZ-CONSUMER

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Herglotz and Lagarias give global equivalence; all 0,k principal minors alone imply disk extension

- Quelltext: [ARITHMETIC/LAGUERRE_PRINGSHEIM.md](../quellen/riemann-forschung/ARITHMETIC/LAGUERRE_PRINGSHEIM.md).

### LAGUERRE-TOEPLITZ-PSD

Status aus der Quelle: `OPEN`.

All genuine T_N are PSD from an independent arithmetic construction, not a numerically certified finite prefix or RH-based Herglotz measure

- Quelltext: [ARITHMETIC/LAGUERRE_PRINGSHEIM.md](../quellen/riemann-forschung/ARITHMETIC/LAGUERRE_PRINGSHEIM.md).
- `equivalent_to`: RH

### LAGUERRE-BOUNDED-HEIGHT

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Unconditionally |a_k|+|c_k|≤C_*(100/97)^k from the genuine centered-grid finite-height exclusion; strict local separation of GAUSS and both XI-SHIFT variants, not subexponential

- Quelltext: [ARITHMETIC/LAGUERRE_PRINGSHEIM.md](../quellen/riemann-forschung/ARITHMETIC/LAGUERRE_PRINGSHEIM.md).
- Berichteter Beleg: [CHECKPOINTS/LAGUERRE_PRINGSHEIM/controls.log](../evidence/rh-historische-kontrollen/CHECKPOINTS/LAGUERRE_PRINGSHEIM/controls.log).
- `scope_note`: Not a premise for either global producer.

### RH-FREQUENCY-SELECTIVE-SPECTRAL-STABILITY

Status aus der Quelle: `OPEN`.

Extend the genuine Mellin–Laguerre track: exact spectral decomposition, frequency-aligned local pole diagnostics and independent arithmetic bound

- Quelltext: [ARITHMETIC/FREQUENCY_SELECTIVE_SPECTRAL_STABILITY.md](../quellen/riemann-forschung/ARITHMETIC/FREQUENCY_SELECTIVE_SPECTRAL_STABILITY.md).
- `obstruction`: Arithmetic FREQ-PRODUCER is not proved.

### FREQ-MELLIN-SPECTRUM

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Ordinary Laguerre difference, absolute smoothed Mellin spectral decomposition, O(k^-3) elementary remainder, and exclusion of a_k→0 and ℓ²

- Quelltext: [ARITHMETIC/FREQUENCY_SELECTIVE_SPECTRAL_STABILITY.md](../quellen/riemann-forschung/ARITHMETIC/FREQUENCY_SELECTIVE_SPECTRAL_STABILITY.md).
- Quellenknoten: [MELLIN-IDENTITY](#mellin-identity), [LAGUERRE-COEFFICIENTS](#laguerre-coefficients).
- `formal_missing`: normal-convergence and Mellin-uniqueness steps; mean-square and remainder bound

### FREQ-MELLIN-ALGEBRA

Status aus der Quelle: `KERNEL_CHECKED`.

Exact individual pole subtraction at 0 and 1 and ordinary Laguerre difference coefficientwise for every order

- Quelltext: [LEAN/FrequencySelective.lean](../eigen/riemann/replay/src/FrequencySelective.lean).
- Deklaration `RHResearch.FrequencySelective.mellinPoleInterpolation`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FrequencySelective.log).
- Deklaration `RHResearch.FrequencySelective.laguerreDifference`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FrequencySelective.log).

### FREQ-MODE-GEOMETRY

Status aus der Quelle: `KERNEL_CHECKED`.

Exact squared mode norm, strict/equal trichotomy, detuning, aligned coordinate and modulus

- Quelltext: [LEAN/FrequencySelective.lean](../eigen/riemann/replay/src/FrequencySelective.lean).
- Deklaration `RHResearch.FrequencySelective.mode_normSq`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FrequencySelective.log).
- Deklaration `RHResearch.FrequencySelective.mode_trichotomy`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FrequencySelective.log).
- Deklaration `RHResearch.FrequencySelective.mode_detuning`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FrequencySelective.log).
- Deklaration `RHResearch.FrequencySelective.aligned_w`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FrequencySelective.log).
- Deklaration `RHResearch.FrequencySelective.aligned_mode_norm`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FrequencySelective.log).

### FREQ-RADIUS-CONSUMER

Status aus der Quelle: `KERNEL_CHECKED`.

For each fixed τ, an actual disk extension or radius ≥1 of the genuine shifted Taylor germ implies RH; no cancellation via the shifted product

- Quelltext: [LEAN/FrequencySelective.lean](../eigen/riemann/replay/src/FrequencySelective.lean).
- Deklaration `RHResearch.FrequencySelective.shiftedH_eq_logDeriv`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FrequencySelective.log).
- Deklaration `RHResearch.FrequencySelective.rhOfShiftedDiskExtension`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FrequencySelective.log).
- Deklaration `RHResearch.FrequencySelective.rhOfShiftedTaylorRadius`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FrequencySelective.log).
- `scope_note`: Radius is an unmet premise.

### FREQ-PRIME-COEFFICIENTS

Status aus der Quelle: `ANALYTIC_DERIVATION`.

The real coefficients of the shifted genuine log derivative satisfy the exact cosine-twisted prime identity at the Euler-domain germ

- Quelltext: [ARITHMETIC/FREQUENCY_SELECTIVE_SPECTRAL_STABILITY.md](../quellen/riemann-forschung/ARITHMETIC/FREQUENCY_SELECTIVE_SPECTRAL_STABILITY.md).
- Quellenknoten: [JUMP-LOG](#jump-log), [LAGUERRE-COEFFICIENTS](#laguerre-coefficients).
- `formal_missing`: real series coefficients and normal Cauchy/Fubini extraction

### FREQ-PRINGSHEIM

Status aus der Quelle: `ANALYTIC_DERIVATION`.

One-sided subexponential control at a fixed τ supplies a unit disk Taylor extension because the positive ray stays in the Euler domain

- Quelltext: [ARITHMETIC/FREQUENCY_SELECTIVE_SPECTRAL_STABILITY.md](../quellen/riemann-forschung/ARITHMETIC/FREQUENCY_SELECTIVE_SPECTRAL_STABILITY.md).
- `formal_missing`: positive-part compensation and full analytic Pringsheim

### FREQ-XI-SHIFT-HIGH

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Exact X1 family at arbitrary height shows aligned per-mode gain independent of height and preserves known Euler half-plane nonvanishing, not JumpLog.expanded

- Quelltext: [ARITHMETIC/FREQUENCY_SELECTIVE_SPECTRAL_STABILITY.md](../quellen/riemann-forschung/ARITHMETIC/FREQUENCY_SELECTIVE_SPECTRAL_STABILITY.md).
- Berichteter Beleg: [CHECKPOINTS/FREQUENCY_SELECTIVE/numerics.json](../evidence/rh-historische-kontrollen/CHECKPOINTS/FREQUENCY_SELECTIVE/numerics.json).

### FREQ-PRODUCER-PARTIAL

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Compensated PNT split gives C(1+|τ|)3^k exp(−b sqrt k); a distinct Laguerre sampling argument proves polynomial infinite-time square mean but no local mean transfer

- Quelltext: [ARITHMETIC/FREQUENCY_SELECTIVE_SPECTRAL_STABILITY.md](../quellen/riemann-forschung/ARITHMETIC/FREQUENCY_SELECTIVE_SPECTRAL_STABILITY.md).
- `scope_note`: Neither estimate satisfies FREQ-PRODUCER; no graph edge discharging it.

### FREQ-LOCAL-RECOVERY

Status aus der Quelle: `ANALYTIC_DERIVATION`.

A fixed local L² window controls a point value with O(k+1) cost and exponentially small additive error; exact compensated signed two-frequency bilinear form

- Quelltext: [ARITHMETIC/FREQUENCY_SELECTIVE_SPECTRAL_STABILITY.md](../quellen/riemann-forschung/ARITHMETIC/FREQUENCY_SELECTIVE_SPECTRAL_STABILITY.md).
- Berichteter Beleg: [CHECKPOINTS/FREQUENCY_SELECTIVE/symbolic-attempt01.log](../evidence/rh-historische-kontrollen/CHECKPOINTS/FREQUENCY_SELECTIVE/symbolic-attempt01.log).
- `scope_note`: The needed local mean estimate remains open; the long-time mean is not its premise.

### LAGUERRE-BOX-TRANSFER

Status aus der Quelle: `ANALYTIC_DERIVATION`.

A fixed causal signed box average of x^(−1/2)P(x) in log x has an exact von-Mangoldt formula; a polynomial damped L² budget yields polynomial Laguerre coefficients by a zero-free multiplier

- Quelltext: [ARITHMETIC/LAGUERRE_SIGNED_AVERAGES_AND_EXTERIOR.md](../quellen/riemann-forschung/ARITHMETIC/LAGUERRE_SIGNED_AVERAGES_AND_EXTERIOR.md).
- Berichteter Beleg: [CHECKPOINTS/ALP_LAGUERRE/structure-controls-final.log](../evidence/rh-historische-kontrollen/CHECKPOINTS/ALP_LAGUERRE/structure-controls-final.log).
- Quellenknoten: [MELLIN-FULL-EULER](#mellin-full-euler), [LAGUERRE-COEFFICIENTS](#laguerre-coefficients).
- `scope_note`: No box budget through the critical damping limit has been proved.

### LAGUERRE-BOX-PNT-PARTIAL

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Exact signed Chebyshev-error weights for the causal box, with an unconditional damped L² bound only for δ≥1 by classical PNT bounds

- Quelltext: [ARITHMETIC/LAGUERRE_SIGNED_AVERAGES_AND_EXTERIOR.md](../quellen/riemann-forschung/ARITHMETIC/LAGUERRE_SIGNED_AVERAGES_AND_EXTERIOR.md).
- Berichteter Beleg: [CHECKPOINTS/ALP_LAGUERRE/structure-controls-final.log](../evidence/rh-historische-kontrollen/CHECKPOINTS/ALP_LAGUERRE/structure-controls-final.log).
- `scope_note`: Does not discharge LAGUERRE-BOX-BUDGET at δ↓0.

### LAGUERRE-BOX-BUDGET

Status aus der Quelle: `OPEN`.

Prove a polynomially weighted Laplace L² budget for one fixed causal Laguerre box difference of the genuine von-Mangoldt primitive

- Quelltext: [ARITHMETIC/LAGUERRE_SIGNED_AVERAGES_AND_EXTERIOR.md](../quellen/riemann-forschung/ARITHMETIC/LAGUERRE_SIGNED_AVERAGES_AND_EXTERIOR.md).
- `equivalent_to`: RH
- `obstruction`: No producer of the required signed cancellation; a signed Gamma window bound is not this budget.

### LAGUERRE-EXTERIOR-MODES

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Cauchy–Binet gives a Hankel exterior detector whose dominant term is nonzero and grows at R_*^r even when r distinct outer modes tie and individual coefficients cancel

- Quelltext: [ARITHMETIC/LAGUERRE_SIGNED_AVERAGES_AND_EXTERIOR.md](../quellen/riemann-forschung/ARITHMETIC/LAGUERRE_SIGNED_AVERAGES_AND_EXTERIOR.md).
- Berichteter Beleg: [CHECKPOINTS/ALP_LAGUERRE/structure-controls-final.log](../evidence/rh-historische-kontrollen/CHECKPOINTS/ALP_LAGUERRE/structure-controls-final.log).
- Quellenknoten: [FREQ-MELLIN-SPECTRUM](#freq-mellin-spectrum), [FREQ-MODE-GEOMETRY](#freq-mode-geometry).
- `scope_note`: Detects hypothesized poles; no new arithmetic bound. The factorization uses transpose, not adjoint.
- `counterexamples`: GAUSS; XI-SHIFT

### HANKEL-CHEBYSHEV-LOCALIZATION

Status aus der Quelle: `ANALYTIC_DERIVATION`.

The unshifted Mellin entries and their Hankel minors have a signed Chebyshev integral representation; under the outer-mode hypothesis the nonzero leading determinant term survives restriction to 2k log R < u ≤ A k²

- Quelltext: [ARITHMETIC/HANKEL_CHEBYSHEV_LOCALIZATION.md](../quellen/riemann-forschung/ARITHMETIC/HANKEL_CHEBYSHEV_LOCALIZATION.md).
- Berichteter Beleg: [CHECKPOINTS/hankel-chebyshev-controls-expanded.log](../evidence/rh-historische-kontrollen/CHECKPOINTS/hankel-chebyshev-controls-expanded.log).
- Quellenknoten: [LAGUERRE-EXTERIOR-MODES](#laguerre-exterior-modes), [LAGUERRE-BOX-PNT-PARTIAL](#laguerre-box-pnt-partial).
- `scope_note`: Analytic localization, not a closed upper-window estimate or an Alpöge lattice realization. The artificial rank and growth controls are not claims about the true Chebyshev error.

### FREQ-PRODUCER

Status aus der Quelle: `OPEN`.

Independently prove |d_k(τ)−Q_k(τ)|≤C log(2+|τ|) uniformly over k≥1 and real τ, or prove a sufficient genuine one-sided subexponential bound

- Quelltext: [ARITHMETIC/FREQUENCY_SELECTIVE_SPECTRAL_STABILITY.md](../quellen/riemann-forschung/ARITHMETIC/FREQUENCY_SELECTIVE_SPECTRAL_STABILITY.md).
- `equivalent_to`: RH
- `obstruction`: No individually sufficient cancellation in the signed bilinear terms, no scale-uniform recovery from τ-averages or valid (M) transfer.

### RH-FACTORIAL-KERNEL-INVERSE-STABILITY

Status aus der Quelle: `OPEN`.

Separate fractional-part and factorial-kernel track for RH; no external Theta-Lift premise

- Quelltext: [ARITHMETIC/FACTORIAL_KERNEL_INVERSE_STABILITY.md](../quellen/riemann-forschung/ARITHMETIC/FACTORIAL_KERNEL_INVERSE_STABILITY.md).
- `obstruction`: FACTORIAL-PRODUCER remains open.

### FACTORIAL-ARITHMETIC

Status aus der Quelle: `KERNEL_CHECKED`.

Finite ramp sum and von-Mangoldt divisor representation, unit jumps and strict positive 1+t/2 majorant of the genuine factorial kernel

- Quelltext: [LEAN/FactorialKernel.lean](../eigen/riemann/replay/src/FactorialKernel.lean).
- Deklaration `RHResearch.FactorialKernel.cell_eq_sum`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FactorialKernel.log).
- Deklaration `RHResearch.FactorialKernel.log_factorial_eq_vonMangoldt`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FactorialKernel.log).
- Deklaration `RHResearch.FactorialKernel.cell_jump`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FactorialKernel.log).
- Deklaration `RHResearch.FactorialKernel.baseline`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FactorialKernel.log).
- Deklaration `RHResearch.FactorialKernel.kernel_bounds`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FactorialKernel.log).

### FACTORIAL-ENERGY-CORE

Status aus der Quelle: `KERNEL_CHECKED`.

Exact real majorant tail integral, weighted kernel integral bound, and generic real Hilbert basis Parseval

- Quelltext: [LEAN/FactorialEnergy.lean](../eigen/riemann/replay/src/FactorialEnergy.lean).
- Deklaration `RHResearch.FactorialKernel.majorant_integral`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FactorialEnergy.log).
- Deklaration `RHResearch.FactorialKernel.kernel_weighted_tail`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FactorialEnergy.log).
- Deklaration `RHResearch.FactorialKernel.hilbertBasis_parseval`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FactorialEnergy.log).
- `scope_note`: Does not construct the concrete Laguerre basis.

### FACTORIAL-FORMAL-INVERSE

Status aus der Quelle: `KERNEL_CHECKED`.

Formal power-series reciprocal product and all-order antidiagonal coefficient recursion

- Quelltext: [LEAN/FactorialEnergy.lean](../eigen/riemann/replay/src/FactorialEnergy.lean).
- Deklaration `RHResearch.FactorialKernel.formal_inverse`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FactorialEnergy.log).
- Deklaration `RHResearch.FactorialKernel.formal_inverse_coeff`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FactorialEnergy.log).

### FACTORIAL-LAPLACE

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Fractional-part and locally finite ramp derivations of the same regularized zeta Laplace transform on Re(s)>0

- Quelltext: [ARITHMETIC/FACTORIAL_KERNEL_INVERSE_STABILITY.md](../quellen/riemann-forschung/ARITHMETIC/FACTORIAL_KERNEL_INVERSE_STABILITY.md).
- Quellenknoten: [FACTORIAL-ARITHMETIC](#factorial-arithmetic).
- `formal_missing`: fractional-part integral and exchange; Laplace holomorphic continuation

### FACTORIAL-LAGUERRE

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Exact ordinary-Laguerre coefficients, Parseval and unconditional simultaneous cutoff bounds

- Quelltext: [ARITHMETIC/FACTORIAL_KERNEL_INVERSE_STABILITY.md](../quellen/riemann-forschung/ARITHMETIC/FACTORIAL_KERNEL_INVERSE_STABILITY.md).
- Quellenknoten: [FACTORIAL-LAPLACE](#factorial-laplace), [LAGUERRE-MOBIUS](#laguerre-mobius), [FACTORIAL-ENERGY-CORE](#factorial-energy-core).
- `formal_missing`: concrete complete orthonormal Laguerre basis; coefficient identification and cutoff transport

### FACTORIAL-RECIPROCAL-ANALYTIC-GATE

Status aus der Quelle: `KERNEL_CHECKED`.

Regularized zeta normalization with filled pole, exact Xi product, analytic G, and RH iff G has an analytic reciprocal on the open unit disk

- Quelltext: [LEAN/FactorialReciprocal.lean](../eigen/riemann/replay/src/FactorialReciprocal.lean).
- Deklaration `RHResearch.FactorialKernel.regularized_one`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FactorialReciprocal.log).
- Deklaration `RHResearch.FactorialKernel.regularized_eq`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FactorialReciprocal.log).
- Deklaration `RHResearch.FactorialKernel.regularized_analytic`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FactorialReciprocal.log).
- Deklaration `RHResearch.FactorialKernel.regularized_zero_iff`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FactorialReciprocal.log).
- Deklaration `RHResearch.FactorialKernel.xi_product`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FactorialReciprocal.log).
- Deklaration `RHResearch.FactorialKernel.diskFunction_analytic`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FactorialReciprocal.log).
- Deklaration `RHResearch.FactorialKernel.rh_iff_disk_nonvanishing`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FactorialReciprocal.log).
- Deklaration `RHResearch.FactorialKernel.rh_iff_analytic_disk_reciprocal`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/FactorialReciprocal.log).
- `scope_note`: No theorem constructing the reciprocal without a premise and no formal identification with the source integrals.

### FACTORIAL-INVERSE-CONSUMER

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Pole-regular Xi log-derivative bridge and implication from subexponential growth of true reciprocal coefficients to RH; reverse likewise analytic

- Quelltext: [ARITHMETIC/FACTORIAL_KERNEL_INVERSE_STABILITY.md](../quellen/riemann-forschung/ARITHMETIC/FACTORIAL_KERNEL_INVERSE_STABILITY.md).
- Quellenknoten: [FACTORIAL-LAPLACE](#factorial-laplace), [FACTORIAL-LAGUERRE](#factorial-laguerre), [FACTORIAL-RECIPROCAL-ANALYTIC-GATE](#factorial-reciprocal-analytic-gate), [LAGUERRE-RADIUS-CONSUMER](#laguerre-radius-consumer), [JUMP-LOG](#jump-log), [MELLIN-PRIME](#mellin-prime).
- `formal_missing`: convergent reciprocal coefficient transport and explicit digamma derivative formula

### FACTORIAL-WEIGHTED-CERTIFICATE

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Weighted polynomial inverse and unconditional tail inequality certify genuine G nonvanishing on the closed disk of radius 0.99 via Acb coefficient intervals

- Quelltext: [ARITHMETIC/FACTORIAL_KERNEL_INVERSE_STABILITY.md](../quellen/riemann-forschung/ARITHMETIC/FACTORIAL_KERNEL_INVERSE_STABILITY.md).
- Berichteter Beleg: [CHECKPOINTS/FACTORIAL_KERNEL/arb-disk-attempt02.log](../evidence/rh-historische-kontrollen/CHECKPOINTS/FACTORIAL_KERNEL/arb-disk-attempt02.log).
- `scope_note`: Analytic inequality plus interval arithmetic; no kernel-checked certificate, no all-radii claim.

### FACTORIAL-LOCAL-FALSIFIER

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Small smooth fixed-cell perturbations retain positivity, majorant, jump neighborhoods, exact tail and any fixed Laguerre prefix while injecting an off-line zero

- Quelltext: [ARITHMETIC/FACTORIAL_KERNEL_INVERSE_STABILITY.md](../quellen/riemann-forschung/ARITHMETIC/FACTORIAL_KERNEL_INVERSE_STABILITY.md).
- Berichteter Beleg: [CHECKPOINTS/FACTORIAL_KERNEL/controls-final.log](../evidence/rh-historische-kontrollen/CHECKPOINTS/FACTORIAL_KERNEL/controls-final.log).
- `scope_note`: The perturbations do not preserve exact cell slopes or the multiplicative identities. Log only demonstrates the non-prefix perturbation numerically, not the general theorem.

### FACTORIAL-PRODUCER

Status aus der Quelle: `OPEN`.

Independently prove limsup |d_k|^(1/k)≤1 for the genuine factorial coefficient inverse, or dimension-free weighted inverse norm bounds for every fixed 0<r<1

- Quelltext: [ARITHMETIC/FACTORIAL_KERNEL_INVERSE_STABILITY.md](../quellen/riemann-forschung/ARITHMETIC/FACTORIAL_KERNEL_INVERSE_STABILITY.md).
- `equivalent_to`: RH
- `obstruction`: Exact signed dilation/cell correlations are not controlled. Stirling, H² norm and fixed-radius certificates cannot provide the uniform-in-order bounds on every radius.
- `counterexamples`: GAUSS; XI-SHIFT; FACTORIAL-LOCAL-FALSIFIER

### FACTORIAL-MOBIUS-LEAN-CORE

Status aus der Quelle: `KERNEL_CHECKED`.

Open-cell derivatives of the genuine f and h; difference of adjacent h branches; elementary convolution integral and regrouped divisor-sum collapse

- Quelltext: [LEAN/LocalArithmetic.lean](../eigen/riemann/replay/src/LocalArithmetic.lean).
- Deklaration `RHResearch.LocalArithmetic.cell_slopes`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/LocalArithmetic.log).
- Deklaration `RHResearch.LocalArithmetic.h_cell_jump`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/LocalArithmetic.log).
- Deklaration `RHResearch.LocalArithmetic.elementary_convolution`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/LocalArithmetic.log).
- Deklaration `RHResearch.LocalArithmetic.collapsed_finite_convolution`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/LocalArithmetic.log).

### FACTORIAL-MOBIUS-SHIFTED-INTEGRALS

Status aus der Quelle: `KERNEL_CHECKED`.

Exact shifted pair integral, zero contribution at the product cutoff, and evaluation of the divisor-indexed sum of shifted integrals

- Quelltext: [LEAN/LocalVolterra.lean](../eigen/riemann/replay/src/LocalVolterra.lean).
- Quellenknoten: [FACTORIAL-MOBIUS-LEAN-CORE](#factorial-mobius-lean-core).
- Deklaration `RHResearch.LocalVolterra.shifted_pair`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/LocalVolterra.log).
- Deklaration `RHResearch.LocalVolterra.shifted_pair_boundary`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/LocalVolterra.log).
- Deklaration `RHResearch.LocalVolterra.grouped_shifted_integrals`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/LocalVolterra.log).
- `scope_note`: Does not identify the original causal convolution with the finite divisor-indexed sum.

### FACTORIAL-MOBIUS-CAUSAL-VOLTERRA

Status aus der Quelle: `KERNEL_CHECKED`.

For all real t >= 0 the original causal factorial–Möbius convolution equals t, by integrable shifted supports, finite expansion and exact product regrouping

- Quelltext: [LEAN/CausalVolterra.lean](../eigen/riemann/replay/src/CausalVolterra.lean).
- Quellenknoten: [FACTORIAL-MOBIUS-SHIFTED-INTEGRALS](#factorial-mobius-shifted-integrals).
- Deklaration `RHResearch.CausalVolterra.pair_integrable`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/CausalVolterra.log).
- Deklaration `RHResearch.CausalVolterra.causal_pair`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/CausalVolterra.log).
- Deklaration `RHResearch.CausalVolterra.kernel_expansion`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/CausalVolterra.log).
- Deklaration `RHResearch.CausalVolterra.h_expansion`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/CausalVolterra.log).
- Deklaration `RHResearch.CausalVolterra.factorial_moebius_convolution`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/CausalVolterra.log).

### FACTORIAL-MOBIUS-DUALITY

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Concrete Volterra f*h=t and the inverse Laguerre germ with multiplier (3+w)^2/4

- Quelltext: [ARITHMETIC/LOCAL_ARITHMETIC_LARGE_SIEVE.md](../quellen/riemann-forschung/ARITHMETIC/LOCAL_ARITHMETIC_LARGE_SIEVE.md).
- Quellenknoten: [FACTORIAL-MOBIUS-CAUSAL-VOLTERRA](#factorial-mobius-causal-volterra), [FACTORIAL-LAPLACE](#factorial-laplace).
- `formal_missing`: Laguerre coefficient identification

### DYADIC-ENERGY-PAIRING

Status aus der Quelle: `KERNEL_CHECKED`.

L² Cauchy–Schwarz for the product integral

- Quelltext: [LEAN/LocalArithmetic.lean](../eigen/riemann/replay/src/LocalArithmetic.lean).
- Deklaration `RHResearch.LocalArithmetic.energy_pairing`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/LocalArithmetic.log).

### DYADIC-ENERGY-CONSUMER

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Subpower dyadic Möbius energy implies weighted L² integrability, analytic Laplace inverse on Re s>1/2, and RH

- Quelltext: [ARITHMETIC/LOCAL_ARITHMETIC_LARGE_SIEVE.md](../quellen/riemann-forschung/ARITHMETIC/LOCAL_ARITHMETIC_LARGE_SIEVE.md).
- Quellenknoten: [DYADIC-ENERGY-PAIRING](#dyadic-energy-pairing), [FACTORIAL-MOBIUS-DUALITY](#factorial-mobius-duality).
- `formal_missing`: weighted dyadic summation; change of variables and Laplace holomorphy

### DYADIC-ENERGY-BUDGET

Status aus der Quelle: `OPEN`.

Prove E_j ≤ Cε 2^(εj) at every dyadic scale for each ε>0 without RH assumptions

- Quelltext: [ARITHMETIC/LOCAL_ARITHMETIC_LARGE_SIEVE.md](../quellen/riemann-forschung/ARITHMETIC/LOCAL_ARITHMETIC_LARGE_SIEVE.md).
- Alternativer Zielpfad: [MOEBIUS-HIGHER-POWER-DELAYED](#moebius-higher-power-delayed) + [PRIME-COMPENSATOR-BUDGET](#prime-compensator-budget).
- Alternativer Zielpfad: [MOEBIUS-HAAR-CONSUMER](#moebius-haar-consumer) + [MOEBIUS-HAAR-COARSE-BUDGET](#moebius-haar-coarse-budget) + [MOEBIUS-HAAR-BRIDGE-BUDGET](#moebius-haar-bridge-budget).
- `equivalent_to`: RH
- `obstruction`: Combined signed terms are open in the prime-compensator route and in both the Haar coarse levels and the adjacent-shell bridge.

### LOCAL-ARITHMETIC-LARGE-SIEVE

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Centered denominator block has weighted energy O(N/X+N^3/X^2); generic bounded coefficients force the N^3 term for N^2/X large

- Quelltext: [ARITHMETIC/LOCAL_ARITHMETIC_LARGE_SIEVE.md](../quellen/riemann-forschung/ARITHMETIC/LOCAL_ARITHMETIC_LARGE_SIEVE.md).
- Berichteter Beleg: [CHECKPOINTS/local-arithmetic-exact-controls-verified.log](../evidence/rh-historische-kontrollen/CHECKPOINTS/local-arithmetic-exact-controls-verified.log).
- `scope_note`: Not the full dyadic energy; no global periodic-to-local bound assumed; full proof is not formalized.

### LOCAL-HIGH-QUOTIENT-HYPERBOLA

Status aus der Quelle: `KERNEL_CHECKED`.

Exact strict quotient-cell endpoints and finite signed high-floor reindexing at integer x

- Quelltext: [LEAN/LocalHyperbola.lean](../eigen/riemann/replay/src/LocalHyperbola.lean).
- Deklaration `RHResearch.LocalArithmetic.quotient_cell`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/LocalHyperbola.log).
- Deklaration `RHResearch.LocalArithmetic.high_floor_hyperbola`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/LocalHyperbola.log).
- `scope_note`: Identity only, no bound on signed cancellation.

### HANKEL-SMALL-DENOMINATOR-EXCISION

Status aus der Quelle: `ANALYTIC_DERIVATION`.

A genuine signed Chebyshev decomposition gives O((k+1)^4) per window entry for the centered small-denominator oscillations and their O(1/y) remainders

- Quelltext: [ARITHMETIC/LOCAL_ARITHMETIC_LARGE_SIEVE.md](../quellen/riemann-forschung/ARITHMETIC/LOCAL_ARITHMETIC_LARGE_SIEVE.md).
- Quellenknoten: [HANKEL-CHEBYSHEV-LOCALIZATION](#hankel-chebyshev-localization), [LOCAL-ARITHMETIC-LARGE-SIEVE](#local-arithmetic-large-sieve).
- `scope_note`: Under the existing hypothetical outer-mode premise only, subtracting this contribution preserves its leading determinant term.

### HANKEL-CHEBYSHEV-HIGH-REMAINDER

Status aus der Quelle: `OPEN`.

Independently bound the signed Chebyshev window after small-denominator excision, including the coupled nonoscillating terms

- Quelltext: [ARITHMETIC/LOCAL_ARITHMETIC_LARGE_SIEVE.md](../quellen/riemann-forschung/ARITHMETIC/LOCAL_ARITHMETIC_LARGE_SIEVE.md).
- `obstruction`: No usable bound on the actual signed high and main-term entries or minors. No transfer to ALP-05, FREQ-PRODUCER or LAGUERRE-BOX-BUDGET.

### FREQUENCY-FINITE-BLOCK-CORE

Status aus der Quelle: `KERNEL_CHECKED`.

Finite nonnegative envelope of squared block values and real prefix-block Cauchy-Schwarz

- Quelltext: [LEAN/ArithmeticFrequencyCore.lean](../eigen/riemann/replay/src/ArithmeticFrequencyCore.lean).
- Deklaration `RHResearch.ArithmeticFrequency.levelEnvelope`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/ArithmeticFrequencyCore.log).
- Deklaration `RHResearch.ArithmeticFrequency.prefixBlockBound`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/ArithmeticFrequencyCore.log).
- `scope_note`: Neither complex Fourier series nor moving-cutoff integral is itself kernel-checked.

### ARITHMETIC-FREQUENCY-GROUPING

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Exact reduced rational coefficients including squarefree, coprime Möbius factorization

- Quelltext: [ARITHMETIC/ARITHMETIC_FREQUENCY_LOCALIZATION.md](../quellen/riemann-forschung/ARITHMETIC/ARITHMETIC_FREQUENCY_LOCALIZATION.md).
- Quellenknoten: [LOCAL-ARITHMETIC-LARGE-SIEVE](#local-arithmetic-large-sieve).

### HIGH-FREQUENCY-BUDGET

Status aus der Quelle: `ANALYTIC_DERIVATION`.

High coefficient mass O(B^-1 log^3(2N)) and the corresponding fixed-prefix Gaussian local sieve for all denominators

- Quelltext: [ARITHMETIC/ARITHMETIC_FREQUENCY_LOCALIZATION.md](../quellen/riemann-forschung/ARITHMETIC/ARITHMETIC_FREQUENCY_LOCALIZATION.md).
- Quellenknoten: [ARITHMETIC-FREQUENCY-GROUPING](#arithmetic-frequency-grouping), [LOCAL-ARITHMETIC-LARGE-SIEVE](#local-arithmetic-large-sieve).

### MOVING-CUTOFF-MAXIMAL

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Dyadic level unsigned envelopes give weighted O(B^-1 log^5(2X)) for the maximum over every prefix up to floor(2X)

- Quelltext: [ARITHMETIC/ARITHMETIC_FREQUENCY_LOCALIZATION.md](../quellen/riemann-forschung/ARITHMETIC/ARITHMETIC_FREQUENCY_LOCALIZATION.md).
- Berichteter Beleg: [CHECKPOINTS/p0-frequency-controls.log](../evidence/rh-historische-kontrollen/CHECKPOINTS/p0-frequency-controls.log).
- Quellenknoten: [HIGH-FREQUENCY-BUDGET](#high-frequency-budget), [FREQUENCY-FINITE-BLOCK-CORE](#frequency-finite-block-core).

### LOW-FREQUENCY-PRODUCER

Status aus der Quelle: `OPEN`.

Prove the genuine combined low-frequency and Möbius-mean dyadic energy budget

- Quelltext: [ARITHMETIC/ARITHMETIC_FREQUENCY_LOCALIZATION.md](../quellen/riemann-forschung/ARITHMETIC/ARITHMETIC_FREQUENCY_LOCALIZATION.md).
- `obstruction`: Bounded signed weights with exactly zero cumulative mean still produce order-X low-frequency energy; genuine arithmetic cancellation has not been proved.

### HANKEL-FREQUENCY-TRANSFER

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Inverse-log cutoff removes the true centered all-denominator high-frequency contribution from integrated Laguerre window entries at O((k+1)^10) cost

- Quelltext: [ARITHMETIC/ARITHMETIC_FREQUENCY_LOCALIZATION.md](../quellen/riemann-forschung/ARITHMETIC/ARITHMETIC_FREQUENCY_LOCALIZATION.md).
- Quellenknoten: [MOVING-CUTOFF-MAXIMAL](#moving-cutoff-maximal), [HANKEL-CHEBYSHEV-LOCALIZATION](#hankel-chebyshev-localization).
- `scope_note`: Preserves a hypothetical dominant mode; doesn't bound the low, smooth, or factorial remainder. The square-root-log cutoff alone does not give a subexponential-in-k excision by this bound.

### MOEBIUS-BLOCK-ALGEBRA

Status aus der Quelle: `KERNEL_CHECKED`.

Exact real finite-block mean projection and ordered-pair identity with both orientations

- Quelltext: [LEAN/MoebiusBlockEnergy.lean](../eigen/riemann/replay/src/MoebiusBlockEnergy.lean).
- Deklaration `RHResearch.MoebiusBlockEnergy.centered`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/MoebiusBlockEnergy.log).
- Deklaration `RHResearch.MoebiusBlockEnergy.orderedPairs`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/MoebiusBlockEnergy.log).
- `scope_note`: Does not formalize divisor arithmetic, the smoothing bridge or the asymptotic squarefree estimate.

### MOEBIUS-BLOCK-PROJECTION

Status aus der Quelle: `ANALYTIC_DERIVATION`.

For blocks of length at most floor(sqrt X), replacing the normalized tent-low Möbius quantity by the exact block levels costs bounded L2 norm; the discarded prefix variance is <1/12

- Quelltext: [ARITHMETIC/MOEBIUS_BLOCK_ENERGY.md](../quellen/riemann-forschung/ARITHMETIC/MOEBIUS_BLOCK_ENERGY.md).
- Quellenknoten: [MOEBIUS-BLOCK-ALGEBRA](#moebius-block-algebra).
- `scope_note`: Not the old sharp Fourier projection or the signed Hankel remainder; does not bound the coarse levels.

### MOEBIUS-SQUAREFREE-FLUCTUATION

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Weighted discrete increment bound and true squarefree support imply limsup discarded energy at block length floor(sqrt X) ≤1/(12 zeta(2))

- Quelltext: [ARITHMETIC/MOEBIUS_SQUAREFREE_FLUCTUATION.md](../quellen/riemann-forschung/ARITHMETIC/MOEBIUS_SQUAREFREE_FLUCTUATION.md).
- Quellenknoten: [MOEBIUS-BLOCK-ALGEBRA](#moebius-block-algebra).
- `scope_note`: Fix prime set before taking the scale limit; no sign-cancellation estimate or upper bound for block levels.

### MOEBIUS-FINITE-PRIME-DEPLETION

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Deleting any fixed finite list of primes preserves the dyadic Möbius energy criterion via an invertible dilation product; its generic inverse constant is sharp and not uniform in the list

- Quelltext: [ARITHMETIC/MOEBIUS_PRIME_DEPLETION.md](../quellen/riemann-forschung/ARITHMETIC/MOEBIUS_PRIME_DEPLETION.md).
- `scope_note`: Sharpness for arbitrary functions in the dyadic norm, not for the actual Möbius vector.

### MOEBIUS-COARSE-LEVEL-BUDGET

Status aus der Quelle: `OPEN`.

Bound the genuine weighted Möbius block-center squares at every dyadic scale by a subpower of the scale

- Quelltext: [ARITHMETIC/MOEBIUS_BLOCK_ENERGY.md](../quellen/riemann-forschung/ARITHMETIC/MOEBIUS_BLOCK_ENERGY.md).
- Quellenknoten: [MOEBIUS-BLOCK-PROJECTION](#moebius-block-projection), [DYADIC-ENERGY-CONSUMER](#dyadic-energy-consumer).
- `equivalent_to`: RH
- `obstruction`: Bounded within-block fluctuation supplies no absolute coarse-level control. A new signed arithmetic cancellation mechanism is necessary.

### MOEBIUS-LOG-RENEWAL-CORE

Status aus der Quelle: `KERNEL_CHECKED`.

The actual pointwise logarithmic Möbius weight is minus the von Mangoldt–Möbius Dirichlet convolution; affine pole-distance inequality for the doubled argument

- Quelltext: [LEAN/PrimePowerRenewal.lean](../eigen/riemann/replay/src/PrimePowerRenewal.lean).
- Deklaration `RHResearch.PrimePowerRenewal.log_moebius_eq_neg_mangoldt_mul`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/PrimePowerRenewal.log).
- Deklaration `RHResearch.PrimePowerRenewal.doubling_pole_distance`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/PrimePowerRenewal.log).
- `scope_note`: Not the integrated renewal, the norm inequality, or analytic continuation.

### MOEBIUS-HIGHER-POWER-DELAYED

Status aus der Quelle: `ANALYTIC_DERIVATION`.

In the exact logarithmic renewal for S the k≥2 prime-power term has delayed L² operator bound 1/2+O(1/log X) at exponent zero and O_t(1/log X) at exponent t>0

- Quelltext: [ARITHMETIC/PRIME_POWER_PRODUCER_EXCISION.md](../quellen/riemann-forschung/ARITHMETIC/PRIME_POWER_PRODUCER_EXCISION.md).
- Berichteter Beleg: [CHECKPOINTS/prime-producer-controls.OBZPoSlQ/renewal.log](../evidence/rh-historische-kontrollen/CHECKPOINTS/prime-producer-controls.OBZPoSlQ/renewal.log).
- Quellenknoten: [MOEBIUS-LOG-RENEWAL-CORE](#moebius-log-renewal-core).
- `scope_note`: Only the sector k≥2 and implication from a genuinely bounded signed compensator; no bound for that compensator.

### PRIME-COMPENSATOR-BLOCK-EXCISION

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Replacing weighted Möbius values by their static block means at local length max(1,floor(m/ceil(sqrt X))) changes the signed normalized prime compensator by O(1) in shell L², including the last partial block

- Quelltext: [ARITHMETIC/PRIME_POWER_PRODUCER_EXCISION.md](../quellen/riemann-forschung/ARITHMETIC/PRIME_POWER_PRODUCER_EXCISION.md).
- Berichteter Beleg: [CHECKPOINTS/prime-adaptive-block.xFp7lJUN/renewal-adaptive.log](../evidence/rh-historische-kontrollen/CHECKPOINTS/prime-adaptive-block.xFp7lJUN/renewal-adaptive.log).
- Quellenknoten: [MOEBIUS-LOG-RENEWAL-CORE](#moebius-log-renewal-core).
- `scope_note`: Not a magnitude bound for the kept block means; not the sharp Fourier projection.

### PRIME-COMPENSATOR-BUDGET

Status aus der Quelle: `OPEN`.

Prove subpower dyadic L² norm for the full signed normalized prime discrepancy R/log in PP-01 without presupposing estimates for S

- Quelltext: [ARITHMETIC/PRIME_POWER_PRODUCER_EXCISION.md](../quellen/riemann-forschung/ARITHMETIC/PRIME_POWER_PRODUCER_EXCISION.md).
- Quellenknoten: [PRIME-COMPENSATOR-BLOCK-EXCISION](#prime-compensator-block-excision).
- `obstruction`: For the fixed sqrt-X hyperbola split the continuous cross term has both signs on certified finite dyadic shells; no uniform joint signed bound for the kept block means.

### LAGUERRE-HIGHER-POWER-EXCISION

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Higher prime powers contribute O(log(2+|τ|)) to the shifted coefficients, O(1+window length) to Chebyshev entry perturbations, and O(√x) to the centered ramp

- Quelltext: [ARITHMETIC/PRIME_POWER_PRODUCER_EXCISION.md](../quellen/riemann-forschung/ARITHMETIC/PRIME_POWER_PRODUCER_EXCISION.md).
- Quellenknoten: [MOEBIUS-LOG-RENEWAL-CORE](#moebius-log-renewal-core), [FREQ-MELLIN-SPECTRUM](#freq-mellin-spectrum), [HANKEL-CHEBYSHEV-LOCALIZATION](#hankel-chebyshev-localization).
- `scope_note`: Shared excision only for FREQ-PRODUCER, HANKEL-CHEBYSHEV-HIGH-REMAINDER, LAGUERRE-BOX-BUDGET and C-BOUND; no identification of any remaining prime contribution across these tracks.

### MOEBIUS-HAAR-FINITE

Status aus der Quelle: `KERNEL_CHECKED`.

Normalized Haar tent identity with true Möbius weights, complete finite dyadic Parseval, exact adjacent unequal-shell bridge and finite telescoping, sign and uniqueness of the large-prime factor grouping

- Quelltext: [LEAN/MoebiusHaar.lean](../eigen/riemann/replay/src/MoebiusHaar.lean).
- Deklaration `RHResearch.MoebiusHaar.tent_identity`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/MoebiusHaar.log).
- Deklaration `RHResearch.MoebiusHaar.moebius_tent`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/MoebiusHaar.log).
- Deklaration `RHResearch.MoebiusHaar.parseval`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/MoebiusHaar.log).
- Deklaration `RHResearch.MoebiusHaar.adjacent_means`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/MoebiusHaar.log).
- Deklaration `RHResearch.MoebiusHaar.finite_telescope`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/MoebiusHaar.log).
- Deklaration `RHResearch.MoebiusHaar.large_prime_sign`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/MoebiusHaar.log).
- Deklaration `RHResearch.MoebiusHaar.unique_large_prime`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/MoebiusHaar.log).

### MOEBIUS-HAAR-DIAGONAL

Status aus der Quelle: `ANALYTIC_DERIVATION`.

All Haar details on a dyadic shell have a combined increment-square diagonal of less than 1/4; the inner signed off-diagonal terms are not removed by Haar orthogonality

- Quelltext: [ARITHMETIC/MOEBIUS_HAAR_MULTISCALE.md](../quellen/riemann-forschung/ARITHMETIC/MOEBIUS_HAAR_MULTISCALE.md).
- Quellenknoten: [MOEBIUS-HAAR-FINITE](#moebius-haar-finite).

### MOEBIUS-HAAR-LARGE-PRIME-SECTOR

Status aus der Quelle: `ANALYTIC_DERIVATION`.

For fixed power cutoff X^α (0<α<1/2), the signed small-cofactor sector on coarse windows has positive log^-2 main term, canceled at main order by its complement on windows h comparable to X

- Quelltext: [ARITHMETIC/MOEBIUS_HAAR_MULTISCALE.md](../quellen/riemann-forschung/ARITHMETIC/MOEBIUS_HAAR_MULTISCALE.md).
- Quellenknoten: [MOEBIUS-HAAR-FINITE](#moebius-haar-finite).
- `scope_note`: Unconditional using classical prime and Möbius error bounds; not a square-root error for the jointly compensated remainder.

### MOEBIUS-HAAR-CONSUMER

Status aus der Quelle: `ANALYTIC_DERIVATION`.

Uniform subpower individual level budgets on coarse scales plus two bridge tent bounds imply the shell budget via Parseval, fine squarefree excision and geometric telescoping at infinity

- Quelltext: [ARITHMETIC/MOEBIUS_HAAR_MULTISCALE.md](../quellen/riemann-forschung/ARITHMETIC/MOEBIUS_HAAR_MULTISCALE.md).
- Quellenknoten: [MOEBIUS-HAAR-FINITE](#moebius-haar-finite), [MOEBIUS-SQUAREFREE-FLUCTUATION](#moebius-squarefree-fluctuation).

### MOEBIUS-HAAR-COARSE-BUDGET

Status aus der Quelle: `OPEN`.

Provide a uniform-in-level subpower upper bound on the signed coarse Haar quadratic sums of genuine Möbius tents

- Quelltext: [ARITHMETIC/MOEBIUS_HAAR_MULTISCALE.md](../quellen/riemann-forschung/ARITHMETIC/MOEBIUS_HAAR_MULTISCALE.md).
- Quellenknoten: [MOEBIUS-HAAR-DIAGONAL](#moebius-haar-diagonal), [MOEBIUS-HAAR-LARGE-PRIME-SECTOR](#moebius-haar-large-prime-sector).
- `obstruction`: Signed cross-products of actual paired increments remain uncontrolled. Splitting the coarse sectors without shared compensation loses a large deterministic cancellation.

### MOEBIUS-HAAR-BRIDGE-BUDGET

Status aus der Quelle: `OPEN`.

Prove a subpower bound for the normalized asymmetric Möbius tent, equivalently the exact signed combination of D(X,X) and D(2X,X); separate subpower bounds for each also suffice

- Quelltext: [ARITHMETIC/MOEBIUS_HAAR_MULTISCALE.md](../quellen/riemann-forschung/ARITHMETIC/MOEBIUS_HAAR_MULTISCALE.md).
- Quellenknoten: [MOEBIUS-HAAR-FINITE](#moebius-haar-finite), [MOEBIUS-HAAR-LARGE-PRIME-SECTOR](#moebius-haar-large-prime-sector), [PRIME-COMPENSATOR-FINITE](#prime-compensator-finite).
- `obstruction`: The shifted overlapping bridge supports are not orthogonal. Landau convergence does not give the quantitative rate.

### PRIME-COMPENSATOR-FINITE

Status aus der Quelle: `KERNEL_CHECKED`.

Finite centered prime-Möbius regrouping, asymmetric bridge for actual Möbius weights, unit contrast normalization, causal shift contraction and finite norm absorption

- Quelltext: [LEAN/PrimeCompensator.lean](../eigen/riemann/replay/src/PrimeCompensator.lean).
- Deklaration `RHResearch.PrimeCompensator.centered_finite_convolution`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/PrimeCompensator.log).
- Deklaration `RHResearch.PrimeCompensator.moebius_asymmetric_bridge`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/PrimeCompensator.log).
- Deklaration `RHResearch.PrimeCompensator.contrast_normalization`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/PrimeCompensator.log).
- Deklaration `RHResearch.PrimeCompensator.causal_shift_sq`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/PrimeCompensator.log).
- Deklaration `RHResearch.PrimeCompensator.finite_operator_bound`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/PrimeCompensator.log).
- Deklaration `RHResearch.PrimeCompensator.finite_absorption`: [benannte Axiomabfrage im RH-Replay](../evidence/replay-rh/PrimeCompensator.log).
- `scope_note`: The actual infinite prime-weight norm and its analytic consumer are separate.

### PRIME-POWER-CRITICAL-SCHUR

Status aus der Quelle: `ANALYTIC_DERIVATION`.

At ε=0, K₀/t on causal tail [L,T] has norm at most 1/2+O(1/L) in L²(dt/t), uniformly in T; leading constant is optimal and unweighted critical strict contraction is not valid in general

- Quelltext: [ARITHMETIC/PRIME_COMPENSATOR_ABSORPTION.md](../quellen/riemann-forschung/ARITHMETIC/PRIME_COMPENSATOR_ABSORPTION.md).
- Quellenknoten: [MOEBIUS-HIGHER-POWER-DELAYED](#moebius-higher-power-delayed), [PRIME-COMPENSATOR-FINITE](#prime-compensator-finite).

### PRIME-COMPENSATOR-SQUARE-JUMP

Status aus der Quelle: `ANALYTIC_DERIVATION`.

All higher prime powers cumulate exactly the one-prime-square Möbius jump defect; its normalized shell jump energy has an unconditional constant limit with explicit O(log³(2X)/√X) error

- Quelltext: [ARITHMETIC/PRIME_COMPENSATOR_ABSORPTION.md](../quellen/riemann-forschung/ARITHMETIC/PRIME_COMPENSATOR_ABSORPTION.md).
- Quellenknoten: [MOEBIUS-LOG-RENEWAL-CORE](#moebius-log-renewal-core).
- `scope_note`: This controls the jump energy, not the signed low-frequency or prefix energy.

[Leseführung und Grenzen der Beweiswege](LESEWEGE.md) · [Maschinenlesbarer Index](../register/rh-forschungsindex.json) · [Prioritäten im Original](../quellen/riemann-forschung/PROOF_OBLIGATIONS.yaml)
