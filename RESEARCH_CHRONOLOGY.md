# Scientific Chronology (as of December 28, 2026)

This chronology strictly separates:
1. **First documented appearance** (external date / repository creation),
2. **Mathematical elaboration**,
3. **Formalization in Lean 4** (with exact commit hash), and
4. **Publication**.

Historical files and commit histories remain unchanged. Wherever a date is supported only by secondary notes (and not by a locally available Git commit), this is explicitly marked.

## 1. Chronological Overview

| Date | Source / Commit | Category | Content & Evidentiary Boundary |
| --- | --- | --- | --- |
| `2025-10-10` | `error-wtf/Riemann-Zeta-Zero-Finding-Suite` *(per B6 audit note; external repo not cloned locally)* | First appearance | Creation of the suite (`prime_shift_kernel.py`, sieve architecture `sieve_from_zeros_psi_rigorous.py`). |
| `2026-08-06` | `quellen/riemann-suite/CITATION.cff` (`date-released: "2026-08-06"`) | Publication (archive holding) | `rh-candidate-v1` (*A Weyl–Volterra and Certified Lyapunov Approach to the Riemann Hypothesis*, Carmen Wrede & Lino Casu, Bingsi AI). |
| `2026-08-07` | `Riemann-Zeta-Zero-Finding-Suite@2ec72af` *(per B6 audit note)* | Elaboration | Documented `main` state of the suite. |
| `2026-11-20` | External: Levent Alpöge (`alpo.ge/remark.pdf`) | External reference | RH/GRH formalization (Claude). |
| `2026-11-24` | External: `openai/math` | External reference | Publication on Euclidean tensor geometry. |
| `2026-11-25` | External: Luke Sernau / Anthropic (`lsernau/grh-lean@72fead1`) | External reference | Readable and compact revisions (`grh` / `grh-compact`). |
| `2026-12-03` | `beweise@7b90f3a` | Publication / archive | Initial setup of `error-wtf/beweise` with provenance and replay documentation. |
| `2026-12-04` | `beweise@9226b77` – `fc0b435` | Formalization | Squarefree support, gcd decomposition, Vaughan identity, parity decomposition, Mellin synthesis. |
| `2026-12-12` | External: `openai/math` | External reference | Arithmetic tensor geometry & ERH (diagonal tensor `D_I(d)`). |
| `2026-12-14` | `beweise@87d69e4`, `cf0e4ba`, `3d9c923` | Formalization | `SignedNearFrequencyProducer`, `ChebyshevRamp`, `MoebiusMangoldt`, `VaughanKernelMellin`. |
| `2026-12-19` | `beweise@1d796a0` | Formalization | `forschung/riemann/ptatg/` (3 modules: `PrimeTorusTensor`, `MoebiusProducerReduction`, etc.) and SSZ phase model V25 (see 2026-12-19 addendum in `AUTHORS.md`). |
| `2026-12-19` | External: `openai/math` | External reference | BSD rank version. |
| `2026-12-21/22` | `beweise@6011c10` – `bda643b` | Formalization | `RH_A11`: `LandauLaplace`, `ElemMellinDirichlet`, `ZetaRealNonvanishing`, `A11DirectClosure`, `ElemFourierDecay`, `ElemFourierInversion`. |
| `2026-12-25` | External: `openai/math` | External reference | Additional preprints. |
| `2026-12-26` | `beweise@92aa70f` (`main`, unchanged) | Publication (`main`) | RH Revision 8 (`6+1` modules, `69` theorems, `leanchecker 6/6`). |
| `2026-12-26` | `beweise@ea3069c` (`research/rh-green-v9-cert-fix`) | Formalization & audit | V6–V9 incl. certificate repair (`489` public theorems). |
| `2026-12-26` | `beweise@2a26d12` (`research/rh-green-v11-b1-arithmetic-height`) | Formalization | B1: height calculus & rational lattice lemma (`89` theorems, `197` constants). |
| `2026-12-26` | `beweise@3ab2c82` (`research/rh-green-v11-b2-graph-lift`) | Formalization | B2: injective graph lifts & quadratic channels (`30` theorems, `78` constants). |
| `2026-12-27` | `beweise@8f83f55` (`research/rh-green-v11-b3-cm-frobenius`) | Formalization | B3: characteristic-`p` Frobenius & torus Fourier (`26` theorems, `99` constants). |
| `2026-12-27` | `beweise@4e9224b` (`research/rh-green-v11-b4-theta-jets`) | Formalization | B4: exact theta-jet coefficients (`20` theorems, `72` constants). |
| `2026-12-27` | `beweise@55e7c15` (`research/rh-green-v11-b4-theta-jets`) | Hybrid closure | `HybridB4.hybrid_riemannHypothesis : RiemannHypothesis` based on `grh-compact@72fead1` (Lean `v4.35.0`, `9,839` tasks, `207,729` constants, `BAD=0`). |
| `2026-12-27` | `beweise@dfd0129` (`research/rh-green-v11-b5-frob-packing`) | Formalization | B5: large-prime Frobenius packing (`37` theorems, `87` constants). |
| `2026-12-27` | `beweise@4b3642d` (`research/rh-green-v11-b6-complete-packing-carry`) | Formalization | B6: small-prime packing & 5-copy carry (`38` theorems, `116` constants). |
| `2026-12-27` | `beweise@143064a` (`research/rh-green-v11-b7-final-synthesis`) | Formalization | B7: synthesis audit, Mellin/pigeonhole/Fourier, `7E` counterexample (`16` theorems, `54` constants). |
| `2026-12-27` | `beweise@35a8cab` (`research/rh-green-v11-b8-katz-divisibility`) | Formalization | B8: direct Katz divisibility (`15` theorems, `69` constants). |
| `2026-12-27` | `beweise@8f34032` (`research/rh-green-v11-b9-lubin-tate-and-ptatg-window`) | Formalization | B9: Lubin–Tate Frobenius parameter & explicit PTATG B-spline window (`17` theorems, `67` constants). |
| `2026-12-27` | `beweise@53fd8b2` (`research/rh-green-v11-b10-quantitative-ptatg-provenance`) | Formalization & provenance | B10: quantitative prime tensor geometry (`15` theorems, `QuantitativePrimeTorus.lean`), screenshot gallery (Excerpts 1–3) & provenance documents (`792` cumulative theorems V6–V9 + B1–B10). |
| `2026-12-27` | `beweise@e224539`, `c0cec40`, `6c9ab1d` | Formalization & replay | Revision 11 B11–B13: deterministic Möbius decomposition (`17`), prime-factor sectors & signed moments (`22`), Vaughan localization (`19`) — together `58` additional Lean theorems (`850` cumulative V6–V9 + B1–B13), Nanoda replay documented. |
| `2026-12-27` | `beweise@097b3d6` | Archive | Indexing of `82` already-public SSZ and RH research PDFs (`1,514` pages, up through SSZ V31 / RH B13; no later private proof PDFs). |
| `2026-12-27` | `beweise@fb54f42` – `1b0bd14` | Formalization (SSZ) | SSZ V27–V36: metric comparison, vacuum-flux barrier, unstable light trajectory, conditional ISCO uniqueness, and mass family. |
| `2026-12-27` | `beweise@270dffc` | Provenance | Inclusion of the three PNG conversation retrospectives (`chatgpt-excerpt-04/05/06.png`) and separation of reported zeta/torus prior history from Lean formalization. |

## 2. Reported Prior History per ChatGPT Conversation Retrospective (Excerpts 4–6)

The [conversation retrospective (Excerpts 4–6)](docs/rh-green-v11-b10/PROVENANCE_GALLERY.md#conversation-retrospective) retrospectively documents the following earlier milestones prior to the December commits (detailed table and formulas in [OPENAI_MATH_COMPARISON.md](OPENAI_MATH_COMPARISON.md#2-combined-timestamp-overview-20252026)):

- **`2025-02-13`–`2025-05-26`:** Geometric interpretation of zeta zeros, *"Spiral Structure of the Riemann Zeta Function's Zeros"* (Carmen and Lino; reference to several months of prior work on `2025-02-14`), segmented Euler spirals (`2025-02-19`, quote: *"wenn man das auf die riemann zeta überträgt sind die nullpunkte mittelpunkte von euler"* *(English: "when you transfer that to the Riemann zeta, the zeros are midpoints of Euler [spirals]")*), angular evolution, inner/outer spirals.
- **`2025-10-14`:** Joint Riemann zeta project with prime sieve and zero computation.
- **`2026-03-06` & `2026-04-09`:** Discrete spiral motion on a 3D torus; connection of tensors, Levi-Civita structures, torus, and Klein bottle.
- **`2026-09-21`:** Euler and unit-circle geometry on 3D structures.
- **`2026-10-04`:** Prime phase torus, logarithmic prime frequencies, zeta phasors, `generate_prime_phase_torus_animation.py`, `n^{-s} = n^{-σ} e^{-it log n}`, `log n = ∑_p v_p(n) log p`, recurrence/pair correlation, phase coherence, alternating zeta/eta phasors — **`51` calendar days before `openai/math` on `2026-11-24` and `69` calendar days before the `2026-12-12` history entry (the screenshot uses the folder date, `2026-12-11`, a gap of 68 days)**.

## 3. Gap in Private Chat Logs & Evidence Protection

Earlier private ChatGPT conversation logs created before `2026-11-24` are **not** present in this repository as a timestamped raw export (`conversations.json`); Excerpt 6 explicitly points to missing original messages immediately prior to October 2026 and notes: *"Der konkrete Übertragungsweg in OpenAIs Forschung: bislang nicht nachgewiesen"* *(English: "The concrete transmission path into OpenAI's research: not yet proven")*. For verifiable commit timestamps, this chronology therefore relies exclusively on the archive and Git dates listed in Section 1 above. The full conversation printouts as PDFs are withheld from upload **only** because they also contain private data.
