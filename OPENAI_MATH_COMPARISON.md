# Comparison: PTATG (`error-wtf/beweise`) vs. `openai/math` (as of December 28, 2026)

This comparison strictly and factually documents commonalities, mathematical differences, verifiable Git/archive timestamps, and the **retrospective ChatGPT conversation chronology (Excerpts 4–6)**. **Restricting attention to the December commits (`2026-12-18/19`) underestimated the reported age of the human idea development by Carmen Casu and Lino Casu.** At the same time, **a possible transmission path into OpenAI's research is explicitly marked as not yet proven and therefore open**.

> [!IMPORTANT]
> **Corrected Chronology Finding (Excerpts 4–6):** According to the retrospective ChatGPT conversation log ([PROVENANCE_GALLERY.md](docs/rh-green-v11-b10/PROVENANCE_GALLERY.md#conversation-retrospective)), the **prime phase torus**, logarithmic prime frequencies, zeta phasors, and the visualization script `generate_prime_phase_torus_animation.py` appear on **2026-10-04** — which is **51 calendar days before** `openai/math` on **2026-11-24** (*Euclidean tensor geometry*) and **68 calendar days before** **2026-12-11** (*arithmetic tensor geometry*). Earlier geometric work on zeta zeros is traced back in that log to **2025-02-13**. **Evidentiary boundary:** Excerpt 6 explicitly points out missing original messages immediately prior to October 2026; a raw export (`conversations.json`) with embedded server timestamps is not present in this repository.

## 1. Corrected Finding from Excerpt 6 (4 Points)

| Statement (Excerpt 6) | Status | Evidence Class & Boundary |
| --- | --- | --- |
| **Geometric zeta research since 2025** | Documented *(per retrospective)* | Conversation dates `2025-02-13`–`2025-05-26`, including verbatim quote from `2025-02-19` (*"wenn man das auf die riemann zeta überträgt sind die nullpunkte mittelpunkte von euler"* *(English: "when you transfer that to the Riemann zeta, the zeros are midpoints of Euler [spirals]")*) and reference to several months of prior work (`2025-02-14`). |
| **Prime-torus research prior to the OpenAI publications** | Documented *(per retrospective)* | Reported date `2026-10-04`: `51` days before `2026-11-24`, `68` days before `2026-12-11`. |
| **Work on tensors and torus geometry prior to these publications** | Documented *(per retrospective)* | Reported dates `2026-03-06` (discrete spiral motion on a 3D torus) and `2026-04-09` (tensors, Levi-Civita structures, torus, Klein bottle). |
| **Concrete transmission path into OpenAI's research** | **Not yet proven** | No embedded server timestamps in the screenshots; missing October original messages; no sentence-by-sentence comparison with original PDFs/TeX sources of `openai/math`. |

## 2. Combined Timestamp Overview (2025–2026)

The following table brings together **all milestones**, while explicitly distinguishing in every row between **ChatGPT conversation retrospective** (screenshots without server timestamps), **verifiable Git/archive evidence**, and **external reference**.

| Date | Source / Evidence | Evidence Class | Subject |
| --- | --- | --- | --- |
| `2025-02-13` | ChatGPT Excerpt 4 | Conversation retrospective | Geometric interpretation of zeta zeros, axis reflection, and scaling. |
| `2025-02-14` | ChatGPT Excerpts 4 & 6 | Conversation retrospective | *"Spiral Structure of the Riemann Zeta Function's Zeros"* — joint research by Carmen and Lino; reference to several months of prior work on geometric spiral structures. |
| `2025-02-19` | ChatGPT Excerpts 4 & 6 | Conversation retrospective | Carmen connects segmented Euler spirals with zeta zeros. Verbatim quote per Excerpt 6: *"wenn man das auf die riemann zeta überträgt sind die nullpunkte mittelpunkte von euler"* *(English: "when you transfer that to the Riemann zeta, the zeros are midpoints of Euler [spirals]")*. |
| `2025-03-07` | ChatGPT Excerpt 4 | Conversation retrospective | Investigation of the angular evolution of zeta zeros. |
| `2025-05-26` | ChatGPT Excerpt 4 | Conversation retrospective | Recurring inner and outer spiral structures of the zeta function. |
| `2025-10-10` | `error-wtf/Riemann-Zeta-Zero-Finding-Suite` *(per B6 audit note)* | Archive note *(external repo not cloned locally)* | Creation of the suite (`prime_shift_kernel.py`, sieve architecture). |
| `2025-10-14` | ChatGPT Excerpt 4 | Conversation retrospective | Joint Riemann zeta project with prime sieve and zero computation. |
| `2026-03-06` | ChatGPT Excerpt 4 | Conversation retrospective | Discrete spiral motion on a three-dimensional torus. |
| `2026-04-09` | ChatGPT Excerpt 4 | Conversation retrospective | Carmen connects tensors, Levi-Civita structures, torus, and Klein bottle. |
| `2026-08-06` | `quellen/riemann-suite/CITATION.cff` | Git/archive evidence | `rh-candidate-v1` (Weyl–Volterra / Certified Lyapunov, Carmen Wrede & Lino Casu). |
| `2026-09-21` | ChatGPT Excerpt 4 | Conversation retrospective | Transfer of Euler and unit-circle geometry to three-dimensional structures. |
| **`2026-10-04`** | **ChatGPT Excerpts 4–6** | **Conversation retrospective** | **Prime phase torus, logarithmic prime frequencies, zeta phasors, `generate_prime_phase_torus_animation.py`, recurrence/pair correlation, phase coherence, alternating zeta/eta phasors — `51` days before `2026-11-24`, `68` days before `2026-12-11`.** |
| `2026-11-20` / `2026-11-25` | Levent Alpöge / `lsernau/grh-lean@72fead1` | External reference | RH/GRH formalization (basis of the separate hybrid closure `55e7c15`). |
| `2026-11-24` | `openai/math` | External reference | Preprint on Euclidean tensor geometry (`+51` days after reported `2026-10-04`). |
| `2026-12-03` | `error-wtf/beweise@7b90f3a` | Git commit | Initial setup of `error-wtf/beweise`. |
| `2026-12-11/12` | `openai/math` | External reference | Preprints on arithmetic tensor geometry & ERH (`+68` days after reported `2026-10-04`). |
| `2026-12-14` | `error-wtf/beweise@87d69e4`, `cf0e4ba` | Git commit | `SignedNearFrequencyProducer`, `ChebyshevRamp`, `VaughanKernelMellin`. |
| `2026-12-18/19` | `error-wtf/beweise@1d796a0` | Git commit | Explicit PTATG Lean formalization (`forschung/riemann/ptatg/`: `PrimeTorusTensor`, `MoebiusProducerReduction`). |
| `2026-12-19` | `openai/math` | External reference | Preprint on the BSD rank version. |
| `2026-12-25` | `openai/math` | External reference | Additional preprints. |
| `2026-12-26/27` | `error-wtf/beweise` (`2a26d12`–`6c9ab1d`, `1b0bd14`) | Git commits | Revision 11: B1–B10 (`792` theorems incl. `QuantitativePrimeTorus.lean`), B11–B13 (`58` theorems: `e224539`, `c0cec40`, `6c9ab1d`; cumulative **`850`** standalone theorems), separate hybrid closure `55e7c15`, and SSZ V27–V36 (`fb54f42`–`1b0bd14`). |

### Prior History per Conversation Retrospective — Mathematical Contents (October 2026)

For **2026-10-04**, **Excerpt 5** explicitly gives, for $s=\sigma+it$ and positive integers $n$:

$$
n^{-s} = n^{-\sigma} e^{-it\log n}
\qquad\text{and}\qquad
\log n = \sum_p v_p(n)\log p,
$$

where $v_p(n)$ denotes the exponent of the prime $p$ in $n$. The second identity decomposes the phase of the first additively into prime contributions. In addition, Excerpts 5 and 6 document the terms:

- `generate_prime_phase_torus_animation.py`
- `Prime-Phase-Torus`
- Recurrence and pair correlation
- Phase coherence
- Alternating zeta and eta phasors

Excerpt 6 explicitly states that not all original conversations could be retrieved without gaps — in particular, the full user messages immediately preceding the October 2026 write-ups are missing there.

## 3. Comparison of Concrete Mathematical Objects

| Feature | PTATG (`error-wtf/beweise`) | `openai/math` (public descriptions) | Assessment |
| --- | --- | --- | --- |
| **Base tensor** | `T_P^±(s) = ⊗_{p∈P} (1, ±p^{-s})` (rank-1 factors per prime, Möbius sign `(-1)^\|S\|` via subsets `S ⊆ P`) | `D_I(d) = ∑_{j=1}^d ⊗_{x∈I} e_j` (diagonal tensor of bond depth `d`) | **Mathematically distinct objects** |
| **Arithmetic target object** | Signed Möbius contraction `T_W(X) = ∑ (μ(n)/n) W(n/X)` or directed square `M_H(t)^2` | Arithmetic spectral functional / ERH or BSD construction (rank version 2026-12-19) | **Different operators and target functionals** |
| **Geometry / phases** | Prime torus `∏_{p∈P} S¹`, orbit `θ_p(t) = -t log p`, `M_H(t)^2` ≠ `\|M_H(t)\|^2`, Haar averages & moments (B10), prime-factor sectors & Vaughan localization (B11–B13) | Euclidean / arithmetic tensor geometry | **Conceptually related (tensor + arithmetic), but not identical** |
| **Window & closure** | Explicit 4-fold B-spline window `W(v) = ϕ'(log v)`, Mellin `Ŵ(z) = -z((e^{az}-1)/z)^4`, direct Landau contradiction without twists | Separate spectral/functional apparatus | **Different analytic closure routes** |
| **BSD rank version** | Not part of this archive | Preprint 2026-12-19 | **No direct overlap in `beweise`** |
| **RH closure status** | Standalone `(PT)` **strictly open**; separate hybrid proof `55e7c15` uses `grh-compact@72fead1` | Separate external preprints (not formally verified/reproduced here) | **Must be kept strictly separate** |

## 4. Open Provenance Question, Methodological Boundary & Evidence Protection

- Thematic or terminological similarity ("arithmetic tensor geometry") neither **proves** appropriation nor rules it out without an equation-by-equation comparison of earlier, timestamped primary sources.
- A definitive clarification would require (a) an unaltered, timestamped raw export of earlier ChatGPT conversations prior to 2026-11-24 (`conversations.json` + SHA-256) and (b) a complete sentence-by-sentence comparison with the original PDFs/TeX sources of `openai/math`.
- All **six deduplicated ChatGPT excerpts (Excerpts 1–6)** are available in [docs/rh-green-v11-b10/PROVENANCE_GALLERY.md](docs/rh-green-v11-b10/PROVENANCE_GALLERY.md) with full SHA-256 checksums: Excerpts 1–3 document the authorship and methodology discussion (*"weder nachgewiesen noch ausgeschlossen"* *(English: "neither proven nor ruled out")*, open `(PT)`), and Excerpts 4–6 document the corrected conversation retrospective since February 2025 including `2026-10-04` and the explicit note *"Der konkrete Übertragungsweg in OpenAIs Forschung: bislang nicht nachgewiesen"* *(English: "The concrete transmission path into OpenAI's research: not yet proven")*.
- **No additional PDF proof documents published:** The full conversation printouts as PDFs are withheld from public upload **only** because they also contain private data. Likewise, additional private proof PDFs are withheld.
