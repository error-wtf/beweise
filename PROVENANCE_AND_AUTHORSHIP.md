# Scientific Provenance, Authorship & Governance (as of December 28, 2026)

## 1. Human Authorship & AI Assistance Roles

In accordance with [AUTHORS.md](AUTHORS.md) and the unchanged [Suite-AUTHORS.md](quellen/riemann-suite/AUTHORS.md):

- **Human originators of ideas:** **Carmen Casu** (also *Carmen Wrede* in historical suite files) and **Lino Casu** for their respective documented research approaches, in particular:
  - *Prime Torus Arithmetic Tensor Geometry (PTATG)*
  - Prime phases and logarithmic prime frequencies
  - Directed and alternating correlation structures
  - Signed prime tensors
  - Möbius inversion and exact producer reduction
  - Geometric interpretation of the critical line
  - Fourier, Mellin, and Landau proof chains
  - Frobenius packings and arithmetic heights (Revision 11, B1–B8)
  - Quantitative tensor energies, higher moments, Borel–Cantelli concentration, and exceptional-phase construction (Revision 11, B10)
- **AI assistance roles (establish no independent authorship or copyright claim):** ChatGPT, Antigravity, ZCode, Hermes/Bingsi, Codex, and Mistral Vibe (research assistance, drafting, structuring, programming, formalization, auditing, replay).
  - *Note on the GitHub Contributors box:* Entries such as `codex` and `mistral-vibe` arise solely from automatic parsing of commit author lines or `Co-Authored-By:` trailers in older commits (e.g., `0bf3722`, `2dc7467`, `e033990`, `1de3149`) and establish neither third-party repository access nor authorship. All AI systems listed here — including Antigravity, ZCode, Hermes/Bingsi, and ChatGPT — were used solely as tools; historical commit metadata is not rewritten, and no fictitious email trailers are added.
- **File-level provenance:** Wherever a file has a different or more specific documented origin, the file-level entry in [register/eigene-lean-dateien.json](register/eigene-lean-dateien.json) and the historical addenda in [AUTHORS.md](AUTHORS.md) (December 10 and December 19, 2026) take precedence.

## 2. External References (Strictly Separate)

| Reference | Date | Rights / Source Notice | Role in This Archive |
| --- | --- | --- | --- |
| Levent Alpöge (RH/GRH formalization with Claude) | `2026-11-20` | `alpo.ge/remark.pdf` (upstream) | External reference; no own claim |
| Luke Sernau / Anthropic (`lsernau/grh-lean@72fead1`) | `2026-11-25` | `"Copyright 2026 Anthropic, PBC"` | External reference for hybrid closure `55e7c15` |
| OpenAI (`openai/math`) | `2026-11-24`–`2026-12-25` | Public preprints / repo | Subject of comparison in [OPENAI_MATH_COMPARISON.md](OPENAI_MATH_COMPARISON.md) |

## 3. Provenance Gallery (Six ChatGPT Conversation Excerpts)

Six deduplicated ChatGPT conversation excerpts (Excerpts 1–3: authorship and methodology discussion; Excerpts 4–6: retrospective chronology `2025-02-13`–`2026-12-19` incl. `2026-10-04`, `51` days before `openai/math` on `2026-11-24` and `69` days before the history entry of `2026-12-12`) are published in [docs/rh-green-v11-b10/PROVENANCE_GALLERY.md](docs/rh-green-v11-b10/PROVENANCE_GALLERY.md) with full SHA-256 checksums and a transparent redaction/privacy notice (files under `docs/rh-green-v11-b10/provenance/screenshots/`). The re-submitted PNG uploads for Excerpts 4–6 are exactly pixel-identical to the repository files already archived (`max_diff = 0`, `mean_diff = 0.0`).

- **Evidentiary boundary:** The screenshots contain **no** embedded server timestamps or account identifiers and by themselves constitute **neither** proof of appropriation by third parties **nor** standalone proof of temporal priority prior to `2026-11-24`. Excerpt 6 itself explicitly notes: *"Der konkrete Übertragungsweg in OpenAIs Forschung: bislang nicht nachgewiesen"* *(English: "The concrete transmission path into OpenAI's research: not yet proven")* and points to gaps in the retrieved October original messages.
- **Protection of private data & proof PDFs:** The full conversation printouts as PDFs are withheld from public upload **only** because they also contain private data. Likewise, additional private proof PDFs are not published.

## 4. Further Documents

- [RESEARCH_CHRONOLOGY.md](RESEARCH_CHRONOLOGY.md) — verifiable development and commit chronology since 2025 (separated from the conversation retrospective)
- [PRIORITY_AND_ORIGINALITY.md](PRIORITY_AND_ORIGINALITY.md) — clear separation of own results, external theorems, hybrid proof, and open questions
- [OPENAI_MATH_COMPARISON.md](OPENAI_MATH_COMPARISON.md) — corrected chronology (`2025-02-13`–`2026-12-28`), 4-point finding from Excerpt 6, and equation-level comparison with `openai/math`
- [EVIDENCE_SHA256SUMS](EVIDENCE_SHA256SUMS) — SHA-256 checksums of the provenance evidence files
- [CITATION.cff](CITATION.cff) — machine-readable citation metadata
- [Live portal page (SSZ Research Portal)](https://error-wtf.github.io/ssz-research-portal/provenance.html) — *Scientific Provenance, Originality and Human Authorship — Carmen & Lino Casu*

The [conversation retrospective, Excerpts 4–6](docs/rh-green-v11-b10/PROVENANCE_GALLERY.md#conversation-retrospective) traces geometric zeta work back to February 2025 (including the verbatim quote from `2025-02-19`) and the prime phase torus back to `2026-10-04` (`51` and `69` days before the history entries of `2026-11-24` and `2026-12-12`). The [chronology](OPENAI_MATH_COMPARISON.md#2-combined-timestamp-overview-20252026) strictly separates these retrospective entries from the Lean formalization in December 2026.
