# Authorship, Roles, and Dating

This archive is compiled for Carmen Casu and Lino Casu. Both are named in the copyright notice for their own contributions and the new compilation. Bingsi (Hermes Agent; `gpt-6.2-sol` at the time this snapshot was built) assisted as an AI tool with inventorying, documenting, and running replays. An assistance role does not attribute third-party mathematics and establishes no copyright claim here.

The original RH suite names **Carmen Wrede and Lino Casu** as the human project originators and rights holders, and Bingsi AI as a research collaboration. Its [original AUTHORS file](quellen/riemann-suite/AUTHORS.md) and license notices remain unchanged. The name form in the new copyright notice does not alter any historical source line.

**Levent Alpöge** presented his formalization of RH and GRH for Dirichlet L-functions, developed with Claude, on November 20, 2026. **Luke Sernau** published the readable and compact revisions on November 25, 2026 together with colleagues at Anthropic and Claude; upstream, the rights notice reads `"Copyright 2026 Anthropic, PBC"`. For material taken from Mathlib, the file- and theorem-level attributions in both `ATTRIBUTION.md` files apply. This archive claims no authorship over these materials.

## SSZ-Related Lean Work (Statement by Lino Casu, December 10, 2026)

On December 10, 2026, Lino Casu stated in chat:
> **"Die SSZ-bezogenen Lean-Arbeiten wurden alle von Lino Casu und Carmen Casu mit Hilfe von Hermes, ZCode und Codex erstellt."**
> *(English: "All SSZ-related Lean work was created by Lino Casu and Carmen Casu with the help of Hermes, ZCode, and Codex.")*

Here Hermes, ZCode, and Codex are AI assistance; an assistance role establishes no authorship claim. This statement is a declaration by the user and not the result of a file-by-file provenance audit; wherever a file has a different, documented origin, the documented origin applies (see [provenance table](register/eigene-lean-dateien.json)).

On scope: according to ZCode's classification of December 10, 2026, the statement covers the SSZ holdings of the repository:
`forschung/ssz/` (complete manuscript V1–V12, Carmen Core, phase models V16–V24, traversal clock), `eigen/ssz/`,
`eigen/ssz-verwandt/`, `forschung/mathverify-korrektur/`, and the templates under `quellen/ssz-vorlagen/`.
The RH holdings (`eigen/riemann/`, `forschung/riemann/`, `quellen/riemann-forschung/`, `quellen/riemann-suite/`)
are not covered by this statement; paragraph 2 above applies to them.

## Addendum December 19, 2026: Phase Model V25 and PTATG

The modules under `forschung/ssz/phasemodelle/v25/` (26 files) and `forschung/riemann/ptatg/` (3 files) were newly created on December 18–19, 2026: statements and proofs were formalized in a cross-agent audit — orchestration, skeletons, and own proofs by ZCode, proof work by subagents of the same model family. They do not fall under the statement of December 10, 2026 (it was made earlier); no statement by the human originators specifically regarding these files exists. An assistance role establishes no authorship claim. What grounds trust in the proofs is solely the kernel check (Lean, leanchecker, Nanoda) in the [strict replay](forschung/belege/quittung.json); see the boundaries in the [V25 overview](forschung/ssz/phasemodelle/v25/README.md) and in [riemann/ptatg](forschung/riemann/ptatg/README.md).

Addendum December 19, 2026, afternoon: `SpiralScalingBounds.lean` (31 statements) and `SpiralScalingBoundsErratum.lean` were proven on December 19, 2026 (ZCode: orchestration and own proofs; a non-compiling agent draft served as the starting point, with no conclusion from it remaining unchanged). The template `quellen/ssz-vorlagen/SSZ_V25/skelett/SpiralScalingBounds.lean` is the statement skeleton frozen on December 18, 2026.

Addendum December 19, 2026, separate compliant run: `SegmentationReconstruction2.lean` (22 target statements), `CatMapErgodicity.lean` (10 target statements), and `CatMapDynamicsErgodicErratum.lean` were proven or formally checked for refutation on December 19, 2026 (ZCode: orchestration and own proofs; types and axiom bases are recorded in the new receipt). The gate files remain in the Git history.

- Publication date: separate external source or dated upstream commit.
- Git author and Git author time: preserved metadata of the commit object, provided the blob matches the archived file exactly. Labels such as `root` or `error-wtf` do not identify a natural person. A file-path history does not prove the creation date of every theorem.
- Filesystem `mtime` and TAR timestamps: indication of the snapshot at hand, neither creation date nor publication date. Without reliable individual evidence, individual authorship remains open.
- Scientific origin: a cited mathematical idea, a modernized formalization, a technical Git import, and an independent verification are distinct contributions.

The [provenance table](register/eigene-lean-dateien.json) maps files by their SHA-256 and concrete origin. Original file headers take precedence. The [source register](docs/QUELLEN.md) and [license overview](docs/LIZENZEN.md) supplement this attribution.

## Addendum December 27, 2026: Revision 11 (B1–B10) & Human Authorship

**Carmen Casu** and **Lino Casu** are the documented human originators of ideas for their respective own research approaches — in particular on *Prime Torus Arithmetic Tensor Geometry (PTATG)*, prime phases and logarithmic prime frequencies, directed and alternating correlation structures, signed prime tensors, Möbius inversion and exact producer reduction, geometric interpretation of the critical line, Fourier/Mellin/Landau proof chains, Frobenius packings and arithmetic heights, and the quantitative tensor energies and higher moments from Revision 11 (B10).

- **AI assistance roles (establish no authorship or copyright claim):** ChatGPT, Antigravity, ZCode, Hermes/Bingsi, Codex, and Mistral Vibe (research assistance, drafting, structuring, programming, formalization, auditing, and replay).
  - *Note on the GitHub Contributors box:* GitHub automatically parses commit author lines and `Co-Authored-By:` trailers. That is why entries such as `codex` (from local Git metadata) and `mistral-vibe` (from trailers such as in `0bf3722`, `2dc7467`, `e033990`, `1de3149`) appear in the history. This establishes neither repository access nor authorship; Antigravity, ZCode, Hermes/Bingsi, and ChatGPT were likewise used as tools without inventing artificial email trailers for them.
- **Preservation of earlier attributions:** All historical paragraphs above (including the file and theorem attributions of December 10 and December 19, 2026, and the unchanged [Suite-AUTHORS.md](quellen/riemann-suite/AUTHORS.md)) remain untouched.
- **External references & hybrid separation:** Alpöge (`2026-11-20`), Sernau / Anthropic (`lsernau/grh-lean@72fead1`, `2026-11-25`, `"Copyright 2026 Anthropic, PBC"`), and `openai/math` (from `2026-11-24`) are documented strictly separately. See [PROVENANCE_AND_AUTHORSHIP.md](PROVENANCE_AND_AUTHORSHIP.md), [RESEARCH_CHRONOLOGY.md](RESEARCH_CHRONOLOGY.md), [PRIORITY_AND_ORIGINALITY.md](PRIORITY_AND_ORIGINALITY.md), and [OPENAI_MATH_COMPARISON.md](OPENAI_MATH_COMPARISON.md).
- **Open RH status:** The hybrid proof (`55e7c15`, `HybridB4.hybrid_riemannHypothesis : RiemannHypothesis`) builds validly on `grh-compact@72fead1`. A standalone RH proof (both `(PT)` at the origin `z = 1` on the PTATG route and the concrete CM realization) remains **strictly open**.
