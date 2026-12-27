# Wissenschaftliche Chronologie (Stand 27. Dezember 2026)

Diese Chronologie trennt strikt zwischen:
1. **Erstmaligem dokumentiertem Auftreten** (externes Datum / Repository-Anlage),
2. **Mathematischer Ausarbeitung**,
3. **Formalisierung in Lean 4** (mit exaktem Commit-Hash), und
4. **Veröffentlichung**.

Historische Dateien und Commit-Historien bleiben unverändert. Wo ein Datum nur über Sekundärvermerke (und nicht über einen lokal vorliegenden Git-Commit) belegt ist, ist dies ausdrücklich gekennzeichnet.

## 1. Chronologische Übersicht

| Datum | Quelle / Commit | Kategorie | Inhalt & Nachweisgrenze |
| --- | --- | --- | --- |
| 10.10.2025 | `error-wtf/Riemann-Zeta-Zero-Finding-Suite` *(laut B6-Auditvermerk; externes Repo hier nicht lokal geklont)* | Erstauftreten | Anlage der Suite (`prime_shift_kernel.py`, Siebarchitektur `sieve_from_zeros_psi_rigorous.py`). |
| 06.08.2026 | `quellen/riemann-suite/CITATION.cff` (`date-released: "2026-08-06"`) | Veröffentlichung (Archivbestand) | `rh-candidate-v1` (*A Weyl–Volterra and Certified Lyapunov Approach to the Riemann Hypothesis*, Carmen Wrede & Lino Casu, Bingsi AI). |
| 07.08.2026 | `Riemann-Zeta-Zero-Finding-Suite@2ec72af` *(laut B6-Auditvermerk)* | Ausarbeitung | Dokumentierter `main`-Stand der Suite. |
| 20.11.2026 | Extern: Levent Alpöge (`alpo.ge/remark.pdf`) | Externe Referenz | RH/GRH-Formalisierung (Claude). |
| 24.11.2026 | Extern: `openai/math` | Externe Referenz | Veröffentlichung zur euklidischen Tensorgeometrie. |
| 25.11.2026 | Extern: Luke Sernau / Anthropic (`lsernau/grh-lean@72fead1`) | Externe Referenz | Lesbare und kompakte Überarbeitung (`grh` / `grh-compact`). |
| 03.12.2026 | `beweise@7b90f3a` | Veröffentlichung / Archiv | Erstaufbau von `error-wtf/beweise` mit Provenienz- und Replay-Dokumentation. |
| 04.12.2026 | `beweise@9226b77` – `fc0b435` | Formalisierung | Quadratfreie Stütze, ggT-Zerlegung, Vaughan-Identität, Paritätszerlegung, Mellin-Synthese. |
| 11./12.12.2026 | Extern: `openai/math` | Externe Referenz | Arithmetische Tensorgeometrie & ERH (Diagonaltensor `D_I(d)`). |
| 14.12.2026 | `beweise@87d69e4`, `cf0e4ba`, `3d9c923` | Formalisierung | `SignedNearFrequencyProducer`, `ChebyshevRamp`, `MoebiusMangoldt`, `VaughanKernelMellin`. |
| 18./19.12.2026 | `beweise@1d796a0` | Formalisierung | `forschung/riemann/ptatg/` (3 Module: `PrimeTorusTensor`, `MoebiusProducerReduction`, u. a.) sowie SSZ-Phasenmodell V25 (vgl. Nachtrag 19.12.2026 in `AUTHORS.md`). |
| 19.12.2026 | Extern: `openai/math` | Externe Referenz | BSD-Rangversion. |
| 21./22.12.2026 | `beweise@6011c10` – `bda643b` | Formalisierung | `RH_A11`: `LandauLaplace`, `ElemMellinDirichlet`, `ZetaRealNonvanishing`, `A11DirectClosure`, `ElemFourierDecay`, `ElemFourierInversion`. |
| 25.12.2026 | Extern: `openai/math` | Externe Referenz | Weitere Preprints. |
| 26.12.2026 | `beweise@92aa70f` (`main`, unverändert) | Veröffentlichung (`main`) | RH Revision 8 (`6+1` Module, `69` Theoreme, `leanchecker 6/6`). |
| 26.12.2026 | `beweise@ea3069c` (`research/rh-green-v9-cert-fix`) | Formalisierung & Audit | V6–V9 inkl. Zertifikatsreparatur (`489` öffentliche Theoreme). |
| 26.12.2026 | `beweise@2a26d12` (`research/rh-green-v11-b1-arithmetic-height`) | Formalisierung | B1: Höhenkalkül & rationales Gitter-Lemma (`89` Theoreme, `197` Konstanten). |
| 26.12.2026 | `beweise@3ab2c82` (`research/rh-green-v11-b2-graph-lift`) | Formalisierung | B2: Injektive Graph-Lifts & quadratische Kanäle (`30` Theoreme, `78` Konstanten). |
| 27.12.2026 | `beweise@8f83f55` (`research/rh-green-v11-b3-cm-frobenius`) | Formalisierung | B3: Charakteristik-`p` Frobenius & Torus-Fourier (`26` Theoreme, `99` Konstanten). |
| 27.12.2026 | `beweise@4e9224b` (`research/rh-green-v11-b4-theta-jets`) | Formalisierung | B4: Exakte Theta-Jet-Koeffizienten (`20` Theoreme, `72` Konstanten). |
| 27.12.2026 | `beweise@55e7c15` (`research/rh-green-v11-b4-theta-jets`) | Hybridabschluss | `HybridB4.hybrid_riemannHypothesis : RiemannHypothesis` auf Basis von `grh-compact@72fead1` (Lean `v4.35.0`, `9.839` Tasks, `207.729` Konstanten, `BAD=0`). |
| 27.12.2026 | `beweise@dfd0129` (`research/rh-green-v11-b5-frob-packing`) | Formalisierung | B5: Großprimzahl-Frobenius-Packung (`37` Theoreme, `87` Konstanten). |
| 27.12.2026 | `beweise@4b3642d` (`research/rh-green-v11-b6-complete-packing-carry`) | Formalisierung | B6: Kleinprimzahl-Packung & 5-Kopien-Carry (`38` Theoreme, `116` Konstanten). |
| 27.12.2026 | `beweise@143064a` (`research/rh-green-v11-b7-final-synthesis`) | Formalisierung | B7: Synthese-Audit, Mellin/Pigeonhole/Fourier, `7E`-Gegenbeispiel (`16` Theoreme, `54` Konstanten). |
| 27.12.2026 | `beweise@35a8cab` (`research/rh-green-v11-b8-katz-divisibility`) | Formalisierung | B8: Direkte Katz-Divisibilität (`15` Theoreme, `69` Konstanten). |
| 27.12.2026 | `beweise@8f34032` (`research/rh-green-v11-b9-lubin-tate-and-ptatg-window`) | Formalisierung | B9: Lubin–Tate-Frobenius-Parameter & explizites PTATG-B-Spline-Fenster (`17` Theoreme, `67` Konstanten). |
| 27.12.2026 | `research/rh-green-v11-b10-quantitative-ptatg-provenance` (dieser Branch) | Formalisierung & Provenienz | B10: Quantitative Primzahltensorgeometrie (`15` Theoreme, `QuantitativePrimeTorus.lean`), Screenshot-Galerie & Provenienz-Dokumente. |

## 2. Lücke bei privaten Chatprotokollen

Frühere, eventuell vor dem 24.11.2026 entstandene private ChatGPT-Gesprächsprotokolle liegen diesem Repository nicht als zeitgestempelter Roh-Export (`conversations.json`) vor. Deshalb werden für die zeitliche Einordnung gegenüber `openai/math` ausschließlich die oben genannten belegbaren Commit- und Veröffentlichungsdaten verwendet.
