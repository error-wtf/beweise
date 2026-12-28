# Wissenschaftliche Chronologie (Stand 28. Dezember 2026)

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
| 27.12.2026 | `beweise@53fd8b2` (`research/rh-green-v11-b10-quantitative-ptatg-provenance`) | Formalisierung & Provenienz | B10: Quantitative Primzahltensorgeometrie (`15` Theoreme, `QuantitativePrimeTorus.lean`), Screenshot-Galerie (Auszüge 1–3) & Provenienz-Dokumente (`792` kumulierte Theoreme V6–V9 + B1–B10). |
| 27.12.2026 | `beweise@e224539`, `c0cec40`, `6c9ab1d` | Formalisierung & Replay | Revision 11 B11–B13: Deterministische Möbius-Zerlegung (`17`), Primfaktorsektoren & signierte Momente (`22`), Vaughan-Lokalisierung (`19`) — zusammen `58` zusätzliche Lean-Theoreme (`850` kumuliert V6–V9 + B1–B13), Nanoda-Replay dokumentiert. |
| 27.12.2026 | `beweise@097b3d6` | Archiv | Indexierung von `82` bereits öffentlichen SSZ- und RH-Forschungs-PDFs (`1.514` Seiten, Stand bis SSZ V31 / RH B13; keine späteren privaten Beweis-PDFs). |
| 27.12.2026 | `beweise@fb54f42` – `1b0bd14` | Formalisierung (SSZ) | SSZ V27–V36: Metrikvergleich, Vakuumfluss-Barriere, instabile Lichtbahn, bedingte ISCO-Eindeutigkeit und Massenfamilie. |
| 27.12.2026 | `beweise@270dffc` | Provenienz | Aufnahme der drei PNG-Gesprächsrückblicke (`chatgpt-excerpt-04/05/06.png`) und Trennung berichteter Zeta-/Torus-Vorgeschichte von der Lean-Formalisierung. |

## 2. Berichtete Vorgeschichte laut ChatGPT-Gesprächsrückblick (Auszüge 4–6)

Der [Gesprächsrückblick (Auszüge 4–6)](docs/rh-green-v11-b10/PROVENANCE_GALLERY.md#gesprächsrückblick) dokumentiert rückblickend folgende frühere Stationen vor den Dezember-Commits (detaillierte Tabelle und Formeln in [OPENAI_MATH_COMPARISON.md](OPENAI_MATH_COMPARISON.md#2-kombinierte-zeitstempel-übersicht-20252026)):

- **13.02.–26.05.2025:** Geometrische Interpretation der Zeta-Nullstellen, *„Spiral Structure of the Riemann Zeta Function's Zeros“* (Carmen und Lino; Hinweis auf mehrere Monate Vorarbeit am `14.02.2025`), segmentierte Euler-Spiralen (`19.02.2025`, Zitat: *„wenn man das auf die riemann zeta überträgt sind die nullpunkte mittelpunkte von euler“*), Winkelentwicklung, innere/äußere Spiralen.
- **14.10.2025:** Gemeinsames Riemann-Zeta-Projekt mit Primzahlsieb und Nullstellenberechnung.
- **06.03. & 09.04.2026:** Diskrete Spiralbewegung auf 3D-Torus; Verbindung von Tensoren, Levi-Civita-Strukturen, Torus und Klein-Flasche.
- **21.09.2026:** Euler- und Einheitskreisgeometrie auf 3D-Strukturen.
- **04.10.2026:** Primzahlphasentorus, logarithmische Primzahlfrequenzen, Zeta-Phasoren, `generate_prime_phase_torus_animation.py`, `n^{-s} = n^{-σ} e^{-it log n}`, `log n = ∑_p v_p(n) log p`, Rekurrenz/Paarkorrelation, Phasenkohärenz, alternierende Zeta-/Eta-Phasoren — **`51` Kalendertage vor `openai/math` am `24.11.2026` und `68` Kalendertage vor `11.12.2026`**.

## 3. Lücke bei privaten Chatprotokollen & Beweisschutz

Frühere, vor dem 24.11.2026 entstandene private ChatGPT-Gesprächsprotokolle liegen diesem Repository **nicht** als zeitgestempelter Roh-Export (`conversations.json`) vor; Auszug 6 weist ausdrücklich auf fehlende Originalnachrichten unmittelbar vor Oktober 2026 hin und stellt fest: *„Der konkrete Übertragungsweg in OpenAIs Forschung: bislang nicht nachgewiesen“*. Für verifizierbare Commit-Zeitpunkte werden deshalb ausschließlich die oben in Abschnitt 1 genannten Archiv- und Git-Daten verwendet. Die vollständigen Gesprächsausdrucke als PDF werden nur deshalb nicht hochgeladen, weil sie auch private Daten enthalten.
