# Provenienz, Autorenschaft & Zeitlinie (Stand 27. Dezember 2026)

## 1. Menschliche Urheberschaft & KI-Assistenzrollen

Im Einklang mit [AUTHORS.md](../../AUTHORS.md):

- **Ursprüngliche menschliche Projekturheber:** Carmen (Wrede) Casu und Lino Casu für ihre jeweiligen Ideen und eigenen Beiträge (u. a. `Riemann-Zeta-Zero-Finding-Suite`, Primzahltorus-/Phasen- und Richtungsansätze; für die genauen dateiweisen Zuordnungen gelten stets `AUTHORS.md` und die Provenienztabelle `register/eigene-lean-dateien.json`).
- **KI-Assistenzrollen (begründen keinen eigenen Urheberschaftsanspruch):** ChatGPT, Hermes/Bingsi, ZCode, Codex und Antigravity (Orchestrierung, Ausarbeitung, Formalisierung, Audit).
- **Externe Referenzen (klar getrennt):**
  - **Levent Alpöge** (20. November 2026) und **Luke Sernau / Anthropic** (`lsernau/grh-lean@72fead1`, 25. November 2026, „Copyright 2026 Anthropic, PBC“).
  - **OpenAI (`openai/math`)**: euklidische Tensorgeometrie (24. November 2026), arithmetische Tensorgeometrie & ERH (11./12. Dezember 2026), BSD-Rangversion (19. Dezember 2026), weitere Preprints (25. Dezember 2026).

## 2. Sachliche Einordnung der Überschneidungen mit `openai/math`

| Datum | Quelle | Inhalt |
|---|---|---|
| 10.10.2025 | `error-wtf/Riemann-Zeta-Zero-Finding-Suite` | Anlage der Suite (`prime_shift_kernel.py`, Siebarchitektur; Orientierungskorrektur `M_-(0) - M_+(0) = E_+ - E_-` dokumentiert in B6) |
| 06.08.2026 | `error-wtf` Forschung | Primzahlfrequenz- und Primzahlphasentorus-Arbeit |
| 20./25.11.2026 | Alpöge / `lsernau/grh-lean@72fead1` | Formalisierte RH/GRH über Dirichlet-`L`-Funktionen, CM-Theta-Lifts und einseitige Primzahlschranke |
| 24.11. / 11.12.2026 | `openai/math` | Euklidische bzw. arithmetische Tensorgeometrie (`D_I(d) = ∑_{j=1}^d ⊗_{x ∈ I} e_j`, Diagonaltensor-Spektralfunktional) |
| 18./19.12.2026 | `error-wtf/beweise` (`forschung/riemann/ptatg/`) | Formalisiertes `PrimeTorusTensor` (`T_P(s) = ⊗ (1, p^{-s})`) & `MoebiusProducerReduction` |
| 26./27.12.2026 | `error-wtf/beweise` (`research/rh-green-v11-b1..b9`) | Eigenständige Mathlib-only Bausteine (B1–B9) sowie strikt getrennter Hybridabschluss (`55e7c15`) |

- **Mathematische Nicht-Identität:** `T_P(s) = ⊗_{p∈P} (1, p^{-s})` und OpenAIs Diagonaltensor `D_I(d)` sind unterschiedliche Objekte; thematische Verwandtschaft belegt **keine** Übernahme und **schließt** sie ohne gleichungsweisen Abgleich der frühesten datierten Quellen auch nicht aus.

## 3. Vollständige Repo-Übersicht (`error-wtf/beweise`)

| Branch / Commit | Inhalt | Öffentliche Theoreme | Status |
|---|---|---:|---|
| `main` (`92aa70f`) | Archivbasis inkl. `forschung/riemann/ptatg/` & `prim-inversion/` | — | Unverändert |
| `research/rh-green-v9-cert-fix` (`ea3069c`) | V6–V9 inkl. Zertifikatsreparatur | 489 | Gepusht |
| `research/rh-green-v11-b1-arithmetic-height` (`2a26d12`) | Höhenkalkül & rationales Gitter-Lemma | 89 | Gepusht |
| `research/rh-green-v11-b2-graph-lift` (`3ab2c82`) | Injektive Graph-Lifts & quadratische Kanäle | 30 | Gepusht |
| `research/rh-green-v11-b3-cm-frobenius` (`8f83f55`) | Charakteristik-`p` Frobenius & Torus-Fourier | 26 | Gepusht |
| `research/rh-green-v11-b4-theta-jets` (`4e9224b`) | Exakte Theta-Jet-Koeffizienten | 20 | Gepusht |
| `research/rh-green-v11-b4-theta-jets` (`55e7c15`) | **Hybridabschluss** `HybridB4.hybrid_riemannHypothesis : RiemannHypothesis` | (5 Adapter-Dekl.) | **Fertig kompiliert (Hybrid)** |
| `research/rh-green-v11-b5-frob-packing` (`dfd0129`) | Großprimzahl-Packung, log. Differentialoperator & Split | 37 | Gepusht |
| `research/rh-green-v11-b6-complete-packing-carry` (`4b3642d`) | Kleinprimzahl-Packung, 5-Kopien-Carry & Suite-Brücke | 38 | Gepusht |
| `research/rh-green-v11-b7-final-synthesis` (`143064a`) | Fehlerkorrekturen (5 Punkte), Mellin/Pigeonhole/Fourier, `7E`-Gegenbeispiel | 16 | Gepusht |
| `research/rh-green-v11-b8-katz-divisibility` (`35a8cab`) | Direkte Katz-Divisibilität (`maxJetNorm`, Submultiplikativität) | 15 | Gepusht |
| `research/rh-green-v11-b9-lubin-tate-and-ptatg-window` | Lubin–Tate Frobenius-Parameter & PTATG-B-Spline-Fenster | siehe `README.md` | Aktiv |

- **Summe V6–V9 + B1–B8 (vor B9):** **`760`** öffentliche Theoreme (Hinweis: frühere Tabelle mit `745` spiegelte den Stand vor B8 `35a8cab` wider).
- **Wissenschaftliche Klarstellung:** Der Hybridbeweis `55e7c15` beweist `RiemannHypothesis` formal gültig *unter Verwendung von `grh-compact@72fead1`*. Ein **von Alpöges/Sernaus und OpenAIs Konstruktion unabhängiger** Beweis von `RiemannHypothesis` bleibt **STRENG OFFEN** — im PTATG-Weg konzentriert sich die offene Hauptverpflichtung auf `(PT)`:
  `Re ∫_ℝ k̂(t) e^{-it log X} M_{⌊√(RX)⌋}(t)^2 dt ≤ 2π C_ε X^{-1/2+ε}`.
