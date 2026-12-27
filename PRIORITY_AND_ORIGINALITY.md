# Priority, Originality & Open Obligations (Stand 28. Dezember 2026)

Diese Übersicht trennt sauber zwischen:
1. **eigenen bewiesenen/formalisierten Bausteinen**,
2. **externen Referenzsätzen**,
3. **dem gültigen Hybridbeweis**, und
4. **streng offenen Forschungsfragen**.

## 1. Eigene dokumentierte Forschungsbeiträge (Mathlib-only Lean 4)

Dokumentierte Summe öffentlicher Theoreme auf den eigenständigen Branches **V6–V9 + B1–B10** (ohne uninventarisiertes V5, ohne geparktes V10, ohne Hybrid `55e7c15`):

`489 (V6–V9) + 89 (B1) + 30 (B2) + 26 (B3) + 20 (B4) + 37 (B5) + 38 (B6) + 16 (B7) + 15 (B8) + 17 (B9) + 15 (B10) = 792`

Zusätzlich auf `main` ergänzt: **B11** (`17` Theoreme, `c0cec40`), **B12** (`22` Theoreme, `e224539`) und **B13** (`19` Theoreme, `6c9ab1d`) — zusammen **`58` zusätzliche Lean-Theoreme** (`792 + 58 = 850` kumuliert V6–V9 + B1–B13, weiterhin ohne V5, ohne geparktes V10 und ohne Hybrid `55e7c15`).

Hinzu kommen die im Archivzweig `main` (`92aa70f`) dokumentierten eigenen Module unter `forschung/riemann/ptatg/` (`PrimeTorusTensor.lean`, `MoebiusProducerReduction.lean`), `forschung/riemann/prim-inversion/` (`SignedNearFrequencyProducer.lean`, `DirectedCorrelationAndTorus.lean`, `RH_A11`) sowie die älteren Suite-Beiträge (`quellen/riemann-suite/`).

### Kerngedanken der direkten PTATG-Linie
- **Primzahltorus & Konvergenzgrenze:** `T_P^±(s) = ⊗_{p∈P} (1, ±p^{-s})`, `‖T_P^±(s)‖² = ∏_{p∈P} (1 + p^{-2σ})`, Phasenblindheit `∂_t ‖T_P^±‖² = 0`.
- **Gerichtete vs. ungerichtete Korrelation:** `M_H(t)^2` (Summenfrequenzen) ≠ `|M_H(t)|^2` (Differenzfrequenzen); explizites Gegenbeispiel bei `H = 2` (`3/4 - i` vs. `5/4`).
- **Exakte Dirichlet-/Producer-Reduktion:** `μ(n) = -∑_{abm=n, a,b≤H} μ(a)μ(b)` ohne Restglied auf `[X, RX]`.
- **Explizites 4-fach-B-Spline-Fenster (B9):** `W(v) = ϕ'(log v)`, `Ŵ(z) = -z ((e^{az}-1)/z)^4 ≠ 0` für `Re z ≠ 0`, `k̂(0) = -a^4`, direktes reelles `η > 0 ⇒ ζ < 0` auf `(0, 1)`.
- **Quantitative Tensorenergien & höhere Momente (B10):**
  - Exakte Haar-Orthogonalität & quadratische Energie `∫ |F_X(z)|² dz = ∑ (μ(n)²/n²) W(n/X)²` (formalisiert).
  - Quadratfreie Dichte-Identität `μ(n)² = ∑_{d² ∣ n} μ(d)` & explizite Fehlerschranke `|Q(x) - x ∑_{d≤√x} μ(d)/d²| ≤ √x` (formalisiert).
  - Gerichtetes Verschwinden `∫ F_X(z)^j dz = 0` (`j ≥ 1`, `n ≥ 2`) & Energieaufteilung `(Re z)² = (‖z‖² + Re(z²))/2` (formalisiert).
  - Höhere Momente `∫ |F_X(z)|^{2k} dz = ∑_m |A_k(m)|² ≤ D_max (∑ |c_n|²)^k` & Markov-Exponent `k = ⌈A/ε⌉₊, δ = kε ⇒ ≤ X^{-A}` (formalisiert).
  - Gleichmäßige Skalen-Ableitungsschranke `‖∂_X F_X(z)‖ ≤ card · M / X²` (formalisiert).
  - Ausdrückliches Gegenbeispiel `z_p* = -p^{iτ}` (`μ(n) χ_{z*}(n) = μ(n)² n^{iτ}`, `Ŵ(i) ≠ 0`, Rotation `Re(X_k^i c) = -r < 0`), das eine *gleichmäßige* Schranke auf dem gesamten Torus widerlegt (formalisiert).

*(Analytische Schritte aus B10 wie die vollständige partielle Summation `C_W X^{-1} + O_W(X^{-3/2})`, `d_k(m) ≪ m^δ`, Borel–Cantelli für a.e.-`z` und `lim |F_X(z*)| = |Ŵ(i)|/ζ(2) > 0` sind mathematisch ausgearbeitet, aber noch nicht in Lean formalisiert.)*

## 2. Externe Referenzsätze & Hybridbeweis

- **Gültiger formaler Hybridbeweis:** `HybridB4.hybrid_riemannHypothesis : RiemannHypothesis` unter Commit `55e7c15` (`docs/rh-green-v11-b4/hybrid/HybridAdapter18480.lean`). Er kombiniert `grh-compact@72fead1` (`eventually_primeError_le_rpow`, `entireL_ne_zero_of_primeError_le`, **nicht** `New.grh` und **nicht** A11) mit der Funktionalgleichung von `ζ` (`Lean v4.35.0`, `9.839` Build-Aufgaben, `207.729` transitive Konstanten, `BAD=0`; `grh-compact` `leanchecker`: `NOT RUN`).
- Dieser Hybridbeweis ist **mathematisch gültig**, aber **nicht unabhängig** von Alpöges/Sernaus Beweiskonstruktion.

## 3. Streng offene Verpflichtungen

| Weg | Offene Hauptverpflichtung | Status |
| --- | --- | --- |
| **Direkter PTATG-Weg** | Punktweise einseitige Schranke am arithmetischen Ursprung `z = 1`: `(PT)` (`T_W(X) ≥ -C_ε X^{-1/2+ε}` bzw. `Re ∫_ℝ k̂(t) e^{-it log X} M_{⌊√(RX)⌋}(t)^2 dt ≤ 2π C_ε X^{-1/2+ε}`) | **Streng offen** |
| **Direkter PTATG-Weg (Analytik-Brücke)** | Vollständige Lean-Formalisierung von `k̂(t) = O((1+t^2)^{-1})`, Fourier-Inversion `(8.1)`/`(8.3)`, `η(s) = (1-2^{1-s})ζ(s)` auf `(0,1)`, Landau-Satz & `ptatg_implies_RH : (PT) → RiemannHypothesis` | **Offen** |
| **Eigenständiger CM-Theta-Weg** | Konkrete CM-Realisierung (`CMLattice.exists_formal_parameter` / `exists_log_theta` in `𝒪[[φ]]`), `thetaProducts_normal_form`, `Data.depth_indicator_jet`, `exists_test_form_inner_kernelForm`, `exists_isFitFamily`, `heightLe_liftVolume_ratio`, `exists_entireL_quadTwist_ne_zero` | **Streng offen** |
| **Prioritäts-/Provenienzfrage `openai/math`** | Berichtete Vorgeschichte (`13.02.2025`–`04.10.2026`, `51`/`68` Tage vor `openai/math`) in Auszügen 4–6 dokumentiert; Roh-`conversations.json` vor dem 24.11.2026 und Satz-für-Satz-Abgleich fehlen weiterhin — *Übertragungsweg bislang nicht nachgewiesen* | **Offen** |
