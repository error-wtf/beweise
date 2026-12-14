# M1 – P1: schwache Kettenregeln und schärfere Morrey-Konstanten (D-AUF-08 P1)

Herleitung: ZCode (im Auftrag von Lino und Carmen Casu). Stand 2026-12-13 (UTC, gemessen; Zeiten siehe Prüfstand unten).
Module: `korrektur.M1LapseKette` (neu, SHA-256 `001b7b52ac3ac042078bc106d06db6065c0aa5a472a464e1b8f5950e932cadec`, 7 Theoreme);
Basis: `korrektur.M1Kette`, `korrektur.M1Morrey`, `korrektur.M1Moll`, `korrektur.SSZAnalyticTargets`. Anlass: D-AUF-08 P1
 („Formalisiere die schwachen Kettenregeln für: v = max(0, 1−exp(y/2)), z = min(1, exp(y/2)−1). Beweise die direkten Konstanten:
 C₋ = 81√3 G/(32ℓ), C± = 81√3 G/(16ℓ). Beweise anschließend die zweiseitige Niedrigenergieabschätzung: 1/4 ≤ exp(y) ≤ 9/4.“).

## 0. Mathlib-Recherche (vor der Behauptung „es fehlt eine Grundlage“)

Gepinnte Mathlib (`2da3ab0a20dc`, Lean 4.35.0-rc4) durchsucht:
- `Analysis/Distribution/Sobolev.lean`: `MemSobolev s p` für gemäßigte Distributionen (Bessel-Potenzial); nur Addition,
  Subtraktion, Negation, Skalarmultiplikation, `lineDerivOp`, `laplacian`; **keine Kompositionsregel**.
- `Analysis/FunctionalSpaces/BesselPotentialSpace.lean`: `H^{s,p}(E,F)` als Lp-Raum (Algebra, Vollständigkeit, Isometrien);
  **keine Lipschitz-Kettenregel** für Compositionen.
- `Analysis/FunctionalSpaces/SobolevInequality.lean`: Sobolev-Ungleichungen nur für `ContDiff ℝ 1` mit kompaktem Träger.
- Verwertbar: `MeasureTheory.tendsto_integral_filter_of_dominated_convergence`
  (`MeasureTheory/Integral/DominatedConvergence.lean`); optional
  `ae_eq_zero_of_integral_contMDiff_smul_eq_zero` (`Analysis/Distribution/AEEqOfIntegralContDiff.lean`) für die Eindeutigkeit
  des schwachen Gradienten (nicht gebraucht: die WeakGradient-Relation legt den Gradienten hier bereits fest).

**Befund:** Die Kettenregel für die nichtglatte Lapse-Funktion ist in der gepinnten Mathlib nicht enthalten; sie ist damit
eigenes Ergebnis (Kategorie „eigene Hilfssätze“ unten).

## 1. Allgemeine glatte Kettenregel (K1, Modul korrektur.M1LapseKette)

**Satz (`smooth_chain_rule`).** Seien ψ, d : ℝ → ℝ mit (i) ψ stetig und L-Lipschitz, (ii) ψ überall differenzierbar mit
ψ′ = d, (iii) d stetig, durch c beschränkt und L_d-Lipschitz. Für ein Segmentprofil y (y ∈ L⁶, g = ∇y komponentenweise in
L², schwacher Gradient) gilt `WeakGradient (fun x => ψ (y.y x)) (fun i x => d (y.y x) * y.grad i x)`.

Beweis (wie `majorantChainRule`, korrektur.M1Kette, nur umgeordnet):
1. `partialD_comp_of_hasDerivAt`: klassische Kettenregel in einer Richtung (Mathlib `HasFDerivAt.comp`).
2. `integrable_lipschitz_comp_mul_compact`, `integrable_lipschitz_comp_moll_mul_compact`: Integrierbarkeit über die lineare
   Wachstumschranke `abs_lipschitz_le` (|ψ t| ≤ |ψ 0| + L|t|) und das Abschneiden auf dem Träger der Testfunktion.
3. `integral_psi_moll_eq_neg`: klassische partielle Integration der gemäßigten Profile über Mathlib
   `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` und die Vertauschung `fderiv_moll_eq`.
4. `integrable_tendsto_integral_bdd_mul_sub`: Grenzübergang mit beschränktem Faktor (Young-Ungleichung, L²-Konvergenz der
   Mollifikation aus korrektur.M1Moll).
5. Zusammensetzung über eindeutigkeit des Limes (`tendsto_nhds_unique`).

Gegenprobe im Modul (`example`): Für den Majoranten `lapseMajorant` liefert die allgemeine Regel denselben schwachen
Gradienten wie `majorantChainRule` (L = 1, c = 4? – im Beispiel: L := 1, c := 4, L_d := 4).

## 2. Approximationsfamilie für die nichtglatte Lapse-Funktion (K3, geplant)

Geplante Familie (noch nicht als Lean-Definitionen; Bauplan steht in NEXT_PROMPT/ALL_TASKS):
σ_ε(t) = ½·(t³/(t²+ε²) − √(t²+ε²)), ε_k = 1/(k+1).
- σ_ε(t) → min(t, 0) punktweise; σ_ε′(t) = h(u(t)) mit u = t/√(t²+ε²), h(u) = (−2u⁴+3u²−u)/2; σ_ε′(0) = 0.
- |σ_ε(t)| ≤ |t| + ε; |σ_ε′| ≤ 3/2; |σ_ε″| ≤ 15/2 (Polynomschranke für h′ und |u′| ≤ 1).
- τ_ε(t) = −σ_ε(−t) → max(t,0); Klemme: ω_ε(t) = c + σ_ε(τ_ε(t) − c) → min(max(t,0), c) mit ω_ε′ → 1_{0<t<c}.
Damit: v = 1 − e^{σ_ε/2} → (1 − e^{t/2})₊ und z_{M,ε} = e^{ω_ε/2} − 1 → min(M, (e^{t/2}−1)₊); die Ableitungen sind gleichmäßig
beschränkt, also dominiert die Konvergenz (MeasureTheory.tendsto_integral_filter_of_dominated_convergence).

## 3. Konstanten (K5–K7, Papier, noch nicht formalisiert)

Mit K = 81√3/(16π) (= morreyK) und v = (1−e^{y/2})₊, ∇v = −(e^{y/2}/2)·1_{y<0}·∇y:
- ‖∇v‖₂² ≤ 2πG·W₂, ‖∇v‖₄⁴ ≤ πG·W₄/(2ℓ²) (W₂, W₄ wie in korrektur.SSZAnalyticTargets; das Gewicht e^{2y} in W₄ liefert
  1/(8πG)·ℓ²; die Umrechnung nutzt ∫ e^{y}|∇y|² ≤ ∫ (|∇y|²)^{1/2}(e^{2y}|∇y|⁴)^{1/2} auf {0≤y<ln 4}).
- Morrey: v³ ≤ K·√(∫|∇v|²)·√(∫|∇v|⁴) = K·√(2πG·W₂)·√(πG·W₄/(2ℓ²)) = K·πG/ℓ·√(W₂W₄).
- √(W₂W₄) ≤ (W₂+W₄)/2 ⇒ v³ ≤ C₋(W₂+W₄) mit C₋ = K·πG/(2ℓ) = 81√3G/(32ℓ). Das ist die im Prüfdokument genannte Konstante;
  sie ist um den Faktor 14,22 besser als die bisher bewiesene 36√3G/ℓ.
- Für das literale z = min(1, e^{t/2}−1) (∇z = (e^{t/2}/2)·1_{t<ln 4}·∇y): auf {0≤y<ln 4} ist
  ∫ e^{y}|∇y|² ≤ 8πG·√(W₂W₄)/ℓ, und (x+√(xw))·w ≤ (x+w)²; daraus |z|³ ≤ C±·(W₂ + W₄/ℓ²) mit C± = K·πG/ℓ = 81√3G/(16ℓ).
  **Hinweis für Carmen:** Das Prüfdokument schreibt „C± = 81√3G/(16ℓ)“ und „zweiseitig 1/4 ≤ exp(y) ≤ 9/4“. In diesen
  Einheiten ist G = ℓ = 1 gesetzt; allgemein steht beim quartischen Term W₄/ℓ² (keine stillschweigende Annahme ℓ ≥ 1).
- P2 (D-AUF-08 P2): z_M = min(M, (e^{y/2}−1)₊), ‖∇z_M‖₂² ≤ (1+M)²·2πG·W₂ (grob), ‖∇z_M‖₄⁴ ≤ πG·W₄/(2ℓ²) (exaktes Gewicht)
  ⇒ z_M³ ≤ (1+M)·C₋·(W₂+W₄); M ↓ s(x) über eine abzählbare Familie ⇒ s³/(1+s) ≤ C₋(W₂+W₄), s ≤ 1+√(2C₋E),
  y ≤ 2·log(2+√(2C₋E)). Die L⁶-Voraussetzung ist gesichert: z_M = M auf {y ≥ 2·log(1+M)} hat endliches Maß, weil y ∈ L⁶.
- Niedrigenergie: W₂+W₄ ≤ min(4ℓ, 2ℓ·min(ℓ,1)²)/(81√3G) ⇒ 1/4 ≤ e^y ≤ 9/4; verbesserte T06-Schranke
  min{4ℓ/(81√3G), m*Q/4} ≤ E_Q⁽⁴⁾ (braucht nur C₋).

## 4. Fünf getrennte Kategorien (vorläufig)

**(1) Wiederverwendete Mathlib-Sätze:** `HasFDerivAt.comp`, `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`,
`norm_add_le`, `abs_mul`, `sq_abs`, `tendsto_integral_filter_of_dominated_convergence` (geplant), `MemLp`-Struktur; aus dem
eigenen Bestand: korrektur.M1Kette (`memLp_two_bounded_mul`, `integrable_mul_memLp_two`, `integrable_mul_test`,
`integrable_of_abs_le`, `exists_abs_bound_of_compactSupport`, `exists_ball_of_compactSupport`, `two_mul_abs_le_sq_split`,
`two_abs_integral_le_sq_split`, `tendsto_integral_zero_of_sq_split`, `memLp_two_moll`, `tendsto_integral_sq_moll_sub`,
`fderiv_moll_eq`, `moll_eq_moll_cut`, `cutBall_eq`, `kern_smooth`, `kern_compact`, `memLp_two_cut_ball`, `continuous_moll`),
korrektur.M1Moll (`hasFDerivAt_moll`, `continuous_moll`, `integral_moll_sq_le`, `memLp_two_iff_integrable_sq`),
korrektur.M1Morrey (`hasDerivAt_lapseMajorant`, `lipschitzWith_lapseMajorant`, `lipschitzWith_lapseMajorantDeriv`,
`continuous_lapseMajorant`, `continuous_lapseMajorantDeriv`, `lapseMajorantDeriv_abs_le_one`, `morreyK`, `MorreyMixed`).

**(2) Eigene Hilfssätze (neu, kernelgeprüft in korrektur.M1LapseKette):** `partialD_comp_of_hasDerivAt`,
`abs_lipschitz_le`, `integrable_lipschitz_comp_mul_compact`, `integrable_lipschitz_comp_moll_mul_compact`,
`integral_psi_moll_eq_neg`, `integrable_tendsto_integral_bdd_mul_sub`, `smooth_chain_rule`.

**(3) Eigene analytische Forschungsresultate:** die Konstanten C₋ und C± und die zweiseitige Niedrigenergieabschätzung
(Papier, Abschnitt 3; Formalisierung offen).

**(4) Vollständig bewiesene ursprüngliche Hauptziele:** T02, T06 (unverändert; das neue Modul ändert daran nichts).

**(5) Offene Beweisverpflichtungen:** K2 (Grenzübergang), K3–K4 (Familie σ_ε, Kettenregeln für v und z_M), K5–K7 (Normen,
Konstanten, zweiseitige Abschätzung, verbesserte T06-Schranke), P2, P3 (T07, T08), P4 (T09). Stand der Formalisierung:
K1 ist kernelgeprüft und Nanoda-bestätigt (pruefung-korrektur-7, 21 Module STRENG_NANODA, 706 Theoreme, 706 Nanoda).

## 5. Prüfstand

| Ebene | Gegenstand | Stand |
|---|---|---|
| 1 Kernel | Sonde `korrektur/SondeKetteAllg` ENDE 0 um 03:08:41Z; Modul `korrektur.M1LapseKette` ENDE 0 um 03:10:41Z (`-DwarningAsError=true`) | erledigt |
| 2 Axiome | 7 Abfragen im Modul: nur propext, Classical.choice, Quot.sound | erledigt |
| 3 Nanoda | pruefung-korrektur-7 (2026-12-13T03:10:57Z–03:33:10Z): 21 Module STRENG_NANODA, 706 Theoreme, 706 Nanoda, kein fremdes Axiom, 0 fehlgeschlagen; korrektur.M1LapseKette 7/7 | erledigt |
| 4 Semantik | Abschnitt 1 und 3 | erledigt (Dokument) |
| 5 Nichtvakuität | für die neuen Konstanten noch offen | offen |
| 6 Physikalische Brücke | offen (wie bei T02/T06) | offen |
