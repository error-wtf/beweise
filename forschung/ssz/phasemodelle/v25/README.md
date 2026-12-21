# SSZ – Phasenmodell V25: goldene Phasendynamik, Katzabbildung, Einheitskreis, Trägheit, Uhrenrate, Phasenmetrik

Stand 19. Dezember 2026. Neuformalisierung vom 18./19. Dezember 2026. Sie setzt vier Aufträge um: „BINGSI² – Golden
Phase Dynamics & Arnold Cat Map Closure" (Teile 1–5), „SSZ V25 – Integration von Phasengeometrie, Trägheit und
Metrikrekonstruktion" (drei Routen: Trägheit, Phasenmetrik, Uhrenrate), den Übergang von der goldenen Spirale zum
Einheitskreis und die geometrische Rekonstruktion von „Segmented Spacetime – π and φ as Structural Constants".

V25 hat anders als V16 bis V24 keine Entwurfsvorlage aus einem Archiv: Aussagen und Beweise sind in diesem
Verzeichnis entstanden (KI-gestützte Formalisierung: Orchestrierung und eigene Beweise durch ZCode, Beweisarbeit
durch Unteragenten derselben Modellfamilie; Rollen nach [AUTHORS.md](../../../../AUTHORS.md)). Die Aussagen wurden vor
der Beweisarbeit als Skelett eingefroren; jede spätere Abweichung steht unten und im Kopf des betreffenden Moduls.
Es gibt keine Manuskriptfassung und keine Autorenfreigabe einer solchen. Maßgeblich sind allein die Typen im
[Satzregister](../../../SATZREGISTER.md) und die [Quittung](../../../belege/quittung.json).

Lean `v4.35.0-rc4`, Mathlib `2da3ab0a`. Reproduktion mit dem strikten Replay des Repos
([docs/REPRODUZIEREN.md](../../../../docs/REPRODUZIEREN.md)).

[Herleitung und numerische Inversion](../../../../docs/V25-Laufzeiten-und-Streuung.md) · [Interaktives Labor](../../../../docs/V25-Labor.html)

## Module (28 Dateien: 28 bewiesen oder widerlegt, keine offenen Tore)

| Teil | Modul | öffentl. Aussagen | Inhalt |
|---|---|---:|---|
| Laufzeiten | [SagnacAberration](SagnacAberration.lean) | 11 | Gerichtete Zeiten, Rapidität, Uhr, passive Aberration und goldener Spezialfall |
| Inverse Streuung | [InverseScattering](InverseScattering.lean) | 4 | Coulomb-Ableitung, Rutherford-Querschnitt, Ableitung von b² und konformer Quotient |
| 1 | [GoldenPhaseCatMap](GoldenPhaseCatMap.lean) | 20 | `Q = [[1,1],[1,0]]`, `M = Q²`, `Q² = Q + I`, `det M = 1`, charakteristisches Polynom `λ² − 3λ + 1`, Eigenwerte `φ²`, `φ⁻²`, Potenzen in Fibonacci-Zahlen, Lyapunov-Exponenten `±2 ln φ`, `det(Mᵏ − I) ≠ 0` |
| 2 | [FibonacciModularPeriod](FibonacciModularPeriod.lean) | 16 | modulo `N = F₂ₘ`: `M^m ≡ F₂ₘ₋₁·I`, `M^{2m} ≡ I`, minimale globale Periode `2m`, Ordnung von `Q` gleich `4m`; globale gegen Punktperioden (Raster 144) |
| 3 | [RelativePhaseLattice](RelativePhaseLattice.lean) | 34 | relativer Raum `H = {x ∈ ℝ⁵ : Σx = 0}`, Gitter `L`, goldener Operator `B = I + C + C⁻¹`, `B² = B + I`, `det B = 3`, Basis `vᵢ = eᵢ − e₅`, Matrix `B_H` |
| 3 | [FivePhaseTorusConjugacy](FivePhaseTorusConjugacy.lean) | 20 | ganzzahlige Basiswechselmatrix `U` (`det U = −1`): `U⁻¹ B_H U = Q ⊕ Q`, `U⁻¹ B_H² U = M ⊕ M`, übertragen auf `ℝ⁴/ℤ⁴` und `H/L` |
| 4 | [CatMapDynamics](CatMapDynamics.lean) | 15 | Haar-Maß, Gruppenwirkung, Stetigkeit, Bijektivität und Maßerhaltung von `torusMap A`, Fourier-Transport durch die Transponierte, Iterierten-Konjugation, Lyapunov-Exponenten |
| 5 | [GoldenPhaseSelfSimilarity](GoldenPhaseSelfSimilarity.lean) | 21 | fünf Wellen im Winkelabstand 72°: `k_{j−1} + k_{j+1} = φ⁻¹ k_j`, `B Θ(x) = φ Θ(x)`, `B² Θ(x) = Θ(φ² x)`, komplementäre Ebene zum Eigenwert `−φ⁻¹`, Projektoren, affine Konjugation |
| Einheitskreis 1 | [UnitCircleTransition](UnitCircleTransition.lean) | 39 | goldene Spirale `z(θ) = R₀ e^{θ(k_φ + i)}`, Euler-Zerlegung, radiale Projektion auf den Einheitskreis, keine Rückkehr der Spirale selbst (injektiv für `R₀ ≠ 0`), relative innere/äußere Skalierung |
| Einheitskreis 2 | [UnitCircleLorentz](UnitCircleLorentz.lean) | 26 | Wick-Identitäten `cos(iη) = cosh η`, Kreis und Hyperbel als dieselbe Konstruktion, Lichtkegelform `K`, Boost als reziproke Skalierung `(u,w) ↦ (e^η u, e^{−η} w)`, `cosh(ln φ) = √5/2`, Interpolationsfreiheit der Viertelphasenpunkte |
| Back to the Core | [RelativePhaseMetric](RelativePhaseMetric.lean) | 14 | Modenzerlegung `4 = 1 + 3`, Abstandsform `(1/16) Σ_{a<b} (dθ_a − dθ_b)²`, metrischer Kandidat `h⁽ᶲ⁾` (symmetrisch, positiv semidefinit, Rang ≤ 3, `¼ Jᵀ P J`) |
| V17 | [EulerPhiTransposition](EulerPhiTransposition.lean) | 17 | Euler-Operator `T = iφ`, `Tⁿ = φⁿ iⁿ`, `T⁴ = φ⁴`, reziproke Skalierung im Lichtkegel erhält `−du dw`, Rapidität `η = n ln φ`, `E_kin = mc²(cosh η − 1)`, 3D-Boosts erhalten die Minkowski-Metrik |
| V17 | [SpiralScalingCorrections](SpiralScalingCorrections.lean) | 13 | Spiralquotient `Π(k) = (2√(1+k²)/k)·tanh(kπ/2)`, Grenzfall `π`, Wert an der goldenen Vierteldrehung, Skalierungsschwelle, Original-Segmentierung `N(r)`, gerichtete Skalierung |
| Metrik: Trägheit | [InertiaJacobian](InertiaJacobian.lean) | 12 | Trägheits-Jacobi-Tensor `M_ij = mS δ_ij + (mS³/c²) v_i v_j` (Eigenwerte `mS³`, `mS`, Determinante `m³S⁵`), Differenzierbarkeit des Impulses, bedingte Rekonstruktion `h = (A/m)·M(0)` |
| Metrik: Uhr | [ClockRateReconstruction](ClockRateReconstruction.lean) | 14 | richtungsabhängige quadrierte Uhrenrate `D²(v) = −g₀₀ − (2/c)Σ g₀ᵢ vⁱ − (1/c²)Σ gᵢⱼ vⁱ vʲ`, Polynom zweiten Grades entlang jeder Geraden, Rekonstruktion der Form aus der Uhr |
| Metrik: Uhr | [ClockReconstructionSufficiency](ClockReconstructionSufficiency.lean) | 1 | `clock_reconstruction`: verschwindet die dritte Richtungsableitung einer `C³`-Funktion überall, ist sie die Uhrrate genau einer symmetrischen Metrik |
| Metrik: Brücke | [MetricBridgeForms](MetricBridgeForms.lean) | 11 | invariante symmetrische Bilinearformen (Vierteldrehung → Kreisform, reziproke Skalierung → Lichtkegelform), tetraedrische Phasenmetrik, `D⁻² = D²` nur für `D = 1` |
| Metrik: Brücke | [MetricBridgeSeries](MetricBridgeSeries.lean) | 15 | Reihen der Zweifaktor-Uhr mit ausdrücklichem Restglied (C1, C3, C4), PPN-Lesart `D²(v)`, Eindeutigkeit der Metrik je Lesart (D4) |
| Geometrie | [SegmentationReconstruction](SegmentationReconstruction.lean) | 1 | Bogen-Sehnen-Verhältnis der logarithmischen Spirale: `arcChord R k = 2√(1+k²)/k · tanh(πk/2)` für `R ≠ 0`, `k ≠ 0` |
| Widerlegung | [SpiralScalingCorrectionsErratum](SpiralScalingCorrectionsErratum.lean) | 1 | Negation der ursprünglichen Aussage `scaling_threshold_shifts` |
| Widerlegung | [FivePhaseTorusConjugacyErratum](FivePhaseTorusConjugacyErratum.lean) | 2 | Negation der beiden vertauscht gerichteten Torus-Konjugationen |
| Widerlegung | [CatMapDynamicsErratum](CatMapDynamicsErratum.lean) | 1 | Negation der vertauscht gerichteten Iterierten-Konjugation |
| Widerlegung | [SegmentationReconstructionErratum](SegmentationReconstructionErratum.lean) | 1 | Negation von `arcChord_eq` ohne Voraussetzung an `R` |
| Geometrie | [SegmentationReconstruction2](SegmentationReconstruction2.lean) | 22 | Ableitungen, Bogenintegral, Skaleninvarianz, Grenzwerte π und 2, Fehlerentwicklungen und inverse Segmentierung; alle 22 Zielaussagen des aufgelösten Tores bewiesen |
| Widerlegung | [CatMapDynamicsErgodicErratum](CatMapDynamicsErgodicErratum.lean) | 4 | Formale Widerlegungen der parabolischen Gegenbeispiele und der beiden ursprünglichen Torusbehauptungen |
| Torusdynamik | [CatMapErgodicity](CatMapErgodicity.lean) | 10 | Ergodizität und Mischen unter `det((A^k)ᵀ − I) ≠ 0` für alle `k ≥ 1` sowie acht Spezialisierungen; alle zehn Zielaussagen des aufgelösten Tores bewiesen |
| Analytik | [SpiralScalingBounds](SpiralScalingBounds.lean) | 31 | Spiralquotient `Π(k) = 2·U(π)/D` der Halbdrehung: `2 < Π(k) < π` für `k > 0`, streng fallend, Grenzwerte `π` (`k → 0`) und `2` (`k → ∞`), beidseitige Schranken des Fehlers durch Vielfache von `k²`; `N`-Eck `N·sin(π/N)`; die Paper-Modelle konvergieren nicht gegen `π`; Abbruchbedingung hängt an `s₀`; `2φ ≠ π`. Bewiesen am 19.12.2026 |
| Widerlegung | [SpiralScalingBoundsErratum](SpiralScalingBoundsErratum.lean) | 1 | Negation von `paper_cutoff_insoluble` ohne Voraussetzung `0 < s₀` |

## Trennung in vier Schichten

**1. Bewiesene Algebra und Geometrie.** Jeder Satz der 28 bewiesenen Module gilt unter seinen Voraussetzungen, von
Lean geprüft und von Nanoda nachgerechnet, abhängig nur von `propext`, `Classical.choice`, `Quot.sound`: die
Fibonacci- und Katzabbildungs-Identitäten, die modularen Perioden, die Gitter- und Torus-Konjugation, die
Eigenstruktur des goldenen Operators, die Maßerhaltung, die Trägheits-Identitäten, die Boost-Identitäten, die
Spiralformeln und die Rekonstruktionssätze der Uhrrate.

**2. Geometrische Deutung.** `H` trägt den goldenen Operator mit einem expandierenden Eigenraum (Faktor `φ`, Bild
der Phasenabbildung `Θ`) und einem dazu senkrechten kontrahierenden Eigenraum (Faktor `−φ⁻¹`, für `B²` der Faktor
`φ⁻²`). Auf dem Quotienten `H/L` ist `B²` zur Verdopplung `M ⊕ M` der Arnold-Katzabbildung konjugiert. Die zehn registrierten Aussagen zu Ergodizität und Mischen sind in `CatMapErgodicity` unter ihren jeweils ausdrücklich genannten Matrix- und Determinantenvoraussetzungen bewiesen.

**3. Physikalische Hypothese (nicht hergeleitet).** Welche dieser Ebenen der inneren und der äußeren Segmentierung
entspricht, ist eine Zuordnung, die aus den bewiesenen Sätzen nicht folgt.

**4. Abgeleitete Dynamik und Vorhersage.** Keine. Aus dem Torusautomorphismus folgt keine Bewegungsgleichung. Die
Sätze mit physikalisch klingendem Namen sind bedingte Sätze; ihre Voraussetzungen sind frei:

* `InertiaJacobian.metric_reconstruction`: Unter der relativistischen Teilchenwirkung in einer statischen
  Raumzeit `ds² = −A²c²dt² + h_ij dx^i dx^j` ist die Jacobimatrix des Impulses im Koordinatenruhezustand
  `M(0) = (m/A)·h`, also `h = (A/m)·M(0)`. `h` und `A` sind vorausgesetzt; die Formel sagt, *welche* Information
  der Kern unabhängig liefern müsste, sie liefert sie nicht. Keine zirkuläre Herleitung (die Metrik ist nicht
  gleichzeitig Voraussetzung und Ergebnis), aber auch keine Herleitung der Metrik aus den Phasen.
* `ClockRateReconstruction` und `clock_reconstruction`: Jede `C³`-Funktion mit überall verschwindender dritter
  Richtungsableitung ist die Uhrrate genau einer symmetrischen Metrik. Das ist eine Eindeutigkeits- und
  Existenzaussage über Funktionen auf `Fin 3 → ℝ`; sie besagt nicht, dass eine Uhr diese Funktion hat.
* `EulerPhiTransposition.boost3_lorentz` und `UnitCircleLorentz`: Wird der Skalierungsschritt mit einer Rapidität
  `η = n ln φ` identifiziert, ist die zugehörige Abbildung ein Lorentz-Boost und erhält die Minkowski-Metrik. Das
  ist eine Verträglichkeitsaussage unter einer Identifikation, keine Herleitung der Lorentz-Signatur aus der
  Segmentierung; eine Quantisierung der Geschwindigkeit folgt nicht.
* `RelativePhaseMetric.phaseMetricTensor_*`: `h⁽ᶲ⁾` ist symmetrisch, positiv semidefinit, invariant unter
  gemeinsamer lokaler Phasenverschiebung und hat Rang höchstens 3. Die Kalibrierung (Umrechnung
  dimensionsloser Phasenabstände in Längen) und die Herleitung einer Metrik aus den Phasen sind nicht Teil des
  Moduls.

Aus dem Torusautomorphismus allein wird nicht behauptet: Gravitation, Lorentz-Signatur, Eigenzeit. Die
Gleichungen `h_ij^Phase = h_ij^Trägheit = h_ij^Uhr` und der Anschluss `h^SSZ → h^PPN` sind offene Ziele; bewiesen
ist allein die Eindeutigkeit der Metrik unter je einer Lesart (`MetricBridgeSeries`, D4), nicht ihre Gleichheit.

## Aussagen, die im eingefrorenen Skelett falsch waren

In V25 und PTATG waren neun gesperrte Aussagen falsch. Alle neun sind jetzt formal widerlegt (Negation der ursprünglichen Aussage bewiesen im jeweiligen Erratum-Modul), die korrigierte Aussage ist jeweils bewiesen. Die Korrekturen sind berichtigte Aussagen mit neuen Beweisen, keine Beweise der ursprünglichen Behauptungen.

| Ursprüngliche Aussage | Gegenbeispiel bzw. Grund | Korrektur |
|---|---|---|
| `scaling_threshold_shifts` ohne `ℓ ≤ s₀` | `s₀ = 1`, `ℓ = φ^(3/2)`: links `0`, rechts `1` | Voraussetzung `ℓ ≤ s₀` ergänzt |
| `torus_conjugacy_catM`, `torus_conjugacy_fibQ` (vertauschte Richtung) | widerspricht `conjugation_catM`; Lift `(0, 1/8, 0, 0)`, Koordinate 1: links `1/8`, rechts `0` | Richtung umgekehrt (`B_H² U = U (M ⊕ M)`) |
| `torus_iterate_conjugacy` (vertauschte Richtung) | für `k = 1` wie oben | Richtung umgekehrt |
| `arcChord_eq` ohne Voraussetzung an `R` | `R = 0`, `k = 1`: links `0`, rechts `2√2·tanh(π/2)` | Voraussetzung `R ≠ 0` ergänzt |
| `paper_cutoff_insoluble` ohne Voraussetzung `0 < s₀` | `s₀ = −1`, `ℓ = −2`, `n = 2`: links `−φ² ≈ −2,618`, rechts `−2` | Voraussetzung `0 < s₀` ergänzt (Berichtigung 19.12.2026, 11:15 Uhr; bis dahin stand hier „Sieben … Fünf …") |
| `torusMap_ergodic`, `torusMap_mixing` mit der Hypothese `∀ k ≥ 1, (A^k)ᵀ ≠ 1` | parabolische Matrix `[[1,1],[0,1]]`: keine Potenz ist die Identität, die zweite Koordinate ist aber invariant; die Aussage ist damit falsch | Hypothese `((A^k)ᵀ − 1).det ≠ 0` gefordert; ursprünglich in `CatMapDynamicsErgodicErratum` widerlegt, korrigierte Fassungen in `CatMapErgodicity` bewiesen |

## Aufgelöste Tore

Die beiden am 18.12.2026 eingefrorenen Tore sind am 19.12.2026 durch `SegmentationReconstruction2` und
`CatMapErgodicity` ersetzt. Ihre Dateien bleiben bytegleich im Git-Verlauf; die Zieltypen sind im neuen Replay geprüft. Es gibt in `SSZ-V25` keine offenen Tore mehr.

## Vorgeschichte der Aussagen

Die Aussagen wurden vor der Beweisarbeit festgeschrieben und berichtigt, jeweils bevor der entsprechende Beweis
abgeschlossen war; kein Beweis wurde an eine geänderte Aussage angepasst:

* `FivePhaseTorusConjugacy.goldBH_pow_fib_real`: ursprünglich für alle `k : ℕ`, für `k = 0` falsch; jetzt mit `k + 1`.
* `InertiaJacobian.momentumStatic_hasFDerivAt`: ohne Symmetrieannahme an `h` falsch (Gegenbeispiel `h = E₁₂`,
  `A = m = c = 1`, `v = e₂`); jetzt mit `hᵀ = h`. Alle übrigen Sätze des Moduls sind von der Symmetrie unabhängig.
* **Auto-Binder `φ`.** Die Mathlib-Notation `φ` (= `Real.goldenRatio`) ist eine Scoped-Notation; `open Real` allein
  aktiviert sie nicht. Lean hatte das freie `φ` in 37 Aussagen von fünf Modulen als implizite Variable `{φ : ℝ}`
  gebunden und die Aussagen damit über ein beliebiges reelles `φ` quantifiziert – falsch. Korrigiert durch
  `open scoped goldenRatio`; der Wortlaut der Aussagen blieb unverändert. Die Endfassungen setzen zusätzlich
  `set_option autoImplicit false`.
* Die Determinante, die Inverse, der longitudinale Eigenwert und die positive Definitheit des Trägheits-Tensors
  gelten unter der Bindung `S²(1 − |v|²/c²) = 1`; sie wird als Voraussetzung geführt, nicht stillschweigend eingesetzt.

## Grenzen

* Keine empirische Bestätigung, keine Prioritätsbehauptung, keine unabhängige Modellkritik durch einen anderen
  Modelldienst (`NOT_REVIEWED`): Die Beweisagenten gehören derselben Modellfamilie an wie die Orchestrierung.
  Geprüft ist die Korrektheit der Aussagen unter ihren Voraussetzungen durch Lean, leanchecker und Nanoda – nicht
  ihre physikalische Bedeutung.
* Die vollständige dreidimensionale metrische Struktur ist nicht rekonstruiert (siehe Schicht 4).
* Keine Aussage dieses Ordners stützt eine universelle Grenze „42". Das mathematische `π` bleibt konstant.
* Kein Bezug zur Riemannschen Vermutung; diese steht getrennt in [riemann/ptatg](../../../riemann/ptatg/README.md).
* Die Originale (`SSZ`-Korpus) sind unveränderte Primärquellen; `SpiralScalingCorrections` präzisiert, ersetzt nicht.
