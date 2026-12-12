# T06, Stufe S: Mollifikation und schwache Kettenregel (Verpflichtung O2)

Stand: 11.12.2026, 16:37 UTC (`date -u`, 2026-12-11T16:37:59Z). Herleitung: ZCode (im Auftrag von Lino und Carmen Casu).
Zugehörige Formalisierung (kernelgeprüft, nur Standardaxiome `propext`, `Classical.choice`, `Quot.sound`;
Nachweislauf 16:36:39–16:37:09Z mit `date -u`: alle vier Module nacheinander ENDE 0, `#print axioms` für jedes Theorem):

| Modul | Inhalt | Theoreme | ENDE | SHA256 |
|---|---|---|---|---|
| `korrektur/M1Morrey.lean` | Majorant w, Lipschitz-Eigenschaften, Reduktion T06 ⇐ (O1) ∧ (O2) | 42 | 0 (10 s) | `16406d5f…` |
| `korrektur/M1Moll.lean` | Mollifikation: S2, S3, S4 | 27 | 0 (10 s) | `aa189c9e…` |
| `korrektur/M1Kette.lean` | S5, S8, (O2), Zusammensetzung | 31 | 0 (8 s) | `3f98759d…` |
| `korrektur/M1T06.lean` | Reduktion: T06 ⇐ Lapse-Würfelschranke | 3 | 0 (2 s) | `7b85279e…` |

## 0. Status (vier getrennte Felder)

| Feld | Stand |
|---|---|
| Behauptung | `MajorantChainRule`: Für jedes Segmentprofil y besitzt w∘y den schwachen Gradienten w′(y)·∇y (w = glatter Majorant der Lapse-Funktion). |
| Historische Implementierung (M0) | Nicht behandelt (Testklasse war zu klein). Nur Archiv, unverändert. |
| Korrigierte Implementierung (M1) | Beweisweg S0–S8 vollständig hergeleitet (dieses Dokument) und formalisiert. **(O2) ist bewiesen.** |
| Formal verifiziert | `SSZ.M1.majorantChainRule : MajorantChainRule` und `SSZ.M1.quartic_positive_infimum_of_morrey_mixed (p) (hO1 : ∀ v g, MorreyMixed v g) : QuarticPositiveInfimumTarget p` (Standardaxiome). T06 hängt in Lean **nur noch an (O1)**; T06 selbst ist damit noch nicht bewiesen. |

## 1. Warum T06 aus (O1) und (O2) folgt (kernelgeprüft)

Für ein Segmentprofil y mit schwachem Gradienten g und quartisch integrierbarem Gewicht:

* |w′|² ≤ 1 und |w′(t)|⁴ ≤ (256/81)·e^{2t} (S6), also
  ∫|g_w|² ≤ ∫|g|² = 8πG·W₂ und ∫|g_w|⁴ ≤ (256/81)·(8πG/ℓ²)·W₄.
* (O1) gibt |w|³ ≤ K·‖g_w‖₂‖g_w‖₄² mit K = 81√3/(16π).
* Wurzel und arithmetisch-geometrisches Mittel (√(ab) ≤ (a+b)/2):
  |w|³ ≤ K·(16/9)·(8πG/ℓ)·√(W₂W₄) ≤ 36√3·(G/ℓ)·(W₂ + W₄).
* v ≤ |w|, also LapseCubeEstimate p (36√3·G/ℓ), und damit T06 (Satz 1.3 des Hauptdokuments).

Konstante **C = 36√3·G/ℓ** (nicht scharf). Der Wert 81√3/32·G/ℓ verlangt die Kettenregel für die
Trunkierung (v = (−z)₊ mit z = min(1, e^{y/2} − 1), |∇v| = ½e^{y/2}|∇y| auf {y < 0}) statt des glatten Majoranten.

## 2. Bausteine

Sei E = ℝ³ = `Fin 3 → ℝ` (Supremumsnorm) mit dem Lebesguemaß. eᵢ = Pi.single i 1.

**S0 (Kerne).** `kern n : ContDiffBump (0 : E)` aus `korrektur/M1Faltung.lean` (rIn = 1/(n+2), rOut = 1/(n+1));
κ_n := (kern n).normed volume. Mathlib liefert: κ_n glatt, κ_n ≥ 0, ∫κ_n = 1, Träger = offene Kugel B(0, 1/(n+1)).
Da 1/(n+1) ≤ 1, liegt der Träger von κ_n für **alle** n in B(0,1).

**S1 (Operator).** M_κ h(x) := ∫ h(z)·κ(x − z) dz (`moll`).

**S2 (Vertauschung, kernelgeprüft).** WeakGradient h g, h lokal integrierbar, κ glatt mit kompaktem Träger.
Dann ist M_κ h überall differenzierbar, (D M_κ h(x))(eᵢ) = M_κ gᵢ(x), und M_κ h ist stetig.
*Beweis.* Sei C := sup‖Dκ‖. Für festes a ist x ↦ h(a)·κ(x − a) überall differenzierbar mit Ableitung h(a)•Dκ(x₀ − a)
und auf B(x₀,1) (C·|h(a)|)-Lipschitz. Auf dem endlichen Maß `volume.restrict (closedBall x₀ (rOut + 1))` ist
a ↦ C·|h(a)| integrierbar. `hasFDerivAt_integral_of_dominated_loc_of_lip` (Mathlib) gibt
HasFDerivAt (M_κ h) D x₀ mit D = ∫ h(a)•Dκ(x₀ − a) da. Die Testfunktion ζ(a) := κ(x₀ − a) ist glatt und kompakt
getragen, (Dζ(a))(eᵢ) = −(Dκ(x₀ − a))(eᵢ). Die schwache Relation liefert
  D(eᵢ) = ∫ h(a)·(Dκ(x₀ − a))(eᵢ) da = −∫ h·(Dζ)(eᵢ) = ∫ gᵢ·ζ = M_κ gᵢ(x₀). ∎
Formal: `hasFDerivAt_moll`, `continuous_moll`, `moll_weak_commute`.

**S3 (nur p = 2 benötigt, kernelgeprüft).** h ∈ L¹, κ ≥ 0, ∫κ = 1, κ stetig, kompakt getragen: ∫ M_κ h = ∫ h.
g ∈ L²: ∫ (M_κ g)² ≤ ∫ g².
*Beweis von ∫ (M_κ g)² ≤ ∫ g².* Fixiere x. Das Maß ν := κ(x − z)·dz ist ein Wahrscheinlichkeitsmaß. Jensen
(Mathlib `ConvexOn.map_integral_le`, `Even.convexOn_pow`) für die konvexe Funktion t ↦ t²:
  (M_κ g(x))² = (∫ g(z) dν(z))² ≤ ∫ g(z)² dν(z) = ∫ g(z)²·κ(x − z) dz.
Integration über x, Fubini (`integrable_prod_iff'`, `integral_integral_swap`) und ∫κ = 1 (Translationsinvarianz):
  ∫ (M_κ g)² dx ≤ ∫ g(z)²·(∫ κ(x − z) dx) dz = ∫ g². ∎
Formal: `integral_moll_eq`, `integral_moll_sq_le`.

**S4 (L²-Konvergenz, kernelgeprüft).** f ∈ L². Dann ∫ (M_{κ_n} f − f)² → 0.
*Beweis.* Sei ε > 0, ε₁ := min(ε/2, 1). Nach Mathlib (`MemLp.exists_hasCompactSupport_eLpNorm_sub_le`, umgerechnet über
`eLpNorm_two_sq`) gibt es ein stetiges F mit kompaktem Träger und ∫ (f − F)² ≤ (ε₁/8)². Sei g := f − F, B := ∫|F|,
η := ε₁/(16(B+1)). F ist gleichmäßig stetig (`Continuous.uniformContinuous_of_tendsto_cocompact`); sei δ mit
|F(a) − F(b)| ≤ η für ‖a − b‖ ≤ δ. Für n mit rOut ≤ δ (`integral_sq_moll_sub_le`):
  ∫ (M_{κ_n} F − F)² ≤ η·2B ≤ ε₁/4.
Linearität (`moll_sub`), |M_κ F − F| ≤ η (`abs_moll_sub_le_of_uniform`) und |M_κ g|² ≤ M_κ(g²) (Jensen, wie in S3) geben
punktweise (M_κ f − f)² ≤ 2(M_κ F − F)² + 4(M_κ g)² + 4g², also nach Integration und S3
  ∫ (M_{κ_n} f − f)² ≤ ε₁/4 + 8·∫ g² ≤ ε₁/4 + ε₁/8 < ε. ∎
Formal: `tendsto_integral_sq_moll_sub`.

**S5 und S8 (Kettenregel und Grenzübergang, kernelgeprüft).** y ∈ L⁶, WeakGradient y g, gᵢ ∈ L²; φ glatt mit
|φ| ≤ 2, φ Lipschitz (Konstante 1), φ′ Lipschitz (Konstante 4), |φ′| ≤ 4. Dann hat φ∘y den schwachen Gradienten φ′(y)·g.
*Beweis.* u := y, u_n := M_{κ_n} u, v_{i,n} := M_{κ_n} gᵢ.
 1. Klassische Ableitung (S2): u_n ist überall differenzierbar, ∂ᵢu_n = v_{i,n}. Kettenregel (∂ᵢ(φ∘u_n) = φ′(u_n)·v_{i,n};
    `partialD_lapseMajorant_comp`, `fderiv_moll_eq`).
 2. Partielle Integration der gemäßigten Profile (Mathlib `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable`):
      ∫ φ(u_n)·∂ᵢtest = −∫ φ′(u_n)·v_{i,n}·test   für alle n.      (5.1)
    Integrierbarkeit: |φ| ≤ 2, |φ′| ≤ 4, v_{i,n} ∈ L² (S3), test und ∂ᵢtest stetig mit kompaktem Träger.
 3. Abschneiden. Sei K := Träger test, R₀ mit K ⊂ B̄(0,R₀), u·1_B := u auf B(0, R₀+2), sonst 0. Da L⁶ ⊂ L² auf
    endlichen Maßen (Mathlib `MemLp.mono_exponent`), liegt u·1_B in L². Für x ∈ K und alle n ist
      M_{κ_n} u(x) = M_{κ_n}(u·1_B)(x)     und     (u·1_B)(x) = u(x),
    denn der Träger von κ_n liegt in B(0,1) (`moll_eq_moll_cut`, `cutBall_eq`). Nach S4 gilt also
      E_n := ∫ (M_{κ_n}(u·1_B) − u·1_B)² → 0, und auf K ist u_n − u = M_{κ_n}(u·1_B) − u·1_B.
 4. Young-Ungleichung mit Parameter (ohne Wurzeln): für alle a, b ∈ ℝ und δ > 0 ist
      2|ab| ≤ δ⁻¹a² + δb²      (aus δ·(|a| − δ|b|)² ≥ 0).
 5. Grenzwert. Es ist 2|φ(u_n) − φ(u)|·|∂ᵢtest| ≤ δ⁻¹(u_n − u)² + δ(∂ᵢtest)² auf K (Lipschitz), und beide Terme
    verschwinden außerhalb K. Integration und Schritt 4/integrale Form geben
      2|∫ (φ(u_n) − φ(u))·∂ᵢtest| ≤ δ⁻¹E_n + δ·∫(∂ᵢtest)²   für jedes δ > 0.
    Ist außerdem ∫ w_n² ≤ C, so liefert dasselbe mit a := 4(u_n − u)·(bis auf Vorzeichen), b := w_n:
      2|∫ (φ′(u_n) − φ′(u))·w_n| ≤ δ⁻¹·16·E_n + δ·C.
    Wählt man zu ε > 0 zunächst δ := ε/(C+1) und dann n mit E_n < ε·δ/17, so ist die rechte Seite < 2ε
    (`two_mul_abs_le_sq_split`, `two_abs_integral_le_sq_split`, `tendsto_integral_zero_of_sq_split`).
 6. Anwendung auf (5.1). Die linke Seite konvergiert gegen ∫ φ(u)·∂ᵢtest (Schritt 5 mit w ≡ 1 auf K). Die rechte
    Seite wird zerlegt:
      φ′(u_n)v_{i,n}test − φ′(u)gᵢtest = (φ′(u_n) − φ′(u))·(v_{i,n}test) + φ′(u)·(v_{i,n} − gᵢ)·test.
    Erster Summand: Schritt 5 mit w_n := v_{i,n}·test; wegen |test| ≤ M auf K (Kompaktheit) ist
    ∫ (v_{i,n}test)² ≤ M²·∫ v_{i,n}² ≤ M²·∫ gᵢ² (S3). Zweiter Summand: Young mit a := 4(v_{i,n} − gᵢ), b := test und
    S4 für gᵢ ∈ L²: ∫ (M_{κ_n}gᵢ − gᵢ)² → 0. Beide Integrale gehen gegen 0.
 Also gilt (5.1) im Limes: ∫ φ(u)·∂ᵢtest = −∫ φ′(u)·gᵢ·test. ∎
Formal: `integral_mul_fderiv_eq_neg_of_sq`, `integral_lapse_moll_eq_neg`, `integrable_tendsto_integral_sub_mul_of_memLp_six`,
`integrable_tendsto_integral_lapseDeriv_mul_sub`, `majorantChainRule`.
Bemerkung: Mathematisch ist die Komposition eines schwachen Gradienten mit einer Lipschitz-Funktion klassisches
Wissen; eigenständig sind hier Herleitung (insbesondere Abschneiden und Young mit Parameter statt Hölder auf K)
und vollständiger Formalisierungsbeweis.

**S6 (Majorant, kernelgeprüft).** w(t) = (1 − e^{t/2})·2/(1 + e^t).
 (i) (1 − e^{t/2})₊ ≤ |w(t)|;  (ii) |w(t)| ≤ 2 und |w(t)| ≤ 2|t| für |t| ≤ 1, also |w|⁶ ≤ 64·t⁶;
 (iii) w′(t) = e^{t/2}(e^t − 2e^{t/2} − 1)/(1 + e^t)², |w′| ≤ 1;  (iv) |w′(t)|⁴ ≤ (256/81)·e^{2t}.
*Beweis von (iii), (iv).* Mit s = e^{t/2} > 0 ist w′ = s(s² − 2s − 1)/(1 + s²)². Es gilt
  s·|s² − 2s − 1| ≤ (1 + s²)²     (für s ≤ 1 mit s² ≤ s, für s ≥ 1 mit s³(s − 1) ≥ 0)
und 3·|s² − 2s − 1| ≤ 4·(1 + s²)² (beide Seiten sind Polynomungleichungen: 0 ≤ 1 − 6s + 11s² + 4s⁴
und 0 ≤ 7 + 6s + 5s² + 4s⁴). Letzteres hoch 4: 81|w′|⁴·(1+s²)⁸·… ≤ 256·s⁴ = 256·e^{2t}. ∎

**S7 (Lipschitz, kernelgeprüft).** w ist 1-Lipschitz und w′ ist 4-Lipschitz.
*Beweis.* w ist 1-Lipschitz nach dem Mittelwertsatz aus (iii) (Mathlib `lipschitzWith_of_nnnorm_deriv_le`). Für w′: mit
s = e^{t/2} ist w″(t) = (−s⁵ + 4s⁴ + 6s³ − 4s² − s)/(2(1 + s²)³). Für s ≥ 0 ist
s⁵ + 4s⁴ + 6s³ + 4s² + s ≤ 8(1 + s²)³ (denn s⁵ ≤ s⁶ + s⁴, 6s³ ≤ 3s⁴ + 3s², s ≤ (s² + 1)/2), also |w″| ≤ 4,
und der Mittelwertsatz gibt die Behauptung. In `M1Kette.lean` als absolute Differenzen: `abs_sub_lapseMajorant_le`,
`abs_sub_lapseMajorantDeriv_le`. ∎

**S8 ((O2), kernelgeprüft).** S5 mit φ = w (S6, S7) liefert `SSZ.M1.majorantChainRule : MajorantChainRule`. ∎

## 3. Mathlib-Protokoll (geprüft an der gepinnten Version, 11.12.2026)

Fremde Vorleistungen, die in `M1Moll.lean` und `M1Kette.lean` verwendet wurden (vollständigen Typ gelesen,
Voraussetzungen einzeln nachgewiesen):

* `hasFDerivAt_integral_of_dominated_loc_of_lip` (Wurzel-Namespace, `Analysis/Calculus/ParametricIntegral.lean`):
  `hs : s ∈ 𝓝 x₀`, `hF_meas`, `hF_int : Integrable (F x₀)`, `hF'_meas`, `h_lip : ∀ᶐ a, LipschitzOnWith (‖bound a‖₊) (F · a) s`,
  `bound_integrable`, `h_diff : ∀ᶐ a, HasFDerivAt (F · a) (F' a) x₀` ⟹ `Integrable F' ∧ HasFDerivAt (fun x ↦ ∫ a, F x a ∂μ) (∫ a, F' a ∂μ) x₀`.
  Angewandt auf `volume.restrict (closedBall x₀ (rOut + 1))`, s := closedBall x₀ 1, bound a := C·|f a|.
* `Convex.lipschitzOnWith_of_nnnorm_fderiv_le` (`Analysis/Calculus/MeanValue.lean`): Beschränktheit von Dκ ⟹ Lipschitz auf konvexen Mengen.
* `ConvexOn.map_integral_le` (`Analysis/Convex/Integral.lean`) und `Even.convexOn_pow` (`Analysis/Convex/Mul.lean`):
  Jensen für Wahrscheinlichkeitsmaße; hier für t ↦ t² auf ν = κ(x − ·)·dz.
* `MeasureTheory.integrable_prod_iff'`, `integral_integral_swap` (`MeasureTheory/Integral/Prod.lean`): Fubini.
* withDensity-API (`MeasureTheory/Measure/WithDensity.lean`): `integrable_withDensity_iff_integrable_smul₀'`,
  `integral_withDensity_eq_integral_toReal_smul₀`, `Measure.withDensity_apply`, `Measure.restrict_univ`, `integral_indicator`.
* `MemLp.exists_hasCompactSupport_eLpNorm_sub_le` (`MeasureTheory/Function/ContinuousMapDense.lean`):
  `p ≠ ∞` ⟹ ∃ g, stetig, kompakt getragen, MemLp, eLpNorm (f − g) p ≤ ε. Angewandt für p = 2.
  **`MeasureTheory.MemLp.exist_sub_eLpNorm_le` ist in dieser Version nicht zugreifbar**; die kompakt getragene Version genügt.
* `Continuous.uniformContinuous_of_tendsto_cocompact` (`Topology/UniformSpace.lean`): gleichmäßige Stetigkeit kompakt getragener
  stetiger Funktionen.
* `ContDiffBump.normed` (`Analysis/Calculus/BumpFunction/Normed.lean`): `contDiff_normed`, `nonneg_normed`, `integral_normed`,
  `support_normed_eq`, `hasCompactSupport_normed`.
* `integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable` (Wurzel-Namespace, `Analysis/Calculus/LineDeriv/IntegrationByParts.lean`), vollständiger Typ:
  `[NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {μ : Measure E} [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure]`
  `[NormedField 𝕜] [NormedAlgebra ℝ 𝕜] {f g : E → 𝕜} {v : E}`, `Integrable (fun x ↦ fderiv ℝ f x v * g x)`,
  `Integrable (fun x ↦ f x * fderiv ℝ g x v)`, `Integrable (fun x ↦ f x * g x)`,
  `∀ x ∈ tsupport g, DifferentiableAt ℝ f x`, `∀ x ∈ tsupport f, DifferentiableAt ℝ g x`
  ⟹ `∫ x, f x * fderiv ℝ g x v ∂μ = -∫ x, fderiv ℝ f x v * g x ∂μ`. Hier μ = volume auf ℝ³ (additives Haar-Maß, endlichdimensional).
* `HasFDerivAt.comp`, `HasDerivAt.hasFDerivAt` (Ableitung `toSpanSingleton ℝ c`), `ContinuousLinearMap.toSpanSingleton_apply`
  (`Analysis/Calculus/FDeriv/Comp.lean`, `Deriv/Basic.lean`): Kettenregel ∂ᵢ(φ∘u) = φ′(u)·∂ᵢu. `HasDerivAt.comp` verlangt einen
  Körper als Definitionsbereich und ist für E = ℝ³ **nicht** anwendbar.
* `MemLp.mono_exponent` (`MeasureTheory/Function/LpSeminorm/CompareExp.lean`): `[IsFiniteMeasure μ]` ⟹ MemLp f q μ → p ≤ q → MemLp f p μ;
  `eLpNorm_restrict_eq_of_support_subset` (`LpSeminorm/Basic.lean`): `AEStronglyMeasurable f μ → support f ⊆ s → eLpNorm f p (μ.restrict s) = eLpNorm f p μ`;
  `measure_ball_ne_top` (Wurzel), `isFiniteMeasure_restrict : IsFiniteMeasure (μ.restrict s) ↔ μ s ≠ ∞`.
* `IsCompact.bddAbove_image` (`Topology/Order/Compact.lean`): Beschränktheit auf kompakten Mengen.
* `integrable_norm_iff`, `Integrable.bdd_mul`, `MemLp.integrable_mul`, `integral_mono_ae`, `abs_integral_le_integral_abs`
  (ohne Integrierbarkeitsvoraussetzung), `memLp_two_iff_integrable_sq`.
* `lipschitzWith_of_nnnorm_deriv_le` (in `M1Morrey.lean`, für S7).

Gesucht und **nicht vorhanden bzw. nicht anwendbar**: Konvergenz der Mollifikation in der Lᵖ-Norm; globale
Young-Ungleichung (p,1); Differenzierbarkeit von f⋆κ für lokal integrierbares f; Kettenregeln für schwache Gradienten;
Poincaré; Morrey (L^∞-Schranke durch Lᵖ-Gradienten); W^{1,p}-Räume in klassischer Definition. (Das Verzeichnis
`Analysis/Convolution/` und die Datei `ApproxIdentity.lean` existieren in dieser Version nicht; die Faltung liegt in
der Einzeldatei `Analysis/Convolution.lean`.)

**Korrektur vom 11.12.2026 (nach gründlicherer Suche, Protokoll in `M1_T06_MorreyMixed.md`, Abschnitt 6):** In dieser
Version gibt es sehr wohl `Analysis/FunctionalSpaces/SobolevInequality.lean` (Gagliardo–Nirenberg–Sobolev für kompakt
getragene C¹-Funktionen), `Analysis/Distribution/Sobolev.lean` und `BesselPotentialSpace.lean` (H^{s,p} temperierter
Distributionen) sowie in `Analysis/Convolution.lean` die Abschätzung `enorm_convolution_le` (Lᵖ ⋆ L^q → L^∞ für
konjugierte Exponenten). Die Formulierung „klassische Sobolev-Räume … nicht vorhanden“ war zu pauschal. Für (O2) wurden
diese Sätze nicht benötigt; die dort eigenen Bausteine (Differentiation unter dem Integral, Vertauschung, L²-Konvergenz,
Kettenregel) bleiben eigene Leistung.

## 4. Aufbau der Formalisierung

* `korrektur/M1Morrey.lean` (S6, S7, Reduktion): `lapseMajorant`, `lapseMajorantDeriv`, `morreyGrad`, `MorreyMixed` (O1, Aussage),
  `MajorantChainRule` (O2, Aussage), `lapse_cube_estimate_of_morrey`, `quartic_positive_infimum_of_obligations`.
* `korrektur/M1Moll.lean` (S2–S4): `moll`, `mollDeriv`, `hasFDerivAt_moll`, `moll_weak_commute`, `integral_moll_eq`,
  `integral_moll_sq_le`, `eLpNorm_two_sq`, `exists_continuous_compact_approx`, `integral_sq_moll_sub_le`,
  `tendsto_integral_sq_moll_sub`.
* `korrektur/M1Kette.lean` (S5, S8): Lipschitz-Abschätzungen; Integrierbarkeits-Hilfssätze; Young mit Parameter
  `two_mul_abs_le_sq_split`, Integralform `two_abs_integral_le_sq_split`, Grenzwertlemma `tendsto_integral_zero_of_sq_split`;
  `partialD_lapseMajorant_comp`, `integral_mul_fderiv_eq_neg_of_sq`, `fderiv_moll_eq`, `integral_lapse_moll_eq_neg` (5.1);
  `cutBall`, `memLp_two_cut_ball`, `moll_eq_moll_cut`, `cutBall_eq` (Abschneiden);
  `integrable_tendsto_integral_sub_mul_of_memLp_six`, `integrable_tendsto_integral_lapseDeriv_mul_sub` (Grenzwertschritt);
  `majorantChainRule`, `quartic_positive_infimum_of_morrey_mixed`.

## 5. Verworfene Wege (Gegenproben)

* **|w′(t)|⁴ ≤ e^{2t} ist falsch.** Für s = e^{t/2} = 1/2 ist |w′|⁴/e^{2t} = (|s² − 2s − 1|/(1 + s²)²)⁴ > 1.
  Der Lean-Beweis schlug fehl; korrekt ist die Faktor-256/81-Schranke.
* **|w′| ≤ 4 (erste Fassung) ist zu schwach** (Konstante 2592√3 statt 36√3); nachgeschärft auf |w′| ≤ 1.
* **Der alte Majorant η(t) = 8/(4 + e^t) ist für y ∈ L⁶ nicht zulässig.** η∘y ∈ L² braucht ∫_{y ≤ 0} 1 < ∞, aber die Menge
  {y = 0} kann unendliches Maß haben; L⁶ impliziert weder L² noch L¹.
* **Dominierende Konvergenz für g_{i,n} → gᵢ ohne Lᵖ-Konvergenz** scheitert an der fehlenden integrierbaren Majorante
  (die Hardy–Littlewood-Funktion ist in Mathlib nicht als Lᵖ-Schranke verfügbar). Deshalb S3/S4.
* **Ohne Lipschitz-Eigenschaft von φ′** ist der Term ∫|φ′(y_n) − φ′(y)||g_{i,n}| nicht durch L²(K)-Konvergenz kontrollierbar; darum S7.
* **Globale L²-Konvergenz der Mollifikation für y ∈ L⁶ ist falsch.** Beispiel (x = (x′, x₁), x′ ∈ ℝ²):
  y(x′, x₁) := |x₁|^{−β}·1_{|x₁| ≤ 1}·(1+|x′|)^{−α} mit 0 ≤ β < 1/6 und 1/3 < α ≤ 1.
  ∫ y⁶ = (∫_{|x₁| ≤ 1} |x₁|^{−6β})·(∫_{ℝ²} (1+|x′|)^{−6α}) < ∞, aber ∫ y² ≥ (∫_{|x₁| ≤ 1} |x₁|^{−2β})·(∫_{ℝ²} (1+|x′|)^{−2α}) = ∞
  für α ≤ 1. Für jeden festen Kern κ mit Radius r ist M_κ y auf der Schicht |x₁| ≤ r/2 durch c·(1+|x′|)^{−α} beschränkt
  (β < 1), während y dort wie |x₁|^{−β} wächst; also ∫ (M_κ y − y)² ≥ c′·∫_{ℝ²} (1+|x′|)^{−2α} dx′ = ∞.
  Deshalb Abschneiden auf den Träger der Testfunktion (Schritt 3 von S5/S8) statt S4 für y selbst.
* **Hölder auf K mit Faktoren |K|^{5/6}, |K|^{1/2}** (erste Fassung von S5): verlangt Maße von Kompakta und Wurzeln;
  ersetzt durch Young mit Parameter δ, das beides vermeidet und die freie Wahl von δ als Grenzwertargument nutzt
  (zu ε > 0 zuerst δ, dann n).
* **`HasDerivAt.comp` für u : ℝ³ → ℝ**: nicht anwendbar (Definitionsbereich muss Körper sein); `HasFDerivAt.comp` mit
  `toSpanSingleton` verwenden.
* **`integral_add` in Pi-Add-Form** wird von `rw`/`exact` nicht mit ∫ (f x + g x) unifiziert; eigene Summenregel
  `integral_add_lambda` in Lambda-Form (dasselbe Mathlib-Lemma).
* **Überflüssige Hypothesen** in der Integralform der Young-Ungleichung (0 < δ, c, d ≥ 0, Messbarkeit von p, q) und im
  Grenzwertlemma (Stetigkeit von test) wurden nach Linter-Hinweis aus den Aussagen entfernt.
