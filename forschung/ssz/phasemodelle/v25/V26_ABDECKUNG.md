# V26 – Sagnac Geometric Closure: Abdeckungsmatrix gegen den bestehenden Repo-Stand

Diese Übersicht trennt strikt zwischen:
- **Bereits im zentralen Replay (`STRENG_NANODA`) bewiesen** (wiederverwendet, nicht dupliziert),
- **Neu in `beweisversuche/V26_SagnacClosure/` kernelgeprüft** (außerhalb des Voll-Replays),
- **Weiterhin offen** (insbesondere physikalische Selektions- und Uhrenkalibrierungsfragen).

| V26-Modul | Gegenstand | Vorhandene Abdeckung im Repo | Status |
|---|---|---|---|
| A (`SagnacUnitCircle`) | Positive Laufzeiten $(a,b) \leftrightarrow (\beta, D, q)$, Einheitskreis | `V25/SagnacAberration.lean` (`physical_range`, `measured_circle`, `ratio_circle`, `clock_factor`) & `SagnacFactorization.lean` | großteils `STRENG_NANODA`; explizite `Equiv`-Verpackung optional |
| B (`SagnacRapidityEquivalence`) | $I(\beta)$, $\eta = \beta I(\beta) = \log q$, $\tanh/\operatorname{sech}$ | `CarmenCore/RapidityChart.lean` & `V25/SagnacAberration.lean` (`isotropic_ratio`) | `STRENG_NANODA` (Kernidentitäten) |
| C (`DirectedTimeLorentz`) | Reziproke Nullkegelmatrix $\Lambda(a,b)$ ohne explizites $\gamma$ | `V25/UnitCircleLorentz.lean` & `V25/SagnacAberration.lean` (`passive_cone`) | `STRENG_NANODA` (Kernidentitäten); Unabhängigkeit von $k(\beta)=1$ als Anti-Zirkularitätsfrage getrennt |
| D (`DirectedTimeComposition`) | Möbius-Addition, Rapiditäts-Addition, Boost-Gruppe | `V25/UnitCircleTransition.lean`, `V25/UnitCircleLorentz.lean` | `STRENG_NANODA` (kollinear) |
| E (`DirectedTimeAberration`) | 3D-Lichtaberration aus $(t_+, t_-)$ | `V25/SagnacAberration.lean` (`aberration`) | `STRENG_NANODA` (Normerhaltung & positiver Nenner) |
| F (`GoldenSagnacCircle`) | $\varphi$-Skalierung, $\beta_1 = 1/\sqrt{5}$, $D_1 = 2/\sqrt{5}$ | `V25/SagnacAberration.lean` (`golden_times`, `golden_step`), `V25/EulerPhiTransposition.lean` | `STRENG_NANODA` (für $n=1$); höhere Indizes & keine physikalische Quantisierungsbehauptung |
| **G (`SagnacTraversalVariance`)** | **Gewichteter Varianzsatz (endlich & Integral), Gegenbeispiel, Nicht-Eindeutigkeit** | **Neu:** [`SagnacTraversalVariance.lean`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/SagnacTraversalVariance.lean) ([Doku](V26_SagnacTraversalVariance.md)) | **kernelgeprüft (`-DwarningAsError=true`, 0 `sorry`, Standardaxiome)** |
| **J1–J5 (`EulerSagnacController`)** | **Cayley-Rekonstruktion, `Equiv`, `HasDerivAt`-Controller, `J`/`K`-Nichtähnlichkeit, goldene Spirale, `eulerComp`** | **Neu:** [`EulerSagnacController.lean`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/EulerSagnacController.lean) ([Doku](V26_EulerSagnacController.md)) | **kernelgeprüft (`-DwarningAsError=true`, 0 `sorry`, Standardaxiome)** |
| **J6 (`EulerClosureGate`)** | **9-Zertifikate-Abschlussgate `eulerMathematicalClosure_holds`** | **Neu:** [`EulerClosureGate.lean`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/EulerClosureGate.lean) ([Doku](V26_EulerClosureGate.md)) | **kernelgeprüft (`-DwarningAsError=true`, 0 `sorry`, Standardaxiome)** |
| **Dual (`DualEulerReconstruction`)** | **`D_rel` vs. `D_sum`, Varianzdefekt `V`, `z_rel`/`z_sum`, Gegenbeispiel `V < 0`** | **Neu:** [`DualEulerReconstruction.lean`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/DualEulerReconstruction.lean) ([Doku](V26_DualEulerReconstruction.md)) | **kernelgeprüft (`-DwarningAsError=true`, 0 `sorry`, Standardaxiome, 13/13)** |
| **Multi (`MultidimensionalEulerController`)** | **Richtung `α` vs. `θ_E`, `S³₊`-Bijektion, Singularität bei `β=0`, Relativistic-Preset** | **Neu:** [`MultidimensionalEulerController.lean`](../../../abdeckung/dossiers/beweisversuche/V26_SagnacClosure/MultidimensionalEulerController.lean) ([Doku](V26_MultidimensionalEulerController.md)) | **kernelgeprüft (`-DwarningAsError=true`, 0 `sorry`, Standardaxiome, 5/5)** |
| H (`SagnacMetricBridge`) | Abgleich $h^{(\Phi)}, h^{(M)}, h^{(D)}, h^{(\mathrm{Sagnac})}$ | `V25/ClockRateReconstruction.lean`, `ClockReconstructionSufficiency.lean`, `RelativePhaseMetric.lean`, `InertiaJacobian.lean`, `MetricBridgeForms.lean`, `MetricBridgeSeries.lean` | Teilwege `STRENG_NANODA`; gemeinsame dynamische Herleitung **offen** |
| I (Anti-Zirkularität) | Selektion von $D_{\mathrm{in}} = 1/\cosh\eta$ aus Carmens Core | `SagnacFactorization.lean` (Galileisches Gegenbeispiel $D=1$) | **physikalische Selektion weiterhin offen** |
| V16–V18 Korrelationen | $G_{ij}$, $\operatorname{spec}(G)=(0,4/3,4/3,4/3)$, Alternanzmode $h=f^2-g^2$ | `v16/Correlation.lean`, `v17/`, `v18/` | im zentralen Replay `STRENG_NANODA` |
