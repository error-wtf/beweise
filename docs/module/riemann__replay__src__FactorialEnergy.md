# FactorialEnergy.lean

- Quelle: [eigen/riemann/replay/src/FactorialEnergy.lean](../../eigen/riemann/replay/src/FactorialEnergy.lean)
- Herkunft im Arbeitsbestand: `beweise/RH_RESEARCH/LEAN/FactorialEnergy.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `c00cde4efb673c18f8af0a6ebd72b10da5faab686d7dc95c34db0de0844ae3c1`; Arbeitsstand (mtime, UTC): `2026-12-02T11:56:02+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `FactorialKernel`, `Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral`, `Mathlib.MeasureTheory.Function.Floor`, `Mathlib.RingTheory.PowerSeries.Inverse`, `Mathlib.Analysis.InnerProductSpace.l2Space`
- Namespace-Zeilen: `RHResearch.FactorialKernel`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 8 Theorem-Einträge | [`FactorialEnergy`](../../eigen/riemann/replay/src/FactorialEnergy.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/RH-Eigen__FactorialEnergy.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/RH-Eigen__FactorialEnergy.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 5 Axiomabfragen | [`FactorialEnergy`](../../eigen/riemann/replay/src/FactorialEnergy.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/FactorialEnergy.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 5 Axiomabfragen | [`FactorialEnergy`](../../eigen/riemann/replay/src/FactorialEnergy.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/FactorialEnergy.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `RHResearch.FactorialKernel.formal_inverse`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FactorialKernel.formal_inverse_coeff`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FactorialKernel.hilbertBasis_parseval`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FactorialKernel.kernel_weighted_tail`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FactorialKernel.majorant_integral`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Der exponentielle Integralausdruck kontrolliert die gewichtete Tail-Norm. Parseval identifiziert die Norm in einer Hilbertbasis; formale Reiheninversion liefert Rekursionen für Koeffizienten. Eine formale inverse Reihe ist noch kein konvergenter analytischer Kehrwert auf der ganzen Scheibe.

## Einzelaussagen

### `weightIntegrable` · theorem

[Original, Zeile 12](../../eigen/riemann/replay/src/FactorialEnergy.lean#L12). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem weightIntegrable (p : ℕ) :
    IntegrableOn (fun t : ℝ => t^p * exp (-t)) (Set.Ioi 0)
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `weightLimit` · theorem

[Original, Zeile 19](../../eigen/riemann/replay/src/FactorialEnergy.lean#L19). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem weightLimit (p : ℕ) : Tendsto (fun t : ℝ => t^p * exp (-t)) atTop (𝓝 0)
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `majorant_integrable` · theorem

[Original, Zeile 23](../../eigen/riemann/replay/src/FactorialEnergy.lean#L23). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem majorant_integrable :
    IntegrableOn (fun t : ℝ => (1+t/2)^2 * exp (-t)) (Set.Ioi 0)
```

Im Beweisskript sichtbar: `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `majorant_integral` · theorem

[Original, Zeile 32](../../eigen/riemann/replay/src/FactorialEnergy.lean#L32). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem majorant_integral {T : ℝ} (hT : 0 ≤ T) :
    (∫ t in Set.Ioi T, (1+t/2)^2 * exp (-t)) = exp (-T) * (T^2+6*T+10)/4
```

Im Beweisskript sichtbar: `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `rfl` (nutzt definitorische Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten); `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `rw` (schreibt mit angegebenen Gleichheiten um).

### `kernel_weighted_tail` · theorem

[Original, Zeile 54](../../eigen/riemann/replay/src/FactorialEnergy.lean#L54). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem kernel_weighted_tail {T : ℝ} (hT : 0 ≤ T) :
    IntegrableOn (fun t : ℝ => kernel t ^ 2 * exp (-t)) (Set.Ioi T) ∧
    (1/2 : ℝ) * (∫ t in Set.Ioi T, kernel t ^ 2 * exp (-t)) ≤
      exp (-T) * (T^2+6*T+10)/8
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `filter_upwards` (kombiniert eventuale Aussagen im selben Filter); `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `hilbertBasis_parseval` · theorem

[Original, Zeile 80](../../eigen/riemann/replay/src/FactorialEnergy.lean#L80). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem hilbertBasis_parseval {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (B : HilbertBasis ℕ ℝ E) (x : E) :
    HasSum (fun k => (@inner ℝ E _ (B k) x)^2) (@inner ℝ E _ x x)
```

Im Beweisskript sichtbar: `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `rw` (schreibt mit angegebenen Gleichheiten um).

### `formal_inverse` · theorem

[Original, Zeile 88](../../eigen/riemann/replay/src/FactorialEnergy.lean#L88). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem formal_inverse {K : Type*} [Field K] (B : PowerSeries K)
    (hB : PowerSeries.constantCoeff B ≠ 0) : B * B⁻¹ = 1
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `formal_inverse_coeff` · theorem

[Original, Zeile 92](../../eigen/riemann/replay/src/FactorialEnergy.lean#L92). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem formal_inverse_coeff {K : Type*} [Field K] (b : ℕ → K) (n : ℕ) :
    let D : PowerSeries K
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
