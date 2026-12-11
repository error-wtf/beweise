# LocalArithmetic.lean

- Quelle: [eigen/riemann/replay/src/LocalArithmetic.lean](../../eigen/riemann/replay/src/LocalArithmetic.lean)
- Herkunft im Arbeitsbestand: `beweise/RH_RESEARCH/LEAN/LocalArithmetic.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `0be48e002d980e824cb627ca59d0d9d3fb066f20e96931c2f4aa63cd697e614e`; Arbeitsstand (mtime, UTC): `2026-12-02T12:51:25+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `FactorialKernel`, `Mathlib.MeasureTheory.Integral.Bochner.Basic`, `Mathlib.MeasureTheory.Function.L2Space`, `Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus`, `Mathlib.NumberTheory.ArithmeticFunction.Moebius`
- Namespace-Zeilen: `RHResearch.LocalArithmetic`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 19 Theorem-Einträge | [`LocalArithmetic`](../../eigen/riemann/replay/src/LocalArithmetic.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/RH-Eigen__LocalArithmetic.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/RH-Eigen__LocalArithmetic.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 5 Axiomabfragen | [`LocalArithmetic`](../../eigen/riemann/replay/src/LocalArithmetic.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/LocalArithmetic.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 5 Axiomabfragen | [`LocalArithmetic`](../../eigen/riemann/replay/src/LocalArithmetic.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/LocalArithmetic.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `RHResearch.LocalArithmetic.cell_slopes`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.LocalArithmetic.collapsed_finite_convolution`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.LocalArithmetic.elementary_convolution`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.LocalArithmetic.energy_pairing`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.LocalArithmetic.h_cell_jump`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Stückweise Ableitungen und Sprungdaten des Möbius-Kerns werden mit einer endlichen Faltung und dem L²-Paarungsschritt verbunden. Eine elementare Faltungsidentität ersetzt nicht das dyadische Budget im echten Fenster.

## Einzelaussagen

### `cell_slopes` · theorem

[Original, Zeile 18](../../eigen/riemann/replay/src/LocalArithmetic.lean#L18). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem cell_slopes {t : ℝ} {n : ℕ}
    (hl : (n : ℝ) < exp t) (hu : exp t < (n : ℝ) + 1) :
    HasDerivAt FactorialKernel.kernel (-(n : ℝ)) t ∧
    HasDerivAt hKernel (hKernel t) t
```

Im Beweisskript sichtbar: `filter_upwards` (kombiniert eventuale Aussagen im selben Filter); `exact` (übergibt einen expliziten Beweisterm); `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `rfl` (nutzt definitorische Gleichheit); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um); `constructor` (zerlegt das Ziel über seine Konstruktoren); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `h_cell_jump` · theorem

[Original, Zeile 46](../../eigen/riemann/replay/src/LocalArithmetic.lean#L46). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem h_cell_jump (n : ℕ) :
    hCell (n+1) (log ((n+1 : ℕ) : ℝ)) - hCell n (log ((n+1 : ℕ) : ℝ)) = μ (n+1)
```

Im Beweisskript sichtbar: `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik); `rw` (schreibt mit angegebenen Gleichheiten um); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `elementary_convolution` · theorem

[Original, Zeile 59](../../eigen/riemann/replay/src/LocalArithmetic.lean#L59). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem elementary_convolution (v : ℝ) :
    (∫ u in (0 : ℝ)..v, (1-u) * exp (v-u)) = v
```

Im Beweisskript sichtbar: `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `rfl` (nutzt definitorische Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten); `fun_prop` (beweist Eigenschaften zusammengesetzter Funktionen mittels registrierter Regeln); `rw` (schreibt mit angegebenen Gleichheiten um).

### `collapsed_finite_convolution` · theorem

[Original, Zeile 70](../../eigen/riemann/replay/src/LocalArithmetic.lean#L70). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem collapsed_finite_convolution (t : ℝ) {K : ℕ} (hK : 0 < K) :
    ∑ k ∈ Icc 1 K, (∑ d ∈ k.divisors, (μ d : ℝ)) * (t - log (k : ℝ)) = t
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `energy_pairing` · theorem

[Original, Zeile 83](../../eigen/riemann/replay/src/LocalArithmetic.lean#L83). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem energy_pairing {α : Type*} [MeasurableSpace α] {m : Measure α}
    {f g : α → ℝ} (hf : MemLp f 2 m) (hg : MemLp g 2 m) :
    (∫ x, |f x * g x| ∂m) ≤
      sqrt (∫ x, (f x)^2 ∂m) * sqrt (∫ x, (g x)^2 ∂m)
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
