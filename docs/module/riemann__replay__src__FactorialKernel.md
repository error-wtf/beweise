# FactorialKernel.lean

- Quelle: [eigen/riemann/replay/src/FactorialKernel.lean](../../eigen/riemann/replay/src/FactorialKernel.lean)
- Herkunft im Arbeitsbestand: `beweise/RH_RESEARCH/LEAN/FactorialKernel.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `b12994e60db8d0b2246514ebf76700597b91fe1e8cf53b2219793547ec499323`; Arbeitsstand (mtime, UTC): `2026-12-02T11:55:11+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.Analysis.SpecialFunctions.Log.Sum`, `Mathlib.Analysis.SpecialFunctions.Log.Deriv`, `Mathlib.Analysis.Calculus.Deriv.MeanValue`, `Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt`, `Mathlib.Algebra.Order.Floor.Semiring`
- Namespace-Zeilen: `RHResearch.FactorialKernel`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 10 Theorem-Einträge | [`FactorialKernel`](../../eigen/riemann/replay/src/FactorialKernel.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__FactorialKernel.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__FactorialKernel.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 5 Axiomabfragen | [`FactorialKernel`](../../eigen/riemann/replay/src/FactorialKernel.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/FactorialKernel.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 5 Axiomabfragen | [`FactorialKernel`](../../eigen/riemann/replay/src/FactorialKernel.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/FactorialKernel.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `RHResearch.FactorialKernel.baseline`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FactorialKernel.cell_eq_sum`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FactorialKernel.cell_jump`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FactorialKernel.kernel_bounds`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FactorialKernel.log_factorial_eq_vonMangoldt`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Der Zellwert wird aus endlichen Summen von log n und der von-Mangoldt-Teilerverschachtelung gebunden. Die elementare Baseline und Hülle sind Vorwärtskontrolle für den positiven Kern; sie sichern keine Inversenstabilität.

## Einzelaussagen

### `cell_eq_sum` · theorem

[Original, Zeile 15](../../eigen/riemann/replay/src/FactorialKernel.lean#L15). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem cell_eq_sum (n : ℕ) (t : ℝ) :
    cell n t = ∑ j ∈ range n, (1 - (t - log ((j + 1 : ℕ) : ℝ)))
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um); `rfl` (nutzt definitorische Gleichheit).

### `log_factorial_eq_vonMangoldt` · theorem

[Original, Zeile 23](../../eigen/riemann/replay/src/FactorialKernel.lean#L23). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem log_factorial_eq_vonMangoldt (n : ℕ) :
    log (n.factorial : ℝ) =
      ∑ j ∈ range n, ∑ d ∈ (j + 1).divisors, ArithmeticFunction.vonMangoldt d
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `cell_succ` · theorem

[Original, Zeile 29](../../eigen/riemann/replay/src/FactorialKernel.lean#L29). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem cell_succ (n : ℕ) (t : ℝ) :
    cell (n + 1) t - cell n t = 1 - (t - log ((n + 1 : ℕ) : ℝ))
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `cell_jump` · theorem

[Original, Zeile 34](../../eigen/riemann/replay/src/FactorialKernel.lean#L34). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem cell_jump (n : ℕ) :
    cell (n+1) (log ((n+1 : ℕ) : ℝ)) - cell n (log ((n+1 : ℕ) : ℝ)) = 1
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `log_lower` · theorem

[Original, Zeile 38](../../eigen/riemann/replay/src/FactorialKernel.lean#L38). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem log_lower (x : ℝ) (hx : 0 ≤ x) : 2*x/(2+x) ≤ log (1+x)
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `exact` (übergibt einen expliziten Beweisterm); `fun_prop` (beweist Eigenschaften zusammengesetzter Funktionen mittels registrierter Regeln); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `baseline_step` · theorem

[Original, Zeile 75](../../eigen/riemann/replay/src/FactorialKernel.lean#L75). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem baseline_step (n : ℕ) (hn : 0 < n) :
    cell (n+1) (log ((n+1 : ℕ) : ℝ)) - cell n (log (n : ℝ)) =
      1 - (n : ℝ) * log (1 + 1/(n : ℝ))
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `ring` (normalisiert Polynomidentitäten).

### `baseline` · theorem

[Original, Zeile 88](../../eigen/riemann/replay/src/FactorialKernel.lean#L88). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem baseline (n : ℕ) (hn : 0 < n) :
    1 ≤ cell n (log (n : ℝ)) ∧ cell n (log (n : ℝ)) ≤ 1 + log (n : ℝ)/2
```

Im Beweisskript sichtbar: `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik); `by_cases` (führt eine Fallunterscheidung durch); `subst` (eliminiert eine Variable über eine Gleichheit); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um); `constructor` (zerlegt das Ziel über seine Konstruktoren); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `calc` (verkettet Gleichheiten oder Ungleichungen).

### `kernel_bounds` · theorem

[Original, Zeile 118](../../eigen/riemann/replay/src/FactorialKernel.lean#L118). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem kernel_bounds {t : ℝ} (ht : 0 ≤ t) : 0 < kernel t ∧ kernel t ≤ 1+t/2
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `exact` (übergibt einen expliziten Beweisterm); `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions); `rfl` (nutzt definitorische Gleichheit); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `rw` (schreibt mit angegebenen Gleichheiten um); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
