# CausalVolterra.lean

- Quelle: [eigen/riemann/replay/src/CausalVolterra.lean](../../eigen/riemann/replay/src/CausalVolterra.lean)
- Herkunft im Arbeitsbestand: `beweise/RH_RESEARCH/LEAN/CausalVolterra.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `fd32a0e3e233b0b4cf3892c8b0585030d08866a67d38bed9a3ee69aca7888528`; Arbeitsstand (mtime, UTC): `2026-12-02T15:32:27+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `LocalVolterra`
- Namespace-Zeilen: `RHResearch.CausalVolterra`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 26 Theorem-Einträge | [`CausalVolterra`](../../eigen/riemann/replay/src/CausalVolterra.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__CausalVolterra.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__CausalVolterra.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 5 Axiomabfragen | [`CausalVolterra`](../../eigen/riemann/replay/src/CausalVolterra.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/CausalVolterra.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 5 Axiomabfragen | [`CausalVolterra`](../../eigen/riemann/replay/src/CausalVolterra.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/CausalVolterra.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `RHResearch.CausalVolterra.causal_pair`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.CausalVolterra.factorial_moebius_convolution`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.CausalVolterra.h_expansion`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.CausalVolterra.kernel_expansion`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.CausalVolterra.pair_integrable`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Die kausale Stütze wird durch einen Indikator repräsentiert. Für t ≥ 0 werden die endlichen Summen in das Paarintegral eingesetzt und über das Produkt der Indizes gruppiert; die Teilersumme kollabiert über die Möbius-Identität. Das Ergebnis ist die konkrete Faltung, keine Abschätzung ihrer inversen Koeffizienten.

## Einzelaussagen

### `pair_indicator` · theorem

[Original, Zeile 11](../../eigen/riemann/replay/src/CausalVolterra.lean#L11). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem pair_indicator (t a d c : ℝ) :
    (fun u => g (u-a) * (c * b (t-u-d))) =
      (Set.Icc a (t-d)).indicator (fun u => (1-(u-a)) * (c * exp (t-u-d)))
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `by_cases` (führt eine Fallunterscheidung durch); `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `pair_integrable` · theorem

[Original, Zeile 22](../../eigen/riemann/replay/src/CausalVolterra.lean#L22). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem pair_integrable (t a d c : ℝ) :
    IntervalIntegrable (fun u => g (u-a) * (c * b (t-u-d))) volume 0 t
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `fun_prop` (beweist Eigenschaften zusammengesetzter Funktionen mittels registrierter Regeln); `exact` (übergibt einen expliziten Beweisterm).

### `causal_pair` · theorem

[Original, Zeile 29](../../eigen/riemann/replay/src/CausalVolterra.lean#L29). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem causal_pair (t a d c : ℝ) (ht : 0 ≤ t) (ha : 0 ≤ a) (hd : 0 ≤ d) :
    (∫ u in (0 : ℝ)..t, g (u-a) * (c * b (t-u-d))) = c * max 0 (t-a-d)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `by_cases` (führt eine Fallunterscheidung durch); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `log_le_iff_floor` · theorem

[Original, Zeile 44](../../eigen/riemann/replay/src/CausalVolterra.lean#L44). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem log_le_iff_floor {n : ℕ} (hn : 0 < n) (x : ℝ) :
    log (n : ℝ) ≤ x ↔ n ≤ ⌊exp x⌋₊
```

Im Beweisskript sichtbar: `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions); `rw` (schreibt mit angegebenen Gleichheiten um).

### `prefix_sum` · theorem

[Original, Zeile 49](../../eigen/riemann/replay/src/CausalVolterra.lean#L49). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem prefix_sum {K : ℕ} {x : ℝ} (hK : ⌊exp x⌋₊ ≤ K) (F : ℕ → ℝ) :
    (∑ n ∈ Icc 1 K, if log (n : ℝ) ≤ x then F n else 0) = ∑ n ∈ Icc 1 ⌊exp x⌋₊, F n
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `constructor` (zerlegt das Ziel über seine Konstruktoren); `exact` (übergibt einen expliziten Beweisterm).

### `floor_mono_exp` · theorem

[Original, Zeile 61](../../eigen/riemann/replay/src/CausalVolterra.lean#L61). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem floor_mono_exp {x t : ℝ} (h : x ≤ t) : ⌊exp x⌋₊ ≤ ⌊exp t⌋₊
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `sum_range_shift` · theorem

[Original, Zeile 64](../../eigen/riemann/replay/src/CausalVolterra.lean#L64). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem sum_range_shift (F : ℕ → ℝ) (K : ℕ) :
    (∑ j ∈ range K, F (j+1)) = ∑ n ∈ Icc 1 K, F n
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik); `rw` (schreibt mit angegebenen Gleichheiten um).

### `kernel_expansion` · theorem

[Original, Zeile 73](../../eigen/riemann/replay/src/CausalVolterra.lean#L73). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem kernel_expansion {u t : ℝ} (hu : u ≤ t) :
    FactorialKernel.kernel u = ∑ n ∈ Icc 1 ⌊exp t⌋₊, g (u - log (n : ℝ))
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `h_expansion` · theorem

[Original, Zeile 81](../../eigen/riemann/replay/src/CausalVolterra.lean#L81). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem h_expansion {u t : ℝ} (hu : u ≤ t) :
    LocalArithmetic.hKernel u = ∑ n ∈ Icc 1 ⌊exp t⌋₊, (μ n : ℝ) * b (u - log (n : ℝ))
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `rfl` (nutzt definitorische Gleichheit); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions); `ring` (normalisiert Polynomidentitäten).

### `prod_log` · theorem

[Original, Zeile 93](../../eigen/riemann/replay/src/CausalVolterra.lean#L93). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem prod_log (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    log ((m*n : ℕ) : ℝ) = log (m : ℝ) + log (n : ℝ)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions).

### `integrate_rectangle` · theorem

[Original, Zeile 97](../../eigen/riemann/replay/src/CausalVolterra.lean#L97). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem integrate_rectangle (t : ℝ) (ht : 0 ≤ t) (K : ℕ) :
    (∫ u in (0 : ℝ)..t, ∑ p ∈ Icc 1 K ×ˢ Icc 1 K,
      g (u-log (p.1 : ℝ)) * ((μ p.2 : ℝ) * b (t-u-log (p.2 : ℝ)))) =
    ∑ p ∈ Icc 1 K ×ˢ Icc 1 K, (μ p.2 : ℝ) * max 0 (t-log ((p.1*p.2 : ℕ) : ℝ))
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `rfl` (nutzt definitorische Gleichheit); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions).

### `collapse_rectangle` · theorem

[Original, Zeile 111](../../eigen/riemann/replay/src/CausalVolterra.lean#L111). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem collapse_rectangle (t : ℝ) (ht : 0 ≤ t) :
    (∑ p ∈ Icc 1 ⌊exp t⌋₊ ×ˢ Icc 1 ⌊exp t⌋₊,
      (μ p.2 : ℝ) * max 0 (t-log ((p.1*p.2 : ℕ) : ℝ))) = t
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `calc` (verkettet Gleichheiten oder Ungleichungen); `exact` (übergibt einen expliziten Beweisterm); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `rfl` (nutzt definitorische Gleichheit); `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `factorial_moebius_convolution` · theorem

[Original, Zeile 156](../../eigen/riemann/replay/src/CausalVolterra.lean#L156). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem factorial_moebius_convolution (t : ℝ) (ht : 0 ≤ t) :
    (∫ u in (0 : ℝ)..t, FactorialKernel.kernel u * LocalArithmetic.hKernel (t-u)) = t
```

Im Beweisskript sichtbar: `calc` (verkettet Gleichheiten oder Ungleichungen); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
