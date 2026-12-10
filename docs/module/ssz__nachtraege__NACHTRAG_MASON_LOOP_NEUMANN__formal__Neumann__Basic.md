# Basic.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/Neumann/Basic.lean](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/Neumann/Basic.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_MASON_LOOP_NEUMANN/formal/Neumann/Basic.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `875ceeed4a9eea857c1acc029224f18cf5e23582e419416c940ffc1aafe1c458`; Arbeitsstand (mtime, UTC): `2026-11-24T20:03:56+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `Neumann`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 18 Theorem-Einträge | [`Neumann.Basic`](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/Neumann/Basic.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-NachtragMason__Neumann_Basic.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-NachtragMason__Neumann_Basic.json) |

## Fachliche Einordnung

Hilfsmodul. Die eingebundenen Fassungen unterscheiden sich: Der Mathverify-Startwert ist eine Demonstrationsdefinition; Neumann/Basic formuliert dagegen die Normkontraktion, unter der sich die geometrische Reihe summieren lässt, und beweist die Inversion von beiden Seiten. Die Ungleichung ‖a‖ < 1 ist nicht für beliebige SSZ-Operatoren gegeben.

## Einzelaussagen

### `hasSum_neumann` · theorem

[Original, Zeile 53](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/Neumann/Basic.lean#L53). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem hasSum_neumann {a : R} (h : ‖a‖ < 1) :
    HasSum (fun n : ℕ => a ^ n) (Ring.inverse (1 - a))
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `tsum_neumann` · theorem

[Original, Zeile 59](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/Neumann/Basic.lean#L59). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem tsum_neumann {a : R} (h : ‖a‖ < 1) :
    ∑' n : ℕ, a ^ n = Ring.inverse (1 - a)
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `mul_one_sub_tsum_neumann` · theorem

[Original, Zeile 64](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/Neumann/Basic.lean#L64). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mul_one_sub_tsum_neumann {a : R} (h : ‖a‖ < 1) :
    (1 - a) * ∑' n : ℕ, a ^ n = 1
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `tsum_neumann_mul_one_sub` · theorem

[Original, Zeile 69](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/Neumann/Basic.lean#L69). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem tsum_neumann_mul_one_sub {a : R} (h : ‖a‖ < 1) :
    (∑' n : ℕ, a ^ n) * (1 - a) = 1
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `isUnit_one_sub_neumann` · theorem

[Original, Zeile 74](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/Neumann/Basic.lean#L74). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem isUnit_one_sub_neumann {a : R} (h : ‖a‖ < 1) : IsUnit (1 - a)
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `neumann_series` · theorem

[Original, Zeile 78](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/Neumann/Basic.lean#L78). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem neumann_series {a : R} (h : ‖a‖ < 1) :
    HasSum (fun n : ℕ => a ^ n) (Ring.inverse (1 - a)) ∧
      (1 - a) * ∑' n : ℕ, a ^ n = 1 ∧
      (∑' n : ℕ, a ^ n) * (1 - a) = 1
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `real_half_pow_ne_zero` · theorem

[Original, Zeile 89](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/Neumann/Basic.lean#L89). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem real_half_pow_ne_zero (n : ℕ) : (1 / 2 : ℝ) ^ n ≠ 0
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `real_half_tsum` · theorem

[Original, Zeile 93](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/Neumann/Basic.lean#L93). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem real_half_tsum : ∑' n : ℕ, (1 / 2 : ℝ) ^ n = 2
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `real_half_hasSum` · theorem

[Original, Zeile 98](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/Neumann/Basic.lean#L98). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem real_half_hasSum : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `matrixNorm_submultiplicative` · theorem

[Original, Zeile 129](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/Neumann/Basic.lean#L129). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem matrixNorm_submultiplicative (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `neumannMatrix_norm_eq_opNorm` · theorem

[Original, Zeile 136](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/Neumann/Basic.lean#L136). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem neumannMatrix_norm_eq_opNorm :
    ‖neumannMatrix‖ = ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) neumannMatrix‖
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `norm_neumannMatrix_lt_one` · theorem

[Original, Zeile 140](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/Neumann/Basic.lean#L140). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem norm_neumannMatrix_lt_one : ‖neumannMatrix‖ < 1
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `neumannMatrix_pow_ne_zero` · theorem

[Original, Zeile 148](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/Neumann/Basic.lean#L148). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem neumannMatrix_pow_ne_zero (n : ℕ) : neumannMatrix ^ n ≠ 0
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `exact` (übergibt einen expliziten Beweisterm); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `neumannMatrix_hasSum` · theorem

[Original, Zeile 159](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/Neumann/Basic.lean#L159). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem neumannMatrix_hasSum :
    HasSum (fun n : ℕ => neumannMatrix ^ n)
      (Ring.inverse (1 - neumannMatrix))
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `neumannMatrix_left` · theorem

[Original, Zeile 165](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/Neumann/Basic.lean#L165). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem neumannMatrix_left :
    (1 - neumannMatrix) * ∑' n : ℕ, neumannMatrix ^ n = 1
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `neumannMatrix_right` · theorem

[Original, Zeile 170](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/Neumann/Basic.lean#L170). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem neumannMatrix_right :
    (∑' n : ℕ, neumannMatrix ^ n) * (1 - neumannMatrix) = 1
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
