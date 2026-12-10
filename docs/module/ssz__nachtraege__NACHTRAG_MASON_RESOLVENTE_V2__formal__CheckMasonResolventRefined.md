# CheckMasonResolventRefined.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/CheckMasonResolventRefined.lean](../../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/CheckMasonResolventRefined.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_MASON_RESOLVENTE_V2/formal/CheckMasonResolventRefined.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `74e0c61a887f9c0bbba3f5a4081dba3923ef4c54f13a86f02b61893905f12891`; Arbeitsstand (mtime, UTC): `2026-11-24T10:04:09+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `MasonResolventRefined`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 2 Theorem-Einträge | [`CheckMasonResolventRefined`](../../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/CheckMasonResolventRefined.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-NachtragMason__CheckMasonResolventRefined.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-NachtragMason__CheckMasonResolventRefined.json) |

## Fachliche Einordnung

Prüft die deklarierten Sätze und verankert ein exaktes nilpotentes Beispiel über ganzen Zahlen; das Quadrat verschwindet, obwohl die Matrix nicht null ist. Ein konkretes Beispiel ist kein allgemeiner Invertibilitätsbeweis.

## Einzelaussagen

### `<anonym:5>` · example

[Original, Zeile 5](../../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/CheckMasonResolventRefined.lean#L5). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : (Matrix.of ![![5, -5], ![2, 1]] : Matrix (Fin 2) (Fin 2) ℝ).det = 15
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `<anonym:8>` · example

[Original, Zeile 8](../../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/CheckMasonResolventRefined.lean#L8). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : ∃! X : Matrix (Fin 2) (Fin 1) ℝ,
    (Matrix.of ![![5, -5], ![2, 1]] : Matrix (Fin 2) (Fin 2) ℝ) * X =
      (Matrix.of ![![5], ![1]] : Matrix (Fin 2) (Fin 1) ℝ)
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `<anonym:13>` · example

[Original, Zeile 13](../../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/CheckMasonResolventRefined.lean#L13). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example (X : Matrix (Fin 2) (Fin 1) ℝ)
    (h : (Matrix.of ![![5, -5], ![2, 1]] : Matrix (Fin 2) (Fin 2) ℝ) * X =
      (Matrix.of ![![5], ![1]] : Matrix (Fin 2) (Fin 1) ℝ)) :
    X 0 0 = (10 : ℝ) / 15 ∧ X 0 0 = 2 / 3 ∧ X 1 0 = -(1 / 3)
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `<anonym:20>` · example

[Original, Zeile 20](../../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/CheckMasonResolventRefined.lean#L20). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example (X : Matrix (Fin 2) (Fin 1) ℝ) (h : sampleMatrix * X = sampleRhs) :
    X 0 0 ≠ (3 : ℝ) / 2
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `<anonym:25>` · example

[Original, Zeile 25](../../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/CheckMasonResolventRefined.lean#L25). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example {R n : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (K : Matrix n n R) (N : ℕ) (h : K ^ (N + 1) = 0) :
    (1 - K) * (∑ k ∈ Finset.range (N + 1), K ^ k) = 1 ∧
      (∑ k ∈ Finset.range (N + 1), K ^ k) * (1 - K) = 1
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `nilpotentExample_square` · theorem

[Original, Zeile 33](../../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/CheckMasonResolventRefined.lean#L33). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem nilpotentExample_square : nilpotentExample ^ (1 + 1 : ℕ) = 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `decide` (wertet eine entscheidbare Proposition aus); `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `<anonym:38>` · example

[Original, Zeile 38](../../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/CheckMasonResolventRefined.lean#L38). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : nilpotentExample ≠ 0
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `<anonym:43>` · example

[Original, Zeile 43](../../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/CheckMasonResolventRefined.lean#L43). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : finiteSum nilpotentExample 1 = 1 + nilpotentExample
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `<anonym:46>` · example

[Original, Zeile 46](../../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/CheckMasonResolventRefined.lean#L46). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : finiteSum nilpotentExample 0 ≠ 1 + nilpotentExample
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `decide` (wertet eine entscheidbare Proposition aus).

### `<anonym:51>` · example

[Original, Zeile 51](../../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/CheckMasonResolventRefined.lean#L51). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example (X B : Matrix (Fin 2) (Fin 3) ℤ) :
    (1 - nilpotentExample) * X = B ↔ X = finiteSum nilpotentExample 1 * B
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `<anonym:55>` · example

[Original, Zeile 55](../../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/CheckMasonResolventRefined.lean#L55). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : (1 - (0 : Matrix (Fin 2) (Fin 2) ℤ)) * finiteSum 0 0 = 1
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `<anonym:58>` · example

[Original, Zeile 58](../../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/CheckMasonResolventRefined.lean#L58). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : finiteSum nilpotentExample 1 = finiteSum nilpotentExample 2
```

Im Beweisskript sichtbar: `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `rw` (schreibt mit angegebenen Gleichheiten um).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
