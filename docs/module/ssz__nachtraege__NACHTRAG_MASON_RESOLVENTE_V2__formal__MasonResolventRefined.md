# MasonResolventRefined.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/MasonResolventRefined.lean](../../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/MasonResolventRefined.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_MASON_RESOLVENTE_V2/formal/MasonResolventRefined.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `2033b3e3268da7571cb6a8ae062f6d57c2195a19c9573c8d9a7b53a5898cdc68`; Arbeitsstand (mtime, UTC): `2026-11-24T10:03:15+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `MasonResolvent`
- Namespace-Zeilen: `MasonResolventRefined`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 15 Theorem-Einträge | [`MasonResolventRefined`](../../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/MasonResolventRefined.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-NachtragMason__MasonResolventRefined.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-NachtragMason__MasonResolventRefined.json) |

## Fachliche Einordnung

Die endliche Neumann-Summe ist im nilpotenten Fall beidseits invers und unabhängig vom ausreichend großen Abbruchindex. Löst daneben die konkrete 2×2-Instanz mit Nichtnull-Determinante.

## Einzelaussagen

### `mason_nilpotent_inverse_two_sided` · theorem

[Original, Zeile 17](../../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/MasonResolventRefined.lean#L17). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mason_nilpotent_inverse_two_sided {R n : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (K : Matrix n n R) (N : ℕ) (h : K ^ (N + 1) = 0) :
    (1 - K) * finiteSum K N = 1 ∧ finiteSum K N * (1 - K) = 1
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm); `rfl` (nutzt definitorische Gleichheit).

### `mason_nilpotent_solve_iff` · theorem

[Original, Zeile 25](../../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/MasonResolventRefined.lean#L25). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mason_nilpotent_solve_iff {R n m : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (K : Matrix n n R) (N : ℕ) (h : K ^ (N + 1) = 0) (X B : Matrix n m R) :
    (1 - K) * X = B ↔ X = finiteSum K N * B
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `calc` (verkettet Gleichheiten oder Ungleichungen); `rw` (schreibt mit angegebenen Gleichheiten um).

### `mason_nilpotent_sum_independent` · theorem

[Original, Zeile 38](../../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/MasonResolventRefined.lean#L38). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mason_nilpotent_sum_independent {R n : Type*} [Ring R] [Fintype n] [DecidableEq n]
    (K : Matrix n n R) (N M : ℕ) (hN : K ^ (N + 1) = 0) (hM : K ^ (M + 1) = 0) :
    finiteSum K N = finiteSum K M
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `sample_det` · theorem

[Original, Zeile 55](../../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/MasonResolventRefined.lean#L55). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem sample_det : sampleMatrix.det = 15
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `sample_response_solves` · theorem

[Original, Zeile 58](../../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/MasonResolventRefined.lean#L58). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem sample_response_solves : sampleMatrix * sampleResponse = sampleRhs
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `rw` (schreibt mit angegebenen Gleichheiten um).

### `sample_solution_iff` · theorem

[Original, Zeile 67](../../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/MasonResolventRefined.lean#L67). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem sample_solution_iff (X : Matrix (Fin 2) (Fin 1) ℝ) :
    sampleMatrix * X = sampleRhs ↔ X = sampleResponse
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `rfl` (nutzt definitorische Gleichheit).

### `mason_instance_unique_response` · theorem

[Original, Zeile 80](../../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/MasonResolventRefined.lean#L80). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mason_instance_unique_response : ∃! X : Matrix (Fin 2) (Fin 1) ℝ,
    sampleMatrix * X = sampleRhs
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `mason_instance_two_thirds_exact` · theorem

[Original, Zeile 85](../../eigen/ssz/nachtraege/NACHTRAG_MASON_RESOLVENTE_V2/formal/MasonResolventRefined.lean#L85). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mason_instance_two_thirds_exact (X : Matrix (Fin 2) (Fin 1) ℝ)
    (h : sampleMatrix * X = sampleRhs) :
    X 0 0 = (10 : ℝ) / 15 ∧ X 0 0 = 2 / 3 ∧ X 1 0 = -(1 / 3)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
