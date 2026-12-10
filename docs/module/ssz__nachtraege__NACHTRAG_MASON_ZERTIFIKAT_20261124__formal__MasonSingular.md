# MasonSingular.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonSingular.lean](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonSingular.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonSingular.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `b0480e9d5255dd472904d8caba7b6fe8766a37034ddfccb79d723bad73d59746`; Arbeitsstand (mtime, UTC): `2026-11-24T09:49:55+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `E067MasonAlgebra`, `Mathlib.LinearAlgebra.Matrix.Rank`, `Mathlib.Tactic`
- Namespace-Zeilen: `MasonSingular`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 25 Theorem-Einträge | [`MasonSingular`](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonSingular.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-NachtragMason__MasonSingular.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-NachtragMason__MasonSingular.json) |

## Fachliche Einordnung

Behandelt Δ = 0 mit Falltrennung nach nichtverschwindendem Pivot, statt durch null zu dividieren. Rang-null und Rang-eins werden unterschieden; Residuenverstärkung quantifiziert Konditionierung, keine Existenzgarantie im singulären Fall.

## Einzelaussagen

### `block_det` · theorem

[Original, Zeile 17](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonSingular.lean#L17). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem block_det (b v w : ℝ) : (block b v w).det = delta b v w
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `unique_solution` · theorem

[Original, Zeile 21](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonSingular.lean#L21). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem unique_solution (b v w r₁ r₂ : ℝ) (h : delta b v w ≠ 0) :
    ∃! x : ℝ × ℝ, equations b v w r₁ r₂ x.1 x.2
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm).

### `singular_pivot_left` · theorem

[Original, Zeile 30](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonSingular.lean#L30). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem singular_pivot_left (b v w r₁ r₂ x₁ x₂ : ℝ) (hb : b ≠ 0)
    (h : delta b v w = 0) : equations b v w r₁ r₂ x₁ x₂ ↔
    2 * b * r₂ = v * r₁ ∧ x₁ = (r₁ - v * x₂) / (2 * b)
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `constructor` (zerlegt das Ziel über seine Konstruktoren).

### `offDiag_eq_zero` · theorem

[Original, Zeile 47](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonSingular.lean#L47). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem offDiag_eq_zero (v w : ℝ) (h : delta 0 v w = 0) : v = 0
```

Im Beweisskript sichtbar: `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `singular_pivot_right` · theorem

[Original, Zeile 52](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonSingular.lean#L52). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem singular_pivot_right (v w r₁ r₂ x₁ x₂ : ℝ) (hw : w ≠ 0)
    (h : delta 0 v w = 0) : equations 0 v w r₁ r₂ x₁ x₂ ↔
    r₁ = 0 ∧ x₂ = r₂ / (2*w)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `singular_zero_iff` · theorem

[Original, Zeile 60](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonSingular.lean#L60). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem singular_zero_iff (r₁ r₂ x₁ x₂ : ℝ) : equations 0 0 0 r₁ r₂ x₁ x₂ ↔
    r₁ = 0 ∧ r₂ = 0
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `rank_zero_block` · theorem

[Original, Zeile 63](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonSingular.lean#L63). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rank_zero_block : (block 0 0 0).rank = 0
```

Im Beweisskript sichtbar: `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `rw` (schreibt mit angegebenen Gleichheiten um).

### `rank_lower_of_entry` · theorem

[Original, Zeile 67](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonSingular.lean#L67). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem rank_lower_of_entry (A : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2)
    (h : A i j ≠ 0) : 1 ≤ A.rank
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `rank_outer_le` · theorem

[Original, Zeile 76](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonSingular.lean#L76). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem rank_outer_le (U : Matrix (Fin 2) (Fin 1) ℝ)
    (V : Matrix (Fin 1) (Fin 2) ℝ) : (U * V).rank ≤ 1
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `rank_one_singular` · theorem

[Original, Zeile 80](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonSingular.lean#L80). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rank_one_singular (b v w : ℝ) (h : delta b v w = 0)
    (hnz : b ≠ 0 ∨ w ≠ 0) : (block b v w).rank = 1
```

Im Beweisskript sichtbar: `by_cases` (führt eine Fallunterscheidung durch); `subst` (eliminiert eine Variable über eine Gleichheit); `rfl` (nutzt definitorische Gleichheit); `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `exact` (übergibt einen expliziten Beweisterm); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `rw` (schreibt mit angegebenen Gleichheiten um).

### `residual_component_bound` · theorem

[Original, Zeile 108](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonSingular.lean#L108). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem residual_component_bound (b v w r₁ r₂ x₁ x₂ : ℝ) (h : delta b v w ≠ 0)
    (he : equations b v w r₁ r₂ x₁ x₂) :
    |x₁| ≤ (|2*w| * |r₁| + |v| * |r₂|) / |delta b v w| ∧
    |x₂| ≤ (|2*b| * |r₂| + |v| * |r₁|) / |delta b v w|
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `rw` (schreibt mit angegebenen Gleichheiten um); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `residual_amplification` · theorem

[Original, Zeile 122](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonSingular.lean#L122). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem residual_amplification (ε ρ : ℝ) (h : ε ≠ 0) :
    equations 1 (2-ε) 1 ρ (-ρ) (ρ/ε) (-(ρ/ε))
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
