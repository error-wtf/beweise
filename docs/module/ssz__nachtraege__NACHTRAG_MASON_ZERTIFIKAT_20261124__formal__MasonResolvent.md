# MasonResolvent.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonResolvent.lean](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonResolvent.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonResolvent.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `66c02642a251e92c4a10ff232a7f348a97814a883d5aeb4e8ace3ff88dba1f75`; Arbeitsstand (mtime, UTC): `2026-11-24T09:46:27+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 6 Theorem-Einträge | [`Mathverify.MasonResolvent`](../../projekte/mathverify/Mathverify/MasonResolvent.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/Mathverify__Mathverify_MasonResolvent.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/Mathverify__Mathverify_MasonResolvent.json) |
| Strichter Replay 10.12. | `STRICT_FULL`; 6 Theorem-Einträge | [`MasonResolvent`](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonResolvent.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-NachtragMason__MasonResolvent.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-NachtragMason__MasonResolvent.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 6 Theorem-Einträge | [`Mathverify.MasonResolvent`](../../projekte/mathverify/Mathverify/MasonResolvent.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.MasonResolvent.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.MasonResolvent.json) |

## Fachliche Einordnung

Endliche geometrische Summen bzw. kleine Matrixidentitäten formalisiert. Bei nilpotenten Operatoren terminiert die Neumann-Summe exakt; eine beliebige Inversion ohne Nichtsingularität folgt daraus nicht. Verschiedene Projekte besitzen eigene gleichnamige Dateien.

## Einzelaussagen

### `mason_geom_sum` · theorem

[Original, Zeile 28](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonResolvent.lean#L28). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mason_geom_sum {n : Type} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (N : ℕ) :
    ((1 : Matrix n n ℝ) - K) * (∑ k ∈ Finset.range (N + 1), K ^ k) = 1 - K ^ (N + 1)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um).

### `mason_nilpotent_inverse` · theorem

[Original, Zeile 40](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonResolvent.lean#L40). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mason_nilpotent_inverse {n : Type} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (N : ℕ) (h : K ^ (N + 1) = 0) :
    ((1 : Matrix n n ℝ) - K) * (∑ k ∈ Finset.range (N + 1), K ^ k) = 1
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um).

### `mason_two_kernel` · theorem

[Original, Zeile 47](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonResolvent.lean#L47). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mason_two_kernel (a b c d f₁ f₂ : ℝ) :
    (a * d - b * c) •
        (Matrix.of ![![f₁], ![f₂]] : Matrix (Fin 2) (Fin 1) ℝ)
      = (Matrix.of ![![a, b], ![c, d]] : Matrix (Fin 2) (Fin 2) ℝ) *
        (Matrix.of ![![d * f₁ - b * f₂], ![a * f₂ - c * f₁]] : Matrix (Fin 2) (Fin 1) ℝ)
```

Im Beweisskript sichtbar: `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `ssz_block_kernel` · theorem

[Original, Zeile 57](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonResolvent.lean#L57). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem ssz_block_kernel (b v w R₁ R₂ : ℝ) :
    (4 * b * w - v * v) •
        (Matrix.of ![![R₁], ![R₂]] : Matrix (Fin 2) (Fin 1) ℝ)
      = (Matrix.of ![![2 * b, v], ![v, 2 * w]] : Matrix (Fin 2) (Fin 2) ℝ) *
        (Matrix.of ![![2 * w * R₁ - v * R₂], ![2 * b * R₂ - v * R₁]] : Matrix (Fin 2) (Fin 1) ℝ)
```

Im Beweisskript sichtbar: `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `mason_instance_two_thirds` · theorem

[Original, Zeile 67](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonResolvent.lean#L67). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mason_instance_two_thirds :
    (15 : ℝ) •
        (Matrix.of ![![5], ![1]] : Matrix (Fin 2) (Fin 1) ℝ)
      = (Matrix.of ![![5, -5], ![2, 1]] : Matrix (Fin 2) (Fin 2) ℝ) *
        (Matrix.of ![![10], ![-5]] : Matrix (Fin 2) (Fin 1) ℝ)
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
