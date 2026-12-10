# CheckMasonNeumann.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/CheckMasonNeumann.lean](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/CheckMasonNeumann.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_MASON_LOOP_NEUMANN/formal/CheckMasonNeumann.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `67a3456f3850d78e93ad16a101fc3b3682b0b7c129e7e265fb3f5c43554773d0`; Arbeitsstand (mtime, UTC): `2026-11-24T20:03:56+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `MasonGeneral.Loop`, `Neumann.Basic`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 0 Theorem-Einträge | [`CheckMasonNeumann`](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/CheckMasonNeumann.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-NachtragMason__CheckMasonNeumann.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-NachtragMason__CheckMasonNeumann.json) |

## Fachliche Einordnung

Ruft die Axiomabfragen zu Schleifen-Potenzmengensummen und zu den Neumann-Modulen auf. Die endliche kombinatorische Determinante ist vom Konvergenzfall in einem normierten Ring zu unterscheiden.

## Einzelaussagen

### `<anonym:7>` · example

[Original, Zeile 7](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/CheckMasonNeumann.lean#L7). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example (A : Matrix (Fin 0) (Fin 0) ℤ) :
    (∑ l : Mason.LoopIdx 0, Mason.loopSign l * Mason.loopWeight A l) = 1
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um).

### `<anonym:12>` · example

[Original, Zeile 12](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/CheckMasonNeumann.lean#L12). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : (1 - (1 : Matrix (Fin 1) (Fin 1) ℤ)).det =
    ∑ l : Mason.LoopIdx 1, Mason.loopSign l * Mason.loopWeight (1 : Matrix (Fin 1) (Fin 1) ℤ) l
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `<anonym:16>` · example

[Original, Zeile 16](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/CheckMasonNeumann.lean#L16). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : ¬IsUnit (1 - (1 : ℝ))
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `<anonym:18>` · example

[Original, Zeile 18](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/CheckMasonNeumann.lean#L18). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
