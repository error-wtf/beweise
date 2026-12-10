# MasonFinite.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonFinite.lean](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonFinite.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonFinite.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `9a4c717d34ca222e4246db88ec2dd5c28cebbcb3dd2719d85b765dbc17d4aef5`; Arbeitsstand (mtime, UTC): `2026-11-24T09:49:55+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.Basic.Real.Basic`, `Mathlib.LinearAlgebra.Matrix.Adjugate`, `Mathlib.Algebra.Ring.GeomSum`, `Mathlib.Tactic.NormNum`
- Namespace-Zeilen: `MasonFinite`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 3 Theorem-Einträge | [`MasonFinite`](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonFinite.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-NachtragMason__MasonFinite.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-NachtragMason__MasonFinite.json) |

## Fachliche Einordnung

Die Adjunkte liefert bei Kommutativität die beidseitige Nennerform der Inversion. Die nilpotente geometrische Summe ist ein separater endlicher Satz; der rationale Quotient ist ein exakt berechnetes Beispiel.

## Einzelaussagen

### `adjugate_two_sided` · theorem

[Original, Zeile 14](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonFinite.lean#L14). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem adjugate_two_sided {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
    (A : Matrix n n R) :
    A * A.adjugate = A.det • (1 : Matrix n n R) ∧
      A.adjugate * A = A.det • (1 : Matrix n n R)
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `nilpotent_two_sided` · theorem

[Original, Zeile 20](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonFinite.lean#L20). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem nilpotent_two_sided {n : Type*} [Fintype n] [DecidableEq n]
    (K : Matrix n n ℝ) (N : ℕ) (h : K ^ (N + 1) = 0) :
    (1 - K) * (∑ k ∈ Finset.range (N + 1), K ^ k) = 1 ∧
      (∑ k ∈ Finset.range (N + 1), K ^ k) * (1 - K) = 1
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm); `rfl` (nutzt definitorische Gleichheit).

### `quotient_example` · theorem

[Original, Zeile 27](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/MasonFinite.lean#L27). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem quotient_example : (10 : ℝ) / 15 = 2 / 3
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
