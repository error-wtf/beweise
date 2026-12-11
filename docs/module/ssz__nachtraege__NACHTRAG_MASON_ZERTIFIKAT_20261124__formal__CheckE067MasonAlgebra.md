# CheckE067MasonAlgebra.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/CheckE067MasonAlgebra.lean](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/CheckE067MasonAlgebra.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/CheckE067MasonAlgebra.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `f2205587fb14c80ef09d791f8ce7b1b91d970fe307fbc618fd0482a90024ab90`; Arbeitsstand (mtime, UTC): `2026-11-24T09:51:10+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `E067MasonAlgebra`, `Mathlib.Tactic.NormNum`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 0 Theorem-Einträge | [`CheckE067MasonAlgebra`](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/CheckE067MasonAlgebra.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-NachtragMason__CheckE067MasonAlgebra.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-NachtragMason__CheckE067MasonAlgebra.json) |
| Strichter Replay 10.12. | `IDENTISCH_STRENG` | [`formal.CheckE067MasonAlgebra`](../../eigen/ssz/nachtraege/NACHTRAG_MASON_E067_20261124/formal/CheckE067MasonAlgebra.lean) | [Quittung](../../forschung/belege/quittung.json) |

## Fachliche Einordnung

Explizite Axiomabfragen für die direkte und rückgekoppelte Lösung, die stationäre Bedingung sowie den charakteristischen Transfer; von der Gleichheit der Lösungsmethoden getrennt bleibt die konkrete Wirkungseinsetzung.

## Einzelaussagen

### `<anonym:9>` · example

[Original, Zeile 9](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/CheckE067MasonAlgebra.lean#L9). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : equations 0 1 0 3 5 5 3
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `<anonym:10>` · example

[Original, Zeile 10](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/CheckE067MasonAlgebra.lean#L10). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : delta 0 1 0 ≠ 0
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `<anonym:13>` · example

[Original, Zeile 13](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/CheckE067MasonAlgebra.lean#L13). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : loopGain 1 2 1 = 1 ∧ delta 1 2 1 = 0
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `<anonym:17>` · example

[Original, Zeile 17](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/CheckE067MasonAlgebra.lean#L17). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : mason₂ 1 1 1 3 0 = -1
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `<anonym:18>` · example

[Original, Zeile 18](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/CheckE067MasonAlgebra.lean#L18). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : ¬ equations 1 1 1 3 0 2 1
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
