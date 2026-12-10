# CheckMasonCertificate.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/CheckMasonCertificate.lean](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/CheckMasonCertificate.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/CheckMasonCertificate.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `29ed1ae5a0e2b5a5f600d1039fc83abc8f3982faad3fc89234ea62beac9a0c29`; Arbeitsstand (mtime, UTC): `2026-11-24T09:58:01+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `MasonFinite`, `MasonSingular`, `E067P5ActionBlock`, `Mathlib.Tactic.NormNum`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 0 Theorem-Einträge | [`CheckMasonCertificate`](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/CheckMasonCertificate.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-NachtragMason__CheckMasonCertificate.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-NachtragMason__CheckMasonCertificate.json) |

## Fachliche Einordnung

Axiomabfragen zu beidseitigen Identitäten, Rangsplitting, Residuenverstärkung und P5-Stationarität. Der Benennungskatalog ist kein unabhängiger Kernel.

## Einzelaussagen

### `<anonym:10>` · example

[Original, Zeile 10](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/CheckMasonCertificate.lean#L10). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : (10 : ℝ) / 15 = 2 / 3
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `<anonym:11>` · example

[Original, Zeile 11](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/CheckMasonCertificate.lean#L11). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : ∃! x : ℝ × ℝ, equations 0 1 0 3 5 x.1 x.2
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `<anonym:15>` · example

[Original, Zeile 15](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/CheckMasonCertificate.lean#L15). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : ¬ ∃ x₁ x₂, equations 1 2 1 1 0 x₁ x₂
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `<anonym:20>` · example

[Original, Zeile 20](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/CheckMasonCertificate.lean#L20). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : (block 0 0 0).rank = 0
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `<anonym:21>` · example

[Original, Zeile 21](../../eigen/ssz/nachtraege/NACHTRAG_MASON_ZERTIFIKAT_20261124/formal/CheckMasonCertificate.lean#L21). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : (block 1 2 1).rank = 1
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
