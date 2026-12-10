# SagnacFormal.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/original/SagnacFormal.lean](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/original/SagnacFormal.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_SAGNAC_E067_20261124/sagnac/original/SagnacFormal.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `d3037c3d86f18356d7a7fc8091555fc27857d66e7324c942f29a349ddc40f980`; Arbeitsstand (mtime, UTC): `2026-11-24T05:48:12+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `SagnacFormal`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 12 Theorem-Einträge | [`Mathverify.SagnacFormal`](../../projekte/mathverify/Mathverify/SagnacFormal.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/Mathverify__Mathverify_SagnacFormal.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/Mathverify__Mathverify_SagnacFormal.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 12 Theorem-Einträge | [`Mathverify.SagnacFormal`](../../projekte/mathverify/Mathverify/SagnacFormal.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SagnacFormal.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.SagnacFormal.json) |

## Fachliche Einordnung

Isoliert Symmetrie, Ordnung und Grenzfälle der formal definierten Sagnac-Ausdrücke. Ein Satz über die gewählte Formel ist kein experimenteller Nachweis oder eine Herleitung aus einer Feldwirkung.

## Einzelaussagen

### `deltaT_at_rest` · theorem

[Original, Zeile 19](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/original/SagnacFormal.lean#L19). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem deltaT_at_rest (L c : ℝ) : deltaT L c 0 = 0
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `deltaT_reverse` · theorem

[Original, Zeile 23](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/original/SagnacFormal.lean#L23). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem deltaT_reverse (L c v : ℝ) :
    deltaT L c (-v) = -deltaT L c v
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `deltaT_pos` · theorem

[Original, Zeile 29](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/original/SagnacFormal.lean#L29). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem deltaT_pos (L c v : ℝ) (hL : 0 < L) (hc : 0 < c) (hv : 0 < v) (hvc : v < c) :
    0 < deltaT L c v
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `nlinarith` (verknüpft auch nichtlineare algebraische Fakten); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `deltaT_neg` · theorem

[Original, Zeile 43](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/original/SagnacFormal.lean#L43). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem deltaT_neg (L c v : ℝ) (hL : 0 < L) (hc : 0 < c) (hv : v < 0) (hvc : -c < v) :
    deltaT L c v < 0
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `rw` (schreibt mit angegebenen Gleichheiten um).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
