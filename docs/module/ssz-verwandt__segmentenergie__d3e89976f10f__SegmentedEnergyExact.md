# SegmentedEnergyExact.lean

- Quelle: [eigen/ssz-verwandt/segmentenergie/d3e89976f10f/SegmentedEnergyExact.lean](../../eigen/ssz-verwandt/segmentenergie/d3e89976f10f/SegmentedEnergyExact.lean)
- Herkunft im Arbeitsbestand: `physics/math-revision.TiPD2jlh own energy/own/lean/SegmentedEnergyExact.lean`; Zuordnung: SSZ-Bezug: segmentenergie.
- SHA-256: `d3e89976f10f649294ffb6b65eab5faeb433e5f31e0735f6708c77ed4a08a64b`; Arbeitsstand (mtime, UTC): `2026-11-24T13:52:15.217564+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `SegmentedEnergyExact`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 17 Theorem-Einträge | [`SegmentedEnergyExact`](../../eigen/ssz-verwandt/segmentenergie/d3e89976f10f/SegmentedEnergyExact.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-Einzelbezug__SegmentedEnergyExact.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-Einzelbezug__SegmentedEnergyExact.json) |

## Fachliche Einordnung

Endliche geometrische Summen und teleskopierende Potentialdifferenz für die angesetzte Diskretisierung; keine Modellwahl, Grenzphysik oder experimentelle Bestätigung.

## Einzelaussagen

### `sum_range_geom` · theorem

[Original, Zeile 27](../../eigen/ssz-verwandt/segmentenergie/d3e89976f10f/SegmentedEnergyExact.lean#L27). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem sum_range_geom (r : ℝ) (n : ℕ) (hr : r ≠ 1) :
    ∑ k ∈ Finset.range n, r ^ k = (1 - r ^ n) / (1 - r)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

### `geometric_midpoint_sum` · theorem

[Original, Zeile 38](../../eigen/ssz-verwandt/segmentenergie/d3e89976f10f/SegmentedEnergyExact.lean#L38). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem geometric_midpoint_sum (a q : ℝ) (ha : 0 < a) (hq : 1 < q)
    (N : ℕ) (_hN : 0 < N) (x : ℝ) (hxq : x ^ (2 * N) = q) :
    (∑ k ∈ Finset.range N, 1 / (a * x ^ (2 * k + 1)))
      = 1 / a * (x⁻¹ * (1 - q⁻¹) / (1 - (x ^ 2)⁻¹))
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `exact` (übergibt einen expliziten Beweisterm); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten); `rfl` (nutzt definitorische Gleichheit).

### `telescoping_potential` · theorem

[Original, Zeile 65](../../eigen/ssz-verwandt/segmentenergie/d3e89976f10f/SegmentedEnergyExact.lean#L65). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem telescoping_potential (c : ℕ → ℝ) (hc : ∀ k, c k ≠ 0) (N : ℕ) :
    (∑ k ∈ Finset.range N, (1 / c k - 1 / c (k + 1)))
      = 1 / c 0 - 1 / c N
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
