# RegularArealCenterNoGo.lean

- Quelle: [eigen/ssz/ergaenzungen/portal-historisch/c0d633934b01/RegularArealCenterNoGo.lean](../../eigen/ssz/ergaenzungen/portal-historisch/c0d633934b01/RegularArealCenterNoGo.lean)
- Herkunft im Arbeitsbestand: `physics/sszformal-portal-p0._9_498d7/ssz/RegularArealCenterNoGo.lean`; Zuordnung: SSZ-Ergänzung: portal-historisch.
- SHA-256: `c0d633934b010060a8dbcc20d0c41b140d8956505625235e4a2a328837f8ad60`; Arbeitsstand (mtime, UTC): `2026-11-24T12:19:21.395589+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `RegularArealCenterNoGo`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 4 Theorem-Einträge | [`RegularArealCenterNoGo`](../../eigen/ssz/ergaenzungen/portal-historisch/c0d633934b01/RegularArealCenterNoGo.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-PortalHistorisch__RegularArealCenterNoGo.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-PortalHistorisch__RegularArealCenterNoGo.json) |

## Fachliche Einordnung

Formuliert punktweise und skalenabhängige Schranken für die Regularitätsprüfung am arealen Zentrum. Die Schlussfolgerung gilt nur unter den angesetzten Voraussetzungen und überträgt sich nicht auf beliebige Koordinaten oder Metriken.

## Einzelaussagen

### `angular_lower` · theorem

[Original, Zeile 7](../../eigen/ssz/ergaenzungen/portal-historisch/c0d633934b01/RegularArealCenterNoGo.lean#L7). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem angular_lower (r a da dda : ℝ) :
    4*((1-a)/r^2)^2 ≤ kretschmann r a da dda
```

Im Beweisskript sichtbar: `nlinarith` (verknüpft auch nichtlineare algebraische Fakten).

### `quadratic_rate` · theorem

[Original, Zeile 12](../../eigen/ssz/ergaenzungen/portal-historisch/c0d633934b01/RegularArealCenterNoGo.lean#L12). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem quadratic_rate {r a da dda C : ℝ} (hr : 0 < r) (hc : 0 ≤ C)
    (hk : kretschmann r a da dda ≤ 4*C^2) : |a-1| ≤ C*r^2
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `rw` (schreibt mit angegebenen Gleichheiten um); `nlinarith` (verknüpft auch nichtlineare algebraische Fakten); `exact` (übergibt einen expliziten Beweisterm).

### `canonical_gap_lower` · theorem

[Original, Zeile 23](../../eigen/ssz/ergaenzungen/portal-historisch/c0d633934b01/RegularArealCenterNoGo.lean#L23). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem canonical_gap_lower {r a da dda : ℝ} (hr : 0 < r) (ha : a ≤ 1/2) :
    1/r^4 ≤ kretschmann r a da dda
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm); `nlinarith` (verknüpft auch nichtlineare algebraische Fakten).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
