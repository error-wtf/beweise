# Sagnac_Emitter_Receiver_Kinematics.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/Sagnac_Emitter_Receiver_Kinematics.lean](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/Sagnac_Emitter_Receiver_Kinematics.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_SAGNAC_E067_20261124/sagnac/Sagnac_Emitter_Receiver_Kinematics.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `e2d82f62210abbb4100e5d3171f59b7e9675f11462b3e7d534afedd558c3f260`; Arbeitsstand (mtime, UTC): `2026-11-24T05:51:24+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.Analysis.Real.Sqrt`, `Mathlib.Tactic`
- Namespace-Zeilen: `SagnacKinematics`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 7 Theorem-Einträge | [`Sagnac_Emitter_Receiver_Kinematics`](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/Sagnac_Emitter_Receiver_Kinematics.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-NachtragSagnac__Sagnac_Emitter_Receiver_Kinematics.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-NachtragSagnac__Sagnac_Emitter_Receiver_Kinematics.json) |

## Fachliche Einordnung

Formuliert Wiederkehr auf dem Ring als ganzzahlige Umlaufbedingung. Die erste positive Wiederkehr folgt aus Positivität von Länge und relativer Geschwindigkeit. Koordinaten- und Detektorzeit sind getrennte Aussagen; der Tangentialstrahl außerhalb des Rings ist eine Gegenkontrolle für die Geometrie.

## Einzelaussagen

### `first_return` · theorem

[Original, Zeile 27](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/Sagnac_Emitter_Receiver_Kinematics.lean#L27). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem first_return {L speed : ℝ} (hL : 0 < L) (hh : 0 < speed) :
    FirstReturn L speed (L / speed)
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `rw` (schreibt mit angegebenen Gleichheiten um).

### `first_return_eq` · theorem

[Original, Zeile 44](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/Sagnac_Emitter_Receiver_Kinematics.lean#L44). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem first_return_eq {L speed t : ℝ} (hL : 0 < L) (hh : 0 < speed)
    (ht : FirstReturn L speed t) : t = L / speed
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm).

### `first_returns` · theorem

[Original, Zeile 49](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/Sagnac_Emitter_Receiver_Kinematics.lean#L49). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem first_returns {L c v : ℝ} (hL : 0 < L) (hm : -c < v) (hp : v < c) :
    FirstReturn L (c - v) (L / (c - v)) ∧ FirstReturn L (c + v) (L / (c + v))
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `coordinate_delay` · theorem

[Original, Zeile 54](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/Sagnac_Emitter_Receiver_Kinematics.lean#L54). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem coordinate_delay {L c v tp tm : ℝ} (hL : 0 < L) (hm : -c < v) (hp : v < c)
    (htp : FirstReturn L (c - v) tp) (htm : FirstReturn L (c + v) tm) :
    tp - tm = 2 * L * v / (c ^ 2 - v ^ 2)
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `detector_delay` · theorem

[Original, Zeile 68](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/Sagnac_Emitter_Receiver_Kinematics.lean#L68). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem detector_delay {L c v tp tm : ℝ} (hL : 0 < L) (hm : -c < v) (hp : v < c)
    (htp : FirstReturn L (c - v) tp) (htm : FirstReturn L (c + v) tm) :
    detectorFactor c v * (tp - tm) = detectorFactor c v * (2 * L * v / (c ^ 2 - v ^ 2))
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um).

### `tangent_ray_not_on_ring` · theorem

[Original, Zeile 74](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/sagnac/Sagnac_Emitter_Receiver_Kinematics.lean#L74). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem tangent_ray_not_on_ring {c t : ℝ} (hc : 0 < c) (ht : 0 < t) (R : ℝ) :
    R ^ 2 + (c * t) ^ 2 ≠ R ^ 2
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
