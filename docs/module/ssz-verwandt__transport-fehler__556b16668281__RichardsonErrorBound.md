# RichardsonErrorBound.lean

- Quelle: [eigen/ssz-verwandt/transport-fehler/556b16668281/RichardsonErrorBound.lean](../../eigen/ssz-verwandt/transport-fehler/556b16668281/RichardsonErrorBound.lean)
- Herkunft im Arbeitsbestand: `physics/formal-specialized.5YDmMjWW/neutral/RichardsonErrorBound.lean`; Zuordnung: SSZ-Bezug: transport-fehler.
- SHA-256: `556b16668281e8c2dabe7958cf4e793cff1181161b7198893f07a9fd4cc923c2`; Arbeitsstand (mtime, UTC): `2026-11-24T13:09:34.864882+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `RichardsonErrorBound`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 1 Theorem-Einträge | [`fassungen.f556b16668281.RichardsonErrorBound`](../../forschung/fassungen-korrigiert/2026-12-11/SSZ-TransportFehler/33d38444681b/RichardsonErrorBound.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-TransportFehler__33d38444681b_RichardsonErrorBound.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-TransportFehler__33d38444681b_RichardsonErrorBound.json) |
| Strichter Replay 10.12. | `STRICT_FULL`; 1 Theorem-Einträge | [`fassungen.f556b16668281.RichardsonErrorBound`](../../forschung/fassungen-korrigiert/2026-12-11/SSZ-TransportFehler/70ed0052feca/RichardsonErrorBound.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-TransportFehler__70ed0052feca_RichardsonErrorBound.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-TransportFehler__70ed0052feca_RichardsonErrorBound.json) |
| Strichter Replay 10.12. | `STRICT_FULL`; 1 Theorem-Einträge | [`RichardsonErrorBound`](../../eigen/ssz-verwandt/transport-fehler/556b16668281/RichardsonErrorBound.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-TransportFehler__RichardsonErrorBound.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-TransportFehler__RichardsonErrorBound.json) |

## Fachliche Einordnung

Bedingte lineare Kombination von Restschranken; ohne gültige Restgrenzen für beide Eingaben kein zertifizierter Anwendungsfall für SSZ-Transport oder ein konkretes Spektrum.

## Einzelaussagen

### `cancel_and_bound` · theorem

[Original, Zeile 7](../../eigen/ssz-verwandt/transport-fehler/556b16668281/RichardsonErrorBound.lean#L7). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem cancel_and_bound (s exactValue lead ec ef Bc Bf : ℝ)
    (hs : 1 < s) (hc : |ec| ≤ Bc) (hf : |ef| ≤ Bf) :
    |extrapolate s (exactValue+lead+ec) (exactValue+lead/s+ef) - exactValue|
       ≤ (s*Bf+Bc)/(s-1)
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `calc` (verkettet Gleichheiten oder Ungleichungen); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
