# RichardsonErrorBound.lean

- Quelle: [eigen/ssz-verwandt/transport-fehler/33d38444681b/RichardsonErrorBound.lean](../../eigen/ssz-verwandt/transport-fehler/33d38444681b/RichardsonErrorBound.lean)
- Herkunft im Arbeitsbestand: `physics/formal-specialized.5YDmMjWW/neutral/replay.7wwvk6ie/RichardsonErrorBound.lean`; Zuordnung: SSZ-Bezug: transport-fehler.
- SHA-256: `33d38444681b5ced1a33a899cd4e9021f898fe039376ec767fe52243961b9617`; Arbeitsstand (mtime, UTC): `2026-11-24T13:09:01.017576+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `RichardsonErrorBound`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`fassungen.f556b16668281.RichardsonErrorBound`](../../eigen/ssz-verwandt/transport-fehler/33d38444681b/RichardsonErrorBound.lean) | [Quittung](../../forschung/belege/quittung.json) |

## Fachliche Einordnung

Bedingte lineare Kombination von Restschranken; ohne gültige Restgrenzen für beide Eingaben kein zertifizierter Anwendungsfall für SSZ-Transport oder ein konkretes Spektrum.

## Einzelaussagen

### `cancel_and_bound` · theorem

[Original, Zeile 7](../../eigen/ssz-verwandt/transport-fehler/33d38444681b/RichardsonErrorBound.lean#L7). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem cancel_and_bound (s exactValue lead ec ef Bc Bf : ℝ)
    (hs : 1 < s) (hc : |ec| ≤ Bc) (hf : |ef| ≤ Bf) :
    |extrapolate s (exactValue+lead+ec) (exactValue+lead/s+ef) - exactValue|
       ≤ (s*Bf+Bc)/(s-1)
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `calc` (verkettet Gleichheiten oder Ungleichungen); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
