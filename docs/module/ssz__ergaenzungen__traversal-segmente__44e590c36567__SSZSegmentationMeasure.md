# SSZSegmentationMeasure.lean

- Quelle: [eigen/ssz/ergaenzungen/traversal-segmente/44e590c36567/SSZSegmentationMeasure.lean](../../eigen/ssz/ergaenzungen/traversal-segmente/44e590c36567/SSZSegmentationMeasure.lean)
- Herkunft im Arbeitsbestand: `physics/master-research.rn14LQaH/m8/segments/SSZSegmentationMeasure.lean`; Zuordnung: SSZ-Ergänzung: traversal-segmente.
- SHA-256: `44e590c365673992af89028f033c8b44846efcbd1dc8862abdc9fb2d61015ef9`; Arbeitsstand (mtime, UTC): `2026-11-24T16:13:28.463358+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts`, `Mathlib.Analysis.SpecialFunctions.Integrals.Basic`, `Mathlib.Topology.UniformSpace.HeineCantor`, `Mathlib.Tactic`
- Namespace-Zeilen: `SSZSegmentation`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 20 Theorem-Einträge | [`SSZSegmentationMeasure`](../../eigen/ssz/ergaenzungen/traversal-segmente/44e590c36567/SSZSegmentationMeasure.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-Traversalsegmente__SSZSegmentationMeasure.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-Traversalsegmente__SSZSegmentationMeasure.json) |

## Fachliche Einordnung

Verknüpft diskrete Mittelpunktsummen mit dem kontinuierlichen Maß für definierte Dichten, mit Fehlerkontrolle und linearem bzw. geometrischem Limit. Kein unabhängiger Nachweis einer physikalischen Segmentdichte.

## Einzelaussagen

### `cell` · theorem

[Original, Zeile 16](../../eigen/ssz/ergaenzungen/traversal-segmente/44e590c36567/SSZSegmentationMeasure.lean#L16). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem cell (n i : ℕ) (hn : 0 < n) (hi : i < n) :
    0 ≤ edge n i ∧ edge n i ≤ node n i ∧ node n i ≤ edge n (i+1) ∧
    edge n (i+1) ≤ 1 ∧ edge n (i+1) - edge n i = 1 / (n : ℝ)
```

Im Beweisskript sichtbar: `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `exact` (übergibt einen expliziten Beweisterm); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `ring` (normalisiert Polynomidentitäten).

### `midpoint_error_of_oscillation` · theorem

[Original, Zeile 29](../../eigen/ssz/ergaenzungen/traversal-segmente/44e590c36567/SSZSegmentationMeasure.lean#L29). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem midpoint_error_of_oscillation (f : ℝ → ℝ) (n : ℕ) (hn : 0 < n)
    (hf : ContinuousOn f (Icc 0 1)) (C : ℝ)
    (osc : ∀ i < n, ∀ t ∈ Icc (edge n i) (edge n (i+1)),
      |f (node n i) - f t| ≤ C) :
    |midpoint f n - ∫ t in (0:ℝ)..1, f t| ≤ C
```

Im Beweisskript sichtbar: `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions); `exact` (übergibt einen expliziten Beweisterm); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `calc` (verkettet Gleichheiten oder Ungleichungen); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `ring` (normalisiert Polynomidentitäten).

### `midpoint_tendsto` · theorem

[Original, Zeile 66](../../eigen/ssz/ergaenzungen/traversal-segmente/44e590c36567/SSZSegmentationMeasure.lean#L66). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem midpoint_tendsto (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) :
    Tendsto (midpoint f) atTop (𝓝 (∫ t in (0:ℝ)..1, f t))
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions); `rwa` (schreibt um und benutzt eine passende Annahme); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `constructor` (zerlegt das Ziel über seine Konstruktoren); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `lin_maps` · theorem

[Original, Zeile 95](../../eigen/ssz/ergaenzungen/traversal-segmente/44e590c36567/SSZSegmentationMeasure.lean#L95). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem lin_maps {a b : ℝ} (hab : a ≤ b) : MapsTo (lin a b) (Icc 0 1) (Icc a b)
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `constructor` (zerlegt das Ziel über seine Konstruktoren); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `geo_maps` · theorem

[Original, Zeile 101](../../eigen/ssz/ergaenzungen/traversal-segmente/44e590c36567/SSZSegmentationMeasure.lean#L101). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem geo_maps {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    MapsTo (geo a b) (Icc 0 1) (Icc a b)
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `linear_limit` · theorem

[Original, Zeile 113](../../eigen/ssz/ergaenzungen/traversal-segmente/44e590c36567/SSZSegmentationMeasure.lean#L113). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem linear_limit {a b m : ℝ} (hab : a < b) (e : ℝ → ℝ)
    (he : ContinuousOn e (Icc a b)) :
    Tendsto (fun n => m * midpoint (e ∘ lin a b) n) atTop
      (𝓝 (m / (b-a) * ∫ r in a..b, e r))
```

Im Beweisskript sichtbar: `fun_prop` (beweist Eigenschaften zusammengesetzter Funktionen mittels registrierter Regeln); `ring` (normalisiert Polynomidentitäten); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `geometric_limit` · theorem

[Original, Zeile 129](../../eigen/ssz/ergaenzungen/traversal-segmente/44e590c36567/SSZSegmentationMeasure.lean#L129). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem geometric_limit {a b m : ℝ} (ha : 0 < a) (hab : a < b) (e : ℝ → ℝ)
    (he : ContinuousOn e (Icc a b)) :
    Tendsto (fun n => m * midpoint (e ∘ geo a b) n) atTop
      (𝓝 (m / Real.log (b/a) * ∫ r in a..b, e r / r))
```

Im Beweisskript sichtbar: `fun_prop` (beweist Eigenschaften zusammengesetzter Funktionen mittels registrierter Regeln); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `exact` (übergibt einen expliziten Beweisterm); `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `mass_preserved` · theorem

[Original, Zeile 169](../../eigen/ssz/ergaenzungen/traversal-segmente/44e590c36567/SSZSegmentationMeasure.lean#L169). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mass_preserved (m : ℝ) (n : ℕ) (hn : 0 < n) :
    m * midpoint (fun _ => 1) n = m
```

Im Beweisskript sichtbar: `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
