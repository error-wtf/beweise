# SSZProfileDisambiguation.lean

- Quelle: [eigen/ssz/ergaenzungen/profile-qnm/103b192f5603/SSZProfileDisambiguation.lean](../../eigen/ssz/ergaenzungen/profile-qnm/103b192f5603/SSZProfileDisambiguation.lean)
- Herkunft im Arbeitsbestand: `physics/formal-specialized.5YDmMjWW/ssz/excluded/SSZProfileDisambiguation.lean`; Zuordnung: SSZ-Ergänzung: profile-qnm.
- SHA-256: `103b192f56033af4d56ad9c4adb41c1011f978b5bc67da9e81f8c2a6e19ce4e2`; Arbeitsstand (mtime, UTC): `2026-11-24T13:09:34.855949+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `SSZProfileDisambiguation`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `AUSGENOMMEN` | [`103b192f5603.SSZProfileDisambiguation`](../../eigen/ssz/ergaenzungen/profile-qnm/103b192f5603/SSZProfileDisambiguation.lean) | [Quittung](../../forschung/belege/quittung.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `inverse_deriv` · theorem

[Original, Zeile 8](../../eigen/ssz/ergaenzungen/profile-qnm/103b192f5603/SSZProfileDisambiguation.lean#L8). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem inverse_deriv (a r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (inverseProfile a) (-(a / r^2) * Real.exp (-(a / r))) r
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `ring` (normalisiert Polynomidentitäten).

### `direct_deriv` · theorem

[Original, Zeile 18](../../eigen/ssz/ergaenzungen/profile-qnm/103b192f5603/SSZProfileDisambiguation.lean#L18). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem direct_deriv (a r : ℝ) :
    HasDerivAt (directProfile a) (a * Real.exp (-(a * r))) r
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `ring` (normalisiert Polynomidentitäten).

### `inverse_decreasing` · theorem

[Original, Zeile 27](../../eigen/ssz/ergaenzungen/profile-qnm/103b192f5603/SSZProfileDisambiguation.lean#L27). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem inverse_decreasing (a : ℝ) (ha : 0 < a) :
    StrictAntiOn (inverseProfile a) (Set.Ioi 0)
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm).

### `direct_increasing` · theorem

[Original, Zeile 36](../../eigen/ssz/ergaenzungen/profile-qnm/103b192f5603/SSZProfileDisambiguation.lean#L36). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem direct_increasing (a : ℝ) (ha : 0 < a) : StrictMono (directProfile a)
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm).

### `same_iff_unit` · theorem

[Original, Zeile 40](../../eigen/ssz/ergaenzungen/profile-qnm/103b192f5603/SSZProfileDisambiguation.lean#L40). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem same_iff_unit (a x : ℝ) (ha : 0 < a) (hx : 0 < x) :
    inverseProfile a x = directProfile a x ↔ x = 1
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `rfl` (nutzt definitorische Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `wrong_gradient_positive` · theorem

[Original, Zeile 56](../../eigen/ssz/ergaenzungen/profile-qnm/103b192f5603/SSZProfileDisambiguation.lean#L56). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem wrong_gradient_positive (phi rs r : ℝ) (hp : 0 < phi) (hs : 0 < rs) :
    0 < (phi / rs) * Real.exp (-(phi*rs/r))
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `physical_inverse_gradient` · theorem

[Original, Zeile 60](../../eigen/ssz/ergaenzungen/profile-qnm/103b192f5603/SSZProfileDisambiguation.lean#L60). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem physical_inverse_gradient (phi rs r : ℝ) (hp : 0 < phi) (hs : 0 < rs) (hr : 0 < r) :
    deriv (inverseProfile (phi*rs)) r < 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
