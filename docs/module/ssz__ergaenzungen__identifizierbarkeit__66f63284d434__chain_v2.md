# chain_v2.lean

- Quelle: [eigen/ssz/ergaenzungen/identifizierbarkeit/66f63284d434/chain_v2.lean](../../eigen/ssz/ergaenzungen/identifizierbarkeit/66f63284d434/chain_v2.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_DN_CHAIN_LEAN_V1/chain_v2.lean`; Zuordnung: SSZ-Ergänzung: identifizierbarkeit.
- SHA-256: `66f63284d434a64fa6d7b6b22f84d5d9f6ddad8eb6d9015373d407910401a28b`; Arbeitsstand (mtime, UTC): `2026-10-13T00:37:25.023918+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `rank2_main`, `Mathlib.Analysis.Calculus.Deriv.Inv`, `Mathlib.Analysis.SpecialFunctions.ExpDeriv`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`chain_v2`](../../eigen/ssz/ergaenzungen/identifizierbarkeit/66f63284d434/chain_v2.lean) | [Quittung](../../forschung/belege/quittung.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `bigD_deriv_u` · theorem

[Original, Zeile 26](../../eigen/ssz/ergaenzungen/identifizierbarkeit/66f63284d434/chain_v2.lean#L26). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem bigD_deriv_u (u r : ℝ) (hr : r ≠ 0) (hpos : 0 < u / r) :
    HasDerivAt (fun t => bigD t r)
      (-Real.exp (-u / r) / (r * (2 - Real.exp (-u / r)) ^ 2)) u
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `exact` (übergibt einen expliziten Beweisterm).

### `bigN_deriv_w` · theorem

[Original, Zeile 56](../../eigen/ssz/ergaenzungen/identifizierbarkeit/66f63284d434/chain_v2.lean#L56). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem bigN_deriv_w (w r : ℝ) :
    HasDerivAt (fun t => bigN t r) (r * Real.exp (-w * r)) w
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten); `exact` (übergibt einen expliziten Beweisterm).

### `cD_ne_zero` · theorem

[Original, Zeile 76](../../eigen/ssz/ergaenzungen/identifizierbarkeit/66f63284d434/chain_v2.lean#L76). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem cD_ne_zero (u r : ℝ) (hr : r ≠ 0) (hpos : 0 < u / r) : cD u r ≠ 0
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `exact` (übergibt einen expliziten Beweisterm).

### `cN_ne_zero` · theorem

[Original, Zeile 93](../../eigen/ssz/ergaenzungen/identifizierbarkeit/66f63284d434/chain_v2.lean#L93). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem cN_ne_zero (w r : ℝ) (hr : r ≠ 0) : cN w r ≠ 0
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm).

### `fderiv_D` · theorem

[Original, Zeile 100](../../eigen/ssz/ergaenzungen/identifizierbarkeit/66f63284d434/chain_v2.lean#L100). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem fderiv_D (rs φ r : ℝ) (hr : r ≠ 0) (hpos : 0 < φ * rs / r) :
    HasFDerivAt (fun p : ℝ × ℝ => bigD (p.2 * p.1) r)
      ((cD (φ * rs) r) • (prodCovector rs φ)) (rs, φ)
```

Im Beweisskript sichtbar: `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten); `exact` (übergibt einen expliziten Beweisterm).

### `fderiv_N` · theorem

[Original, Zeile 117](../../eigen/ssz/ergaenzungen/identifizierbarkeit/66f63284d434/chain_v2.lean#L117). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem fderiv_N (rs φ r : ℝ) (hrs : rs ≠ 0) :
    HasFDerivAt (fun p : ℝ × ℝ => bigN (p.2 / p.1) r)
      ((cN (φ / rs) r) • (wCovector rs φ)) (rs, φ)
```

Im Beweisskript sichtbar: `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten); `exact` (übergibt einen expliziten Beweisterm).

### `fderiv_DN` · theorem

[Original, Zeile 133](../../eigen/ssz/ergaenzungen/identifizierbarkeit/66f63284d434/chain_v2.lean#L133). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem fderiv_DN (rs φ r : ℝ) (hrs : rs ≠ 0) (hr : r ≠ 0) (hpos : 0 < φ * rs / r) :
    HasFDerivAt (fun p : ℝ × ℝ => (bigD (p.2 * p.1) r, bigN (p.2 / p.1) r))
      (((cD (φ * rs) r) • (prodCovector rs φ)).prod
       ((cN (φ / rs) r) • (wCovector rs φ)))
      (rs, φ)
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `rank2_DN_main` · theorem

[Original, Zeile 144](../../eigen/ssz/ergaenzungen/identifizierbarkeit/66f63284d434/chain_v2.lean#L144). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rank2_DN_main (rs φ r : ℝ) (hrs : rs ≠ 0) (hφ : φ ≠ 0) (hr : r ≠ 0)
    (hpos : 0 < φ * rs / r) :
    Function.Injective
      (fderiv ℝ (fun p : ℝ × ℝ => (bigD (p.2 * p.1) r, bigN (p.2 / p.1) r)) (rs, φ))
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `exact` (übergibt einen expliziten Beweisterm); `ring` (normalisiert Polynomidentitäten).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
