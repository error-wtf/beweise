# dn_closure.lean

- Quelle: [eigen/ssz/ergaenzungen/identifizierbarkeit/107cd7d527d4/dn_closure.lean](../../eigen/ssz/ergaenzungen/identifizierbarkeit/107cd7d527d4/dn_closure.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_DN_LEAN_CLOSURE_V1/dn_closure.lean`; Zuordnung: SSZ-Ergänzung: identifizierbarkeit.
- SHA-256: `107cd7d527d4803c466532010e9bebd7effeb8c4f491b2278e2a2a2f5da0aff8`; Arbeitsstand (mtime, UTC): `2026-10-13T01:10:10.677862+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `rank2_main`, `Mathlib.Analysis.Calculus.Deriv.Inv`, `Mathlib.Analysis.SpecialFunctions.ExpDeriv`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`dn_closure`](../../eigen/ssz/ergaenzungen/identifizierbarkeit/107cd7d527d4/dn_closure.lean) | [Quittung](../../forschung/belege/quittung.json) |

## Fachliche Einordnung

Die Kettenregel zerlegt den D/N-Jacobian; die explizite Determinante ist unter den deklarierten Nichtentartungsannahmen von null verschieden. Keine globale Injektivität oder experimentelle Konditionsschranke.

## Einzelaussagen

### `exp_arg_pos_lt_two` · lemma

[Original, Zeile 40](../../eigen/ssz/ergaenzungen/identifizierbarkeit/107cd7d527d4/dn_closure.lean#L40). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma exp_arg_pos_lt_two (u r : ℝ) (hr : r ≠ 0) (hpos : 0 < u / r) :
    0 < 2 - Real.exp (-u / r)
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `bigD_deriv_u` · theorem

[Original, Zeile 51](../../eigen/ssz/ergaenzungen/identifizierbarkeit/107cd7d527d4/dn_closure.lean#L51). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem bigD_deriv_u (u r : ℝ) (hr : r ≠ 0) (hpos : 0 < u / r) :
    HasDerivAt (fun t => bigD t r) (cD u r) u
```

Im Beweisskript sichtbar: `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten); `exact` (übergibt einen expliziten Beweisterm).

### `bigN_deriv_w` · theorem

[Original, Zeile 70](../../eigen/ssz/ergaenzungen/identifizierbarkeit/107cd7d527d4/dn_closure.lean#L70). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem bigN_deriv_w (w r : ℝ) :
    HasDerivAt (fun t => bigN t r) (cN w r) w
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten); `exact` (übergibt einen expliziten Beweisterm).

### `fderiv_D` · theorem

[Original, Zeile 82](../../eigen/ssz/ergaenzungen/identifizierbarkeit/107cd7d527d4/dn_closure.lean#L82). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem fderiv_D (rs φ r : ℝ) (hr : r ≠ 0) (hpos : 0 < φ * rs / r) :
    HasFDerivAt (fun p : ℝ × ℝ => bigD (p.2 * p.1) r)
      ((cD (φ * rs) r) • (prodCovector rs φ)) (rs, φ)
```

Im Beweisskript sichtbar: `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten); `exact` (übergibt einen expliziten Beweisterm).

### `fderiv_N` · theorem

[Original, Zeile 98](../../eigen/ssz/ergaenzungen/identifizierbarkeit/107cd7d527d4/dn_closure.lean#L98). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem fderiv_N (rs φ r : ℝ) (hrs : rs ≠ 0) :
    HasFDerivAt (fun p : ℝ × ℝ => bigN (p.2 / p.1) r)
      ((cN (φ / rs) r) • (wCovector rs φ)) (rs, φ)
```

Im Beweisskript sichtbar: `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten); `exact` (übergibt einen expliziten Beweisterm).

### `fderiv_DN` · theorem

[Original, Zeile 114](../../eigen/ssz/ergaenzungen/identifizierbarkeit/107cd7d527d4/dn_closure.lean#L114). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem fderiv_DN (rs φ r : ℝ) (hrs : rs ≠ 0) (hr : r ≠ 0) (hpos : 0 < φ * rs / r) :
    HasFDerivAt (fun p : ℝ × ℝ => (bigD (p.2 * p.1) r, bigN (p.2 / p.1) r))
      (((cD (φ * rs) r) • (prodCovector rs φ)).prod
       ((cN (φ / rs) r) • (wCovector rs φ)))
      (rs, φ)
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `cD_mul_cN` · lemma

[Original, Zeile 130](../../eigen/ssz/ergaenzungen/identifizierbarkeit/107cd7d527d4/dn_closure.lean#L130). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma cD_mul_cN (u w r : ℝ) (hr : r ≠ 0) (hne : 2 - Real.exp (-u / r) ≠ 0) :
    cD u r * cN w r
      = -(Real.exp (-u / r - w * r) / (2 - Real.exp (-u / r)) ^ 2)
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `detDN_value` · theorem

[Original, Zeile 144](../../eigen/ssz/ergaenzungen/identifizierbarkeit/107cd7d527d4/dn_closure.lean#L144). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem detDN_value (rs φ r : ℝ) (hrs : rs ≠ 0) (hφ : φ ≠ 0) (hr : r ≠ 0)
    (hpos : 0 < φ * rs / r) :
    detDN rs φ r ≠ 0 ∧
    detDN rs φ r
      = (2 * φ / rs) * (cD (φ * rs) r * cN (φ / rs) r)
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `exact` (übergibt einen expliziten Beweisterm); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
