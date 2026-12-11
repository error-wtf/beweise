# E067B2A3Derivative.lean

- Quelle: [eigen/ssz/Mathverify/E067B2A3Derivative.lean](../../eigen/ssz/Mathverify/E067B2A3Derivative.lean)
- Herkunft im Arbeitsbestand: `math-verify/Mathverify/E067B2A3Derivative.lean`; Zuordnung: math-verify: Arbeitsbestand.
- SHA-256: `3195a7bce959c8f5f9e1597005b685827e09448bd0e4c56ec4f48fc4db1e060a`; Arbeitsstand (mtime, UTC): `2026-11-23T01:51:44+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `TotDeriv`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`Mathverify.E067B2A3Derivative`](../../eigen/ssz/Mathverify/E067B2A3Derivative.lean) | [Quittung](../../forschung/belege/quittung.json) |
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`Mathverify.E067B2A3Derivative`](../../projekte/mathverify/Mathverify/E067B2A3Derivative.lean) | [Quittung](../../forschung/belege/quittung.json) |
| Mathverify-Replay 03.12. | `ELABORATION_FAILED` | [`Mathverify.E067B2A3Derivative`](../../projekte/mathverify/Mathverify/E067B2A3Derivative.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.E067B2A3Derivative.build.log) |

## Fachliche Einordnung

Formuliert einen abstrakten totalen Ableitungsoperator über algebraische Axiome einer Derivation. Die Konstantenregeln und Produktregeln werden vor der konkreten a₃-Identität verwendet; eine numerische Anpassung kommt in diesem Modellbeweis nicht vor.

## Einzelaussagen

### `zero'` · theorem

[Original, Zeile 29](../../eigen/ssz/Mathverify/E067B2A3Derivative.lean#L29). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem zero' (T : TotDeriv) : T.D 0 = 0
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `one` · theorem

[Original, Zeile 34](../../eigen/ssz/Mathverify/E067B2A3Derivative.lean#L34). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem one (T : TotDeriv) : T.D 1 = 0
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `nat_const` · theorem

[Original, Zeile 39](../../eigen/ssz/Mathverify/E067B2A3Derivative.lean#L39). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem nat_const (T : TotDeriv) (n : ℕ) : T.D (n : ℝ) = 0
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um).

### `neg_one` · theorem

[Original, Zeile 49](../../eigen/ssz/Mathverify/E067B2A3Derivative.lean#L49). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem neg_one (T : TotDeriv) : T.D (-1 : ℝ) = 0
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `const_mul` · theorem

[Original, Zeile 57](../../eigen/ssz/Mathverify/E067B2A3Derivative.lean#L57). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem const_mul (T : TotDeriv) (c x : ℝ) (hc : T.D c = 0) :
    T.D (c * x) = c * T.D x
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `inv_const` · theorem

[Original, Zeile 63](../../eigen/ssz/Mathverify/E067B2A3Derivative.lean#L63). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem inv_const (T : TotDeriv) (c : ℝ) (hc : T.D c = 0) (hne : c ≠ 0) :
    T.D (c⁻¹) = 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `exact` (übergibt einen expliziten Beweisterm).

### `div_two` · theorem

[Original, Zeile 74](../../eigen/ssz/Mathverify/E067B2A3Derivative.lean#L74). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem div_two (T : TotDeriv) (x : ℝ) : T.D (x / 2) = T.D x / 2
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `div_four` · theorem

[Original, Zeile 84](../../eigen/ssz/Mathverify/E067B2A3Derivative.lean#L84). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem div_four (T : TotDeriv) (x : ℝ) : T.D (x / 4) = T.D x / 4
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um).

### `sq` · theorem

[Original, Zeile 93](../../eigen/ssz/Mathverify/E067B2A3Derivative.lean#L93). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem sq (T : TotDeriv) (x : ℝ) : T.D (x ^ 2) = 2 * x * T.D x
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `a3_eq_closed` · theorem

[Original, Zeile 105](../../eigen/ssz/Mathverify/E067B2A3Derivative.lean#L105). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem a3_eq_closed (r p F q : ℝ) : a3 r p F q = a3closed r p F q
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `deriv_scale_q1` · theorem

[Original, Zeile 110](../../eigen/ssz/Mathverify/E067B2A3Derivative.lean#L110). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem deriv_scale_q1 (T : TotDeriv) (r p q : ℝ) :
    T.D (q * (p * r ^ 2 / 4))
      = T.D q * (p * r ^ 2 / 4) + q * (T.D p * r ^ 2 / 4 + p * r * T.D r / 2)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `deriv_scale_q2` · theorem

[Original, Zeile 122](../../eigen/ssz/Mathverify/E067B2A3Derivative.lean#L122). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem deriv_scale_q2 (T : TotDeriv) (r F q : ℝ) :
    T.D (q * (r * F / 2))
      = T.D q * (r * F / 2) + q * (T.D r * F / 2 + r * T.D F / 2)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `deriv_a3_prule` · theorem

[Original, Zeile 135](../../eigen/ssz/Mathverify/E067B2A3Derivative.lean#L135). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem deriv_a3_prule (T : TotDeriv) (r p F q : ℝ) :
    T.D (a3 r p F q)
      = -(T.D p * a1 r q + p * T.D (a1 r q)) / 2
        - (T.D r * a4 F q + r * T.D (a4 F q))
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um).

### `deriv_a3_eq_closed` · theorem

[Original, Zeile 157](../../eigen/ssz/Mathverify/E067B2A3Derivative.lean#L157). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem deriv_a3_eq_closed (T : TotDeriv) (r p F q : ℝ) :
    T.D (a3 r p F q) = T.D (a3closed r p F q)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um).

### `deriv_a3closed_explicit` · theorem

[Original, Zeile 163](../../eigen/ssz/Mathverify/E067B2A3Derivative.lean#L163). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem deriv_a3closed_explicit (T : TotDeriv) (r p F q : ℝ) :
    T.D (a3closed r p F q)
      = T.D q * (p * r ^ 2 / 4 - r * F / 2)
        + q * (T.D p * r ^ 2 / 4 + p * r * T.D r / 2 - T.D F * r / 2 - F * T.D r / 2)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `deriv_forms_consistent` · theorem

[Original, Zeile 177](../../eigen/ssz/Mathverify/E067B2A3Derivative.lean#L177). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem deriv_forms_consistent (T : TotDeriv) (r p F q : ℝ) :
    (-(T.D p * a1 r q + p * T.D (a1 r q)) / 2
      - (T.D r * a4 F q + r * T.D (a4 F q)))
      = (T.D q * (p * r ^ 2 / 4 - r * F / 2)
        + q * (T.D p * r ^ 2 / 4 + p * r * T.D r / 2 - T.D F * r / 2 - F * T.D r / 2))
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
