# SszItem9Unterbestimmung.lean

- Quelle: [eigen/ssz/Mathverify/SszItem9Unterbestimmung.lean](../../eigen/ssz/Mathverify/SszItem9Unterbestimmung.lean)
- Herkunft im Arbeitsbestand: `math-verify/Mathverify/SszItem9Unterbestimmung.lean`; Zuordnung: math-verify: Arbeitsbestand.
- SHA-256: `a28a7010ad28183adadeb548a2d8ac621801681873764f23327def9d37c6d4f8`; Arbeitsstand (mtime, UTC): `2026-11-24T11:18:46+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `SszItem9`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`Mathverify.SszItem9Unterbestimmung`](../../eigen/ssz/Mathverify/SszItem9Unterbestimmung.lean) | [Quittung](../../forschung/belege/quittung.json) |
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`Mathverify.SszItem9Unterbestimmung`](../../projekte/mathverify/Mathverify/SszItem9Unterbestimmung.lean) | [Quittung](../../forschung/belege/quittung.json) |
| Mathverify-Replay 03.12. | `ELABORATION_FAILED` | [`Mathverify.SszItem9Unterbestimmung`](../../projekte/mathverify/Mathverify/SszItem9Unterbestimmung.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SszItem9Unterbestimmung.build.log) |

## Fachliche Einordnung

Behandelt Entkopplung, Gegenbeispiele und β-Werte unterschiedlicher präziser Profile. Die Unterscheidung der Profile verhindert, dass aus einem Spezialfall eine allgemeine Festlegung von β gemacht wird.

## Einzelaussagen

### `deriv_A2_quadratic_at_zero` · theorem

[Original, Zeile 27](../../eigen/ssz/Mathverify/SszItem9Unterbestimmung.lean#L27). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem deriv_A2_quadratic_at_zero (b : ℝ) :
    deriv (fun x => Real.exp (b * x ^ 2)) 0 = 0
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `decoupling_slope` · theorem

[Original, Zeile 36](../../eigen/ssz/Mathverify/SszItem9Unterbestimmung.lean#L36). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem decoupling_slope (b : ℝ) :
    deriv (fun x => Real.exp (b * x ^ 2)) 0 = 0
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `deriv_linear_coupling_at_zero` · theorem

[Original, Zeile 42](../../eigen/ssz/Mathverify/SszItem9Unterbestimmung.lean#L42). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem deriv_linear_coupling_at_zero (a : ℝ) :
    deriv (fun x => 1 + 2 * a * x) 0 = 2 * a
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `counterexample_nonzero` · theorem

[Original, Zeile 46](../../eigen/ssz/Mathverify/SszItem9Unterbestimmung.lean#L46). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem counterexample_nonzero (a : ℝ) (ha : a ≠ 0) :
    deriv (fun x => 1 + 2 * a * x) 0 ≠ 0
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `beta_p0_eq_5_half` · theorem

[Original, Zeile 55](../../eigen/ssz/Mathverify/SszItem9Unterbestimmung.lean#L55). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem beta_p0_eq_5_half : betaOf 0 = 5 / 2
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `beta_p3_eq_1` · theorem

[Original, Zeile 57](../../eigen/ssz/Mathverify/SszItem9Unterbestimmung.lean#L57). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem beta_p3_eq_1 : betaOf 3 = 1
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `endpoints_differ` · theorem

[Original, Zeile 60](../../eigen/ssz/Mathverify/SszItem9Unterbestimmung.lean#L60). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem endpoints_differ : betaOf 0 ≠ betaOf 3
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `sol_p3_satisfies` · theorem

[Original, Zeile 82](../../eigen/ssz/Mathverify/SszItem9Unterbestimmung.lean#L82). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem sol_p3_satisfies (M C r : ℝ) (hr : r ≠ 0) (hpos : -2 / (M / r + C) > 0) :
    sszt_eq 3 M (fun x => sol_p3 M C x) r
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `exact` (übergibt einen expliziten Beweisterm); `rfl` (nutzt definitorische Gleichheit); `ring` (normalisiert Polynomidentitäten).

### `sol_p3_initial` · theorem

[Original, Zeile 135](../../eigen/ssz/Mathverify/SszItem9Unterbestimmung.lean#L135). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem sol_p3_initial (M C r0 Ξ0 : ℝ) (hinit : sol_p3 M C r0 = Ξ0) :
    Ξ0 = ((-2) / (M / r0 + C)) ^ (1/2) - 1
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
