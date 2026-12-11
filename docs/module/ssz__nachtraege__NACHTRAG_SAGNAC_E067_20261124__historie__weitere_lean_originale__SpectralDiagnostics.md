# SpectralDiagnostics.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SpectralDiagnostics.lean](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SpectralDiagnostics.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SpectralDiagnostics.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `26c0385e7d18a2c9f7a468baac4faf2a37f6a43a4b63be36a2d8da0f39239ac5`; Arbeitsstand (mtime, UTC): `2026-11-24T05:51:11+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`Mathverify.SpectralDiagnostics`](../../eigen/ssz/Mathverify/SpectralDiagnostics.lean) | [Quittung](../../forschung/belege/quittung.json) |
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`Mathverify.SpectralDiagnostics`](../../projekte/mathverify/Mathverify/SpectralDiagnostics.lean) | [Quittung](../../forschung/belege/quittung.json) |
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`SpectralDiagnostics`](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SpectralDiagnostics.lean) | [Quittung](../../forschung/belege/quittung.json) |
| Mathverify-Replay 03.12. | `ELABORATION_FAILED` | [`Mathverify.SpectralDiagnostics`](../../projekte/mathverify/Mathverify/SpectralDiagnostics.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SpectralDiagnostics.build.log) |

## Fachliche Einordnung

Betrifft endliche Modengewichte, inverse Partizipation und deren Extremfälle. Die algebraische Konzentration misst nicht automatisch eine experimentell gekoppelte Mode.

## Einzelaussagen

### `two_mode_convexity` · theorem

[Original, Zeile 21](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SpectralDiagnostics.lean#L21). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem two_mode_convexity (a b : ℝ) : 2 * (a * a + b * b) ≥ (a + b) ^ 2
```

Im Beweisskript sichtbar: `nlinarith` (verknüpft auch nichtlineare algebraische Fakten).

### `ipr_lower_bound` · theorem

[Original, Zeile 26](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SpectralDiagnostics.lean#L26). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem ipr_lower_bound (a b r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 ≤ r) :
    a * a + b * b + r * r ≥ (a + b) ^ 2 / 2
```

Im Beweisskript sichtbar: `nlinarith` (verknüpft auch nichtlineare algebraische Fakten).

### `neff_two_mode_bound` · theorem

[Original, Zeile 33](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SpectralDiagnostics.lean#L33). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem neff_two_mode_bound (a b r : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (_hr : 0 ≤ r)
    (hpos : 0 < a * a + b * b + r * r) (hs : (19:ℝ) / 20 ≤ a + b) :
    1 / (a * a + b * b + r * r) ≤ 800 / 361
```

Im Beweisskript sichtbar: `nlinarith` (verknüpft auch nichtlineare algebraische Fakten); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `exact` (übergibt einen expliziten Beweisterm).

### `neff_point_mass` · theorem

[Original, Zeile 47](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SpectralDiagnostics.lean#L47). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem neff_point_mass : (1:ℝ) / ((1:ℝ) * 1 + 0 * 0 + 0 * 0) = 1
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `neff_uniform_three` · theorem

[Original, Zeile 51](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SpectralDiagnostics.lean#L51). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem neff_uniform_three :
    (1:ℝ) / ((1/3:ℝ)^2 + (1/3:ℝ)^2 + (1/3:ℝ)^2) = 3
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `ipr_bound_sharp_at_balance` · theorem

[Original, Zeile 56](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SpectralDiagnostics.lean#L56). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem ipr_bound_sharp_at_balance (a : ℝ) (_ha : 0 ≤ a) :
    (2 * a) ^ 2 / 2 = a * a + a * a
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
