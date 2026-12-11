# SszP0Metrics.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Metrics.lean](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Metrics.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Metrics.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `caaa11910d6bacdaa7f8c39dcea47ff614539e0fe53f0f852622a5cc30e9b4a8`; Arbeitsstand (mtime, UTC): `2026-11-24T05:51:11+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 13 Theorem-Einträge | [`Mathverify.SszP0Metrics`](../../projekte/mathverify/Mathverify/SszP0Metrics.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/Mathverify__Mathverify_SszP0Metrics.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/Mathverify__Mathverify_SszP0Metrics.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 13 Theorem-Einträge | [`Mathverify.SszP0Metrics`](../../projekte/mathverify/Mathverify/SszP0Metrics.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SszP0Metrics.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.SszP0Metrics.json) |

## Fachliche Einordnung

Instanziiert Reihenkoeffizienten und Folgeidentitäten der P0-Metriken. Die Aussagen über Näherungen und empirische Passung bleiben außerhalb eines algebraischen Replays getrennt.

## Einzelaussagen

### `p0_a2_truncation` · theorem

[Original, Zeile 14](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Metrics.lean#L14). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem p0_a2_truncation (u : ℝ) :
    (1 + u)^2 * (1 - 2*u + 3*u^2) = 1 + 4*u^3 + 3*u^4
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten).

### `p0_b1_expansion` · theorem

[Original, Zeile 18](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Metrics.lean#L18). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem p0_b1_expansion (u : ℝ) : (1 + u)^2 = 1 + 2*u + u^2
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten).

### `p0_gamma_beta_instantiation` · theorem

[Original, Zeile 25](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Metrics.lean#L25). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem p0_gamma_beta_instantiation :
    ((3:ℝ) + 2) / 2 = 5/2 ∧ ((2:ℝ) / 2) = 1
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `p0_perihelion_ratio_half` · theorem

[Original, Zeile 30](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Metrics.lean#L30). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem p0_perihelion_ratio_half :
    ((2:ℝ) + 2*1 - 5/2) / 3 = 1/2
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `p0_misner_sharp` · theorem

[Original, Zeile 39](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Metrics.lean#L39). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem p0_misner_sharp (r l : ℝ) (hr : r ≠ 0) (hl : l ≠ 0) (hrl : r + l ≠ 0) :
    r * (1 - 1/(1 + l/r)^2) / (2*l) = r * (2*r + l) / (2*(r + l)^2)
```

Im Beweisskript sichtbar: `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `p0_ms_at_two_l` · theorem

[Original, Zeile 49](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Metrics.lean#L49). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem p0_ms_at_two_l (l : ℝ) (hl : l ≠ 0) :
    (2*l) * (2*(2*l) + l) / (2*((2*l) + l)^2) = 5/9
```

Im Beweisskript sichtbar: `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

### `twofold_det_factorization` · theorem

[Original, Zeile 61](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Metrics.lean#L61). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem twofold_det_factorization (w k : ℝ) :
    ((w^2 - 7/10*k^2)^2 - (1/5*w^2 - 1/10*k^2)^2)
      = 24/25 * (w^2 - 2/3*k^2) * (w^2 - 3/4*k^2)
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten).

### `tinv_s_components` · theorem

[Original, Zeile 67](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Metrics.lean#L67). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem tinv_s_components :
    (((68:ℝ)/100) / (24/25) = 17/24)
    ∧ (((-1:ℝ)/25 * 25/24) = -1/24)
    ∧ (((68:ℝ)/100) / (24/25) = 17/24)
    ∧ (((-1:ℝ)/25 * 25/24) = -1/24)
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `twofold_eigen_two_thirds` · theorem

[Original, Zeile 77](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Metrics.lean#L77). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem twofold_eigen_two_thirds :
    ((2:ℝ)/3)^2 - (17/12)*(2/3) + 1/2 = 0
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `twofold_eigen_three_quarters` · theorem

[Original, Zeile 80](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Metrics.lean#L80). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem twofold_eigen_three_quarters :
    ((3:ℝ)/4)^2 - (17/12)*(3/4) + 1/2 = 0
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `split_diagnostic_one_over_290` · theorem

[Original, Zeile 84](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Metrics.lean#L84). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem split_diagnostic_one_over_290 :
    (1:ℝ) - ((2/3 + 3/4)^2) / (2 * ((2/3)^2 + (3/4)^2)) = 1/290
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `split_diagnostic_one_over_289` · theorem

[Original, Zeile 89](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Metrics.lean#L89). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem split_diagnostic_one_over_289 :
    (1:ℝ) - 4*((2:ℝ)/3 * 3/4) / (2/3 + 3/4)^2 = 1/289
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `split_diagnostics_distinct` · theorem

[Original, Zeile 92](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Metrics.lean#L92). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem split_diagnostics_distinct : (1:ℝ)/290 ≠ 1/289
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
