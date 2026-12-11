# SszP0Isotropic.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Isotropic.lean](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Isotropic.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Isotropic.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `06f3a7597d70f8b255f1aaadf1d958f64c2e9b582dc2733571fc3b5a48a22c94`; Arbeitsstand (mtime, UTC): `2026-11-24T05:51:11+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 13 Theorem-Einträge | [`Mathverify.SszP0Isotropic`](../../projekte/mathverify/Mathverify/SszP0Isotropic.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/Mathverify__Mathverify_SszP0Isotropic.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/Mathverify__Mathverify_SszP0Isotropic.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 13 Theorem-Einträge | [`Mathverify.SszP0Isotropic`](../../projekte/mathverify/Mathverify/SszP0Isotropic.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SszP0Isotropic.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.SszP0Isotropic.json) |

## Fachliche Einordnung

Beweist Isotropie- und Entwicklungsidentitäten für die im Modul gesetzten Größen. Ein formaler Reihenkoeffizient des Ansatzes beweist keine eindeutige fundamentale Dynamik.

## Einzelaussagen

### `isotropy_diff` · theorem

[Original, Zeile 18](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Isotropic.lean#L18). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem isotropy_diff (b1 b2 s1 s2 u : ℝ) :
    (1 + s1*u + s2*u^2)^2 * (1 + b1*u + b2*u^2) - (1 - s2*u^2)^2
      = (b1 + 2*s1)*u + (s1^2 + 2*s1*b1 + b2 + 4*s2)*u^2
        + (2*s1*s2 + 2*s1*b2 + s1^2*b1 + 2*s2*b1)*u^3
        + (2*s1*b1*s2 + s1^2*b2 + 2*s2*b2)*u^4
        + (2*s1*b2*s2 + b1*s2^2)*u^5 + (b2*s2^2)*u^6
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten).

### `isotropy_solution` · theorem

[Original, Zeile 27](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Isotropic.lean#L27). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem isotropy_solution (b1 b2 s1 s2 : ℝ) (h1 : b1 + 2*s1 = 0)
    (h2 : s1^2 + 2*s1*b1 + b2 + 4*s2 = 0) :
    s1 = -b1/2 ∧ s2 = (3*b1^2 - 4*b2)/16
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `rw` (schreibt mit angegebenen Gleichheiten um); `ring_nf` (normalisiert Polynomterme).

### `inversion_remainder` · theorem

[Original, Zeile 42](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Isotropic.lean#L42). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem inversion_remainder (s1 s2 w : ℝ) :
    (1 + s1*(w + s1*w^2) + s2*(w + s1*w^2)^2) * w - (w + s1*w^2)
      = (s1^2 + s2)*w^3 + (2*s1*s2)*w^4 + (s1^2*s2)*w^5
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten).

### `k2_first_order` · theorem

[Original, Zeile 48](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Isotropic.lean#L48). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem k2_first_order (b1 s1 s2 w : ℝ) :
    (1 + s1*(w + s1*w^2) + s2*(w + s1*w^2)^2)^2 * (1 + b1*w)
      = 1 + (2*s1 + b1)*w + (3*s1^2 + 2*s2 + 2*s1*b1)*w^2
        + (6*s1*s2 + 3*s1^2*b1 + 2*s1^3 + 2*s2*b1)*w^3
        + (6*s1*b1*s2 + 8*s1^2*s2 + 2*s1^3*b1 + s1^4 + s2^2)*w^4
        + (4*s1*s2^2 + 8*s1^2*s2*b1 + 6*s1^3*s2 + s1^4*b1 + s2^2*b1)*w^5
        + (4*s1*b1*s2^2 + 6*s1^2*s2^2 + 2*s1^4*s2 + 6*s1^3*s2*b1)*w^6
        + (6*s1^2*s2^2*b1 + 4*s1^3*s2^2 + 2*s1^4*s2*b1)*w^7
        + (4*s1^3*s2^2*b1 + s1^4*s2^2)*w^8
        + (b1*s1^4*s2^2)*w^9
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten).

### `gamma_coefficient` · theorem

[Original, Zeile 61](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Isotropic.lean#L61). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem gamma_coefficient (b1 s1 : ℝ) (h1 : b1 + 2*s1 = 0) : -2*s1 = b1
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `a_u0_expansion` · theorem

[Original, Zeile 64](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Isotropic.lean#L64). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem a_u0_expansion (a2 s1 w : ℝ) :
    1 - 2*(w + s1*w^2) + a2*(w + s1*w^2)^2
      = 1 - 2*w + (a2 - 2*s1)*w^2 + (2*a2*s1)*w^3 + (a2*s1^2)*w^4
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten).

### `beta_coefficient` · theorem

[Original, Zeile 70](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Isotropic.lean#L70). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem beta_coefficient (a2 b1 s1 : ℝ) (h1 : b1 + 2*s1 = 0) : a2 - 2*s1 = a2 + b1
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `ppn_from_isotropy` · theorem

[Original, Zeile 79](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Isotropic.lean#L79). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem ppn_from_isotropy (a2 b1 b2 s1 s2 : ℝ)
    (h1 : b1 + 2*s1 = 0) (_h2 : s1^2 + 2*s1*b1 + b2 + 4*s2 = 0) :
    2*(-s1) = b1 ∧ (a2 - 2*s1) = a2 + b1
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `p0_isotropic_s1` · theorem

[Original, Zeile 88](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Isotropic.lean#L88). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem p0_isotropic_s1 : (2:ℝ) + 2*(-1) = 0
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `p0_isotropy_residual_check` · theorem

[Original, Zeile 91](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Isotropic.lean#L91). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem p0_isotropy_residual_check :
    ((-1:ℝ)^2 + 2*(-1)*2 + 1 + 4*(1/2)) = 0
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `p0_gamma_chain` · theorem

[Original, Zeile 95](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Isotropic.lean#L95). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem p0_gamma_chain : ((2:ℝ)/2) = 1
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `p0_beta_chain` · theorem

[Original, Zeile 98](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Isotropic.lean#L98). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem p0_beta_chain : ((3:ℝ) + 2)/2 = 5/2
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `negprobe_flat_map` · theorem

[Original, Zeile 102](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszP0Isotropic.lean#L102). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem negprobe_flat_map (b1 : ℝ) (hb : b1 ≠ 0) : b1 + (2:ℝ)*0 ≠ 0
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
