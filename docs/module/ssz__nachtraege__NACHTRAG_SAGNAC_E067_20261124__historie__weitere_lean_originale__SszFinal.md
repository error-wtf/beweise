# SszFinal.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszFinal.lean](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszFinal.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszFinal.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `fc3b5b9c9c53395441762a3102357958f788b3fc254a529c1c4471630b21caec`; Arbeitsstand (mtime, UTC): `2026-11-24T05:51:11+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `SszFinal`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 30 Theorem-Einträge | [`Mathverify.SszFinal`](../../projekte/mathverify/Mathverify/SszFinal.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/Mathverify__Mathverify_SszFinal.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/Mathverify__Mathverify_SszFinal.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 30 Theorem-Einträge | [`Mathverify.SszFinal`](../../projekte/mathverify/Mathverify/SszFinal.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.SszFinal.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.SszFinal.json) |

## Fachliche Einordnung

Prüft Norm-, Unitaritäts- und Protokollbedingungen innerhalb des angegebenen Traversal-Modells. Kein Schluss von einer algebraischen Normrelation auf einen beobachteten Kegel ohne zusätzliche Bindung.

## Einzelaussagen

### `norm_condition` · theorem

[Original, Zeile 16](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszFinal.lean#L16). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem norm_condition (e : ℝ) :
    1 / (1 + e * e) + e * e / (1 + e * e) = 1
```

Im Beweisskript sichtbar: `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `nonunitary_when_offdiagonal` · theorem

[Original, Zeile 24](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszFinal.lean#L24). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem nonunitary_when_offdiagonal (u a : ℝ) (hu : u ≠ 0) (ha : a ≠ 0) :
    2 * u * a ≠ 0
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `unitarity_condition_algebra` · theorem

[Original, Zeile 32](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszFinal.lean#L32). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem unitarity_condition_algebra (u a : ℝ) (h : u * u + a * a = 1) :
    u * u = 1 - a * a
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `kappa_zeta_invariant` · theorem

[Original, Zeile 39](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszFinal.lean#L39). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem kappa_zeta_invariant (kappa zeta a : ℝ) (ha : a ≠ 0) :
    (kappa / a) * (a * zeta) = kappa * zeta
```

Im Beweisskript sichtbar: `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `cone_relation_iff` · theorem

[Original, Zeile 45](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszFinal.lean#L45). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem cone_relation_iff (A B D : ℝ) (hB : B ≠ 0) :
    A / B = D * D ↔ A = D * D * B
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `protocol_a_shortening` · theorem

[Original, Zeile 59](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszFinal.lean#L59). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem protocol_a_shortening (f0 D dr c : ℝ) (hD : D ≠ 0) (hc : c ≠ 0) :
    f0 * D * (dr / (c * D)) = f0 * dr / c
```

Im Beweisskript sichtbar: `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `mass_gap_nonzero` · theorem

[Original, Zeile 65](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszFinal.lean#L65). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mass_gap_nonzero (theta eps : ℝ) (hθ : theta ≠ 0) (hε : eps ≠ 0) :
    theta / eps ≠ 0
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm).

### `laplace_symbol_forces_cos_two` · theorem

[Original, Zeile 72](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszFinal.lean#L72). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem laplace_symbol_forces_cos_two (k : ℝ) (h : 4 - 2 * Real.cos k = 0) :
    Real.cos k ≥ 2
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `exact` (übergibt einen expliziten Beweisterm).

### `cos_two_no_real_solution` · theorem

[Original, Zeile 81](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/historie/weitere_lean_originale/SszFinal.lean#L81). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem cos_two_no_real_solution (k : ℝ) : Real.cos k ≠ 2
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
