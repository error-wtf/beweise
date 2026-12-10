# E067_LEAN_A_Cone.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/e067/E067_LEAN_A_Cone.lean](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/e067/E067_LEAN_A_Cone.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_SAGNAC_E067_20261124/e067/E067_LEAN_A_Cone.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `9f1c95614785090eb54ee33ae26b0723d40e53709a4056fcfe73de374c444631`; Arbeitsstand (mtime, UTC): `2026-11-24T05:48:12+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `E067LeanA`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 4 Theorem-Einträge | [`Mathverify.E067_LEAN_A_Cone`](../../projekte/mathverify/Mathverify/E067_LEAN_A_Cone.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/Mathverify__Mathverify_E067_LEAN_A_Cone.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/Mathverify__Mathverify_E067_LEAN_A_Cone.json) |
| Mathverify-Replay 03.12. | `BUILT_AND_AUDITED`; 4 Theorem-Einträge | [`Mathverify.E067_LEAN_A_Cone`](../../projekte/mathverify/Mathverify/E067_LEAN_A_Cone.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.E067_LEAN_A_Cone.build.log) · [Theorem-Typen](../../evidence/mathverify-20261203/declarations/Mathverify.E067_LEAN_A_Cone.json) |

## Fachliche Einordnung

Verwendet Homogenität der Determinante eines Dreierblocks und setzt die konkret angenommene Relation zwischen K und G ein. Der Ausschluss weiterer Wurzeln hängt vom Symbolansatz und den Nichtsingularitätsprämissen ab.

## Einzelaussagen

### `det_smul_three` · theorem

[Original, Zeile 17](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/e067/E067_LEAN_A_Cone.lean#L17). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem det_smul_three (K : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) :
    Matrix.det (c • K) = c ^ 3 * Matrix.det K
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um).

### `symbol_under_identity` · theorem

[Original, Zeile 23](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/e067/E067_LEAN_A_Cone.lean#L23). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem symbol_under_identity (K G : Matrix (Fin 3) (Fin 3) ℝ) (fh ν : ℝ)
    (hG : G = fh • K) :
    Matrix.det (ν^2 • K - G) = (ν^2 - fh) ^ 3 * Matrix.det K
```

Im Beweisskript sichtbar: `subst` (eliminiert eine Variable über eine Gleichheit); `rw` (schreibt mit angegebenen Gleichheiten um).

### `no_other_roots` · theorem

[Original, Zeile 31](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/e067/E067_LEAN_A_Cone.lean#L31). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem no_other_roots (K G : Matrix (Fin 3) (Fin 3) ℝ) (fh ν : ℝ)
    (hK : Matrix.det K ≠ 0) (hG : G = fh • K) (hν : ν^2 ≠ fh) :
    Matrix.det (ν^2 • K - G) ≠ 0
```

Im Beweisskript sichtbar: `subst` (eliminiert eine Variable über eine Gleichheit); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `Z_positivity` · theorem

[Original, Zeile 42](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/e067/E067_LEAN_A_Cone.lean#L42). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem Z_positivity (φ : ℝ) (hφ : 2 - φ > 0) :
    0 < 1 / (2 - φ) + 3 / (2 * (2 - φ) ^ 2)
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `rw` (schreibt mit angegebenen Gleichheiten um).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
