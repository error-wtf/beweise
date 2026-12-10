# E067_LEAN_B_Reduction_v2.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/e067/E067_LEAN_B_Reduction_v2.lean](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/e067/E067_LEAN_B_Reduction_v2.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_SAGNAC_E067_20261124/e067/E067_LEAN_B_Reduction_v2.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `77a102baf39d269c18d10d0e18ef39de5aecaa6425004159769eac2480c03dbc`; Arbeitsstand (mtime, UTC): `2026-11-24T05:50:09+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `E067LeanB`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 4 Theorem-Einträge | [`E067_LEAN_B_Reduction_v2`](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/e067/E067_LEAN_B_Reduction_v2.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-NachtragSagnac__E067_LEAN_B_Reduction_v2.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-NachtragSagnac__E067_LEAN_B_Reduction_v2.json) |

## Fachliche Einordnung

Separate spätere Fassung mit eigener Quellbindung. Trennt das Verschwinden des Eintrags und das luminale Beispiel; nicht einfach der ältere Datei- oder Beweisstatus.

## Einzelaussagen

### `P22_vanishes` · theorem

[Original, Zeile 33](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/e067/E067_LEAN_B_Reduction_v2.lean#L33). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem P22_vanishes (a3 a4 f ell : ℝ)
    (ha3 : a3 ≠ 0) (hf : f ≠ 0) (hEll : ell ≠ 0) (ha4 : a4 ≠ 0) :
    P22 a3 a4 f ell = 0
```

Im Beweisskript sichtbar: `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `rw` (schreibt mit angegebenen Gleichheiten um).

### `luminal_instance` · theorem

[Original, Zeile 48](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/e067/E067_LEAN_B_Reduction_v2.lean#L48). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem luminal_instance (K : Matrix (Fin 3) (Fin 3) ℝ) (fh : ℝ)
    (hK : Matrix.det K ≠ 0) :
    K⁻¹ * (fh • K) = fh • (1 : Matrix (Fin 3) (Fin 3) ℝ)
```

Im Beweisskript sichtbar: `calc` (verkettet Gleichheiten oder Ungleichungen); `rw` (schreibt mit angegebenen Gleichheiten um).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
