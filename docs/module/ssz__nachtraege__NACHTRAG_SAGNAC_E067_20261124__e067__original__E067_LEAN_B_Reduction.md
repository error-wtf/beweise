# E067_LEAN_B_Reduction.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/e067/original/E067_LEAN_B_Reduction.lean](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/e067/original/E067_LEAN_B_Reduction.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_SAGNAC_E067_20261124/e067/original/E067_LEAN_B_Reduction.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `e5dbd272afa6a5970d81a81b9c1b945ec2f9070b7d9e8e3a9805b3e9ad762116`; Arbeitsstand (mtime, UTC): `2026-11-24T05:48:12+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `E067LeanB`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`Mathverify.E067_LEAN_B_Reduction`](../../eigen/ssz/Mathverify/E067_LEAN_B_Reduction.lean) | [Quittung](../../forschung/belege/quittung.json) |
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`Mathverify.E067_LEAN_B_Reduction`](../../projekte/mathverify/Mathverify/E067_LEAN_B_Reduction.lean) | [Quittung](../../forschung/belege/quittung.json) |
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`original.E067_LEAN_B_Reduction`](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/e067/original/E067_LEAN_B_Reduction.lean) | [Quittung](../../forschung/belege/quittung.json) |
| Mathverify-Replay 03.12. | `ELABORATION_FAILED` | [`Mathverify.E067_LEAN_B_Reduction`](../../projekte/mathverify/Mathverify/E067_LEAN_B_Reduction.lean) | [Quittung](../../evidence/mathverify-20261203/receipt.json) · [Rohlog](../../evidence/mathverify-20261203/logs/Mathverify.E067_LEAN_B_Reduction.build.log) |

## Fachliche Einordnung

Historisches algebraisches Vanishing-/Luminal-Lemma mit expliziten Voraussetzungen. Für die verwendete Instanz sind diese Hypothesen separat aus der Quelle zu binden; der Satz setzt sie nicht selbst durch.

## Einzelaussagen

### `P22_vanishes` · theorem

[Original, Zeile 32](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/e067/original/E067_LEAN_B_Reduction.lean#L32). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem P22_vanishes (a3 a4 f ell : ℝ)
    (ha3 : a3 ≠ 0) (hf : f ≠ 0) (hEll : ell ≠ 0) (ha4 : a4 ≠ 0) :
    P22 a3 a4 f ell = 0
```

Im Beweisskript sichtbar: `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `rw` (schreibt mit angegebenen Gleichheiten um).

### `luminal_instance` · theorem

[Original, Zeile 48](../../eigen/ssz/nachtraege/NACHTRAG_SAGNAC_E067_20261124/e067/original/E067_LEAN_B_Reduction.lean#L48). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem luminal_instance (K : Matrix (Fin 3) (Fin 3) ℝ) (fh : ℝ)
    (hK : Matrix.det K ≠ 0) :
    K⁻¹ * (fh • K) = fh • (1 : Matrix (Fin 3) (Fin 3) ℝ)
```

Im Beweisskript sichtbar: `calc` (verkettet Gleichheiten oder Ungleichungen); `rw` (schreibt mit angegebenen Gleichheiten um).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
