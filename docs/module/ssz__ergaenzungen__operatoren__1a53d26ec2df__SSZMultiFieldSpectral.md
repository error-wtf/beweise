# SSZMultiFieldSpectral.lean

- Quelle: [eigen/ssz/ergaenzungen/operatoren/1a53d26ec2df/SSZMultiFieldSpectral.lean](../../eigen/ssz/ergaenzungen/operatoren/1a53d26ec2df/SSZMultiFieldSpectral.lean)
- Herkunft im Arbeitsbestand: `physics/mathverify-round3.9ts40r61/ssz-multifield/SSZMultiFieldSpectral.lean`; Zuordnung: SSZ-Ergänzung: operatoren.
- SHA-256: `1a53d26ec2df3cc194a439181fd1deb5647098f59b33d23297359b3b7e08a45e`; Arbeitsstand (mtime, UTC): `2026-11-24T11:33:38.391650+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `SSZMultiFieldSpectral`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 2 Theorem-Einträge | [`SSZMultiFieldSpectral`](../../eigen/ssz/ergaenzungen/operatoren/1a53d26ec2df/SSZMultiFieldSpectral.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Operatoren__SSZMultiFieldSpectral.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-Operatoren__SSZMultiFieldSpectral.json) |

## Fachliche Einordnung

Behandelt den verallgemeinerten Rayleigh-Quotienten und Modenschranken; diese benötigen die expliziten Annahmen an die betrachteten Matrizen.

## Einzelaussagen

### `generalized_rayleigh_quotient` · theorem

[Original, Zeile 8](../../eigen/ssz/ergaenzungen/operatoren/1a53d26ec2df/SSZMultiFieldSpectral.lean#L8). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem generalized_rayleigh_quotient {ι : Type*} [Fintype ι] (T S : Matrix ι ι ℝ)
    (x : ι → ℝ) (hS : 0 < x ⬝ᵥ (S *ᵥ x)) (hST : x ⬝ᵥ (S *ᵥ x) ≤ x ⬝ᵥ (T *ᵥ x)) :
    0 < (x ⬝ᵥ (S *ᵥ x)) / (x ⬝ᵥ (T *ᵥ x)) ∧
    (x ⬝ᵥ (S *ᵥ x)) / (x ⬝ᵥ (T *ᵥ x)) ≤ 1
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `generalized_mode_bounds` · theorem

[Original, Zeile 16](../../eigen/ssz/ergaenzungen/operatoren/1a53d26ec2df/SSZMultiFieldSpectral.lean#L16). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem generalized_mode_bounds {ι : Type*} [Fintype ι] (T S : Matrix ι ι ℝ) (x : ι → ℝ)
    (t : ℝ) (hS : 0 < x ⬝ᵥ (S *ᵥ x)) (hST : x ⬝ᵥ (S *ᵥ x) ≤ x ⬝ᵥ (T *ᵥ x))
    (hx : S *ᵥ x = t • (T *ᵥ x)) :
    t = (x ⬝ᵥ (S *ᵥ x)) / (x ⬝ᵥ (T *ᵥ x)) ∧ 0 < t ∧ t ≤ 1
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
