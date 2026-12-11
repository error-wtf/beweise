# QNMFluxOrientation.lean

- Quelle: [eigen/ssz/ergaenzungen/profile-qnm/7f50b4033502/QNMFluxOrientation.lean](../../eigen/ssz/ergaenzungen/profile-qnm/7f50b4033502/QNMFluxOrientation.lean)
- Herkunft im Arbeitsbestand: `physics/formal-specialized.5YDmMjWW/ssz/replay.7L6dNUq1/QNMFluxOrientation.lean`; Zuordnung: SSZ-Ergänzung: profile-qnm.
- SHA-256: `7f50b40335020d8cafafe68a2e5f819ccb623ff61e20c8dbc9f2a33e77594277`; Arbeitsstand (mtime, UTC): `2026-11-24T13:08:56.321810+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `QNMFluxOrientation`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`fassungen.f43bab698c77e.QNMFluxOrientation`](../../eigen/ssz/ergaenzungen/profile-qnm/7f50b4033502/QNMFluxOrientation.lean) | [Quittung](../../forschung/belege/quittung.json) |

## Fachliche Einordnung

Leitet die Exponentiallösung und die Vorzeichen der linken und rechten Robin-Bedingung her. Ein Vorzeichentest für Randorientierung, kein vollständiger Moden- oder Frequenzbeweis.

## Einzelaussagen

### `derivative` · theorem

[Original, Zeile 8](../../eigen/ssz/ergaenzungen/profile-qnm/7f50b4033502/QNMFluxOrientation.lean#L8). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem derivative (k : ℂ) (x : ℝ) : HasDerivAt (wave k) (I*k*wave k x) x
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `right_robin` · theorem

[Original, Zeile 13](../../eigen/ssz/ergaenzungen/profile-qnm/7f50b4033502/QNMFluxOrientation.lean#L13). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem right_robin (k : ℂ) (x : ℝ) : deriv (wave k) x - I*k*wave k x = 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um).

### `left_robin` · theorem

[Original, Zeile 16](../../eigen/ssz/ergaenzungen/profile-qnm/7f50b4033502/QNMFluxOrientation.lean#L16). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem left_robin (k : ℂ) (x : ℝ) : deriv (wave (-k)) x + I*k*wave (-k) x = 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `both_ingoing_rejects_right` · theorem

[Original, Zeile 20](../../eigen/ssz/ergaenzungen/profile-qnm/7f50b4033502/QNMFluxOrientation.lean#L20). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem both_ingoing_rejects_right (k : ℂ) (x : ℝ) (hk : k ≠ 0) :
    deriv (wave k) x + I*k*wave k x ≠ 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `time_sign` · theorem

[Original, Zeile 25](../../eigen/ssz/ergaenzungen/profile-qnm/7f50b4033502/QNMFluxOrientation.lean#L25). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem time_sign (k : ℂ) (t : ℝ) : (-I*k*(t:ℂ)).re = k.im*t
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
