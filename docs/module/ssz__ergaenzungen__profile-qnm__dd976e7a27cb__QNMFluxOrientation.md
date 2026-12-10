# QNMFluxOrientation.lean

- Quelle: [eigen/ssz/ergaenzungen/profile-qnm/dd976e7a27cb/QNMFluxOrientation.lean](../../eigen/ssz/ergaenzungen/profile-qnm/dd976e7a27cb/QNMFluxOrientation.lean)
- Herkunft im Arbeitsbestand: `physics/formal-specialized.5YDmMjWW/ssz/QNMFluxOrientation.lean`; Zuordnung: SSZ-Ergänzung: profile-qnm.
- SHA-256: `dd976e7a27cb0fe60ac4d92790fc59d794fca9d6cf0fa24454c605fc9a968f60`; Arbeitsstand (mtime, UTC): `2026-11-24T13:09:34.866493+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `QNMFluxOrientation`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 5 Theorem-Einträge | [`QNMFluxOrientation`](../../eigen/ssz/ergaenzungen/profile-qnm/dd976e7a27cb/QNMFluxOrientation.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-ProfilQNM__QNMFluxOrientation.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-ProfilQNM__QNMFluxOrientation.json) |

## Fachliche Einordnung

Leitet die Exponentiallösung und die Vorzeichen der linken und rechten Robin-Bedingung her. Ein Vorzeichentest für Randorientierung, kein vollständiger Moden- oder Frequenzbeweis.

## Einzelaussagen

### `derivative` · theorem

[Original, Zeile 8](../../eigen/ssz/ergaenzungen/profile-qnm/dd976e7a27cb/QNMFluxOrientation.lean#L8). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem derivative (k : ℂ) (x : ℝ) : HasDerivAt (wave k) (I*k*wave k x) x
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `right_robin` · theorem

[Original, Zeile 14](../../eigen/ssz/ergaenzungen/profile-qnm/dd976e7a27cb/QNMFluxOrientation.lean#L14). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem right_robin (k : ℂ) (x : ℝ) : deriv (wave k) x - I*k*wave k x = 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um).

### `left_robin` · theorem

[Original, Zeile 17](../../eigen/ssz/ergaenzungen/profile-qnm/dd976e7a27cb/QNMFluxOrientation.lean#L17). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem left_robin (k : ℂ) (x : ℝ) : deriv (wave (-k)) x + I*k*wave (-k) x = 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `both_ingoing_rejects_right` · theorem

[Original, Zeile 21](../../eigen/ssz/ergaenzungen/profile-qnm/dd976e7a27cb/QNMFluxOrientation.lean#L21). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem both_ingoing_rejects_right (k : ℂ) (x : ℝ) (hk : k ≠ 0) :
    deriv (wave k) x + I*k*wave k x ≠ 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `time_sign` · theorem

[Original, Zeile 26](../../eigen/ssz/ergaenzungen/profile-qnm/dd976e7a27cb/QNMFluxOrientation.lean#L26). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem time_sign (k : ℂ) (t : ℝ) : (-I*k*(t:ℂ)).re = k.im*t
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
