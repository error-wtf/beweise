# E067B2A3Radial.lean

- Quelle: [eigen/ssz/ergaenzungen/operatoren/5be7d44901c9/E067B2A3Radial.lean](../../eigen/ssz/ergaenzungen/operatoren/5be7d44901c9/E067B2A3Radial.lean)
- Herkunft im Arbeitsbestand: `physics/mathverify-closure.j159fyv5/ssz-radial/E067B2A3Radial.lean`; Zuordnung: SSZ-Ergänzung: operatoren.
- SHA-256: `5be7d44901c9600fb618d82db33d3a0d10c0b88c0556219e9fd56775b1a1e5f7`; Arbeitsstand (mtime, UTC): `2026-11-24T10:39:26.132199+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.Analysis.SpecialFunctions.Sqrt`, `Mathlib.Analysis.Calculus.Deriv.Pow`, `Mathlib.Analysis.Calculus.Deriv.Abs`, `Mathlib.Analysis.Calculus.Deriv.Mul`, `Mathlib.Tactic.Ring`
- Namespace-Zeilen: `E067B2A3Radial`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 6 Theorem-Einträge | [`E067B2A3Radial`](../../eigen/ssz/ergaenzungen/operatoren/5be7d44901c9/E067B2A3Radial.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Operatoren__E067B2A3Radial.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-Operatoren__E067B2A3Radial.json) |

## Fachliche Einordnung

Explizite radiale Ableitung über die Hilfsprofile F und q; der Satz bindet die Ableitung algebraisch unter seinen Nichtnull- und Regularitätsannahmen. Kein numerisch geschätzter Jet.

## Einzelaussagen

### `a3_eq_closed` · theorem

[Original, Zeile 18](../../eigen/ssz/ergaenzungen/operatoren/5be7d44901c9/E067B2A3Radial.lean#L18). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem a3_eq_closed (f h p φ : ℝ → ℝ) : a3 f h p φ =
    (fun r => q f h r * (p r * r ^ 2 / 4 - r * F φ r / 2))
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten).

### `hasDerivAt_F` · theorem

[Original, Zeile 24](../../eigen/ssz/ergaenzungen/operatoren/5be7d44901c9/E067B2A3Radial.lean#L24). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem hasDerivAt_F {φ : ℝ → ℝ} {r dφ : ℝ} (hφ : HasDerivAt φ dφ r) :
    HasDerivAt (F φ) (-dφ) r
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm).

### `hasDerivAt_q` · theorem

[Original, Zeile 28](../../eigen/ssz/ergaenzungen/operatoren/5be7d44901c9/E067B2A3Radial.lean#L28). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem hasDerivAt_q {f h : ℝ → ℝ} {r df dh : ℝ}
    (hf : HasDerivAt f df r) (hh : HasDerivAt h dh r) (hfh : 0 < f r * h r) :
    HasDerivAt (q f h) ((df * h r + f r * dh) / (2 * q f h r)) r
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `hasDerivAt_a3_expanded` · theorem

[Original, Zeile 35](../../eigen/ssz/ergaenzungen/operatoren/5be7d44901c9/E067B2A3Radial.lean#L35). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem hasDerivAt_a3_expanded {f h p φ : ℝ → ℝ} {r df dh dp dφ : ℝ}
    (hf : HasDerivAt f df r) (hh : HasDerivAt h dh r)
    (hp : HasDerivAt p dp r) (hφ : HasDerivAt φ dφ r) (hfh : 0 < f r * h r) :
    HasDerivAt (a3 f h p φ)
      (((df * h r + f r * dh) / (2 * q f h r)) *
        (p r * r ^ 2 / 4 - r * F φ r / 2) +
      q f h r * (dp * r ^ 2 / 4 + p r * r / 2 - F φ r / 2 + r * dφ / 2)) r
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `hasDerivAt_a3_profile` · theorem

[Original, Zeile 50](../../eigen/ssz/ergaenzungen/operatoren/5be7d44901c9/E067B2A3Radial.lean#L50). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem hasDerivAt_a3_profile {f h φ : ℝ → ℝ} {r df dh dφ d₂φ : ℝ}
    (hf : HasDerivAt f df r) (hh : HasDerivAt h dh r)
    (hφ : HasDerivAt φ dφ r) (hφ₂ : HasDerivAt (deriv φ) d₂φ r) (hfh : 0 < f r * h r) :
    HasDerivAt (a3 f h (deriv φ) φ)
      (((df * h r + f r * dh) / (2 * q f h r)) *
        (dφ * r ^ 2 / 4 - r * F φ r / 2) +
      q f h r * (d₂φ * r ^ 2 / 4 + dφ * r / 2 - F φ r / 2 + r * dφ / 2)) r
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
