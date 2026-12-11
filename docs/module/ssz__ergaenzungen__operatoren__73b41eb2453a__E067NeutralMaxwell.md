# E067NeutralMaxwell.lean

- Quelle: [eigen/ssz/ergaenzungen/operatoren/73b41eb2453a/E067NeutralMaxwell.lean](../../eigen/ssz/ergaenzungen/operatoren/73b41eb2453a/E067NeutralMaxwell.lean)
- Herkunft im Arbeitsbestand: `physics/master-research.rn14LQaH/m5/p5/E067NeutralMaxwell.lean`; Zuordnung: SSZ-Ergänzung: operatoren.
- SHA-256: `73b41eb2453aa8654622b315f9832a9afbba6fcd39746fd92813718f622d3615`; Arbeitsstand (mtime, UTC): `2026-11-24T15:26:36.044952+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `E067NeutralMaxwell`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 14 Theorem-Einträge | [`E067NeutralMaxwell`](../../eigen/ssz/ergaenzungen/operatoren/73b41eb2453a/E067NeutralMaxwell.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Operatoren__E067NeutralMaxwell.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-Operatoren__E067NeutralMaxwell.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `neutral_pivot` · theorem

[Original, Zeile 14](../../eigen/ssz/ergaenzungen/operatoren/73b41eb2453a/E067NeutralMaxwell.lean#L14). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem neutral_pivot (f h φ : ℝ) (hf : 0 < f) (hh : 0 < h) (hφ : φ < 2) :
    4*b1 f h φ*v10 f h = -h*(2-φ)/2 ∧ 4*b1 f h φ*v10 f h < 0
```

Im Beweisskript sichtbar: `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `exact` (übergibt einen expliziten Beweisterm); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `auxiliary_reconstruct` · theorem

[Original, Zeile 24](../../eigen/ssz/ergaenzungen/operatoren/73b41eb2453a/E067NeutralMaxwell.lean#L24). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem auxiliary_reconstruct (L w x y : ℝ) (h : L*w ≠ 0) :
    2*L*w*x + 2*y = 0 ↔ x = -y/(L*w)
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `nlinarith` (verknüpft auch nichtlineare algebraische Fakten).

### `auxiliary_value` · theorem

[Original, Zeile 34](../../eigen/ssz/ergaenzungen/operatoren/73b41eb2453a/E067NeutralMaxwell.lean#L34). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem auxiliary_value (L w y : ℝ) (_h : L*w ≠ 0) :
    L*w*(-y/(L*w))^2 + 2*y*(-y/(L*w)) = -y^2/(L*w)
```

Im Beweisskript sichtbar: `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

### `neutral_characteristic_coeffs` · theorem

[Original, Zeile 38](../../eigen/ssz/ergaenzungen/operatoren/73b41eb2453a/E067NeutralMaxwell.lean#L38). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem neutral_characteristic_coeffs (r f h L : ℝ)
    (hr : 0 < r) (hf : 0 < f) (hh : 0 < h) (hL : 0 < L) :
    0 < K r f h L ∧ 0 < G r f h L ∧ G r f h L = (f*h)*K r f h L
```

Im Beweisskript sichtbar: `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `exact` (übergibt einen expliziten Beweisterm); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `rw` (schreibt mit angegebenen Gleichheiten um); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `signs_witness` · theorem

[Original, Zeile 57](../../eigen/ssz/ergaenzungen/operatoren/73b41eb2453a/E067NeutralMaxwell.lean#L57). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem signs_witness : ∃ r f h L φ : ℝ, 0 < r ∧ 0 < f ∧ 0 < h ∧ 0 < L ∧ φ < 2
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
