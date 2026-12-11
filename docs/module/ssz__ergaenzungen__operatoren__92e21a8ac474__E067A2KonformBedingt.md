# E067A2KonformBedingt.lean

- Quelle: [eigen/ssz/ergaenzungen/operatoren/92e21a8ac474/E067A2KonformBedingt.lean](../../eigen/ssz/ergaenzungen/operatoren/92e21a8ac474/E067A2KonformBedingt.lean)
- Herkunft im Arbeitsbestand: `beweise/adjudikation-v4/abnahme/E067A2KonformBedingt.lean`; Zuordnung: SSZ-Ergänzung: operatoren.
- SHA-256: `92e21a8ac474aadf912c3e659b65a85cfc60ea66a4420fcc04b8e61cbc7b4dac`; Arbeitsstand (mtime, UTC): `2026-11-25T03:34:21.522474+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`E067A2KonformBedingt`](../../eigen/ssz/ergaenzungen/operatoren/92e21a8ac474/E067A2KonformBedingt.lean) | [Quittung](../../forschung/belege/quittung.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `kinetikkoeffizient_bedingt` · theorem

[Original, Zeile 55](../../eigen/ssz/ergaenzungen/operatoren/92e21a8ac474/E067A2KonformBedingt.lean#L55). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem kinetikkoeffizient_bedingt (F : ℝ) (hF : F ≠ 0) :
    -3 / (4 * F ^ 2) - 1 / (2 * F) = -(1 / 2) * ZFactor F
```

Im Beweisskript sichtbar: `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

### `Z_mutante_differenz` · theorem

[Original, Zeile 63](../../eigen/ssz/ergaenzungen/operatoren/92e21a8ac474/E067A2KonformBedingt.lean#L63). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem Z_mutante_differenz (F : ℝ) (hF : F ≠ 0) :
    (1 / F + 3 / F ^ 2) - (1 / F + 3 / (2 * F ^ 2)) = 3 / (2 * F ^ 2)
```

Im Beweisskript sichtbar: `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

### `Z_mutante_nicht_gleich` · theorem

[Original, Zeile 68](../../eigen/ssz/ergaenzungen/operatoren/92e21a8ac474/E067A2KonformBedingt.lean#L68). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem Z_mutante_nicht_gleich (F : ℝ) (hF : F ≠ 0) :
    (1 / F + 3 / F ^ 2) ≠ (1 / F + 3 / (2 * F ^ 2))
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `exact` (übergibt einen expliziten Beweisterm); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `ZFactor_pos_of_pos` · theorem

[Original, Zeile 80](../../eigen/ssz/ergaenzungen/operatoren/92e21a8ac474/E067A2KonformBedingt.lean#L80). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem ZFactor_pos_of_pos (F : ℝ) (hF : 0 < F) : 0 < ZFactor F
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `exact` (übergibt einen expliziten Beweisterm).

### `alte_formel_falsch_konstantF` · theorem

[Original, Zeile 95](../../eigen/ssz/ergaenzungen/operatoren/92e21a8ac474/E067A2KonformBedingt.lean#L95). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem alte_formel_falsch_konstantF (R Rt F : ℝ) (hF : 0 < F) (hF1 : F ≠ 1)
    (hR : R ≠ 0) (hAlt : R = Rt / F) (hWahr : Rt = R / F) : False
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `exact` (übergibt einen expliziten Beweisterm); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `<anonym:105>` · example

[Original, Zeile 105](../../eigen/ssz/ergaenzungen/operatoren/92e21a8ac474/E067A2KonformBedingt.lean#L105). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : ZFactor (3 / 2 : ℝ) = 13 / 6
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `<anonym:108>` · example

[Original, Zeile 108](../../eigen/ssz/ergaenzungen/operatoren/92e21a8ac474/E067A2KonformBedingt.lean#L108). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : (1 / (3 / 2 : ℝ) + 3 / (3 / 2 : ℝ) ^ 2) = 10 / 3
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `<anonym:109>` · example

[Original, Zeile 109](../../eigen/ssz/ergaenzungen/operatoren/92e21a8ac474/E067A2KonformBedingt.lean#L109). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : (10 / 3 : ℝ) ≠ 13 / 6
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
