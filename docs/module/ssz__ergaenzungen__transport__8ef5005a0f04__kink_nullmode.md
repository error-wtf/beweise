# kink_nullmode.lean

- Quelle: [eigen/ssz/ergaenzungen/transport/8ef5005a0f04/kink_nullmode.lean](../../eigen/ssz/ergaenzungen/transport/8ef5005a0f04/kink_nullmode.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_TRANSPORTKETTE_20261024/lean/kink_nullmode.lean`; Zuordnung: SSZ-Ergänzung: transport.
- SHA-256: `8ef5005a0f044e2bcae3e277721569aaaaa1f2fd103dac944598680f9f7caee7`; Arbeitsstand (mtime, UTC): `2026-10-25T03:25:16.728689+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`kink_nullmode`](../../eigen/ssz/ergaenzungen/transport/8ef5005a0f04/kink_nullmode.lean) | [Quittung](../../forschung/belege/quittung.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `kink_energy_translation_invariant` · theorem

[Original, Zeile 45](../../eigen/ssz/ergaenzungen/transport/8ef5005a0f04/kink_nullmode.lean#L45). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem kink_energy_translation_invariant
    (g : ℝ → ℝ) (u : ℝ → ℝ) (a b d : ℝ) :
    (∫ x in a..b, g (u (x - d))) = (∫ y in a - d..b - d, g (u y))
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm).

### `kink_energy_full_line_invariant` · theorem

[Original, Zeile 58](../../eigen/ssz/ergaenzungen/transport/8ef5005a0f04/kink_nullmode.lean#L58). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem kink_energy_full_line_invariant
    (g : ℝ → ℝ) (u : ℝ → ℝ) (d : ℝ) : True
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
