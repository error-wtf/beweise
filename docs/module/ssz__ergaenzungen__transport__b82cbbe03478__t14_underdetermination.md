# t14_underdetermination.lean

- Quelle: [eigen/ssz/ergaenzungen/transport/b82cbbe03478/t14_underdetermination.lean](../../eigen/ssz/ergaenzungen/transport/b82cbbe03478/t14_underdetermination.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_TRANSPORTKETTE_20261024/lean/t14_underdetermination.lean`; Zuordnung: SSZ-Ergänzung: transport.
- SHA-256: `b82cbbe0347831cc357117f12c54062e728454f7d29752b1285ee8fdb2208195`; Arbeitsstand (mtime, UTC): `2026-10-25T00:39:29.901504+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.Analysis.Calculus.FDeriv.Basic`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `VORLAGE_GEPRUEFT` | [`t14_underdetermination`](../../eigen/ssz/ergaenzungen/transport/b82cbbe03478/t14_underdetermination.lean) | [Quittung](../../forschung/belege/quittung.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `t14_underdetermination` · theorem

[Original, Zeile 32](../../eigen/ssz/ergaenzungen/transport/b82cbbe03478/t14_underdetermination.lean#L32). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem t14_underdetermination (P : ℝ) (hP : P ≠ 0) :
    ∃ p₁ p₂ : ℝ × ℝ,
      p₁ ≠ p₂ ∧ radial p₁ = radial p₂ ∧ radial p₁ = P
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `t14_theta_freedom` · theorem

[Original, Zeile 50](../../eigen/ssz/ergaenzungen/transport/b82cbbe03478/t14_underdetermination.lean#L50). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem t14_theta_freedom (a b b' : ℝ) (hb : b ≠ 0) (hb' : b' ≠ 0) :
    radial (a, b) = radial (a * b / b', b') ∧ (a, b) ≠ (a * b / b', b') ∨
      b = b'
```

Im Beweisskript sichtbar: `by_cases` (führt eine Fallunterscheidung durch); `exact` (übergibt einen expliziten Beweisterm); `constructor` (zerlegt das Ziel über seine Konstruktoren); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `intro` (führt Voraussetzungen oder gebundene Variablen ein).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
