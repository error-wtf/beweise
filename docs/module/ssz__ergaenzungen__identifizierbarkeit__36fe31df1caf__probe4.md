# probe4.lean

- Quelle: [eigen/ssz/ergaenzungen/identifizierbarkeit/36fe31df1caf/probe4.lean](../../eigen/ssz/ergaenzungen/identifizierbarkeit/36fe31df1caf/probe4.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_DN_CHAIN_LEAN_V1/probe4.lean`; Zuordnung: SSZ-Ergänzung: identifizierbarkeit.
- SHA-256: `36fe31df1caf88fdab74db49cdc9dad6035f72d98228aee6bd58fe9fb565d44f`; Arbeitsstand (mtime, UTC): `2026-10-13T00:16:03.840469+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `rank2_main`, `Mathlib.Analysis.Calculus.Deriv.Inv`, `Mathlib.Analysis.SpecialFunctions.ExpDeriv`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 0 Theorem-Einträge | [`probe4`](../../eigen/ssz/ergaenzungen/identifizierbarkeit/36fe31df1caf/probe4.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Identifizierbarkeit__probe4.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-Identifizierbarkeit__probe4.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `<anonym:10>` · example

[Original, Zeile 10](../../eigen/ssz/ergaenzungen/identifizierbarkeit/36fe31df1caf/probe4.lean#L10). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example (x : ℝ) (hx : x ≠ 0) : HasDerivAt (fun y => y⁻¹) (-(x^2)⁻¹) x
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
