# chain_v1.lean

- Quelle: [eigen/ssz/ergaenzungen/identifizierbarkeit/8c2593b92711/chain_v1.lean](../../eigen/ssz/ergaenzungen/identifizierbarkeit/8c2593b92711/chain_v1.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_DN_CHAIN_LEAN_V1/chain_v1.lean`; Zuordnung: SSZ-Ergänzung: identifizierbarkeit.
- SHA-256: `8c2593b927111c21b59cf8e0104aec768116086e483bd0437dd5ba6f88ca0e69`; Arbeitsstand (mtime, UTC): `2026-10-13T00:19:47.014579+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `rank2_main`, `Mathlib.Analysis.Calculus.Deriv.Inv`, `Mathlib.Analysis.SpecialFunctions.ExpDeriv`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 10 Theorem-Einträge | [`chain_v1`](../../eigen/ssz/ergaenzungen/identifizierbarkeit/8c2593b92711/chain_v1.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-Identifizierbarkeit__chain_v1.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-Identifizierbarkeit__chain_v1.json) |

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `bigD_deriv_u` · theorem

[Original, Zeile 28](../../eigen/ssz/ergaenzungen/identifizierbarkeit/8c2593b92711/chain_v1.lean#L28). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem bigD_deriv_u (u r : ℝ) (hr : r ≠ 0) (hpos : 0 < u / r) :
    HasDerivAt (fun t => bigD t r)
      (-Real.exp (-u / r) / (r * (2 - Real.exp (-u / r)) ^ 2)) u
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `exact` (übergibt einen expliziten Beweisterm); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `bigN_deriv_w` · theorem

[Original, Zeile 64](../../eigen/ssz/ergaenzungen/identifizierbarkeit/8c2593b92711/chain_v1.lean#L64). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem bigN_deriv_w (w r : ℝ) :
    HasDerivAt (fun t => bigN t r) (r * Real.exp (-w * r)) w
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
