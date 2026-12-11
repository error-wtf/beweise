# CheckScopeAndSeams.lean

- Quelle: [eigen/ssz/ergaenzungen/portal-v2/CheckScopeAndSeams.lean](../../eigen/ssz/ergaenzungen/portal-v2/CheckScopeAndSeams.lean)
- Herkunft im Arbeitsbestand: `physics/sszformal-portal-v2._bmle5v9/ssz-replay/CheckScopeAndSeams.lean`; Zuordnung: SSZ-Ergänzung: portal-v2.
- SHA-256: `d6430cda2a0fb4d4362d1f7ad16ae2c969ac31c4fbb14b22c642e2aa76fe15fb`; Arbeitsstand (mtime, UTC): `2026-11-24T12:37:02.794167+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `SSZCanonicalRegularity`, `ResearchClaimRegistry`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 4 Theorem-Einträge | [`CheckScopeAndSeams`](../../eigen/ssz/ergaenzungen/portal-v2/CheckScopeAndSeams.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Portal__CheckScopeAndSeams.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-Portal__CheckScopeAndSeams.json) |
| SSZ-Portal-V2-Replay | `SSZ_BUILD_WITH_QUERIES`; 4 Axiomabfragen | [`CheckScopeAndSeams`](../../eigen/ssz/ergaenzungen/portal-v2/CheckScopeAndSeams.lean) | [Quittung](../../evidence/ssz-portal-v2/receipt.json) · [Rohlog](../../evidence/ssz-portal-v2/logs/CheckScopeAndSeams.log) |

Benannte transitive Axiome im SSZ-Portal-V2-Replay (kein Ersatz für die Signaturprüfung):

- `exterior_cannot_cover_all_radii`: `propext`, `Classical.choice`, `Quot.sound`.
- `missing_width_detected`: `propext`, `Classical.choice`, `Quot.sound`.
- `nonempty_cycle_cannot_be_registered`: `propext`, `Classical.choice`, `Quot.sound`.
- `positive_exterior_restriction`: `propext`, `Classical.choice`, `Quot.sound`.

## Fachliche Einordnung

Die Originalsignaturen und Beweisskripte dieser SSZ-Fassung stehen unten; siehe die [SSZ-Leseführung nach Forschungsstrang](../SSZ.md). Ein Vergleich mit einem byteverschiedenen Stand darf gemeinsame Satznamen nicht als Gleichheitsbeleg benutzen.

## Einzelaussagen

### `<anonym:8>` · example

[Original, Zeile 8](../../eigen/ssz/ergaenzungen/portal-v2/CheckScopeAndSeams.lean#L8). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
example : ContDiffOn ℝ 2 xi (Ioi 0)
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `missing_width_detected` · theorem

[Original, Zeile 11](../../eigen/ssz/ergaenzungen/portal-v2/CheckScopeAndSeams.lean#L11). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem missing_width_detected : deriv (value width leftJet rightJet) 1 ≠ rightJet.slope
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `positive_exterior_restriction` · theorem

[Original, Zeile 18](../../eigen/ssz/ergaenzungen/portal-v2/CheckScopeAndSeams.lean#L18). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem positive_exterior_restriction : Verified (demoClaim .canonicalP0 (Ioi (11/5)))
```

Im Beweisskript sichtbar: `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `exterior_cannot_cover_all_radii` · theorem

[Original, Zeile 27](../../eigen/ssz/ergaenzungen/portal-v2/CheckScopeAndSeams.lean#L27). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem exterior_cannot_cover_all_radii :
    ¬ ScopeTransport (demoClaim .canonicalP0 (Ioi (11/5))) (demoClaim .canonicalP0 (Ioi 0))
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `nonempty_cycle_cannot_be_registered` · theorem

[Original, Zeile 35](../../eigen/ssz/ergaenzungen/portal-v2/CheckScopeAndSeams.lean#L35). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem nonempty_cycle_cannot_be_registered :
    ¬ ∃ r : Registry Unit, r.direct () ()
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
