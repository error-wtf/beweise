# CheckAllSeamScales.lean

- Quelle: [eigen/ssz/ergaenzungen/portal-v2/CheckAllSeamScales.lean](../../eigen/ssz/ergaenzungen/portal-v2/CheckAllSeamScales.lean)
- Herkunft im Arbeitsbestand: `physics/sszformal-portal-v2._bmle5v9/ssz-replay/CheckAllSeamScales.lean`; Zuordnung: SSZ-Ergänzung: portal-v2.
- SHA-256: `ae1bdb83d7255e32fa197fbd6fe2f893d9af15f83e965f46cc528bf5ba07ceb9`; Arbeitsstand (mtime, UTC): `2026-11-24T12:39:15.736963+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `CanonicalJets`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 3 Theorem-Einträge | [`CheckAllSeamScales`](../../eigen/ssz/ergaenzungen/portal-v2/CheckAllSeamScales.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-Portal__CheckAllSeamScales.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-Portal__CheckAllSeamScales.json) |
| SSZ-Portal-V2-Replay | `SSZ_BUILD_WITH_QUERIES`; 2 Axiomabfragen | [`CheckAllSeamScales`](../../eigen/ssz/ergaenzungen/portal-v2/CheckAllSeamScales.lean) | [Quittung](../../evidence/ssz-portal-v2/receipt.json) · [Rohlog](../../evidence/ssz-portal-v2/logs/CheckAllSeamScales.log) |

Benannte transitive Axiome im SSZ-Portal-V2-Replay (kein Ersatz für die Signaturprüfung):

- `rejects_unscaled_strong`: `propext`, `Classical.choice`, `Quot.sound`.
- `rejects_unscaled_weak`: `propext`, `Classical.choice`, `Quot.sound`.

## Fachliche Einordnung

Kontrolliert für beide wirklichen Nähte, dass ausgelassene Breitenfaktoren nicht dieselbe erste bzw. zweite Ableitung liefern. Die Kontrollen sind Fehlerdetektoren im konkreten Modell.

## Einzelaussagen

### `hscale` · theorem

[Original, Zeile 5](../../eigen/ssz/ergaenzungen/portal-v2/CheckAllSeamScales.lean#L5). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem hscale {a : ℝ} (h : a ≠ 0) : width*a ≠ a ∧ width^2*a ≠ a
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `exact` (übergibt einen expliziten Beweisterm); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `rejects_unscaled_strong` · theorem

[Original, Zeile 10](../../eigen/ssz/ergaenzungen/portal-v2/CheckAllSeamScales.lean#L10). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rejects_unscaled_strong :
    deriv (value width leftJet rightJet) 0 ≠ leftJet.slope ∧
      deriv (deriv (value width leftJet rightJet)) 0 ≠ leftJet.curvature
```

Im Beweisskript sichtbar: `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `nlinarith` (verknüpft auch nichtlineare algebraische Fakten); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `exact` (übergibt einen expliziten Beweisterm); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `rw` (schreibt mit angegebenen Gleichheiten um); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur).

### `rejects_unscaled_weak` · theorem

[Original, Zeile 35](../../eigen/ssz/ergaenzungen/portal-v2/CheckAllSeamScales.lean#L35). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rejects_unscaled_weak :
    deriv (value width leftJet rightJet) 1 ≠ rightJet.slope ∧
      deriv (deriv (value width leftJet rightJet)) 1 ≠ rightJet.curvature
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
