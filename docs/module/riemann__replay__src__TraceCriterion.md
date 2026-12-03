# TraceCriterion.lean

- Quelle: [eigen/riemann/replay/src/TraceCriterion.lean](../../eigen/riemann/replay/src/TraceCriterion.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/TraceCriterion.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `255d6d3bddc0ad3a7de955efe77e3d8b928702600730834a2a11f99c6beedc6b`; Arbeitsstand (mtime, UTC): `2026-11-25T17:19:19+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `RHXiSeam`
- Namespace-Zeilen: `VolterraComparison`
- Kompilierungs- und Axiomstatus: [Replay](../REPRODUZIEREN.md); nur die exakte Quittung ist Evidenz.

## Fachliche Einordnung

RH wird äquivalent zur Nichtverschwindung der oberen Jump-Spur formuliert. Der Satz schließt die Produzentenlücke nicht, sondern fixiert ihr exaktes Ziel.

## Einzelaussagen

### `rh_iff_upper_jump_ne_zero` · theorem

[Original, Zeile 8](../../eigen/riemann/replay/src/TraceCriterion.lean#L8). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rh_iff_upper_jump_ne_zero : RiemannHypothesis ↔
    ∀ α : ℂ, 0 < α.im → α.im < 1/2 →
      volterraUminus kernel α 0 - volterraUplus kernel α 0 ≠ 0
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `rw` (schreibt mit angegebenen Gleichheiten um); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
