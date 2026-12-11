# LogPole.lean

- Quelle: [eigen/riemann/replay/src/LogPole.lean](../../eigen/riemann/replay/src/LogPole.lean)
- Herkunft im Arbeitsbestand: `beweise/RH_RESEARCH/LEAN/LogPole.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `c7129eb2b1735a2d319c34f8c55f1e71e6b7986bbbd695b1c554f93c0f1bfe05`; Arbeitsstand (mtime, UTC): `2026-12-02T08:59:38+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.Analysis.Complex.CauchyIntegral`, `Mathlib.Analysis.Analytic.IsolatedZeros`, `Mathlib.Analysis.Calculus.LogDeriv`
- Namespace-Zeilen: `RHResearch`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 11 Theorem-Einträge | [`LogPole`](../../eigen/riemann/replay/src/LogPole.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/RH-Eigen__LogPole.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/RH-Eigen__LogPole.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 2 Axiomabfragen | [`LogPole`](../../eigen/riemann/replay/src/LogPole.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/LogPole.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 2 Axiomabfragen | [`LogPole`](../../eigen/riemann/replay/src/LogPole.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/LogPole.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `RHResearch.noLowerBoundOnLeftOfPole`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.nonzeroOfLocalLogDerivFloor`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Ein logarithmischer Pol liefert auf der linken lokalen Anlaufrichtung beliebig negative Werte. Der Satz zeigt, was eine unabhängige lokale Untergrenze ausschließen würde, und setzt sie nicht selbst voraussetzungslos für J durch.

## Einzelaussagen

### `noLowerBoundOnLeftOfPole` · theorem

[Original, Zeile 12](../../eigen/riemann/replay/src/LogPole.lean#L12). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem noLowerBoundOnLeftOfPole {r : ℝ → ℝ} (hr : ContinuousAt r 0)
    {m : ℝ} (hm : 0 < m) (b : ℝ) :
    ¬ ∀ᶠ t : ℝ in 𝓝[<] 0, b ≤ m / t + r t
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `filter_upwards` (kombiniert eventuale Aussagen im selben Filter); `rw` (schreibt mit angegebenen Gleichheiten um); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `exact` (übergibt einen expliziten Beweisterm).

### `nonzeroOfLocalLogDerivFloor` · theorem

[Original, Zeile 31](../../eigen/riemann/replay/src/LogPole.lean#L31). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem nonzeroOfLocalLogDerivFloor {f : ℂ → ℂ} {ρ : ℂ}
    (hf : AnalyticAt ℂ f ρ) (hntriv : ¬ ∀ᶠ z in 𝓝 ρ, f z = 0)
    (b : ℝ) (hb : ∀ᶠ z in 𝓝 ρ, f z ≠ 0 → b ≤ (logDeriv f z).re) : f ρ ≠ 0
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `filter_upwards` (kombiniert eventuale Aussagen im selben Filter); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `exact` (übergibt einen expliziten Beweisterm); `fun_prop` (beweist Eigenschaften zusammengesetzter Funktionen mittels registrierter Regeln); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
