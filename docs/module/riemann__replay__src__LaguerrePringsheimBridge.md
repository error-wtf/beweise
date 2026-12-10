# LaguerrePringsheimBridge.lean

- Quelle: [eigen/riemann/replay/src/LaguerrePringsheimBridge.lean](../../eigen/riemann/replay/src/LaguerrePringsheimBridge.lean)
- Herkunft im Arbeitsbestand: `beweise/RH_RESEARCH/LEAN/LaguerrePringsheimBridge.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `c36714f2ec3875720d54aca5adac1968330a332fa8a71e6f3f1d013f799182ac`; Arbeitsstand (mtime, UTC): `2026-12-02T10:33:38+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `ConditionalConsumer`, `Mathlib.Analysis.Complex.Convex`
- Namespace-Zeilen: `RHResearch.LaguerrePringsheim`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 17 Theorem-Einträge | [`LaguerrePringsheimBridge`](../../eigen/riemann/replay/src/LaguerrePringsheimBridge.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__LaguerrePringsheimBridge.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__LaguerrePringsheimBridge.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 10 Axiomabfragen | [`LaguerrePringsheimBridge`](../../eigen/riemann/replay/src/LaguerrePringsheimBridge.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/LaguerrePringsheimBridge.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 10 Axiomabfragen | [`LaguerrePringsheimBridge`](../../eigen/riemann/replay/src/LaguerrePringsheimBridge.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/LaguerrePringsheimBridge.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `RHResearch.LaguerrePringsheim.rhOfDiskExtension`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.LaguerrePringsheim.rhOfTaylorRadius`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.LaguerrePringsheim.summable_of_recenter_budget`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.LaguerrePringsheim.toS_inEuler_iff`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.LaguerrePringsheim.toS_inRight_iff`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.LaguerrePringsheim.toS_re`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.LaguerrePringsheim.toS_toW`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.LaguerrePringsheim.toS_zero`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.LaguerrePringsheim.toW_inDisk`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.LaguerrePringsheim.toW_toS`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Die gebrochen-linearen Karten verbinden Scheibe, Eulergebiet und rechte Halbebene. Transportlemmata prüfen die Geometrie; der analytische Consumer verlangt Erweiterung oder Radius als tatsächlichen Input. Die nötige einseitige arithmetische Kontrolle bleibt separat offen.

## Einzelaussagen

### `toS_zero` · theorem

[Original, Zeile 12](../../eigen/riemann/replay/src/LaguerrePringsheimBridge.lean#L12). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem toS_zero : toS 0 = 3/2
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `toS_toW` · theorem

[Original, Zeile 14](../../eigen/riemann/replay/src/LaguerrePringsheimBridge.lean#L14). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem toS_toW (s : ℂ) (hs : 1/2 < s.re) : toS (toW s) = s
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `toS_re` · theorem

[Original, Zeile 37](../../eigen/riemann/replay/src/LaguerrePringsheimBridge.lean#L37). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem toS_re (w : ℂ) : (toS w).re = 1/2 + (1 - normSq w)/normSq (1-w)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `rw` (schreibt mit angegebenen Gleichheiten um); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `ring` (normalisiert Polynomidentitäten).

### `normSq_one_sub_pos` · theorem

[Original, Zeile 45](../../eigen/riemann/replay/src/LaguerrePringsheimBridge.lean#L45). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem normSq_one_sub_pos {w : ℂ} (hw : w ≠ 1) : 0 < normSq (1-w)
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `toS_inRight_iff` · theorem

[Original, Zeile 48](../../eigen/riemann/replay/src/LaguerrePringsheimBridge.lean#L48). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem toS_inRight_iff (w : ℂ) (hw : w ≠ 1) :
    1/2 < (toS w).re ↔ ‖w‖ < 1
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `nlinarith` (verknüpft auch nichtlineare algebraische Fakten).

### `toS_inEuler_iff` · theorem

[Original, Zeile 54](../../eigen/riemann/replay/src/LaguerrePringsheimBridge.lean#L54). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem toS_inEuler_iff (w : ℂ) (hw : w ≠ 1) :
    1 < (toS w).re ↔ ‖w-(1/3 : ℂ)‖ < 2/3
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten); `nlinarith` (verknüpft auch nichtlineare algebraische Fakten).

### `toW_toS` · theorem

[Original, Zeile 68](../../eigen/riemann/replay/src/LaguerrePringsheimBridge.lean#L68). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem toW_toS (w : ℂ) (hw : w ≠ 1) : toW (toS w) = w
```

Im Beweisskript sichtbar: `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `toW_inDisk` · theorem

[Original, Zeile 76](../../eigen/riemann/replay/src/LaguerrePringsheimBridge.lean#L76). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem toW_inDisk (s : ℂ) (hs : 1/2 < s.re) : ‖toW s‖ < 1
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `rw` (schreibt mit angegebenen Gleichheiten um); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `rwa` (schreibt um und benutzt eine passende Annahme).

### `rhOfDiskExtension` · theorem

[Original, Zeile 93](../../eigen/riemann/replay/src/LaguerrePringsheimBridge.lean#L93). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rhOfDiskExtension {F : ℂ → ℂ}
    (hF : AnalyticOnNhd ℂ F (Metric.ball 0 1))
    (hg : F =ᶠ[𝓝 0] fun w => logDeriv J (toS w)) : RiemannHypothesis
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `exact` (übergibt einen expliziten Beweisterm); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `filter_upwards` (kombiniert eventuale Aussagen im selben Filter); `rw` (schreibt mit angegebenen Gleichheiten um); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms).

### `rhOfTaylorRadius` · theorem

[Original, Zeile 137](../../eigen/riemann/replay/src/LaguerrePringsheimBridge.lean#L137). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rhOfTaylorRadius {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hg : HasFPowerSeriesAt (fun w => logDeriv J (toS w)) p 0)
    (hr : 1 ≤ p.radius) : RiemannHypothesis
```

Im Beweisskript sichtbar: `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `rw` (schreibt mit angegebenen Gleichheiten um); `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions); `filter_upwards` (kombiniert eventuale Aussagen im selben Filter).

### `summable_of_recenter_budget` · theorem

[Original, Zeile 156](../../eigen/riemann/replay/src/LaguerrePringsheimBridge.lean#L156). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem summable_of_recenter_budget {b : ℕ → ℝ} (hb : ∀ n, 0 ≤ b n)
    {x y C : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ m : ℕ, (∑ n ∈ Finset.range m, ∑ j ∈ Finset.range (n+1),
      b n * (x^j * y^(n-j) * (n.choose j : ℝ))) ≤ C) :
    Summable (fun n => b n * (x+y)^n)
```

Im Beweisskript sichtbar: `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `calc` (verkettet Gleichheiten oder Ungleichungen); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
