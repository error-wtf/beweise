# ThetaMellinExplicitBand.lean

- Quelle: [eigen/riemann/replay/src/ThetaMellinExplicitBand.lean](../../eigen/riemann/replay/src/ThetaMellinExplicitBand.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/ThetaMellinExplicitBand.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `a01e1270b80e86430f23f391209e5b44b03175282eda559542077fce81243a48`; Arbeitsstand (mtime, UTC): `2026-11-25T17:19:19+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `ThetaMellinBand`, `Mathlib.Analysis.Real.Pi.Bounds`, `Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds`, `Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Ring`
- Namespace-Zeilen: `ThetaMellinExplicitBand`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 21 Theorem-Einträge | [`ThetaMellinExplicitBand`](../../eigen/riemann/replay/src/ThetaMellinExplicitBand.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__ThetaMellinExplicitBand.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__ThetaMellinExplicitBand.json) |
| RH-Replay 03.12. | `RH_BUILD_ONLY` | [`ThetaMellinExplicitBand`](../../eigen/riemann/replay/src/ThetaMellinExplicitBand.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/ThetaMellinExplicitBand.log) |
| RH-Replay 02.12. | `RH_BUILD_ONLY` | [`ThetaMellinExplicitBand`](../../eigen/riemann/replay/src/ThetaMellinExplicitBand.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/ThetaMellinExplicitBand.log) |

## Fachliche Einordnung

Explizite Log-/Potenzmajoranten liefern realteilpositive Bänder. Die zwei Schwellen gehören zu ihren jeweils angegebenen Aussagen; die Restdomäne wird in eine RH-Äquivalenz ausgelagert, nicht bewiesen.

## Einzelaussagen

### `g_integrable` · theorem

[Original, Zeile 29](../../eigen/riemann/replay/src/ThetaMellinExplicitBand.lean#L29). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem g_integrable (s : ℂ) : Integrable (g s) μ
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `integral_g` · theorem

[Original, Zeile 35](../../eigen/riemann/replay/src/ThetaMellinExplicitBand.lean#L35). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem integral_g (s : ℂ) : (∫ t, g s t ∂μ) = (mellin thetaSeries s).re
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `g_eq` · theorem

[Original, Zeile 40](../../eigen/riemann/replay/src/ThetaMellinExplicitBand.lean#L40). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem g_eq (s : ℂ) {t : ℝ} (ht : 0 < t) :
    g s t = t ^ (s.re - 1) * Real.cos (Real.log t * s.im) * (thetaSeries t).re
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `g_ofReal` · theorem

[Original, Zeile 50](../../eigen/riemann/replay/src/ThetaMellinExplicitBand.lean#L50). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem g_ofReal (x : ℝ) {t : ℝ} (ht : 0 < t) :
    g (x : ℂ) t = t ^ (x - 1) * (thetaSeries t).re
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `log_majorant` · theorem

[Original, Zeile 55](../../eigen/riemann/replay/src/ThetaMellinExplicitBand.lean#L55). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem log_majorant {t : ℝ} (ht : 0 < t) : |Real.log t| ≤ t + t⁻¹ - 1
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `power_bounds` · theorem

[Original, Zeile 61](../../eigen/riemann/replay/src/ThetaMellinExplicitBand.lean#L61). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem power_bounds {t x : ℝ} (ht : 0 < t) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) :
    t - t ^ 2 / 2 ≤ t ^ x ∧ t ^ x ≤ 1 + t
```

Im Beweisskript sichtbar: `by_cases` (führt eine Fallunterscheidung durch); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm); `nlinarith` (verknüpft auch nichtlineare algebraische Fakten); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `pointwise_lower` · theorem

[Original, Zeile 78](../../eigen/riemann/replay/src/ThetaMellinExplicitBand.lean#L78). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem pointwise_lower (s : ℂ) (h₀ : 0 ≤ s.re) (h₁ : s.re ≤ 1)
    {t : ℝ} (ht : 0 < t) :
    g 1 t - (1 / 2 : ℝ) * g 2 t - |s.im| * (g (-1) t + g 2 t) ≤ g s t
```

Im Beweisskript sichtbar: `calc` (verkettet Gleichheiten oder Ungleichungen); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

### `thetaSeries_mellin_re_lower` · theorem

[Original, Zeile 116](../../eigen/riemann/replay/src/ThetaMellinExplicitBand.lean#L116). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaSeries_mellin_re_lower (s : ℂ) (h₀ : 0 ≤ s.re) (h₁ : s.re ≤ 1) :
    (1 / 4 : ℝ) - Real.pi / 24 - |s.im| * (Real.pi / 6) ≤ (mellin thetaSeries s).re
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `calc` (verkettet Gleichheiten oder Ungleichungen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `thetaSeries_mellin_re_gt_one_fifth_band` · theorem

[Original, Zeile 145](../../eigen/riemann/replay/src/ThetaMellinExplicitBand.lean#L145). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaSeries_mellin_re_gt_one_fifth_band (s : ℂ) (h₀ : 0 ≤ s.re) (h₁ : s.re ≤ 1)
    (h : |s.im| ≤ 1 / 5) : (1 / 80 : ℝ) < (mellin thetaSeries s).re
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `thetaSeries_mellin_re_gt_explicit` · theorem

[Original, Zeile 152](../../eigen/riemann/replay/src/ThetaMellinExplicitBand.lean#L152). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaSeries_mellin_re_gt_explicit (s : ℂ) (h₀ : 0 ≤ s.re) (h₁ : s.re ≤ 1)
    (h : |s.im| ≤ 1 / 16) : (1 / 96 : ℝ) < (mellin thetaSeries s).re
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `rh_iff_theta_mellin_above_one_fifth` · theorem

[Original, Zeile 158](../../eigen/riemann/replay/src/ThetaMellinExplicitBand.lean#L158). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rh_iff_theta_mellin_above_one_fifth : RiemannHypothesis ↔
    (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → (1 / 5 : ℝ) < s.im →
      mellin thetaSeries s ≠ 0)
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `exact` (übergibt einen expliziten Beweisterm).

### `rh_iff_theta_mellin_above_one_sixteenth` · theorem

[Original, Zeile 167](../../eigen/riemann/replay/src/ThetaMellinExplicitBand.lean#L167). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rh_iff_theta_mellin_above_one_sixteenth : RiemannHypothesis ↔
    (∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → (1 / 16 : ℝ) < s.im →
      mellin thetaSeries s ≠ 0)
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
