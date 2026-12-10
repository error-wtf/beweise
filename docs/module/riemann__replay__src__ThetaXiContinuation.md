# ThetaXiContinuation.lean

- Quelle: [eigen/riemann/replay/src/ThetaXiContinuation.lean](../../eigen/riemann/replay/src/ThetaXiContinuation.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/ThetaXiContinuation.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `0b557d7a2042bc4e2782d8ca7dc470e706eb07c9201ea647dbca15c638242b7c`; Arbeitsstand (mtime, UTC): `2026-11-25T17:19:19+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `ThetaMellinExchange`, `Mathlib.Analysis.Complex.CauchyIntegral`, `Mathlib.Analysis.Analytic.Uniqueness`, `Mathlib.Analysis.SpecialFunctions.Gamma.Deligne`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Ring`
- Namespace-Zeilen: `ThetaXiContinuation`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 12 Theorem-Einträge | [`ThetaXiContinuation`](../../eigen/riemann/replay/src/ThetaXiContinuation.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__ThetaXiContinuation.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__ThetaXiContinuation.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 6 Axiomabfragen | [`ThetaXiContinuation`](../../eigen/riemann/replay/src/ThetaXiContinuation.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/ThetaXiContinuation.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 6 Axiomabfragen | [`ThetaXiContinuation`](../../eigen/riemann/replay/src/ThetaXiContinuation.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/ThetaXiContinuation.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `ThetaXiContinuation.existsUnique_entire_mellin_extension`: `Classical.choice`, `Quot.sound`, `propext`.
- `ThetaXiContinuation.mellinExtension_entire`: `Classical.choice`, `Quot.sound`, `propext`.
- `ThetaXiContinuation.mellinExtension_one_sub`: `Classical.choice`, `Quot.sound`, `propext`.
- `ThetaXiContinuation.mellinExtension_two`: `Classical.choice`, `Quot.sound`, `propext`.
- `ThetaXiContinuation.mellinExtension_zero_iff_zeta`: `Classical.choice`, `Quot.sound`, `propext`.
- `ThetaXiContinuation.thetaSeries_hasMellin_extension`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Konstruiert und charakterisiert die analytische Fortsetzung über completed ζ, einschließlich Reflexion und Sonderwerten. Die Identität betrifft Funktionen auf ihrer präzisen formalen Domäne, nicht bloß eine numerische Übereinstimmung.

## Einzelaussagen

### `mellinExtension_entire` · theorem

[Original, Zeile 30](../../eigen/riemann/replay/src/ThetaXiContinuation.lean#L30). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mellinExtension_entire : Differentiable ℂ mellinExtension
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm).

### `mellinExtension_one_sub` · theorem

[Original, Zeile 42](../../eigen/riemann/replay/src/ThetaXiContinuation.lean#L42). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mellinExtension_one_sub (s : ℂ) : mellinExtension (1 - s) = mellinExtension s
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `mellinExtension_eq_completed` · theorem

[Original, Zeile 48](../../eigen/riemann/replay/src/ThetaXiContinuation.lean#L48). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mellinExtension_eq_completed (s : ℂ) (h0 : s ≠ 0) (h1 : s ≠ 1) :
    mellinExtension s = s * (s - 1) / 4 * completedRiemannZeta s
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

### `mellinExtension_eq_zeta` · theorem

[Original, Zeile 56](../../eigen/riemann/replay/src/ThetaXiContinuation.lean#L56). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mellinExtension_eq_zeta (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1) :
    mellinExtension s = s * (s - 1) / 4 * Gammaℝ s * riemannZeta s
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um).

### `thetaSeries_hasMellin_extension` · theorem

[Original, Zeile 68](../../eigen/riemann/replay/src/ThetaXiContinuation.lean#L68). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaSeries_hasMellin_extension (s : ℂ) (hs : 1 < s.re) :
    HasMellin thetaSeries s (mellinExtension s)
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `existsUnique_entire_mellin_extension` · theorem

[Original, Zeile 77](../../eigen/riemann/replay/src/ThetaXiContinuation.lean#L77). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem existsUnique_entire_mellin_extension : ∃! F : ℂ → ℂ, Differentiable ℂ F ∧
    ∀ s : ℂ, 1 < s.re → HasMellin thetaSeries s (F s)
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `exact` (übergibt einen expliziten Beweisterm).

### `mellinExtension_zero_iff_zeta` · theorem

[Original, Zeile 89](../../eigen/riemann/replay/src/ThetaXiContinuation.lean#L89). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mellinExtension_zero_iff_zeta (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) :
    mellinExtension s = 0 ↔ riemannZeta s = 0
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `rw` (schreibt mit angegebenen Gleichheiten um).

### `mellinExtension_two` · theorem

[Original, Zeile 99](../../eigen/riemann/replay/src/ThetaXiContinuation.lean#L99). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mellinExtension_two : mellinExtension (2 : ℂ) = (Real.pi : ℂ) / 12
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
