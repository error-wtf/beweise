# ThetaZetaMellin.lean

- Quelle: [eigen/riemann/replay/src/ThetaZetaMellin.lean](../../eigen/riemann/replay/src/ThetaZetaMellin.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/ThetaZetaMellin.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `8168f2b213a5253bf0881ff3efa42f74d97001cf31387ced50c13ddd27179f04`; Arbeitsstand (mtime, UTC): `2026-11-25T17:19:19+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.Analysis.PSeriesComplex`, `Mathlib.NumberTheory.LSeries.RiemannZeta`, `Mathlib.NumberTheory.LSeries.HurwitzZetaValues`, `Mathlib.Analysis.SpecialFunctions.Complex.Log`, `Mathlib.Analysis.SpecialFunctions.Pow.Complex`, `Mathlib.Analysis.MellinTransform`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.NormNum`, `Mathlib.Tactic.Ring`, `ThetaSeriesMellin`
- Namespace-Zeilen: `ThetaZetaMellin`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 5 Theorem-Einträge | [`ThetaZetaMellin`](../../eigen/riemann/replay/src/ThetaZetaMellin.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__ThetaZetaMellin.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__ThetaZetaMellin.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 4 Axiomabfragen | [`ThetaZetaMellin`](../../eigen/riemann/replay/src/ThetaZetaMellin.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/ThetaZetaMellin.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 4 Axiomabfragen | [`ThetaZetaMellin`](../../eigen/riemann/replay/src/ThetaZetaMellin.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/ThetaZetaMellin.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `ThetaZetaMellin.cpow_ofReal_mul`: `Classical.choice`, `Quot.sound`, `propext`.
- `ThetaZetaMellin.cpow_ofReal_sq`: `Classical.choice`, `Quot.sound`, `propext`.
- `ThetaZetaMellin.thetaModeMellinValue_series_tsum_at_two`: `Classical.choice`, `Quot.sound`, `propext`.
- `ThetaZetaMellin.thetaModeMellinValue_series_tsum_eq_zeta`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Macht die Skalierungs-Potenzgesetze explizit und summiert die Werte zum ζ-Ausdruck im zulässigen Bereich. Der Sonderwert bei zwei dient als getrennte Normalisierungsbindung.

## Einzelaussagen

### `log_ofReal_mul_ofReal` · theorem

[Original, Zeile 34](../../eigen/riemann/replay/src/ThetaZetaMellin.lean#L34). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem log_ofReal_mul_ofReal (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Complex.log ((a * b : ℝ) : ℂ) = Complex.log (a : ℂ) + Complex.log (b : ℂ)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um).

### `cpow_ofReal_mul` · theorem

[Original, Zeile 40](../../eigen/riemann/replay/src/ThetaZetaMellin.lean#L40). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem cpow_ofReal_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (w : ℂ) :
    ((a * b : ℝ) : ℂ) ^ w = (a : ℂ) ^ w * (b : ℂ) ^ w
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um).

### `cpow_ofReal_sq` · theorem

[Original, Zeile 48](../../eigen/riemann/replay/src/ThetaZetaMellin.lean#L48). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem cpow_ofReal_sq {z : ℝ} (hz : 0 < z) (s : ℂ) :
    ((z ^ 2 : ℝ) : ℂ) ^ (-(s / 2)) = (z : ℂ) ^ (-(s))
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `thetaModeMellinValue_series_tsum_eq_zeta` · theorem

[Original, Zeile 60](../../eigen/riemann/replay/src/ThetaZetaMellin.lean#L60). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaModeMellinValue_series_tsum_eq_zeta (s : ℂ) (hs : 1 < s.re) :
    ∑' n : ℕ, thetaModeMellinValue s (Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2)) =
      s * (s - 1) / 4 * (Real.pi : ℂ) ^ (-(s / 2)) * Gamma (s / 2) * riemannZeta s
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `ring` (normalisiert Polynomidentitäten); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `calc` (verkettet Gleichheiten oder Ungleichungen).

### `thetaModeMellinValue_series_tsum_at_two` · theorem

[Original, Zeile 89](../../eigen/riemann/replay/src/ThetaZetaMellin.lean#L89). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem thetaModeMellinValue_series_tsum_at_two :
    ∑' n : ℕ, thetaModeMellinValue (2 : ℂ) (Real.pi * (((n + 1 : ℕ) : ℝ) ^ 2)) =
      (Real.pi : ℂ) / 12
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
