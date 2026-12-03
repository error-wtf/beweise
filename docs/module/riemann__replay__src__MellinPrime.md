# MellinPrime.lean

- Quelle: [eigen/riemann/replay/src/MellinPrime.lean](../../eigen/riemann/replay/src/MellinPrime.lean)
- Herkunft im Arbeitsbestand: `beweise/RH_RESEARCH/LEAN/MellinPrime.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `660373f6bca9f12d5aa7d55392b4c54e0d6d76001d8934cec61f3371a808a020`; Arbeitsstand (mtime, UTC): `2026-12-02T09:25:44+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `MellinRamp`, `JumpLog`, `Mathlib.MeasureTheory.Integral.DominatedConvergence`
- Namespace-Zeilen: `RHResearch`
- Kompilierungs- und Axiomstatus: [Replay](../REPRODUZIEREN.md); nur die exakte Quittung ist Evidenz.

## Fachliche Einordnung

Absolute Summierbarkeit macht den Austausch zwischen Rampensumme und Integral zulässig. Zusammen mit der arithmetischen Zeta-Identität ergibt sich die normierte logarithmische Ableitung; Nichtnull- und Gebietshypothesen stehen nahe bei der Hauptaussage.

## Einzelaussagen

### `weightedRamp_integral` · theorem

[Original, Zeile 16](../../eigen/riemann/replay/src/MellinPrime.lean#L16). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem weightedRamp_integral {s : ℂ} (hs : 1 < s.re) (n : ℕ) :
    let μ
```

Im Beweisskript sichtbar: `by_cases` (führt eine Fallunterscheidung durch); `subst` (eliminiert eine Variable über eine Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `exact` (übergibt einen expliziten Beweisterm); `ring` (normalisiert Polynomidentitäten).

### `weightedRamp_norm_cast` · theorem

[Original, Zeile 42](../../eigen/riemann/replay/src/MellinPrime.lean#L42). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem weightedRamp_norm_cast (s : ℂ) (n : ℕ) (x : ℝ) :
    (‖weightedRamp s n x‖ : ℂ) = weightedRamp (s.re : ℂ) n x
```

Im Beweisskript sichtbar: `by_cases` (führt eine Fallunterscheidung durch); `subst` (eliminiert eine Variable über eine Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `rfl` (nutzt definitorische Gleichheit); `rw` (schreibt mit angegebenen Gleichheiten um).

### `weightedRamp_summable` · theorem

[Original, Zeile 63](../../eigen/riemann/replay/src/MellinPrime.lean#L63). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem weightedRamp_summable {s : ℂ} (hs : 1 < s.re) :
    Summable fun n : ℕ => ∫ x in Ioi (1 : ℝ), ‖weightedRamp s n x‖
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `primeMellin` · theorem

[Original, Zeile 78](../../eigen/riemann/replay/src/MellinPrime.lean#L78). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem primeMellin {s : ℂ} (hs : 1 < s.re) :
    (∫ x in Ioi (1 : ℝ), ∑' n : ℕ, weightedRamp s n x) =
      LSeries JumpLog.Λc s / (s * (s - 1))
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `primeMellin_eq_jumpLog` · theorem

[Original, Zeile 92](../../eigen/riemann/replay/src/MellinPrime.lean#L92). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem primeMellin_eq_jumpLog {s : ℂ} (hs : 1 < s.re) :
    JumpTransfer.J s ≠ 0 ∧
    (∫ x in Ioi (1 : ℝ), ∑' n : ℕ, weightedRamp s n x) =
      (archLog s - deriv JumpTransfer.J s / JumpTransfer.J s) / (s * (s - 1))
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
