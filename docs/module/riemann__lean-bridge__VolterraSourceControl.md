# VolterraSourceControl.lean

- Quelle: [eigen/riemann/lean-bridge/VolterraSourceControl.lean](../../eigen/riemann/lean-bridge/VolterraSourceControl.lean)
- Herkunft im Arbeitsbestand: `physics/clones/Riemann-Zeta-Zero-Finding-Suite/docs/LEAN_BRIDGE/VolterraSourceControl.lean`; Zuordnung: RH: Brücke zum Forschungsrepo.
- SHA-256: `a3e2955ba88bfbfae7cb4a876f49f480f26dd05898014731ccc24ac3492f6749`; Arbeitsstand (mtime, UTC): `2026-11-23T21:10:46+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform`
- Namespace-Zeilen: `VolterraSourceControl`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 14 Theorem-Einträge | [`VolterraSourceControl`](../../eigen/riemann/lean-bridge/VolterraSourceControl.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-LeanBruecke__VolterraSourceControl.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-LeanBruecke__VolterraSourceControl.json) |

## Fachliche Einordnung

Verifiziert konkrete Gauß-Spiegelung, Positivität, integrierbare Einzelterme und die passende Integralform. Die Bindung an die eigentlichen ζ-Nullstellen ist getrennt.

## Einzelaussagen

### `gaussian_reflect` · lemma

[Original, Zeile 19](../../eigen/riemann/lean-bridge/VolterraSourceControl.lean#L19). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma gaussian_reflect (a x : ℝ) : gaussian a (-x) = gaussian (-a) x
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `source_even` · theorem

[Original, Zeile 23](../../eigen/riemann/lean-bridge/VolterraSourceControl.lean#L23). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem source_even (x : ℝ) : source (-x) = source x
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `source_positive` · theorem

[Original, Zeile 28](../../eigen/riemann/lean-bridge/VolterraSourceControl.lean#L28). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem source_positive (x : ℝ) : 0 < source x
```

Im Beweisskript sichtbar: `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen).

### `term_quadratic` · lemma

[Original, Zeile 32](../../eigen/riemann/lean-bridge/VolterraSourceControl.lean#L32). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private lemma term_quadratic (z : ℂ) (a x : ℝ) :
    term z a x = Complex.exp ((-1/4 : ℂ) * (x : ℂ)^2 +
      ((a : ℂ)/2 + I*z)*x - (a : ℂ)^2/4)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `term_integrable` · lemma

[Original, Zeile 42](../../eigen/riemann/lean-bridge/VolterraSourceControl.lean#L42). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private lemma term_integrable (z : ℂ) (a : ℝ) : Integrable (term z a)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `term_integral` · lemma

[Original, Zeile 48](../../eigen/riemann/lean-bridge/VolterraSourceControl.lean#L48). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private lemma term_integral (z : ℂ) (a : ℝ) :
    (∫ x : ℝ, term z a x) =
      ((Real.pi : ℂ) / (1/4 : ℂ)) ^ (1/2 : ℂ) *
        Complex.exp (-z^2) * Complex.exp (I*z*a)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `ring` (normalisiert Polynomidentitäten).

### `split_integrand` · lemma

[Original, Zeile 60](../../eigen/riemann/lean-bridge/VolterraSourceControl.lean#L60). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private lemma split_integrand (z : ℂ) (x : ℝ) :
    Complex.exp (I*z*x) * (source x : ℂ) =
      (weight : ℂ) * term z 0 x + (term z 1 x + term z (-1) x)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `weighted_integrable` · theorem

[Original, Zeile 66](../../eigen/riemann/lean-bridge/VolterraSourceControl.lean#L66). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem weighted_integrable (z : ℂ) :
    Integrable (fun x : ℝ => Complex.exp (I*z*x) * (source x : ℂ))
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm).

### `transform_formula` · theorem

[Original, Zeile 72](../../eigen/riemann/lean-bridge/VolterraSourceControl.lean#L72). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem transform_formula (z : ℂ) : transform z =
    ((Real.pi : ℂ)/(1/4 : ℂ))^(1/2 : ℂ) * Complex.exp (-z^2) *
      ((weight : ℂ) + Complex.exp (I*z) + Complex.exp (-(I*z)))
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `off_axis_zero_at` · theorem

[Original, Zeile 89](../../eigen/riemann/lean-bridge/VolterraSourceControl.lean#L89). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem off_axis_zero_at : transform ((Real.pi : ℂ) + I/4) = 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rfl` (nutzt definitorische Gleichheit).

### `off_axis_zero` · theorem

[Original, Zeile 106](../../eigen/riemann/lean-bridge/VolterraSourceControl.lean#L106). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem off_axis_zero :
    ∃ z : ℂ, 0 < z.im ∧ z.im < 1/2 ∧ transform z = 0
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `exact` (übergibt einen expliziten Beweisterm); `rw` (schreibt mit angegebenen Gleichheiten um).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
