# RadialSchrodingerTransform.lean

- Quelle: [eigen/ssz-verwandt/radiale-transformation/7fa3bd7b5730/RadialSchrodingerTransform.lean](../../eigen/ssz-verwandt/radiale-transformation/7fa3bd7b5730/RadialSchrodingerTransform.lean)
- Herkunft im Arbeitsbestand: `physics/master-research.rn14LQaH/m7/radial/RadialSchrodingerTransform.lean`; Zuordnung: SSZ-Bezug: radiale-transformation.
- SHA-256: `7fa3bd7b5730f4678c96ccbc86a6b16da13400c2af1ec89fddd7da6e1fa43f89`; Arbeitsstand (mtime, UTC): `2026-11-24T16:03:15.223026+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.Analysis.SpecialFunctions.ExpDeriv`, `Mathlib.Analysis.Calculus.Deriv.Mul`, `Mathlib.Tactic`
- Namespace-Zeilen: `RadialTransform`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 7 Theorem-Einträge | [`RadialSchrodingerTransform`](../../eigen/ssz-verwandt/radiale-transformation/7fa3bd7b5730/RadialSchrodingerTransform.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Verwandt__RadialSchrodingerTransform.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-Verwandt__RadialSchrodingerTransform.json) |
| SSZ-verwandter Quellreplay | `SSZ_BUILD_WITH_QUERIES`; 4 Axiomabfragen | [`RadialSchrodingerTransform`](../../eigen/ssz-verwandt/radiale-transformation/7fa3bd7b5730/RadialSchrodingerTransform.lean) | [Quittung](../../evidence/ssz-verwandt/receipt.json) · [Rohlog](../../evidence/ssz-verwandt/RadialSchrodingerTransform.log) |

Benannte transitive Axiome im Replay der SSZ-verwandten Quellen (kein Ersatz für die Signaturprüfung):

- `RadialTransform.flat_measure_chain`: `propext`, `Classical.choice`, `Quot.sound`.
- `RadialTransform.langer_residual`: `propext`, `Classical.choice`, `Quot.sound`.
- `RadialTransform.naive_residual_gap`: `propext`, `Classical.choice`, `Quot.sound`.
- `RadialTransform.radial_chain`: `propext`, `Classical.choice`, `Quot.sound`.

## Fachliche Einordnung

Explizite radiale Differentialtransformation und Langer-Korrektur. Das Gewicht des Maßtransports und die Entfernung der ersten Ableitung benötigen unterschiedliche Faktoren; der Satz bestimmt keine selbstadjungierte Domäne.

## Einzelaussagen

### `expScale` · theorem

[Original, Zeile 11](../../eigen/ssz-verwandt/radiale-transformation/7fa3bd7b5730/RadialSchrodingerTransform.lean#L11). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem expScale (a x : ℝ) :
    HasDerivAt (fun t => Real.exp (a*t)) (Real.exp (a*x) * a) x
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `exact` (übergibt einen expliziten Beweisterm).

### `pull` · theorem

[Original, Zeile 17](../../eigen/ssz-verwandt/radiale-transformation/7fa3bd7b5730/RadialSchrodingerTransform.lean#L17). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem pull (w : ℝ → ℝ) (x : ℝ)
    (hw : DifferentiableAt ℝ w (Real.exp x)) :
    HasDerivAt (fun t => w (Real.exp t)) (deriv w (Real.exp x) * Real.exp x) x
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `radial_chain` · theorem

[Original, Zeile 22](../../eigen/ssz-verwandt/radiale-transformation/7fa3bd7b5730/RadialSchrodingerTransform.lean#L22). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem radial_chain (a : ℝ) (w : ℝ → ℝ)
    (hw : ∀ r > 0, DifferentiableAt ℝ w r)
    (hww : ∀ r > 0, DifferentiableAt ℝ (deriv w) r) (x : ℝ) :
    deriv (deriv (changeRadial a w)) x - (2*a+1)*deriv (changeRadial a w) x
      + a*(a+1)*changeRadial a w x =
    Real.exp (a*x) * (Real.exp x)^2 * deriv (deriv w) (Real.exp x)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `langer_residual` · theorem

[Original, Zeile 49](../../eigen/ssz-verwandt/radiale-transformation/7fa3bd7b5730/RadialSchrodingerTransform.lean#L49). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem langer_residual (k l E : ℝ) (V w : ℝ → ℝ)
    (hw : ∀ r > 0, DifferentiableAt ℝ w r)
    (hww : ∀ r > 0, DifferentiableAt ℝ (deriv w) r) (x : ℝ) :
    -k * deriv (deriv (changeRadial (-1/2) w)) x +
       (k*(l+1/2)^2 + (Real.exp x)^2*(V (Real.exp x)-E))*changeRadial (-1/2) w x =
    Real.exp ((-1/2)*x) * (Real.exp x)^2 * reducedResidual k l E V w (Real.exp x)
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit); `rw` (schreibt mit angegebenen Gleichheiten um); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

### `flat_measure_chain` · theorem

[Original, Zeile 70](../../eigen/ssz-verwandt/radiale-transformation/7fa3bd7b5730/RadialSchrodingerTransform.lean#L70). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem flat_measure_chain (w : ℝ → ℝ)
    (hw : ∀ r > 0, DifferentiableAt ℝ w r)
    (hww : ∀ r > 0, DifferentiableAt ℝ (deriv w) r) (x : ℝ) :
    deriv (deriv (changeRadial (1/2) w)) x - 2*deriv (changeRadial (1/2) w) x
      + 3/4 * changeRadial (1/2) w x =
    Real.exp ((1/2)*x) * (Real.exp x)^2 * deriv (deriv w) (Real.exp x)
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `naive_residual_gap` · theorem

[Original, Zeile 80](../../eigen/ssz-verwandt/radiale-transformation/7fa3bd7b5730/RadialSchrodingerTransform.lean#L80). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem naive_residual_gap (k l y : ℝ) :
    k*l*(l+1)*y - k*(l+1/2)^2*y = -(k*y)/4
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
