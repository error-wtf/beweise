# RiemannXiKernel.lean

- Quelle: [eigen/riemann/replay/src/RiemannXiKernel.lean](../../eigen/riemann/replay/src/RiemannXiKernel.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/RiemannXiKernel.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `250fee58bf13c11edd7607580b94f16d01d1b04de5e98a896f1862b8349d6661`; Arbeitsstand (mtime, UTC): `2026-11-25T17:19:19+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`, `ThetaMellinXi`, `ThetaMellinRealAxis`, `RiemannChallengeAdapter`, `VolterraCore`
- Namespace-Zeilen: `RiemannXiKernel`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 9 Theorem-Einträge | [`RiemannXiKernel`](../../eigen/riemann/replay/src/RiemannXiKernel.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/RH-Eigen__RiemannXiKernel.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/RH-Eigen__RiemannXiKernel.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 6 Axiomabfragen | [`RiemannXiKernel`](../../eigen/riemann/replay/src/RiemannXiKernel.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/RiemannXiKernel.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 6 Axiomabfragen | [`RiemannXiKernel`](../../eigen/riemann/replay/src/RiemannXiKernel.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/RiemannXiKernel.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `RiemannXiKernel.matched_xi_states`: `Classical.choice`, `Quot.sound`, `propext`.
- `RiemannXiKernel.rh_from_trace_separation`: `Classical.choice`, `Quot.sound`, `propext`.
- `RiemannXiKernel.xi_fourier_kernel`: `Classical.choice`, `Quot.sound`, `propext`.
- `RiemannXiKernel.xi_fourier_zero_iff_zeta`: `Classical.choice`, `Quot.sound`, `propext`.
- `RiemannXiKernel.xi_kernel_even`: `Classical.choice`, `Quot.sound`, `propext`.
- `RiemannXiKernel.xi_kernel_positive`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Baut die gerade Fourier-Kerndarstellung auf, bindet sie an das Mellin-/Xi-Objekt und transportiert Nullstellen. Positivität eines Kerns ist keine Nichtverschwindung seines Fouriertransforms.

## Einzelaussagen

### `xi_kernel_positive` · theorem

[Original, Zeile 15](../../eigen/riemann/replay/src/RiemannXiKernel.lean#L15). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem xi_kernel_positive (x : ℝ) : 0 < (kernel x).re
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `xi_kernel_even` · theorem

[Original, Zeile 19](../../eigen/riemann/replay/src/RiemannXiKernel.lean#L19). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem xi_kernel_even (x : ℝ) : kernel (-x) = kernel x
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `integrand_eq` · theorem

[Original, Zeile 25](../../eigen/riemann/replay/src/RiemannXiKernel.lean#L25). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem integrand_eq (α : ℂ) (x : ℝ) :
    exp (I*α*x)*kernel x = Real.exp x •
      ((Real.exp x : ℂ)^(param α-1) • thetaSeries (Real.exp x))
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `xi_fourier_kernel` · theorem

[Original, Zeile 36](../../eigen/riemann/replay/src/RiemannXiKernel.lean#L36). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem xi_fourier_kernel (α : ℂ) :
    Integrable (fun x : ℝ => exp (I*α*x)*kernel x) ∧ xiFourier α = mellinExtension (param α)
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `xi_fourier_zero_iff_zeta` · theorem

[Original, Zeile 47](../../eigen/riemann/replay/src/RiemannXiKernel.lean#L47). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem xi_fourier_zero_iff_zeta (α : ℂ) (h0 : 0 < (param α).re) (h1 : (param α).re < 1) :
    xiFourier α = 0 ↔ riemannZeta (param α) = 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um).

### `matched_xi_states` · theorem

[Original, Zeile 51](../../eigen/riemann/replay/src/RiemannXiKernel.lean#L51). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem matched_xi_states {α : ℂ} (hz : xiFourier α = 0) :
    volterraUminus kernel α = volterraUplus kernel α
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `rh_from_trace_separation` · theorem

[Original, Zeile 56](../../eigen/riemann/replay/src/RiemannXiKernel.lean#L56). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rh_from_trace_separation
    (h : ∀ α : ℂ, 0 < α.im → α.im < 1/2 → α.re < -(1/5 : ℝ) →
      ∃ x : ℝ, volterraUminus kernel α x ≠ volterraUplus kernel α x) : RiemannHypothesis
```

Im Beweisskript sichtbar: `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
