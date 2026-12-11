# FourierLaguerreEnergy.lean

- Quelle: [eigen/riemann/replay/src/FourierLaguerreEnergy.lean](../../eigen/riemann/replay/src/FourierLaguerreEnergy.lean)
- Herkunft im Arbeitsbestand: `beweise/RH_RESEARCH/LEAN/FourierLaguerreEnergy.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `9b6f39101f0a1203e292a72150e9ca2220bd1c5a8011631d22662dceaa7fb791`; Arbeitsstand (mtime, UTC): `2026-12-02T11:24:01+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `MellinFull`, `Mathlib.Analysis.Fourier.LpSpace`, `Mathlib.MeasureTheory.Measure.Haar.NormedSpace`
- Namespace-Zeilen: `RHResearch.FourierLaguerreEnergy`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 19 Theorem-Einträge | [`FourierLaguerreEnergy`](../../eigen/riemann/replay/src/FourierLaguerreEnergy.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/RH-Eigen__FourierLaguerreEnergy.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/RH-Eigen__FourierLaguerreEnergy.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 5 Axiomabfragen | [`FourierLaguerreEnergy`](../../eigen/riemann/replay/src/FourierLaguerreEnergy.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/FourierLaguerreEnergy.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 5 Axiomabfragen | [`FourierLaguerreEnergy`](../../eigen/riemann/replay/src/FourierLaguerreEnergy.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/FourierLaguerreEnergy.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `RHResearch.FourierLaguerreEnergy.coeffIntegral`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FourierLaguerreEnergy.coeffPlancherel`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FourierLaguerreEnergy.fourier_ae`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FourierLaguerreEnergy.radianPlancherel`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.FourierLaguerreEnergy.radian_integral`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Die Fourier-Normierung mit Radiant-Argument führt zum Plancherel-Faktor; lineare Änderung des Arguments und die verwendeten Normen müssen gemeinsam transportiert werden. Der L²-Satz liefert kein kurzes Fensterbudget für einen einzelnen Koeffizienten.

## Einzelaussagen

### `radian_integral` · theorem

[Original, Zeile 13](../../eigen/riemann/replay/src/FourierLaguerreEnergy.lean#L13). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem radian_integral (f : ℝ → ℂ) (τ : ℝ) :
    radian f τ = ∫ t : ℝ, Complex.exp ((↑(-τ*t : ℝ) : ℂ) * Complex.I) * f t
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `filter_upwards` (kombiniert eventuale Aussagen im selben Filter); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `fourier_pair` · theorem

[Original, Zeile 23](../../eigen/riemann/replay/src/FourierLaguerreEnergy.lean#L23). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem fourier_pair (f : ℝ → ℂ) (hf : Integrable f) (g : 𝓢(ℝ, ℂ)) :
    (∫ x, g x * 𝓕 f x) = ∫ x, 𝓕 g x * f x
```

Im Beweisskript sichtbar: `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm); `rw` (schreibt mit angegebenen Gleichheiten um); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `fourier_ae` · theorem

[Original, Zeile 43](../../eigen/riemann/replay/src/FourierLaguerreEnergy.lean#L43). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem fourier_ae (f : ℝ → ℂ) (hf : Integrable f) (h2 : MemLp f 2) :
    (𝓕 f) =ᵐ[volume] (𝓕 (h2.toLp f) : Lp ℂ 2 volume)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `filter_upwards` (kombiniert eventuale Aussagen im selben Filter); `exact` (übergibt einen expliziten Beweisterm); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rfl` (nutzt definitorische Gleichheit); `fun_prop` (beweist Eigenschaften zusammengesetzter Funktionen mittels registrierter Regeln); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `energy_Lp` · theorem

[Original, Zeile 62](../../eigen/riemann/replay/src/FourierLaguerreEnergy.lean#L62). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
private theorem energy_Lp (f : Lp ℂ 2 (volume : Measure ℝ)) :
    (∫ x, ‖f x‖ ^ 2) = ‖f‖ ^ 2
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `radianPlancherel` · theorem

[Original, Zeile 70](../../eigen/riemann/replay/src/FourierLaguerreEnergy.lean#L70). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem radianPlancherel (f : ℝ → ℂ) (hf : Integrable f) (h2 : MemLp f 2) :
    (∫ τ, ‖radian f τ‖ ^ 2) = (2 * Real.pi) * ∫ t, ‖f t‖ ^ 2
```

Im Beweisskript sichtbar: `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `rw` (schreibt mit angegebenen Gleichheiten um); `calc` (verkettet Gleichheiten oder Ungleichungen); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `filter_upwards` (kombiniert eventuale Aussagen im selben Filter).

### `coeffIntegral` · theorem

[Original, Zeile 100](../../eigen/riemann/replay/src/FourierLaguerreEnergy.lean#L100). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem coeffIntegral (k : ℕ) (τ : ℝ) :
    coeff k τ = ∫ t in Ici (0 : ℝ),
      Complex.exp ((↑(-τ*t : ℝ) : ℂ) * Complex.I) *
      (smoothedP (Real.exp t) * (Real.exp (-(3/2 : ℝ)*t) * laguerreMinusOne k (2*t) : ℝ))
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `filter_upwards` (kombiniert eventuale Aussagen im selben Filter); `by_cases` (führt eine Fallunterscheidung durch); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `coeffPlancherel` · theorem

[Original, Zeile 111](../../eigen/riemann/replay/src/FourierLaguerreEnergy.lean#L111). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem coeffPlancherel (k : ℕ) (h1 : Integrable (signal k)) (h2 : MemLp (signal k) 2) :
    (∫ τ, ‖coeff k τ‖ ^ 2) = (2 * Real.pi) * ∫ t, ‖signal k t‖ ^ 2
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
