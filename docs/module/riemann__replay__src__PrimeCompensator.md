# PrimeCompensator.lean

- Quelle: [eigen/riemann/replay/src/PrimeCompensator.lean](../../eigen/riemann/replay/src/PrimeCompensator.lean)
- Herkunft im Arbeitsbestand: `beweise/RH_RESEARCH/LEAN/PrimeCompensator.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `c8ede0008b9304ee9add90d308c3a0020714c7d8ee937ad370c877edf0a59148`; Arbeitsstand (mtime, UTC): `2026-12-02T21:48:44+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.NumberTheory.ArithmeticFunction.Moebius`, `Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic`, `Mathlib.Analysis.Real.Sqrt`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.Positivity`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.FieldSimp`
- Namespace-Zeilen: `RHResearch.PrimeCompensator`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 30 Theorem-Einträge | [`PrimeCompensator`](../../eigen/riemann/replay/src/PrimeCompensator.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__PrimeCompensator.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__PrimeCompensator.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 6 Axiomabfragen | [`PrimeCompensator`](../../eigen/riemann/replay/src/PrimeCompensator.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/PrimeCompensator.log) |
| RH-Einzellauf 03.12. | `RH_BUILD_WITH_QUERIES`; 6 Axiomabfragen | [`PrimeCompensator`](../../eigen/riemann/replay/src/PrimeCompensator.lean) | [Quittung](../../evidence/replay-prime/receipt.json) · [Rohlog](../../evidence/replay-prime/PrimeCompensator.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `RHResearch.PrimeCompensator.causal_shift_sq`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.PrimeCompensator.centered_finite_convolution`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.PrimeCompensator.contrast_normalization`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.PrimeCompensator.finite_absorption`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.PrimeCompensator.finite_operator_bound`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.PrimeCompensator.moebius_asymmetric_bridge`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Präzisiert die endliche Operation mit Primzahlgewichten: Umordnung, asymmetrische Haar-Gewichte, Normierung, Verschiebung und Absorptionsschranken. Die Vorzeichen-Kompensation im tatsächlichen analytischen Fenster bleibt ein eigener Produzent.

## Einzelaussagen

### `centered_finite_convolution` · theorem

[Original, Zeile 19](../../eigen/riemann/replay/src/PrimeCompensator.lean#L19). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem centered_finite_convolution (x b : ℝ) (N : ℕ) :
    (∑ n ∈ Icc 1 N, weightedMoebius n * (Real.log (x / n) - b)) -
      (∑ p ∈ primesTo N, primeWeight p * (∑ n ∈ Icc 1 (N/p), weightedMoebius n)) =
    ∑ n ∈ Icc 1 N, weightedMoebius n *
      (Real.log (x / n) - (∑ p ∈ (primesTo N).filter (fun p => p*n ≤ N), primeWeight p) - b)
```

Im Beweisskript sichtbar: `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik); `calc` (verkettet Gleichheiten oder Ungleichungen); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `rfl` (nutzt definitorische Gleichheit); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `interval_weighted_parts` · lemma

[Original, Zeile 55](../../eigen/riemann/replay/src/PrimeCompensator.lean#L55). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma interval_weighted_parts (w f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (w (i+1)-w i)*f i) =
      w n*f n - w 0*f 0 - (∑ i ∈ range n, w (i+1)*(f (i+1)-f i))
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `asymmetric_step` · lemma

[Original, Zeile 65](../../eigen/riemann/replay/src/PrimeCompensator.lean#L65). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma asymmetric_step (h i : ℕ) (hh : 0 < h) (hi : i < h+(h+h)) :
    asymmetricWeight h (i+1) - asymmetricWeight h i =
      if i < h then (1:ℝ)/h else -(1/(2*(h : ℝ)))
```

Im Beweisskript sichtbar: `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions); `by_cases` (führt eine Fallunterscheidung durch); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um); `subst` (eliminiert eine Variable über eine Gleichheit); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `asymmetric_contrast` · theorem

[Original, Zeile 92](../../eigen/riemann/replay/src/PrimeCompensator.lean#L92). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem asymmetric_contrast (f : ℕ → ℝ) (a h : ℕ) (hh : 0 < h) :
    shellMean f a h - shellMean f (a+h) (h+h) =
      -(∑ i ∈ range (h+(h+h)), asymmetricWeight h (i+1) * (f (a+i+1) - f (a+i)))
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `rfl` (nutzt definitorische Gleichheit); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik); `ring` (normalisiert Polynomidentitäten); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `moebius_asymmetric_bridge` · theorem

[Original, Zeile 123](../../eigen/riemann/replay/src/PrimeCompensator.lean#L123). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem moebius_asymmetric_bridge (X : ℕ) (hX : 0 < X) :
    shellMean moebiusPrefix X X - shellMean moebiusPrefix (X+X) (X+X) =
      -(∑ i ∈ range (X+(X+X)), asymmetricWeight X (i+1)*weightedMoebius (X+i+1))
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `rfl` (nutzt definitorische Gleichheit); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `contrast_normalization` · theorem

[Original, Zeile 133](../../eigen/riemann/replay/src/PrimeCompensator.lean#L133). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem contrast_normalization (x : ℝ) (hx : 0 < x) :
    let c
```

Im Beweisskript sichtbar: `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `constructor` (zerlegt das Ziel über seine Konstruktoren); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten); `nlinarith` (verknüpft auch nichtlineare algebraische Fakten).

### `causal_shift_sq` · theorem

[Original, Zeile 144](../../eigen/riemann/replay/src/PrimeCompensator.lean#L144). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem causal_shift_sq (F : ℝ → ℝ) (T d : ℝ) (hT : 0 ≤ T) (hd : 0 ≤ d)
    (hn : ∀ t, 0 ≤ F t) (hz : ∀ t ≤ 0, F t = 0)
    (hI : ∀ a b, IntervalIntegrable F volume a b) :
    (∫ t in (0:ℝ)..T, F (t-d)) ≤ ∫ t in (0:ℝ)..T, F t
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `exact` (übergibt einen expliziten Beweisterm); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `by_cases` (führt eine Fallunterscheidung durch); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `finite_operator_bound` · theorem

[Original, Zeile 164](../../eigen/riemann/replay/src/PrimeCompensator.lean#L164). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem finite_operator_bound {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (w : ι → ℝ) (v : ι → E) (G : ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hv : ∀ i ∈ s, ‖v i‖ ≤ G) :
    ‖∑ i ∈ s, w i • v i‖ ≤ (∑ i ∈ s, w i) * G
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `exact` (übergibt einen expliziten Beweisterm).

### `finite_absorption` · theorem

[Original, Zeile 176](../../eigen/riemann/replay/src/PrimeCompensator.lean#L176). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem finite_absorption (A C B L G : ℝ) (hG : 0 ≤ G) (hL : 0 < L) (hBL : 2*B ≤ L)
    (h : G ≤ A + C/L + (B/L)*G) : G ≤ 2*A + 2*C/L
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `rw` (schreibt mit angegebenen Gleichheiten um).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
