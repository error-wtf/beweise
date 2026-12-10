# MoebiusHaar.lean

- Quelle: [eigen/riemann/replay/src/MoebiusHaar.lean](../../eigen/riemann/replay/src/MoebiusHaar.lean)
- Herkunft im Arbeitsbestand: `beweise/RH_RESEARCH/LEAN/MoebiusHaar.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `9c768ad39bd460eeac12871be9efa4845f5a7ecbe3c5ace85dfdb3b5e28da270`; Arbeitsstand (mtime, UTC): `2026-12-02T17:32:28+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.NumberTheory.ArithmeticFunction.Moebius`, `Mathlib.Analysis.Real.Sqrt`, `Mathlib.Algebra.BigOperators.Intervals`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.Linarith`, `Mathlib.Tactic.Positivity`, `Mathlib.Tactic.Ring`
- Namespace-Zeilen: `RHResearch.MoebiusHaar`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 48 Theorem-Einträge | [`MoebiusHaar`](../../eigen/riemann/replay/src/MoebiusHaar.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__MoebiusHaar.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__MoebiusHaar.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 7 Axiomabfragen | [`MoebiusHaar`](../../eigen/riemann/replay/src/MoebiusHaar.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/MoebiusHaar.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 7 Axiomabfragen | [`MoebiusHaar`](../../eigen/riemann/replay/src/MoebiusHaar.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/MoebiusHaar.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `RHResearch.MoebiusHaar.adjacent_means`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.MoebiusHaar.finite_telescope`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.MoebiusHaar.large_prime_sign`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.MoebiusHaar.moebius_tent`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.MoebiusHaar.parseval`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.MoebiusHaar.tent_identity`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.MoebiusHaar.unique_large_prime`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Abel-/Teleskopumformung liefert die expliziten Dreiecksgewichte. Dyadisches Parseval trennt Mittel und Differenzen; Nachbarschalen benötigen getrennte überlappende Koeffizienten. Der Großprimfaktor-Split ist arithmetisch exakt, liefert allein aber keine Auslöschung.

## Einzelaussagen

### `blockSum_add` · lemma

[Original, Zeile 25](../../eigen/riemann/replay/src/MoebiusHaar.lean#L25). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma blockSum_add (f : ℕ → ℝ) (a n m : ℕ) :
    blockSum f a (n + m) = blockSum f a n + blockSum f (a + n) m
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `summation_by_parts` · lemma

[Original, Zeile 29](../../eigen/riemann/replay/src/MoebiusHaar.lean#L29). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma summation_by_parts (w f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ range n, (w (i + 1) - w i) * f i) =
      w n * f n - w 0 * f 0 - ∑ i ∈ range n, w (i + 1) * (f (i + 1) - f i)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `tentWeight_step` · lemma

[Original, Zeile 40](../../eigen/riemann/replay/src/MoebiusHaar.lean#L40). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma tentWeight_step (h i : ℕ) (hi : i < h+h) :
    (tentWeight h (i+1) : ℝ) - (tentWeight h i : ℝ) = if i < h then 1 else -1
```

Im Beweisskript sichtbar: `by_cases` (führt eine Fallunterscheidung durch); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `tent_identity` · theorem

[Original, Zeile 55](../../eigen/riemann/replay/src/MoebiusHaar.lean#L55). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem tent_identity (f : ℕ → ℝ) (a h : ℕ) :
    blockSum f a h - blockSum f (a+h) h =
      -(∑ i ∈ range (h+h), (tentWeight h (i+1) : ℝ) * (f (a+i+1) - f (a+i)))
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `rfl` (nutzt definitorische Gleichheit); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `moebius_tent` · theorem

[Original, Zeile 77](../../eigen/riemann/replay/src/MoebiusHaar.lean#L77). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem moebius_tent (a h : ℕ) (hh : 0 < h) :
    haar moebiusPrefix a h =
      -(∑ i ∈ range (2*h-1), (tentWeight h (i+1) : ℝ) *
        ((μ (a+i+1) : ℝ) / (a+i+1 : ℕ))) / Real.sqrt (2*(h : ℝ))
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `haar_sq` · lemma

[Original, Zeile 90](../../eigen/riemann/replay/src/MoebiusHaar.lean#L90). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma haar_sq (f : ℕ → ℝ) (a h : ℕ) :
    (haar f a h)^2 = (blockSum f a h - blockSum f (a+h) h)^2 / (2*(h : ℝ))
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen).

### `parseval` · theorem

[Original, Zeile 100](../../eigen/riemann/replay/src/MoebiusHaar.lean#L100). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem parseval (f : ℕ → ℝ) (a k : ℕ) :
    blockSum (fun n => (f n)^2) a (2^k) =
      (blockSum f a (2^k))^2 / (2^k : ℕ) + details f a k
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

### `mean_sub_mean` · lemma

[Original, Zeile 112](../../eigen/riemann/replay/src/MoebiusHaar.lean#L112). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma mean_sub_mean (f : ℕ → ℝ) (a h : ℕ) :
    blockMean f a h - blockMean f (a+h) h =
      Real.sqrt (2 * (h : ℝ)) / h * haar f a h
```

Im Beweisskript sichtbar: `by_cases` (führt eine Fallunterscheidung durch); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `adjacent_means` · theorem

[Original, Zeile 123](../../eigen/riemann/replay/src/MoebiusHaar.lean#L123). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem adjacent_means (f : ℕ → ℝ) (a h : ℕ) :
    blockMean f a h - blockMean f (a+h) (h+h) =
      (Real.sqrt (2 * (h : ℝ)) / h) * (haar f a h + haar f (a+h) h / 2)
```

Im Beweisskript sichtbar: `by_cases` (führt eine Fallunterscheidung durch); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `positivity` (bestimmt Positivität oder Nichtnegativität aus passenden Teilinformationen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um); `calc` (verkettet Gleichheiten oder Ungleichungen).

### `finite_telescope` · theorem

[Original, Zeile 141](../../eigen/riemann/replay/src/MoebiusHaar.lean#L141). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem finite_telescope (A : ℕ → ℝ) (n : ℕ) :
    (∑ j ∈ range n, (A j - A (j+1))) = A 0 - A n
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `large_prime_sign` · theorem

[Original, Zeile 148](../../eigen/riemann/replay/src/MoebiusHaar.lean#L148). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem large_prime_sign {p d : ℕ} (hp : p.Prime) (hd : 0 < d) (hlt : d < p) :
    μ (p*d) = -μ d
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um).

### `unique_large_prime` · theorem

[Original, Zeile 156](../../eigen/riemann/replay/src/MoebiusHaar.lean#L156). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem unique_large_prime {y p q d e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hy : y < p) (hqd : d ≤ y) (hd : 0 < d) (he : 0 < e) (hye : e ≤ y)
    (hh : p*d = q*e) : p = q ∧ d = e
```

Im Beweisskript sichtbar: `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `subst` (eliminiert eine Variable über eine Gleichheit); `exact` (übergibt einen expliziten Beweisterm); `rfl` (nutzt definitorische Gleichheit); `nlinarith` (verknüpft auch nichtlineare algebraische Fakten).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
