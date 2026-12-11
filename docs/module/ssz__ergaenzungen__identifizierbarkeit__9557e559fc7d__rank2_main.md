# rank2_main.lean

- Quelle: [eigen/ssz/ergaenzungen/identifizierbarkeit/9557e559fc7d/rank2_main.lean](../../eigen/ssz/ergaenzungen/identifizierbarkeit/9557e559fc7d/rank2_main.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_RANK2_LEAN_V1/rank2_main.lean`; Zuordnung: SSZ-Ergänzung: identifizierbarkeit.
- SHA-256: `9557e559fc7d1e88ce2fedb14d6eb1e60d8668c4a91ff131949f64b85f9cec68`; Arbeitsstand (mtime, UTC): `2026-10-12T23:14:55.748634+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.Analysis.Calculus.FDeriv.Mul`, `Mathlib.Analysis.Calculus.FDeriv.Prod`
- Namespace-Zeilen: keine expliziten Treffer.

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 23 Theorem-Einträge | [`rank2_main`](../../eigen/ssz/ergaenzungen/identifizierbarkeit/9557e559fc7d/rank2_main.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Identifizierbarkeit__rank2_main.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-Identifizierbarkeit__rank2_main.json) |

## Fachliche Einordnung

Lokale Ranganalyse für zwei getrennte Parameterkombinationen. Aus der Nichtentartung folgt kein Beleg für ihre experimentelle Messbarkeit.

## Einzelaussagen

### `kernels_apply` · theorem

[Original, Zeile 13](../../eigen/ssz/ergaenzungen/identifizierbarkeit/9557e559fc7d/rank2_main.lean#L13). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem kernels_apply (r φ : ℝ) (hr : r ≠ 0) (hφ : φ ≠ 0) (a b : ℝ)
    (h₁ : φ * a + r * b = 0)
    (h₂ : -(φ / (r * r) * a) + r⁻¹ * b = 0) :
    a = 0 ∧ b = 0
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `rw` (schreibt mit angegebenen Gleichheiten um); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `exact` (übergibt einen expliziten Beweisterm); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `fderiv_prod` · theorem

[Original, Zeile 38](../../eigen/ssz/ergaenzungen/identifizierbarkeit/9557e559fc7d/rank2_main.lean#L38). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem fderiv_prod (r φ : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => p.2 * p.1) (prodCovector r φ) (r, φ)
```

Im Beweisskript sichtbar: `convert` (stellt Beweisterm und Ziel gegenüber und erzeugt verbleibende Gleichheitsziele); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `fderiv_div_direct` · theorem

[Original, Zeile 49](../../eigen/ssz/ergaenzungen/identifizierbarkeit/9557e559fc7d/rank2_main.lean#L49). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem fderiv_div_direct (r φ : ℝ) (hr : r ≠ 0) :
    HasFDerivAt (fun p : ℝ × ℝ => p.2 * (p.1)⁻¹) (wCovector r φ) (r, φ)
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um); `rfl` (nutzt definitorische Gleichheit); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen).

### `rank2_main` · theorem

[Original, Zeile 81](../../eigen/ssz/ergaenzungen/identifizierbarkeit/9557e559fc7d/rank2_main.lean#L81). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem rank2_main (r φ : ℝ) (hr : r ≠ 0) (hφ : φ ≠ 0) :
    Function.Injective
      (fderiv ℝ (fun p : ℝ × ℝ => (p.2 * p.1, p.2 * (p.1)⁻¹)) (r, φ))
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
