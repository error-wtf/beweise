# nogo_rank1.lean

- Quelle: [eigen/ssz/ergaenzungen/identifizierbarkeit/d60f17da3248/nogo_rank1.lean](../../eigen/ssz/ergaenzungen/identifizierbarkeit/d60f17da3248/nogo_rank1.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_NOGO_RANK1_LEAN_V1/nogo_rank1.lean`; Zuordnung: SSZ-Ergänzung: identifizierbarkeit.
- SHA-256: `d60f17da3248f917da2ae02187865b399b3bcef021de9ea061cf08f7e213cac2`; Arbeitsstand (mtime, UTC): `2026-10-12T22:01:04.994743+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.Analysis.Calculus.FDeriv.Basic`, `Mathlib.Analysis.Calculus.FDeriv.Mul`, `Mathlib.Analysis.Calculus.Deriv.CompMul`, `Mathlib.Analysis.SpecialFunctions.ExpDeriv`
- Namespace-Zeilen: `SSZ`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 8 Theorem-Einträge | [`nogo_rank1`](../../eigen/ssz/ergaenzungen/identifizierbarkeit/d60f17da3248/nogo_rank1.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-Identifizierbarkeit__nogo_rank1.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-Identifizierbarkeit__nogo_rank1.json) |

## Fachliche Einordnung

No-Go für Parameterauflösung aus einer Rang-eins-Struktur. Geltungsbereich ist die angegebene Faktorisierung, nicht jede denkbare SSZ-Beobachtung.

## Einzelaussagen

### `hasFDerivAt_prod` · lemma

[Original, Zeile 37](../../eigen/ssz/ergaenzungen/identifizierbarkeit/d60f17da3248/nogo_rank1.lean#L37). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
lemma hasFDerivAt_prod (r φ : ℝ) :
    HasFDerivAt (fun p : ℝ × ℝ => p.1 * p.2) (prodCovector r φ) (r, φ)
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm).

### `nogo_rank1` · theorem

[Original, Zeile 49](../../eigen/ssz/ergaenzungen/identifizierbarkeit/d60f17da3248/nogo_rank1.lean#L49). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem nogo_rank1 {r φ : ℝ} (g : ι → ℝ → ℝ)
    (hg : ∀ i, DifferentiableAt ℝ (g i) (r * φ)) (i : ι) :
    HasFDerivAt (fun p : ℝ × ℝ => g i (p.1 * p.2))
      (deriv (g i) (r * φ) • prodCovector r φ) (r, φ)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `column_proportional` · theorem

[Original, Zeile 69](../../eigen/ssz/ergaenzungen/identifizierbarkeit/d60f17da3248/nogo_rank1.lean#L69). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem column_proportional {r φ : ℝ} (g : ℝ → ℝ)
    (hg : DifferentiableAt ℝ g (r * φ)) :
    r * deriv (fun r' => g (r' * φ)) r
      = φ * deriv (fun φ' => g (r * φ')) φ
```

Im Beweisskript sichtbar: `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `d_only_degenerate` · theorem

[Original, Zeile 89](../../eigen/ssz/ergaenzungen/identifizierbarkeit/d60f17da3248/nogo_rank1.lean#L89). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem d_only_degenerate (r φ : ℝ) (hne : 2 - Real.exp (-(r * φ)) ≠ 0) :
    HasFDerivAt
      (fun p : ℝ × ℝ => 1 / (2 - Real.exp (-(p.1 * p.2))))
      ((deriv (fun u => 1 / (2 - Real.exp (-u))) (r * φ)) • prodCovector r φ)
      (r, φ)
```

Im Beweisskript sichtbar: `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `exact` (übergibt einen expliziten Beweisterm); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
