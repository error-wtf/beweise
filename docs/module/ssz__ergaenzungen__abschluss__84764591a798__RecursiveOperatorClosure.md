# RecursiveOperatorClosure.lean

- Quelle: [eigen/ssz/ergaenzungen/abschluss/84764591a798/RecursiveOperatorClosure.lean](../../eigen/ssz/ergaenzungen/abschluss/84764591a798/RecursiveOperatorClosure.lean)
- Herkunft im Arbeitsbestand: `beweise/adjudikation-v4/abnahme/RecursiveOperatorClosure.lean`; Zuordnung: SSZ-Ergänzung: abschluss.
- SHA-256: `84764591a798790271a013eb8e791b5729f8121915f3cd74b48727da99de9cb3`; Arbeitsstand (mtime, UTC): `2026-11-25T03:34:21.522513+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.Topology.MetricSpace.Contracting`, `Mathlib.Topology.UniformSpace.Real`
- Namespace-Zeilen: `RecursiveOperatorClosure`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 19 Theorem-Einträge | [`RecursiveOperatorClosure`](../../eigen/ssz/ergaenzungen/abschluss/84764591a798/RecursiveOperatorClosure.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-Abschluss__RecursiveOperatorClosure.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-Abschluss__RecursiveOperatorClosure.json) |

## Fachliche Einordnung

Fixpunkt, Iterationskonvergenz und Abbruchfehler unter strikter Kontraktion; ohne diese Voraussetzung sind Gegenfälle möglich. Die Hypothese selbst wird nicht für beliebige SSZ-Operatoren bewiesen.

## Einzelaussagen

### `solver_existence_unique` · theorem

[Original, Zeile 56](../../eigen/ssz/ergaenzungen/abschluss/84764591a798/RecursiveOperatorClosure.lean#L56). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem solver_existence_unique [Nonempty α] [CompleteSpace α]
    (hf : ContractingWith K f) : ∃! x : α, IsFixedPt f x
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `solver_tendsto` · theorem

[Original, Zeile 63](../../eigen/ssz/ergaenzungen/abschluss/84764591a798/RecursiveOperatorClosure.lean#L63). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem solver_tendsto [Nonempty α] [CompleteSpace α]
    (hf : ContractingWith K f) (x : α) :
    Tendsto (fun n : ℕ => f^[n] x) atTop (nhds (ContractingWith.fixedPoint f hf))
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm).

### `truncation_bound` · theorem

[Original, Zeile 73](../../eigen/ssz/ergaenzungen/abschluss/84764591a798/RecursiveOperatorClosure.lean#L73). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem truncation_bound [Nonempty α] [CompleteSpace α]
    (hf : ContractingWith K f) (x : α) (n : ℕ) :
    dist (f^[n] x) (ContractingWith.fixedPoint f hf) ≤
      (dist x (f x) : ℝ) * (K : ℝ) ^ n / (1 - K)
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm).

### `truncation_step_contracts` · theorem

[Original, Zeile 82](../../eigen/ssz/ergaenzungen/abschluss/84764591a798/RecursiveOperatorClosure.lean#L82). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem truncation_step_contracts [Nonempty α] [CompleteSpace α]
    (hf : ContractingWith K f) (x : α) (n : ℕ) :
    dist (f^[n + 1] x) (ContractingWith.fixedPoint f hf) ≤
      K * dist (f^[n] x) (ContractingWith.fixedPoint f hf)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `residual_bound` · theorem

[Original, Zeile 98](../../eigen/ssz/ergaenzungen/abschluss/84764591a798/RecursiveOperatorClosure.lean#L98). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem residual_bound (hf : ContractingWith K f) (x : α) (n : ℕ) :
    dist (f^[n] x) (f^[n + 1] x) ≤ (dist x (f x) : ℝ) * (K : ℝ) ^ n
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm).

### `counterexample_without_strictness` · theorem

[Original, Zeile 109](../../eigen/ssz/ergaenzungen/abschluss/84764591a798/RecursiveOperatorClosure.lean#L109). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem counterexample_without_strictness :
    LipschitzWith (1 : ℝ≥0) (fun x : ℝ => x + 1) ∧
      ¬ ∃ x : ℝ, IsFixedPt (fun x : ℝ => x + 1) x
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten); `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `contractingWith_affine` · theorem

[Original, Zeile 125](../../eigen/ssz/ergaenzungen/abschluss/84764591a798/RecursiveOperatorClosure.lean#L125). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem contractingWith_affine (a b : ℝ) (h : |a| < 1) :
    ContractingWith ⟨|a|, abs_nonneg a⟩ (fun x : ℝ => a * x + b)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten); `rfl` (nutzt definitorische Gleichheit); `exact` (übergibt einen expliziten Beweisterm).

### `affine_isFixedPt` · theorem

[Original, Zeile 136](../../eigen/ssz/ergaenzungen/abschluss/84764591a798/RecursiveOperatorClosure.lean#L136). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem affine_isFixedPt (a b : ℝ) (h : |a| < 1) :
    IsFixedPt (fun x : ℝ => a * x + b) (b / (1 - a))
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `field_simp` (beseitigt Nenner unter den erforderlichen Nichtnullbedingungen); `ring` (normalisiert Polynomidentitäten).

### `affine_fixedPoint_eq` · theorem

[Original, Zeile 144](../../eigen/ssz/ergaenzungen/abschluss/84764591a798/RecursiveOperatorClosure.lean#L144). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem affine_fixedPoint_eq (a b : ℝ) (h : |a| < 1) :
    ContractingWith.fixedPoint (fun x : ℝ => a * x + b) (contractingWith_affine a b h)
      = b / (1 - a)
```

Im Beweisskript sichtbar: `exact` (übergibt einen expliziten Beweisterm).

### `affine_closure_tendsto` · theorem

[Original, Zeile 151](../../eigen/ssz/ergaenzungen/abschluss/84764591a798/RecursiveOperatorClosure.lean#L151). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem affine_closure_tendsto (a b x₀ : ℝ) (h : |a| < 1) :
    Tendsto (fun n : ℕ => (fun x : ℝ => a * x + b)^[n] x₀) atTop (nhds (b / (1 - a)))
```

Im Beweisskript sichtbar: `rwa` (schreibt um und benutzt eine passende Annahme).

### `normalized_closure_tendsto` · theorem

[Original, Zeile 163](../../eigen/ssz/ergaenzungen/abschluss/84764591a798/RecursiveOperatorClosure.lean#L163). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem normalized_closure_tendsto (sigma beta : ℝ) (habs : |sigma| = 1)
    (hbeta : 0 ≤ beta) (hlt : beta < 1) :
    Tendsto (fun n : ℕ => (fun x : ℝ => sigma * beta * x + 1)^[n] 0)
      atTop (nhds (1 / (1 - sigma * beta)))
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `exact` (übergibt einen expliziten Beweisterm).

### `normalized_closure_fixedPoint` · theorem

[Original, Zeile 173](../../eigen/ssz/ergaenzungen/abschluss/84764591a798/RecursiveOperatorClosure.lean#L173). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem normalized_closure_fixedPoint (sigma beta : ℝ) (habs : |sigma| = 1)
    (hbeta : 0 ≤ beta) (hlt : beta < 1) :
    ContractingWith.fixedPoint (fun x : ℝ => sigma * beta * x + 1)
      (contractingWith_affine (sigma * beta) 1 (by
        rw [abs_mul, habs, abs_of_nonneg hbeta]
        linarith)) = 1 / (1 - sigma * beta)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `exact` (übergibt einen expliziten Beweisterm).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
