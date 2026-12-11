# DiscreteLaplacianExact.lean

- Quelle: [eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean)
- Herkunft im Arbeitsbestand: `beweise/nachtraege/laplace-rc4/DiscreteLaplacianExact.lean`; Zuordnung: SSZ-Bezug: spektral-und-gitter.
- SHA-256: `ffe7067a3a1fdf91d4df0f1e6ec6cc9641593555c5115e4fc0abde10e97838b2`; Arbeitsstand (mtime, UTC): `2026-11-25T02:33:34.313118+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib`
- Namespace-Zeilen: `DiscreteLaplacianExact`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 61 Theorem-Einträge | [`DiscreteLaplacianExact`](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/SSZ-Einzelbezug__DiscreteLaplacianExact.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/SSZ-Einzelbezug__DiscreteLaplacianExact.json) |

## Fachliche Einordnung

Funktion im Archiv: [Bezug und Aussagegrenzen](../SSZ-VERWANDT.md). Byteverschiedene Arbeitsstände bleiben getrennt. Nur die Quellen mit ausgewiesenem Replay wurden hier neu geprüft.

## Einzelaussagen

### `next_val_lt` · theorem

[Original, Zeile 66](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L66). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem next_val_lt (i : Fin n) (h : i.val + 1 < n) : (next hn i).val = i.val + 1
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `next_val_wrap` · theorem

[Original, Zeile 69](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L69). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem next_val_wrap (i : Fin n) (h : i.val + 1 = n) : (next hn i).val = 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um).

### `prev_val_lt` · theorem

[Original, Zeile 73](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L73). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem prev_val_lt (i : Fin n) (h : 0 < i.val) : (prev hn i).val = i.val - 1
```

Im Beweisskript sichtbar: `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um).

### `prev_val_wrap` · theorem

[Original, Zeile 79](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L79). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem prev_val_wrap (i : Fin n) (h : i.val = 0) : (prev hn i).val = n - 1
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik).

### `next_prev` · theorem

[Original, Zeile 84](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L84). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem next_prev (i : Fin n) : next hn (prev hn i) = i
```

Im Beweisskript sichtbar: `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `rw` (schreibt mit angegebenen Gleichheiten um); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik).

### `prev_next` · theorem

[Original, Zeile 96](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L96). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem prev_next (i : Fin n) : prev hn (next hn i) = i
```

Im Beweisskript sichtbar: `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `rw` (schreibt mit angegebenen Gleichheiten um); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik); `ring` (normalisiert Polynomidentitäten); `exact` (übergibt einen expliziten Beweisterm).

### `sum_next` · theorem

[Original, Zeile 118](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L118). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem sum_next (u : Fin n → ℝ) : ∑ i, u (next hn i) = ∑ i, u i
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit).

### `sum_prev` · theorem

[Original, Zeile 121](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L121). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem sum_prev (u : Fin n → ℝ) : ∑ i, u (prev hn i) = ∑ i, u i
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm).

### `secondDiff_eq_delta` · theorem

[Original, Zeile 139](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L139). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem secondDiff_eq_delta (u : Fin n → ℝ) (i : Fin n) :
    secondDiff hn u i = cyclicDelta hn u i - cyclicDelta hn u (prev hn i)
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `secondDiff_const` · theorem

[Original, Zeile 145](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L145). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem secondDiff_const (c : ℝ) (i : Fin n) : secondDiff hn (fun _ => c) i = 0
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ring` (normalisiert Polynomidentitäten).

### `sum_secondDiff` · theorem

[Original, Zeile 150](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L150). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem sum_secondDiff (u : Fin n → ℝ) : ∑ i, secondDiff hn u i = 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `rfl` (nutzt definitorische Gleichheit); `ring` (normalisiert Polynomidentitäten).

### `delta_all_eq` · theorem

[Original, Zeile 162](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L162). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem delta_all_eq (d : Fin n → ℝ) (h : ∀ i, d i = d (prev hn i)) :
    ∀ i j : Fin n, d i = d j
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik); `rw` (schreibt mit angegebenen Gleichheiten um); `rfl` (nutzt definitorische Gleichheit); `exact` (übergibt einen expliziten Beweisterm).

### `secondDiff_zero_const` · theorem

[Original, Zeile 186](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L186). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem secondDiff_zero_const (u : Fin n → ℝ) (h : ∀ i, secondDiff hn u i = 0) :
    ∀ i j : Fin n, u i = u j
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `rfl` (nutzt definitorische Gleichheit); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `ring` (normalisiert Polynomidentitäten); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `exact` (übergibt einen expliziten Beweisterm); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur).

### `cyclic_poisson_source_neutral` · theorem

[Original, Zeile 267](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L267). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem cyclic_poisson_source_neutral {c κ : ℝ} {u q : Fin n → ℝ} (hκ : κ ≠ 0)
    (h : ∀ i, c * c * secondDiff hn u i + κ * q i = 0) :
    ∑ i, q i = 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `exact` (übergibt einen expliziten Beweisterm).

### `symbol_nonneg` · theorem

[Original, Zeile 284](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L284). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem symbol_nonneg (k : ℝ) : 0 ≤ 2 - 2 * Real.cos k
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `symbol_eq_zero_iff` · theorem

[Original, Zeile 289](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L289). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem symbol_eq_zero_iff (k : ℝ) :
    (2 - 2 * Real.cos k = 0 ↔ ∃ m : ℤ, (m : ℝ) * (2 * Real.pi) = k)
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `exact` (übergibt einen expliziten Beweisterm).

### `wrong_symbol_strictly_positive` · theorem

[Original, Zeile 302](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L302). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem wrong_symbol_strictly_positive (k : ℝ) : 2 ≤ 4 - 2 * Real.cos k
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `wrong_symbol_ne_zero` · theorem

[Original, Zeile 306](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L306). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem wrong_symbol_ne_zero (k : ℝ) : 4 - 2 * Real.cos k ≠ 0
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `constant_mode_contrast_baseline` · theorem

[Original, Zeile 312](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L312). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem constant_mode_contrast_baseline :
    (2 - 2 * Real.cos 0 : ℝ) = 0 ∧ (4 - 2 * Real.cos 0 : ℝ) = 2
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

### `baseline_scalars_hold` · theorem

[Original, Zeile 317](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L317). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem baseline_scalars_hold (k : ℝ) (h : 4 - 2 * Real.cos k = 0) :
    Real.cos k ≥ 2 ∧ Real.cos k ≠ 2
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen); `intro` (führt Voraussetzungen oder gebundene Variablen ein).

### `msd2_s1a_zero` · theorem

[Original, Zeile 332](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L332). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem msd2_s1a_zero (c0 cx cy cd : ℝ) :
    c0 * 0 + cx * 1 + cx * (-1) + cy * 0 + cy * 0
      + cd * 1 + cd * (-1) + cd * (-1) + cd * 1 = 0
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten).

### `msd2_s1b_zero` · theorem

[Original, Zeile 337](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L337). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem msd2_s1b_zero (c0 cx cy cd : ℝ) :
    c0 * 0 + cx * 0 + cx * 0 + cy * 1 + cy * (-1)
      + cd * 1 + cd * (-1) + cd * 1 + cd * (-1) = 0
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten).

### `msd2_s2ab_zero` · theorem

[Original, Zeile 344](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L344). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem msd2_s2ab_zero (cd : ℝ) :
    cd * ((1 : ℝ) * 1) + cd * ((-1 : ℝ) * 1)
      + cd * ((1 : ℝ) * (-1)) + cd * ((-1 : ℝ) * (-1)) = 0
```

Im Beweisskript sichtbar: `ring` (normalisiert Polynomidentitäten).

### `msd2_f1_family` · theorem

[Original, Zeile 352](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L352). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem msd2_f1_family (c0 cx cy cd : ℝ)
    (hS0 : c0 + 2 * cx + 2 * cy + 4 * cd = 0)
    (hIso : 2 * cx + 4 * cd = 2 * cy + 4 * cd) :
    cy = cx ∧ c0 = -4 * cd - 4 * cy ∧ c0 + 2 * cx + 2 * cy + 4 * cd = 0
```

Im Beweisskript sichtbar: `linarith` (verknüpft lineare Gleichungen/Ungleichungen).

### `msd2_family_const_mode` · theorem

[Original, Zeile 360](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L360). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem msd2_family_const_mode (c0 cx cy cd c : ℝ) (h : cy = cx)
    (h0 : c0 = -4 * cd - 4 * cy) :
    c0 * c + 2 * (cx * c) + 2 * (cy * c) + 4 * (cd * c) = 0
```

Im Beweisskript sichtbar: `subst` (eliminiert eine Variable über eine Gleichheit); `ring` (normalisiert Polynomidentitäten).

### `stencil_const_mode_value` · theorem

[Original, Zeile 367](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L367). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem stencil_const_mode_value {κ : Type*} [Fintype κ] (offs : κ → Fin n)
    (w : κ → ℝ) (c : ℝ) :
    (∑ j, w j * (fun _ => c) (offs j)) = c * ∑ j, w j
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

### `stencil_annihilates_const_iff` · theorem

[Original, Zeile 375](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L375). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem stencil_annihilates_const_iff {κ : Type*} [Fintype κ] (hn0 : 0 < n)
    (offs : κ → Fin n) (w : κ → ℝ) :
    (∑ j, w j = 0) ↔
      (∀ c : ℝ, ∀ _i : Fin n, (∑ j, w j * (fun _ => c) (offs j)) = 0)
```

Im Beweisskript sichtbar: `constructor` (zerlegt das Ziel über seine Konstruktoren); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `simpa` (vereinfacht Ziel und Zeugen bzw. Annahmen vor dem Abgleich).

### `dirichlet_const_mode_row` · theorem

[Original, Zeile 401](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L401). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem dirichlet_const_mode_row (c : ℝ) (i : Fin n)
    (h : i.val = 0 ∨ i.val + 1 = n) : dirichletRow (fun _ => c) i = c
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um).

### `dirichlet_kernel_no_constants` · theorem

[Original, Zeile 408](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L408). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem dirichlet_kernel_no_constants (hn0 : 0 < n) (c : ℝ)
    (h : ∀ i : Fin n, dirichletRow (fun _ => c) i = 0) : c = 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `rfl` (nutzt definitorische Gleichheit); `exact` (übergibt einen expliziten Beweisterm).

### `walk_gap_at_zero` · theorem

[Original, Zeile 422](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L422). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem walk_gap_at_zero (theta eps : ℝ) (hθ : theta ≠ 0) (hε : eps ≠ 0) :
    theta / eps ≠ 0
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `laplace_symbol_at_zero` · theorem

[Original, Zeile 427](../../eigen/ssz-verwandt/spektral-und-gitter/ffe7067a3a1f/DiscreteLaplacianExact.lean#L427). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem laplace_symbol_at_zero : (2 - 2 * Real.cos 0 : ℝ) = 0
```

Im Beweisskript sichtbar: `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
