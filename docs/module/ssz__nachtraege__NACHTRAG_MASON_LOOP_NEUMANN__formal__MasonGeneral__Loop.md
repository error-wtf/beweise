# Loop.lean

- Quelle: [eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/MasonGeneral/Loop.lean](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/MasonGeneral/Loop.lean)
- Herkunft im Arbeitsbestand: `physics/SSZ_THEORIEENTWICKLUNG_20261115/NACHTRAG_MASON_LOOP_NEUMANN/formal/MasonGeneral/Loop.lean`; Zuordnung: SSZ-Theorieentwicklung: datierter Nachtrag.
- SHA-256: `9eeb1be3af759e7bacdab768ea1d2d40d751a823632eb8ae5232abcd229432b2`; Arbeitsstand (mtime, UTC): `2026-11-24T20:03:56+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.Tactic`, `Mathlib.LinearAlgebra.Matrix.Determinant.Basic`, `Mathlib.GroupTheory.Perm.Cycle.Type`, `Mathlib.GroupTheory.Perm.Sign`, `Mathlib.GroupTheory.Perm.Support`, `Mathlib.GroupTheory.Perm.Fin`, `Mathlib.Order.Interval.Finset.Fin`, `Mathlib.Logic.Equiv.Fintype`
- Namespace-Zeilen: `Mason`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 19 Theorem-Einträge | [`MasonGeneral.Loop`](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/MasonGeneral/Loop.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/SSZ-NachtragMason__MasonGeneral_Loop.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/SSZ-NachtragMason__MasonGeneral_Loop.json) |

## Fachliche Einordnung

Zerlegt die Determinantenentwicklung nach markierten Permutationen, ordnet sie eindeutig Schleifen zu und ermittelt das Vorzeichen aus den Zyklen. Die endliche Schleifenformel beweist noch keine Konvergenz einer unendlichen Resolvente.

## Einzelaussagen

### `toLoops_injective` · theorem

[Original, Zeile 71](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/MasonGeneral/Loop.lean#L71). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem toLoops_injective : Function.Injective (toLoops (n := n))
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `exact` (übergibt einen expliziten Beweisterm); `rw` (schreibt mit angegebenen Gleichheiten um).

### `toLoops_surjective` · theorem

[Original, Zeile 76](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/MasonGeneral/Loop.lean#L76). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem toLoops_surjective : Function.Surjective (toLoops (n := n))
```

Im Beweisskript sichtbar: `rfl` (nutzt definitorische Gleichheit); `exact` (übergibt einen expliziten Beweisterm).

### `toLoops_bijective` · theorem

[Original, Zeile 83](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/MasonGeneral/Loop.lean#L83). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem toLoops_bijective : Function.Bijective (toLoops (n := n))
```

Kein beschriebener Taktiktreffer. Der exakte Term bzw. das weitere Skript steht an der Originalstelle.

### `prod_one_sub_eq_sum_powerset` · theorem

[Original, Zeile 101](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/MasonGeneral/Loop.lean#L101). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem prod_one_sub_eq_sum_powerset {ι : Type*} [DecidableEq ι] (f : ι → R)
    (s : Finset ι) :
    (∏ i ∈ s, (1 - f i)) =
      ∑ t ∈ s.powerset, (-1 : R) ^ t.card * ∏ i ∈ t, f i
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um); `rfl` (nutzt definitorische Gleichheit); `exact` (übergibt einen expliziten Beweisterm); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `constructor` (zerlegt das Ziel über seine Konstruktoren); `rcases` (zerlegt eine Fall-, Existenz- oder Produktstruktur); `ring` (normalisiert Polynomidentitäten).

### `sign_eq_neg_one_pow_add` · theorem

[Original, Zeile 149](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/MasonGeneral/Loop.lean#L149). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem sign_eq_neg_one_pow_add {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) :
    Equiv.Perm.sign σ =
      (-(1 : ℤˣ)) ^ (σ.support.card + Multiset.card σ.cycleType)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um).

### `cast_negOneUnit_pow` · theorem

[Original, Zeile 157](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/MasonGeneral/Loop.lean#L157). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem cast_negOneUnit_pow (j : ℕ) :
    (↑↑((-(1 : ℤˣ)) ^ j) : R) = (-1 : R) ^ j
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um).

### `det_one_sub_eq_sum_marked` · theorem

[Original, Zeile 168](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/MasonGeneral/Loop.lean#L168). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem det_one_sub_eq_sum_marked (A : Matrix (Fin n) (Fin n) R) :
    (1 - A).det =
      ∑ mp : Marked n,
        (↑↑(Equiv.Perm.sign mp.1.1) : R) *
          ((-1 : R) ^ (mp.1.2.card + mp.1.1.support.card)) *
          (∏ i ∈ mp.1.2, A i i) *
          (∏ x : {x // x ∈ mp.1.1.support}, A (mp.1.1 x) x)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `exact` (übergibt einen expliziten Beweisterm); `calc` (verkettet Gleichheiten oder Ungleichungen); `rfl` (nutzt definitorische Gleichheit); `ring` (normalisiert Polynomidentitäten); `constructor` (zerlegt das Ziel über seine Konstruktoren).

### `det_one_sub_eq_loop_sum` · theorem

[Original, Zeile 317](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/MasonGeneral/Loop.lean#L317). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem det_one_sub_eq_loop_sum (A : Matrix (Fin n) (Fin n) R) :
    (1 - A).det =
      ∑ l : LoopIdx n, loopSign l * loopWeight A l
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `exact` (übergibt einen expliziten Beweisterm).

### `mason_two_loop_sum` · theorem

[Original, Zeile 362](../../eigen/ssz/nachtraege/NACHTRAG_MASON_LOOP_NEUMANN/formal/MasonGeneral/Loop.lean#L362). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem mason_two_loop_sum (a b c d : R) :
    ∑ l : LoopIdx 2,
        loopSign l * loopWeight (Matrix.of !![a, b; c, d]) l =
      1 - (a + d + b * c) + a * d
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rfl` (nutzt definitorische Gleichheit); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
