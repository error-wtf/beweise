# LocalHyperbola.lean

- Quelle: [eigen/riemann/replay/src/LocalHyperbola.lean](../../eigen/riemann/replay/src/LocalHyperbola.lean)
- Herkunft im Arbeitsbestand: `beweise/RH_RESEARCH/LEAN/LocalHyperbola.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `21e3d6873a177411d0e3ecc3bfd96ff1530e9ee4ae2fd87f8936ac3d275fc750`; Arbeitsstand (mtime, UTC): `2026-12-02T13:00:40+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.Algebra.BigOperators.Ring.Finset`, `Mathlib.Algebra.BigOperators.Group.Finset.Sigma`, `Mathlib.Order.Interval.Finset.Nat`
- Namespace-Zeilen: `RHResearch.LocalArithmetic`
- Kompilierungs- und Axiomstatus: [Replay](../REPRODUZIEREN.md); nur die exakte Quittung ist Evidenz.

## Fachliche Einordnung

Die Bodenfunktion legt die Quotienten-Zellen fest. Hyperbelumordnung gruppiert einen endlichen ganzzahligen Summenbereich um; aus der bloßen Umsortierung folgt keine Vorzeichenauslöschung.

## Einzelaussagen

### `quotient_cell` · theorem

[Original, Zeile 10](../../eigen/riemann/replay/src/LocalHyperbola.lean#L10). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem quotient_cell {x n q : ℕ} (hn : 0 < n) (hq : 0 < q) :
    x / n = q ↔ x / (q+1) < n ∧ n ≤ x / q
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik).

### `high_floor_hyperbola` · theorem

[Original, Zeile 20](../../eigen/riemann/replay/src/LocalHyperbola.lean#L20). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem high_floor_hyperbola {A : Type*} [AddCommMonoid A] (a : ℕ → A) (x N : ℕ) :
    ∑ n ∈ Ioc N x, (x/n) • a n =
      ∑ q ∈ Icc 1 (x/(N+1)), ∑ n ∈ Ioc N (x/q), a n
```

Im Beweisskript sichtbar: `calc` (verkettet Gleichheiten oder Ungleichungen); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `rfl` (nutzt definitorische Gleichheit); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `omega` (entscheidet ausgewählte lineare Ganzzahlarithmetik); `rw` (schreibt mit angegebenen Gleichheiten um); `ext` (reduziert Gleichheit auf komponentenweise Gleichheit); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
