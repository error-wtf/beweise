# MoebiusBlockEnergy.lean

- Quelle: [eigen/riemann/replay/src/MoebiusBlockEnergy.lean](../../eigen/riemann/replay/src/MoebiusBlockEnergy.lean)
- Herkunft im Arbeitsbestand: `beweise/RH_RESEARCH/LEAN/MoebiusBlockEnergy.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `98b05ed2afee3d52fbeab2a053b05d7b43bed682a6fe25c56db6b1b37dc5164b`; Arbeitsstand (mtime, UTC): `2026-12-02T16:32:16+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `Mathlib.Algebra.BigOperators.Ring.Finset`, `Mathlib.Basic.Real.Basic`, `Mathlib.Tactic.Ring`, `Mathlib.Tactic.FieldSimp`, `Mathlib.Tactic.Linarith`
- Namespace-Zeilen: `RHResearch.MoebiusBlockEnergy`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 4 Theorem-Einträge | [`MoebiusBlockEnergy`](../../eigen/riemann/replay/src/MoebiusBlockEnergy.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261211/logs/RH-Eigen__MoebiusBlockEnergy.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261211/typen/RH-Eigen__MoebiusBlockEnergy.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 2 Axiomabfragen | [`MoebiusBlockEnergy`](../../eigen/riemann/replay/src/MoebiusBlockEnergy.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/MoebiusBlockEnergy.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 2 Axiomabfragen | [`MoebiusBlockEnergy`](../../eigen/riemann/replay/src/MoebiusBlockEnergy.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/MoebiusBlockEnergy.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `RHResearch.MoebiusBlockEnergy.centered`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.MoebiusBlockEnergy.orderedPairs`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Die Quadrate der zentrierten Präfixe und die geordneten Paare zählen denselben endlichen Ausdruck in zwei Formen. Das Varianzbudget bestimmt nicht die signierten Blockmittel der echten Möbius-Funktion.

## Einzelaussagen

### `centered` · theorem

[Original, Zeile 12](../../eigen/riemann/replay/src/MoebiusBlockEnergy.lean#L12). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem centered {ι : Type*} (s : Finset ι) (r : ι → ℝ) (b : ℝ)
    (hb : ∑ i ∈ s, r i = (s.card : ℝ) * b) :
    ∑ i ∈ s, (r i)^2 = (s.card : ℝ) * b^2 + ∑ i ∈ s, (r i - b)^2
```

Im Beweisskript sichtbar: `calc` (verkettet Gleichheiten oder Ungleichungen); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `rfl` (nutzt definitorische Gleichheit); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `ring` (normalisiert Polynomidentitäten); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `rw` (schreibt mit angegebenen Gleichheiten um).

### `orderedPairs` · theorem

[Original, Zeile 27](../../eigen/riemann/replay/src/MoebiusBlockEnergy.lean#L27). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem orderedPairs {ι : Type*} (s : Finset ι) (r : ι → ℝ) (b : ℝ)
    (hb : ∑ i ∈ s, r i = (s.card : ℝ) * b) :
    (∑ i ∈ s, ∑ j ∈ s, (r i - r j)^2) =
      2 * (s.card : ℝ) * ∑ i ∈ s, (r i - b)^2
```

Im Beweisskript sichtbar: `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `calc` (verkettet Gleichheiten oder Ungleichungen); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `rfl` (nutzt definitorische Gleichheit); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `ring` (normalisiert Polynomidentitäten); `rw` (schreibt mit angegebenen Gleichheiten um).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
