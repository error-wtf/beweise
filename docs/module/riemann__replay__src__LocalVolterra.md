# LocalVolterra.lean

- Quelle: [eigen/riemann/replay/src/LocalVolterra.lean](../../eigen/riemann/replay/src/LocalVolterra.lean)
- Herkunft im Arbeitsbestand: `beweise/RH_RESEARCH/LEAN/LocalVolterra.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `43a89ba27ab46e15a4ec6b8d45265e48ebb86468cfea47e0ace8d06275b93cb6`; Arbeitsstand (mtime, UTC): `2026-12-02T14:38:40+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `LocalArithmetic`
- Namespace-Zeilen: `RHResearch.LocalVolterra`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 3 Theorem-Einträge | [`LocalVolterra`](../../eigen/riemann/replay/src/LocalVolterra.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__LocalVolterra.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__LocalVolterra.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 3 Axiomabfragen | [`LocalVolterra`](../../eigen/riemann/replay/src/LocalVolterra.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/LocalVolterra.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 3 Axiomabfragen | [`LocalVolterra`](../../eigen/riemann/replay/src/LocalVolterra.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/LocalVolterra.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `RHResearch.LocalVolterra.grouped_shifted_integrals`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.LocalVolterra.shifted_pair`: `Classical.choice`, `Quot.sound`, `propext`.
- `RHResearch.LocalVolterra.shifted_pair_boundary`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Durch Verschiebung der Integrationsvariable und die verschwindende Randlänge werden kausale Paarintegrale identifiziert. Die gruppierten Integrale sind ein Zwischenschritt; die volle Stützzerlegung steht in CausalVolterra.

## Einzelaussagen

### `shifted_pair` · theorem

[Original, Zeile 9](../../eigen/riemann/replay/src/LocalVolterra.lean#L9). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem shifted_pair (t a b c : ℝ) :
    (∫ u in a..(t - b), (1 - (u - a)) * (c * exp (t - u - b))) =
      c * (t - a - b)
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten); `exact` (übergibt einen expliziten Beweisterm).

### `shifted_pair_boundary` · theorem

[Original, Zeile 24](../../eigen/riemann/replay/src/LocalVolterra.lean#L24). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem shifted_pair_boundary (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    (∫ u in log (n : ℝ)..(log ((m * n : ℕ) : ℝ) - log (m : ℝ)),
        (1 - (u - log (n : ℝ))) *
          ((μ m : ℝ) * exp (log ((m * n : ℕ) : ℝ) - u - log (m : ℝ)))) = 0
```

Im Beweisskript sichtbar: `rw` (schreibt mit angegebenen Gleichheiten um); `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions); `ring` (normalisiert Polynomidentitäten).

### `grouped_shifted_integrals` · theorem

[Original, Zeile 33](../../eigen/riemann/replay/src/LocalVolterra.lean#L33). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem grouped_shifted_integrals (t : ℝ) {K : ℕ} (hK : 0 < K) :
    (∑ k ∈ Icc 1 K, ∑ m ∈ k.divisors,
      ∫ u in log ((k / m : ℕ) : ℝ)..(t - log (m : ℝ)),
        (1 - (u - log ((k / m : ℕ) : ℝ))) * ((μ m : ℝ) * exp (t - u - log (m : ℝ)))) = t
```

Im Beweisskript sichtbar: `calc` (verkettet Gleichheiten oder Ungleichungen); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `rfl` (nutzt definitorische Gleichheit); `intro` (führt Voraussetzungen oder gebundene Variablen ein); `rw` (schreibt mit angegebenen Gleichheiten um); `exact` (übergibt einen expliziten Beweisterm); `exact_mod_cast` (transportiert einen Beweis über passende Zahltyp-Coercions); `ring` (normalisiert Polynomidentitäten).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
