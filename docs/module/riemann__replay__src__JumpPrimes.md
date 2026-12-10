# JumpPrimes.lean

- Quelle: [eigen/riemann/replay/src/JumpPrimes.lean](../../eigen/riemann/replay/src/JumpPrimes.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/JumpPrimes.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `e87d9cc45246b00ffd3bea550543e23c8dd12997cf1808325d4898876dd1cd31`; Arbeitsstand (mtime, UTC): `2026-11-25T18:04:37+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `JumpTransport`, `Mathlib.NumberTheory.LSeries.Dirichlet`
- Namespace-Zeilen: `JumpPrimes`

## Prüfstatus dieser Fassung

Die Zuordnung gilt für bytegleichen Quelltext im unten genannten Laufkontext, nicht automatisch für einen abweichenden Importgraphen.

| Lauf | Status | Geprüfte Quellstelle | Beleg |
|---|---|---|---|
| Strichter Replay 10.12. | `STRICT_FULL`; 4 Theorem-Einträge | [`JumpPrimes`](../../eigen/riemann/replay/src/JumpPrimes.lean) | [Quittung](../../forschung/belege/quittung.json) · [Rohlog](../../forschung/belege/replay-20261210/logs/RH-Eigen__JumpPrimes.compile.log) · [Theorem-Typen](../../forschung/belege/replay-20261210/typen/RH-Eigen__JumpPrimes.json) |
| RH-Replay 03.12. | `RH_BUILD_WITH_QUERIES`; 2 Axiomabfragen | [`JumpPrimes`](../../eigen/riemann/replay/src/JumpPrimes.lean) | [Quittung](../../evidence/replay-rh/receipt.json) · [Rohlog](../../evidence/replay-rh/JumpPrimes.log) |
| RH-Replay 02.12. | `RH_BUILD_WITH_QUERIES`; 2 Axiomabfragen | [`JumpPrimes`](../../eigen/riemann/replay/src/JumpPrimes.lean) | [Quittung](../../evidence/rh-20261202/receipt.json) · [Rohlog](../../evidence/rh-20261202/JumpPrimes.log) |

Benannte transitive Axiome im vollständigen RH-Replay (kein Ersatz für die Signaturprüfung):

- `JumpPrimes.normalization`: `Classical.choice`, `Quot.sound`, `propext`.
- `JumpPrimes.prime_identity`: `Classical.choice`, `Quot.sound`, `propext`.

## Fachliche Einordnung

Bindet die arithmetische von-Mangoldt-Darstellung an die entvollständigte Zeta-Identität; archimedische Korrektur und Normierung bleiben explizit. Das Eulergebiet ist nicht der gesamte kritische Streifen.

## Einzelaussagen

### `normalization` · theorem

[Original, Zeile 10](../../eigen/riemann/replay/src/JumpPrimes.lean#L10). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem normalization {s : ℂ} (hs : 1 < s.re) : uncomplete s = riemannZeta s
```

Im Beweisskript sichtbar: `intro` (führt Voraussetzungen oder gebundene Variablen ein); `simp` (normalisiert mit Simp-Regeln und den angegebenen Zusätzen); `norm_num` (wertet exakte Zahlenarithmetik und Vergleiche aus); `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `rw` (schreibt mit angegebenen Gleichheiten um); `ring` (normalisiert Polynomidentitäten).

### `prime_identity` · theorem

[Original, Zeile 19](../../eigen/riemann/replay/src/JumpPrimes.lean#L19). Dateiweite `variable`- und Namespace-Bindungen gelten zusätzlich.

```lean
theorem prime_identity {s : ℂ} (hs : 1 < s.re) :
    LSeries (fun n : ℕ => (ArithmeticFunction.vonMangoldt n : ℂ)) s = -deriv uncomplete s / uncomplete s
```

Im Beweisskript sichtbar: `apply` (reduziert das Ziel auf die Prämissen eines Beweisterms); `exact` (übergibt einen expliziten Beweisterm); `rw` (schreibt mit angegebenen Gleichheiten um).

## Methodengrenze

Quelltextindex, kein Lean-Parser: Bindungen aus dem Modulkontext, Makros, generierte und mehrzeilig ungewöhnlich formatierte Deklarationen können vom Index abweichen. Die Originaldatei bleibt maßgeblich; die Taktikliste ist kein formaler Abhängigkeitsbeweis.
