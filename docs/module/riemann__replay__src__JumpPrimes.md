# JumpPrimes.lean

- Quelle: [eigen/riemann/replay/src/JumpPrimes.lean](../../eigen/riemann/replay/src/JumpPrimes.lean)
- Herkunft im Arbeitsbestand: `beweise/track_D_work/runs/C/JumpPrimes.lean`; Zuordnung: RH: frischer Reproduktionssatz.
- SHA-256: `e87d9cc45246b00ffd3bea550543e23c8dd12997cf1808325d4898876dd1cd31`; Arbeitsstand (mtime, UTC): `2026-11-25T18:04:37+00:00`.
- Git-Metadaten für die exakten Bytes: kein identischer Git-Blob mit Datierung in der geprüften Pfadhistorie belegt.
- Autoren und Lizenz: [Rollen und Grenzen](../../AUTHORS.md), [Lizenz nach Bereich](../LIZENZEN.md); keine Einzelurheberschaft aus Dateidatum abgeleitet.
- Importzeilen: `JumpTransport`, `Mathlib.NumberTheory.LSeries.Dirichlet`
- Namespace-Zeilen: `JumpPrimes`
- Kompilierungs- und Axiomstatus: [Replay](../REPRODUZIEREN.md); nur die exakte Quittung ist Evidenz.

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
